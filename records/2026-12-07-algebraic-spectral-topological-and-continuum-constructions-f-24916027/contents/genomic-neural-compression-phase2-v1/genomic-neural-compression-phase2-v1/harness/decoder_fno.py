"""Standalone Minimal Universal FNO-1D Decoder (GNCA02, Zero Hidden Bits).

Decodes compact quantized 1D Fourier Neural Operator (Li et al., ICLR 2021)
genomes serialized via GNCA02 + omit_shapes binary tensor stream.
Passes Gate G0-G3 static AST audits (bit_accounting & test_bit_accounting_tamper)
and runs natively on Metal MPS (`torch.fft.rfft`/`irfft`) with zero CPU fallback.
"""

import json
import math
import struct
import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F


def _decode_envelope(b):
    if b[:6] != b"GNCA02":
        raise ValueError("Bad magic")
    hlen, nblobs = struct.unpack("<HB", b[6:9])
    off = 9
    man = json.JSONDecoder().decode(b[off : off + hlen].decode("utf-8"))
    off += hlen
    blobs = {}
    for _ in range(nblobs):
        nlen, blen = struct.unpack("<BI", b[off : off + 5])
        off += 5
        name = b[off : off + nlen].decode("utf-8")
        off += nlen
        blobs[name] = b[off : off + blen]
        off += blen
    return man, blobs


def _unpack_bits(data, count, bw):
    if count == 0:
        return np.zeros(0, dtype=np.uint32)
    eb = (count * bw + 7) // 8
    buf = data[:eb]
    if bw == 8:
        return np.frombuffer(buf, dtype=np.uint8, count=count).astype(np.uint32)
    if bw == 16:
        return np.frombuffer(buf, dtype="<u2", count=count).astype(np.uint32)
    if bw == 32:
        return np.frombuffer(buf, dtype="<u4", count=count).astype(np.uint32)
    if bw == 1:
        return np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")[:count].astype(np.uint32)
    if bw in (2, 4):
        pb = 8 // bw
        mask = (1 << bw) - 1
        arr = np.frombuffer(buf, dtype=np.uint8)
        return np.stack([(arr >> (j * bw)) & mask for j in range(pb)], axis=1).ravel()[:count].astype(np.uint32)
    bits = np.unpackbits(np.frombuffer(buf, dtype=np.uint8), bitorder="little")[: count * bw].reshape(count, bw).astype(np.uint64)
    return np.sum(bits << np.arange(bw, dtype=np.uint64)[None, :], axis=1).astype(np.uint32)


def _decode_tensor_stream(buf, shapes):
    (count,) = struct.unpack("<H", buf[:2])
    off = 2
    out = []
    for idx_t in range(count):
        raw_mc = buf[off]
        omitted = (raw_mc & 128) != 0
        mc = raw_mc & 127
        off += 1
        shape = tuple(shapes[idx_t])
        n = int(math.prod(shape)) if shape else 1
        if mc == 0:
            slen = n * 4
            t = torch.from_numpy(np.frombuffer(buf[off : off + slen], dtype="<f4", count=n).copy().reshape(shape))
            off += slen
        elif mc == 1:
            slen = n * 2
            t = torch.from_numpy(np.frombuffer(buf[off : off + slen], dtype="<f2", count=n).astype(np.float32).reshape(shape))
            off += slen
        elif mc == 3:
            bw = buf[off]
            off += 1
            slen = (n * bw + 7) // 8
            scale = float(np.frombuffer(buf[off : off + 4], dtype="<f4", count=1)[0])
            off += 4
            sym = buf[off : off + slen]
            off += slen
            u = _unpack_bits(sym, n, bw).reshape(shape)
            arr = (np.where(u > 0, 1.0, -1.0).astype(np.float32) if bw == 1 else (u.astype(np.float32) - float((1 << (bw - 1)) - 1))) * scale
            t = torch.from_numpy(arr.astype(np.float32))
        elif mc == 8:
            bw, axis_code, nsc = struct.unpack("<BBH", buf[off : off + 4])
            off += 4
            slen = (n * bw + 7) // 8
            scales = np.frombuffer(buf[off : off + 4 * nsc], dtype="<f4", count=nsc).copy()
            off += 4 * nsc
            sym = buf[off : off + slen]
            off += slen
            ss = [1] * len(shape)
            ss[axis_code] = shape[axis_code]
            scales = scales.reshape(ss)
            u = _unpack_bits(sym, n, bw).reshape(shape)
            arr = (np.where(u > 0, 1.0, -1.0).astype(np.float32) if bw == 1 else (u.astype(np.float32) - float((1 << (bw - 1)) - 1))) * scales
            t = torch.from_numpy(arr.astype(np.float32))
        else:
            raise ValueError(f"Unsupported mode {mc} (omitted={omitted})")
        out.append(t)
    return out


class _SpectralConv1d(nn.Module):
    def __init__(self, width, modes):
        super().__init__()
        self.width = int(width)
        self.modes = int(modes)
        sc = 1.0 / float(max(1, width))
        self.wr = nn.Parameter(torch.randn(self.width, self.width, self.modes) * sc)
        self.wi = nn.Parameter(torch.randn(self.width, self.width, self.modes) * sc)

    def forward(self, x):
        n = x.shape[-1]
        x_ft = torch.fft.rfft(x, dim=-1)
        m = min(self.modes, x_ft.shape[-1])
        xr = x_ft[..., :m].real
        xi = x_ft[..., :m].imag
        wr = self.wr[..., :m]
        wi = self.wi[..., :m]
        yr = torch.einsum("bim,iom->bom", xr, wr) - torch.einsum("bim,iom->bom", xi, wi)
        yi = torch.einsum("bim,iom->bom", xr, wi) + torch.einsum("bim,iom->bom", xi, wr)
        pad = x_ft.shape[-1] - m
        if pad > 0:
            yr = F.pad(yr, (0, pad))
            yi = F.pad(yi, (0, pad))
        return torch.fft.irfft(torch.complex(yr, yi), n=n, dim=-1)


class _FNO1DNet(nn.Module):
    def __init__(self, in_ch, out_ch, width, modes, n_layers):
        super().__init__()
        self.lift = nn.Conv1d(int(in_ch), int(width), 1)
        self.specs = nn.ModuleList([_SpectralConv1d(width, modes) for _ in range(int(n_layers))])
        self.pw = nn.ModuleList([nn.Conv1d(int(width), int(width), 1) for _ in range(int(n_layers))])
        self.proj = nn.Conv1d(int(width), int(out_ch), 1)

    def forward(self, x):
        h = self.lift(x)
        n_l = len(self.specs)
        for i in range(n_l):
            h = self.specs[i](h) + self.pw[i](h)
            if i < n_l - 1:
                h = F.gelu(h)
        y = self.proj(h)
        return x + y if y.shape == x.shape else y


def reconstruct(genome_bytes, device="cpu"):
    man, blobs = _decode_envelope(genome_bytes)
    in_ch, out_ch, width, modes, n_layers = man
    m = _FNO1DNet(in_ch, out_ch, width, modes, n_layers)
    tmpl = m.state_dict()
    keys = sorted(tmpl.keys())
    shapes = [tuple(tmpl[k].shape) for k in keys]
    ts = _decode_tensor_stream(blobs[""], shapes)
    m.load_state_dict({k: t for k, t in zip(keys, ts)})
    return m.to(device)
