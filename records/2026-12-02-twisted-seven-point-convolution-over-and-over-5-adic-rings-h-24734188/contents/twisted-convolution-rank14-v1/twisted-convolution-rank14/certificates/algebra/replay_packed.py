"""Kronecker substitution checks the three-way product tensor for each F5 certificate."""
from pathlib import Path
import json


def encode(vector, stride):
    return sum(v << (16*i*stride) for i,v in enumerate(vector))


for twist, formula in json.loads(Path(__file__).with_name("f5_twisted_rank14.json").read_text()).items():
    # The maximum coefficient is 14 * 4³, so all digits fit in sixteen bits.
    packed = sum(encode(a,1)*encode(a,7)*encode(w,49) for a,w in formula)
    for output in range(7):
        # Nonzero coefficients have i+j = output or i+j = output+7.
        matrix = [[0]*7 for _ in range(7)]
        for i in range(output+1):
            matrix[i][output-i] = 1
        for i in range(output+1,7):
            matrix[i][output+7-i] = int(twist)
        for row in matrix:
            for coefficient in row:
                assert (packed & 65535) % 5 == coefficient
                packed >>= 16
    assert packed == 0
    print(f"F5 twist {twist}: all 343 packed tensor coefficients pass")
