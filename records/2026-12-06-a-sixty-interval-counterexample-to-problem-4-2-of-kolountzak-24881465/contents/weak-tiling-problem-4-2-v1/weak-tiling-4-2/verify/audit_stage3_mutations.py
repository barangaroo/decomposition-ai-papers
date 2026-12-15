#!/usr/bin/env python3
"""Stage 3 Gate 3B: Fresh /tmp/ clean replay of reproduce.sh + 6 adversarial mutation tests."""
import os
import pathlib
import shutil
import subprocess
import sys
import tempfile
import time

CAMPAIGN = pathlib.Path(__file__).resolve().parent.parent


def run_cmd(cmd, cwd, env=None):
    return subprocess.run(cmd, cwd=str(cwd), text=True, capture_output=True, env=env)


def clone_package(dst: pathlib.Path, strip_project_oleans: bool = True):
    """Clone reproduce.sh and lean/ (using APFS copy-on-write on macOS for fast Mathlib cache)."""
    dst.mkdir(parents=True, exist_ok=True)
    shutil.copy2(CAMPAIGN / "reproduce.sh", dst / "reproduce.sh")
    # Use cp -cR on macOS (APFS CoW) to clone lean/ quickly without modifying source!
    proc = subprocess.run(["cp", "-cR", str(CAMPAIGN / "lean"), str(dst / "lean")], capture_output=True, text=True)
    if proc.returncode != 0:
        shutil.copytree(CAMPAIGN / "lean", dst / "lean")
    if strip_project_oleans:
        # Delete ALL compiled artifacts for Challenge and Solution so Lake compiles them 100% fresh!
        build_dir = dst / "lean" / ".lake" / "build"
        if build_dir.exists():
            for p in list(build_dir.rglob("*")):
                if p.name.startswith("Challenge") or p.name.startswith("Solution"):
                    if p.is_dir():
                        shutil.rmtree(p, ignore_errors=True)
                    elif p.exists():
                        p.unlink(missing_ok=True)
        # Verify stripped!
        leftover = [
            p for p in (dst / "lean" / ".lake" / "build").rglob("*.olean")
            if p.name.startswith("Challenge") or p.name.startswith("Solution")
        ]
        assert not leftover, f"Failed to strip project .oleans: {leftover}"


def main() -> int:
    env = os.environ.copy()
    env["PATH"] = f"{pathlib.Path.home() / '.elan' / 'bin'}:{env.get('PATH', '')}"

    with tempfile.TemporaryDirectory(prefix="wt42_stage3_") as tmp_root:
        tmp = pathlib.Path(tmp_root)

        # =====================================================================
        # PART A: FRESH SCRATCH REPLAY OF ./reproduce.sh (CLEAN PROJECT BUILD)
        # =====================================================================
        replay_dir = tmp / "fresh_replay"
        clone_package(replay_dir, strip_project_oleans=True)
        t0 = time.monotonic()
        res = run_cmd(["bash", "./reproduce.sh"], cwd=replay_dir, env=env)
        elapsed = time.monotonic() - t0
        print(f"=== PART A: FRESH /tmp/ REPLAY (clean Challenge+Solution compile) ===")
        print(f"Exit code: {res.returncode} | Wall time: {elapsed:.2f}s")
        print("--- stdout ---")
        print(res.stdout)
        if res.stderr.strip():
            print("--- stderr ---")
            print(res.stderr)
        assert res.returncode == 0, f"Fresh replay FAILED with code {res.returncode}!"
        assert "ALL REPRODUCE CHECKS PASSED" in res.stdout
        assert "ALL KERNEL EXPR-EQUALITY AND AXIOM CHECKS PASSED" in res.stdout
        # Verify zero warnings on Solution files during fresh compile
        combined = res.stdout + "\n" + res.stderr
        for line in combined.splitlines():
            if "warning:" in line and "Solution" in line:
                raise AssertionError(f"Unexpected warning in Solution build: {line}")
        # Check no /Users/ paths leaked into stdout/stderr
        assert "/Users/" not in combined, f"/Users/ leaked in reproduce.sh output!"
        print(f"[VERIFIED] Fresh /tmp/ replay PASSED in {elapsed:.2f}s with 0 Solution warnings and 0 /Users/ paths.\n")

        # =====================================================================
        # PART B: 6 ADVERSARIAL MUTATION TESTS
        # =====================================================================
        print("=== PART B: ADVERSARIAL MUTATION TESTS ===")

        # Mutation 1: Tamper Challenge.lean theorem hypothesis (3 ≤ n -> 4 ≤ n)
        m1 = tmp / "mut1_challenge_thm"
        clone_package(m1, strip_project_oleans=False)
        c1 = m1 / "lean" / "Challenge.lean"
        txt = c1.read_text()
        assert "3 ≤ n" in txt
        c1.write_text(txt.replace("3 ≤ n", "4 ≤ n", 1))
        b1 = run_cmd(["lake", "build", "Challenge"], cwd=m1 / "lean", env=env)
        assert b1.returncode == 0, f"Mut1 setup build failed: {b1.stderr}"
        v1 = run_cmd(["python3", "scripts/verify_kernel.py"], cwd=m1 / "lean", env=env)
        assert v1.returncode != 0, "MUTATION 1 FAILED TO CATCH Challenge theorem tampering!"
        assert "EXPR MISMATCH" in (v1.stdout + v1.stderr)
        print("[VERIFIED] Mutation 1 (Challenge.lean `3 ≤ n` -> `4 ≤ n`): verify_kernel.py REJECTED (EXPR MISMATCH).")

        # Mutation 2: Tamper Challenge.lean definition (b i < a j -> b i ≤ a j)
        m2 = tmp / "mut2_challenge_def"
        clone_package(m2, strip_project_oleans=False)
        c2 = m2 / "lean" / "Challenge.lean"
        txt = c2.read_text()
        assert "b i < a j" in txt
        c2.write_text(txt.replace("b i < a j", "b i ≤ a j", 1))
        b2 = run_cmd(["lake", "build", "Challenge"], cwd=m2 / "lean", env=env)
        assert b2.returncode == 0, f"Mut2 setup build failed: {b2.stderr}"
        v2 = run_cmd(["python3", "scripts/verify_kernel.py"], cwd=m2 / "lean", env=env)
        assert v2.returncode != 0, "MUTATION 2 FAILED TO CATCH Challenge def tampering!"
        assert "EXPR MISMATCH" in (v2.stdout + v2.stderr)
        print("[VERIFIED] Mutation 2 (Challenge.lean `b i < a j` -> `b i ≤ a j`): verify_kernel.py REJECTED (EXPR MISMATCH).")

        # Mutation 3: Inject `sorry` into Solution.lean
        m3 = tmp / "mut3_solution_sorry"
        clone_package(m3, strip_project_oleans=False)
        s3 = m3 / "lean" / "Solution.lean"
        txt = s3.read_text()
        assert "Counterexample.problem_4_2_refutation" in txt
        s3.write_text(txt.replace("Counterexample.problem_4_2_refutation", "by sorry", 1))
        cc3 = run_cmd(["python3", "scripts/check_clean.py", "."], cwd=m3 / "lean", env=env)
        assert cc3.returncode != 0, "MUTATION 3: check_clean.py failed to catch sorry in Solution.lean!"
        b3 = run_cmd(["lake", "build", "Solution"], cwd=m3 / "lean", env=env)
        assert b3.returncode == 0, f"Mut3 setup build failed: {b3.stderr}"
        v3 = run_cmd(["python3", "scripts/verify_kernel.py"], cwd=m3 / "lean", env=env)
        assert v3.returncode != 0, "MUTATION 3: verify_kernel.py failed to catch sorryAx in Solution.lean!"
        assert "FORBIDDEN AXIOM" in (v3.stdout + v3.stderr)
        print("[VERIFIED] Mutation 3 (Solution.lean `sorry` injection): BOTH check_clean.py and verify_kernel.py REJECTED.")

        # Mutation 4: Corrupt witness A1List (20 -> 21) in Solution/Construction.lean
        m4 = tmp / "mut4_corrupt_witness"
        clone_package(m4, strip_project_oleans=False)
        f4 = m4 / "lean" / "Solution" / "Construction.lean"
        txt = f4.read_text()
        assert "[0, 20, 45," in txt
        f4.write_text(txt.replace("[0, 20, 45,", "[0, 21, 45,", 1))
        b4 = run_cmd(["lake", "build", "Solution"], cwd=m4 / "lean", env=env)
        assert b4.returncode != 0, "MUTATION 4: corrupted witness unexpectedly compiled!"
        print("[VERIFIED] Mutation 4 (Construction.lean witness `20 -> 21`): lake build Solution REJECTED (compile error).")

        # Mutation 5: Tamper file covered by SHA256SUMS
        m5 = tmp / "mut5_checksum"
        clone_package(m5, strip_project_oleans=False)
        s5 = m5 / "lean" / "Solution.lean"
        s5.write_text(s5.read_text() + "\n-- tampered\n")
        sh5 = run_cmd(["shasum", "-a", "256", "-c", "SHA256SUMS"], cwd=m5 / "lean", env=env)
        assert sh5.returncode != 0, "MUTATION 5: shasum failed to detect tampered Solution.lean!"
        print("[VERIFIED] Mutation 5 (SHA256SUMS tamper): shasum -c REJECTED.")

        # Mutation 6: check_clean.py on empty dir (0 files) & native_decide detection
        empty_dir = tmp / "empty_dir"
        empty_dir.mkdir()
        cc6a = run_cmd(["python3", str(replay_dir / "lean" / "scripts" / "check_clean.py"), str(empty_dir)], cwd=tmp, env=env)
        assert cc6a.returncode != 0, "MUTATION 6a: check_clean.py accepted 0 files!"
        nd_file = tmp / "Bad.lean"
        nd_file.write_text("theorem bad : 1 = 1 := by native_decide\n")
        cc6b = run_cmd(["python3", str(replay_dir / "lean" / "scripts" / "check_clean.py"), str(nd_file)], cwd=tmp, env=env)
        assert cc6b.returncode != 0, "MUTATION 6b: check_clean.py accepted native_decide!"
        print("[VERIFIED] Mutation 6 (check_clean.py 0-file & native_decide): BOTH REJECTED.")

    print("\nALL FRESH REPLAY AND 6/6 ADVERSARIAL MUTATION TESTS PASSED!")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
