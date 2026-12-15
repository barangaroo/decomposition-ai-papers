"""Replay the existing Cramer proof with the enlarged inner radius."""
from pathlib import Path

source = (Path(__file__).resolve().parent.parent/'midpoints'/'replay_missing.py').read_text()
old = 'hi=Fraction(321*SCALE**2,1000)'
assert source.count(old) == 1
exec(compile(source.replace(old,'hi=Fraction(360*SCALE**2,1000)'), 'inner-region-replay', 'exec'))
