"""Second implementation for the inner region |x|^2 <= 0.36 of Theorem 11:
rerun the vertex-enumeration checker of supplement/midpoints/missing_anchor.py with its
upper q endpoint changed from 321/1000 to 360/1000 (all other code unchanged)."""
from pathlib import Path

source = (Path(__file__).resolve().parent.parent/'midpoints'/'missing_anchor.py').read_text()
old = 'add([0]*5,1,F(321,1000))'
assert source.count(old) == 1
exec(compile(source.replace(old, 'add([0]*5,1,F(360,1000))'), 'inner-region-vertices', 'exec'))
