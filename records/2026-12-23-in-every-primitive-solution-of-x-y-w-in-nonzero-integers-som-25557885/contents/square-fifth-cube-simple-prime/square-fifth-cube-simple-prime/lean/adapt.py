"""Rebuild the local Lean specialization from exact copies of the pinned Apache-2.0 sources.
The local changes concern Bad, lift_real's square input, the box, and the 2-full test.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
from pathlib import Path
import re,hashlib,json,sys
here=Path(__file__).resolve().parent
src=Path(sys.argv[1]).resolve()  # lean/OAI/NumberTheory/Beal/Edwards of the pinned openai/math source
names=('Spec','Search','Verify','Descent','Sound')
ns='OAI.NumberTheory.Beal.Edwards'
hashes=json.loads((here/'upstream.json').read_text())
for n in names:
    filename=n+'.lean'
    raw=(src/filename).read_bytes()
    assert hashlib.sha256(raw).hexdigest()==hashes[n]
    s=raw.decode()
    for m in names:s=s.replace('import '+ns+'.'+m+'\n','import Hx'+m+'\n')
    s=s.replace('namespace '+ns,'namespace '+ns+'.Simple').replace('end '+ns,'end '+ns+'.Simple')
    pre=('/- Adapted from openai/math, d8a83e95f2784780115951f4e26343f0de305676,\n'
         '   lean/OAI/NumberTheory/Beal/Edwards/'+filename+'. Apache License 2.0.\n'
         '   Local variant for a 2-full Hessian. See adapt.py for changes. -/\n')
    if n=='Spec':
        s=s.replace('z⁵ + y³ + u⁴ = 0 with integer z,y.','z⁵ + y³ + u² = 0 with signed z,y and |y| 2-full.')
        s=s.replace('We arrange a height bound of 2^270 via cyclic inequalities.','The caller must supply the height bound of 2^270.')
        s=s.replace('(u:ℤ)^4 = 0','(u:ℤ)^2 = 0\n  full : Full 2 y.natAbs')
        assert 'full : ' in s
        s=s.replace('public import '+ns+'.Form','public import '+ns+'.Form\npublic import OAI.NumberTheory.Beal.PrimitiveSum')
    if n=='Descent':
        st=s.index('  obtain ⟨u, _, eqn⟩')
        en=s.index('\nnamespace Good',st)
        s=s[:st]+'''  obtain ⟨u, hu, eqn⟩ := h.equation
  obtain ⟨a, b, bez⟩ := Int.isCoprime_iff_gcd_eq_one.mpr h.primitive
  have eqn' : (z:ℝ)^5 + (y:ℝ)^3 + (u:ℝ)^2 = 0 := by exact_mod_cast eqn
  have hu' : (0:ℝ) ≤ u := by positivity
  obtain ⟨P, hZ, hY, hX⟩ := lift_real (by exact_mod_cast h.nonzeroZ) hu' eqn'
  exact ⟨_,_, good_partner (x := -(u:ℤ)) h hZ hY
    (by simpa only [Int.cast_neg, Int.cast_natCast] using hX) bez⟩
''' +s[en:]
    if n=='Search':
        s=s.replace('public import '+ns+'.Form','public import '+ns+'.Form\npublic import HxSift')
        st=s.index('/-- Reject a value')
        en=s.index('lemma reject_eq',st)
        s=s[:st]+'''/-- In the new problem x must be nonzero and |y| must be 2-full. -/
def rejectBody (zy : Diff × Diff) : Bool :=
  let z := zy.1
  let y := zy.2
  let d := (-(z^5 + y^3)).pos
  z.mag.gcd y.mag != 1 || z.mag == 0 || y.mag == 0 || d == 0 ||
    Sift.cut z.mag y.mag

def reject : Diff × Diff → Bool := inline_nat [Sift.cut] rejectBody
''' +s[en:]
    if n=='Sound':
        s=s.replace('import HxVerify','import HxVerify\nimport HxSiftOk')
        s=s.replace(')).pos = u^4 := by',')).pos = u^2 := by')
        assert ')).pos = u^2' in s
        s=s.replace('lemma reject_ok','set_option exponentiation.threshold 500 in\nlemma reject_ok')
        st=s.index('  simp only [rejectBody')
        en=s.index('  rcases h with',st)
        s=s[:st]+'''  simp only [rejectBody, Bool.or_eq_true, bne_iff_ne, beq_iff_eq,
    ne_eq, Diff.mag_eq, hd] at h
'''+s[en:]
        s=s.replace('  · exact no_gap gap.1 gap.2','''  · rw [Sift.ok (Int.natAbs_pos.mpr b.nonzeroY) (z:=zy.1.val.natAbs) b.height_le b.full] at gap
    contradiction''',1)
    s=s.replace('2^270','2^420').replace('exponentiation.threshold 300','exponentiation.threshold 500')
    if n=='Spec':
        s=s.replace('m.natAbs ≤ 25 ∧ n ≤ 15','m.natAbs ≤ 142 ∧ n ≤ 86')
    if n=='Search':
        s=s.replace('loop 51 fun','loop 285 fun').replace('⟨k,25⟩','⟨k,142⟩').replace('loop 16 fun n','loop 87 fun n')
    if n=='Sound':
        s=s.replace('(m+25)','(m+142)').replace('⟨k,25⟩','⟨k,142⟩').replace('k < 51','k < 285').replace('loop 16 _','loop 87 _').replace('show n < 16 by','show n < 87 by')
    if n=='Descent':
        raw=(src/'Bounds.lean').read_bytes()
        assert hashlib.sha256(raw).hexdigest()==hashes['Bounds']
        bounds=raw.decode()
        helper=bounds[bounds.index('set_option exponentiation.threshold 300 in'):bounds.index('/- Now the estimates')]
        helper+="variable {P Q : Point}\ninclude P Q in\n"
        helper+=bounds[bounds.index('lemma box {'):bounds.index('end ShortPair')]
        helper=helper.replace('include P Q in\nlemma box','lemma newbox (h : ShortPair P Q)').replace('N_high','N_long')
        helper=helper.replace('2^270','2^420').replace('204','6523').replace('threshold 300','threshold 500')
        helper=helper.replace('|m| < 26 ∧ |n| < 16','|m| < 143 ∧ |n| < 87')
        s=s.replace('set_option exponentiation.threshold 500 in\nlemma last','/- Bounds.lean with a larger target. -/\n'+helper+'set_option exponentiation.threshold 500 in\nlemma last')
        s=s.replace('sh.box hs','newbox sh hs').replace('< 26 :=','< 143 :=').replace('n < 16 :=','n < 87 :=')
        assert 'lemma newbox' in s
    if n=='Verify':
        from chunks import render
        s=render(here/'lean',s,pre)
    (here/'lean'/('Hx'+filename)).write_text(pre+s)
