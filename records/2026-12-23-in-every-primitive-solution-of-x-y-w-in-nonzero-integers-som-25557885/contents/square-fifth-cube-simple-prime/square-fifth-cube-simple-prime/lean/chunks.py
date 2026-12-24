"""Split the same 768 membership tests by consecutive intervals, combining in Lean.
Boundaries follow the number of forms in the pilot, with an explicit final interval through 768.
"""
if not __debug__:
    raise SystemExit("Verification requires assertions. Disable Python optimization.")
cuts=[0,1,5,6,9,18,24,54,56,63,80,99,124,161,184,191,294,358,394,511,536,768]
ns="OAI.NumberTheory.Beal.Edwards.Simple.Search"
lemma="""/-- The start is an offset before the first positive index of the interval. -/
noncomputable def batch (l n : ℕ) : Bool := loop n fun i => nonzeroCase (i+l+1)

lemma batch_succ (l n : ℕ) : batch l (n+1) = true ↔
    batch l n = true ∧ nonzeroCase (n+l+1) = true := by
  change Bool.rec false (batch l n) (nonzeroCase (n+l+1)) = true ↔ _
  cases nonzeroCase (n+l+1) <;> simp

lemma join {l n m : ℕ} (a : batch l n = true) (b : batch (l+n) m = true) :
    batch l (n+m) = true := by
  induction m with
  | zero => exact a
  | succ m ih =>
    rw [batch_succ] at b
    rw [←Nat.add_assoc,batch_succ]
    refine ⟨ih b.1,?_⟩
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using b.2
"""

def render(path,s,pre):
    assert 'theorem zero_verified' in s and 'theorem nonzero_verified' in s
    head=s[:s.index('theorem zero_verified')]
    tail='\nend '+ns+'\n'
    mid=s[s.index('theorem zero_verified'):s.index('theorem nonzero_verified')]
    (path/'HxBatch.lean').write_text(pre+head.replace('public section','@[expose] public section')+lemma+tail)
    (path/'HxZero.lean').write_text(pre+head+mid.strip()+'\n'+tail)
    imports=['HxZero','HxBatch']
    out=[]
    for i,(l,r) in enumerate(zip(cuts,cuts[1:])):
        mod=f'HxSlice{i}'
        sub=f'theorem slice_{i} : batch {l} {r-l} = true := by decide +kernel\n'
        (path/(mod+'.lean')).write_text(pre+head.replace('HxSearch','HxBatch')+sub+tail)
        imports.append(mod)
        out.append(f'slice_{i}')
    term=out.pop(0)
    assert len(out)==len(cuts)-2
    for c,l,r in zip(out,cuts[1:-1],cuts[2:]):
        term=f'(@join 0 {l} {r-l} {term} {c})'
    s=head.replace('public import HxSearch','\n'.join('public import '+name for name in imports))
    s+='theorem nonzero_verified : loop 768 (fun i => nonzeroCase (i+1)) = true := by\n  have h : batch 0 768 = true :=\n    '+term+'\n  unfold batch at h\n  exact h\n'
    return s+tail
