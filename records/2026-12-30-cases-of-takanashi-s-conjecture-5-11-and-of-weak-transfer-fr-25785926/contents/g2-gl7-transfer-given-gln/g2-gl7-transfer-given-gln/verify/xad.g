# Finite part of Theorem 1(2), checked on GAP's character tables (independent of the Python programs).
# For each group, every irreducible character of degree 8 is tested on every conjugacy class against
# all six equations of Theorem 1(1) (power sums -> elementary symmetric functions by Newton's identities).
# No invariant form is used. Exits 1 on any mismatch with the expected pattern.
LoadPackage("ctbllib");
InXAd := function(tbl, chi, i)
  local p, e, k, j, s;
  p := List([1..8], k -> chi[PowerMap(tbl, k)[i]]);
  e := [1];
  for k in [1..8] do
    s := 0;
    for j in [1..k] do s := s + (-1)^(j-1) * e[k-j+1] * p[j]; od;
    Add(e, s / k);
  od;
  # e_j = e[j+1]
  return e[9] = 1 and e[8] = e[2] and e[7] = e[3] and e[6] = e[4]
    and e[4] = e[2]^2 - e[2] and e[5] = 2*e[4] - 2*e[3] + 2*e[2] - 2;
end;
Pattern := function(tbl)   # sorted list of booleans, one per degree-8 irreducible character
  return SortedList(List(Filtered(Irr(tbl), chi -> chi[1] = 8),
    chi -> ForAll([1..NrConjugacyClasses(tbl)], i -> InXAd(tbl, chi, i))));
end;
bad := 0;
Expect := function(name, tbl, expected)
  local got;
  got := Pattern(tbl);
  Print(name, " |G|=", Size(tbl), " degree-8 characters in X_Ad: ", got, "\n");
  if got <> expected then Print("MISMATCH for ", name, ", expected ", expected, "\n"); bad := bad + 1; fi;
end;
# Simple groups with an 8-dimensional irreducible (Hiss-Malle; census.g) and their automorphic extensions.
Expect("L2(7)", CharacterTable("L2(7)"), [true]);
Expect("L2(7).2 = PGL2(7)", CharacterTable("L2(7).2"), [false, false]);
Expect("A6", CharacterTable("A6"), [true, true]);
Expect("A6.2_1 = S6", CharacterTable("A6.2_1"), []);
Expect("A6.2_2 = PGL2(9)", CharacterTable("A6.2_2"), [false, false, false, false]);
Expect("A6.2_3 = M10", CharacterTable("A6.2_3"), []);
Expect("L2(8)", CharacterTable("L2(8)"), [false]);
Expect("A9", CharacterTable("A9"), [false]);
# Affine groups F_3^2 : H with H <= GL(2,3) transitive on the 8 nonzero vectors.
V := FullRowSpace(GF(3), 2);
nz := Difference(AsList(V), [Zero(V)]);
expected := rec(("8") := [false], ("16") := [false, false], ("24") := [true, false, false],
                ("48") := [false, false]);
subs := Filtered(List(ConjugacyClassesSubgroups(GL(2,3)), Representative),
                 H -> IsTransitive(H, nz, OnRight));
Print("transitive subgroups of GL(2,3): ", List(subs, StructureDescription), "\n");
for H in subs do
  t := CharacterTable(SemidirectProduct(H, V));
  if StructureDescription(H) = "Q8" then
    Expect("F3^2:Q8", t, [true]);
  else
    Expect(Concatenation("F3^2:", StructureDescription(H)), t, expected.(String(Size(H))));
  fi;
od;
if Length(subs) <> 5 then Print("MISMATCH: expected 5 transitive subgroups\n"); bad := bad + 1; fi;
if bad > 0 then QuitGap(1); fi;
Print("in X_Ad: L2(7), A6 (2 chars), F3^2:Q8, F3^2:SL(2,3) (1 char)\n");
Print("xad OK\n");
QuitGap(0);
