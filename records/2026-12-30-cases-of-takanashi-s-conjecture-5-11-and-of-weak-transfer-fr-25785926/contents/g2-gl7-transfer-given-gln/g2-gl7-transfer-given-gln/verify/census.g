# Census of the non-abelian simple character tables in GAP's ctbllib library.
# Lists the isomorphism types (keyed by order and character degrees) with an irreducible
# character of degree 4 or 8, and asserts the lists used in the proof of Theorem 1.
LoadPackage("ctbllib");
names := AllCharacterTableNames(IsSimple, true, IsAbelian, false);;
keys := [];; k4 := [];; k8 := [];;
for n in names do
  t := CharacterTable(n);
  key := [Size(t), SortedList(List(Irr(t), x -> x[1]))];
  if not key in keys then
    Add(keys, key);
    if 4 in key[2] then Add(k4, key[1]); fi;
    if 8 in key[2] then Add(k8, key[1]); fi;
  fi;
od;
k4 := Set(k4);; k8 := Set(k8);;
Print("tables: ", Length(names), "  distinct groups: ", Length(keys), "\n");
Print("orders with a degree-4 character: ", k4, "\n");
Print("orders with a degree-8 character: ", k8, "\n");
if k4 <> [60] or k8 <> [168, 360, 504, 181440] then Print("CENSUS MISMATCH\n"); QuitGap(1); fi;
Print("census OK: ", Length(names), " tables, ", Length(keys), " groups\n");
QuitGap(0);
