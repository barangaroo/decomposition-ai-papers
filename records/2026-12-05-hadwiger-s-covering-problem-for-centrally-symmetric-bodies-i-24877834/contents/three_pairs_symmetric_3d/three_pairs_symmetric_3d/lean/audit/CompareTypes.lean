import LassakSolution
import ChkStmt
open Lean in
#eval show MetaM Unit from do
  let env ← getEnv
  for n in [`lassak_1984_origin_symmetric_3d, `lassak_1984_centrally_symmetric_3d,
            `lassak_1984_three_opposite_pairs_illumination, `lassak_1984_two_opposite_pairs_insufficient] do
    let some s := env.find? n | throwError "missing {n}"
    let some c := env.find? (`chk ++ n) | throwError "missing chk {n}"
    IO.println s!"{n}: typesEqual={s.type == c.type} isThm={s matches .thmInfo _} lp={s.levelParams}"
