import EFX4Lean.FarkasKernel

/-! ### Auto-generated Pure-Integer Motzkin–Farkas Chamber Data (`m = 5 .. 10`) -/

namespace EFX4Lean

def m5_diag_discordant_chamber_bt_0 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [(-1), (-1), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0]) .empty .empty) .empty)) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1]) .empty .empty) .empty))))
def m5_diag_discordant_chamber_rows : BTree (List Int) :=
  m5_diag_discordant_chamber_bt_0

def m5_diag_discordant_chamber_pf_0 : ConeProof :=
  (ConeProof.witness [0, 2, 3, 3, 1] [(0, 3, 2, [(7, 1), (8, 1), (9, 1)]), (0, 3, 3, [(7, 1), (8, 1)]), (1, 3, 2, [(13, 1)]), (1, 3, 3, [(13, 1), (14, 1)]), (2, 3, 2, [(16, 1), (17, 1), (18, 1)]), (2, 3, 3, [(16, 1)])])
def m5_diag_discordant_chamber_proof : ConeProof :=
  m5_diag_discordant_chamber_pf_0

def m5_diag_discordant_chamber_baseP : List Nat := [0]
def m5_diag_discordant_chamber_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]

def m6_diag_full_order_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) (BTree.node (some [(-1), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m6_diag_full_order_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) (BTree.node (some [1, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) (BTree.node (some [1, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m6_diag_full_order_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m6_diag_full_order_bt_0 m6_diag_full_order_bt_1)
def m6_diag_full_order_rows : BTree (List Int) :=
  m6_diag_full_order_bt_2

def m6_diag_full_order_pf_0 : ConeProof :=
  (ConeProof.farkas [(40, 1), (38, 1)] [(7, 1), (8, 1), (10, 1), (11, 1)])
def m6_diag_full_order_pf_1 : ConeProof :=
  (ConeProof.farkas [(42, 1), (38, 1)] [(7, 1), (8, 1), (11, 1)])
def m6_diag_full_order_pf_2 : ConeProof :=
  (ConeProof.farkas [(44, 1), (38, 1)] [(7, 1), (8, 1)])
def m6_diag_full_order_pf_3 : ConeProof :=
  (ConeProof.farkas [(46, 1), (32, 1)] [(20, 1), (21, 1)])
def m6_diag_full_order_pf_4 : ConeProof :=
  (ConeProof.farkas [(48, 1), (32, 1)] [(21, 1)])
def m6_diag_full_order_pf_5 : ConeProof :=
  (ConeProof.farkas [(33, 1), (32, 1)] [])
def m6_diag_full_order_pf_6 : ConeProof :=
  (ConeProof.farkas [(50, 1), (34, 1)] [(23, 1), (25, 1), (26, 1)])
def m6_diag_full_order_pf_7 : ConeProof :=
  (ConeProof.farkas [(52, 1), (34, 1)] [(23, 1), (26, 1)])
def m6_diag_full_order_pf_8 : ConeProof :=
  (ConeProof.farkas [(54, 1), (34, 1)] [(23, 1)])
def m6_diag_full_order_pf_9 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1] [(0, 1, 3, [(41, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(45, 1)]), (2, 1, 3, [(47, 1)]), (2, 1, 4, [(49, 1)]), (2, 1, 5, [(32, 1)]), (3, 1, 3, [(51, 1)]), (3, 1, 4, [(53, 1)]), (3, 1, 5, [(55, 1)])])
def m6_diag_full_order_pf_10 : ConeProof :=
  (ConeProof.split 54 55 m6_diag_full_order_pf_8 m6_diag_full_order_pf_9)
def m6_diag_full_order_pf_11 : ConeProof :=
  (ConeProof.split 52 53 m6_diag_full_order_pf_7 m6_diag_full_order_pf_10)
def m6_diag_full_order_pf_12 : ConeProof :=
  (ConeProof.split 50 51 m6_diag_full_order_pf_6 m6_diag_full_order_pf_11)
def m6_diag_full_order_pf_13 : ConeProof :=
  (ConeProof.split 33 32 m6_diag_full_order_pf_5 m6_diag_full_order_pf_12)
def m6_diag_full_order_pf_14 : ConeProof :=
  (ConeProof.split 48 49 m6_diag_full_order_pf_4 m6_diag_full_order_pf_13)
def m6_diag_full_order_pf_15 : ConeProof :=
  (ConeProof.split 46 47 m6_diag_full_order_pf_3 m6_diag_full_order_pf_14)
def m6_diag_full_order_pf_16 : ConeProof :=
  (ConeProof.split 44 45 m6_diag_full_order_pf_2 m6_diag_full_order_pf_15)
def m6_diag_full_order_pf_17 : ConeProof :=
  (ConeProof.split 42 43 m6_diag_full_order_pf_1 m6_diag_full_order_pf_16)
def m6_diag_full_order_pf_18 : ConeProof :=
  (ConeProof.split 40 41 m6_diag_full_order_pf_0 m6_diag_full_order_pf_17)
def m6_diag_full_order_pf_19 : ConeProof :=
  (ConeProof.witness [2, 3, 1, 0, 0, 1] [(0, 1, 2, [(11, 1)]), (0, 1, 5, [(39, 1)]), (1, 0, 3, [(14, 1), (15, 1)]), (1, 0, 4, [(14, 1)]), (2, 0, 3, [(17, 1), (18, 1), (19, 1), (20, 1)]), (2, 0, 4, [(17, 1), (18, 1), (19, 1)]), (2, 1, 2, [(17, 1), (18, 1), (19, 1), (20, 1), (21, 1)]), (2, 1, 5, [(17, 1), (18, 1)]), (3, 0, 3, [(23, 1), (24, 1), (25, 1)]), (3, 0, 4, [(23, 1), (24, 1)]), (3, 1, 2, [(23, 1), (24, 1), (25, 1), (26, 1)]), (3, 1, 5, [(23, 1)])])
def m6_diag_full_order_pf_20 : ConeProof :=
  (ConeProof.split 38 39 m6_diag_full_order_pf_18 m6_diag_full_order_pf_19)
def m6_diag_full_order_pf_21 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 2, 1] [(0, 1, 3, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 1, 5, [(7, 1), (8, 1), (9, 1)]), (0, 2, 2, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 2, 4, [(7, 1), (8, 1)]), (1, 2, 2, [(15, 1)]), (1, 2, 4, [(37, 1)]), (2, 1, 3, [(21, 1)]), (2, 1, 5, [(19, 1)]), (3, 1, 3, [(23, 1), (24, 1), (25, 1), (26, 1)]), (3, 1, 5, [(23, 1), (24, 1)]), (3, 2, 2, [(23, 1), (24, 1), (25, 1)]), (3, 2, 4, [(23, 1)])])
def m6_diag_full_order_pf_22 : ConeProof :=
  (ConeProof.split 36 37 m6_diag_full_order_pf_20 m6_diag_full_order_pf_21)
def m6_diag_full_order_pf_23 : ConeProof :=
  (ConeProof.witness [1, 0, 2, 3, 3, 2] [(0, 2, 2, [(8, 1), (9, 1), (10, 1), (11, 1)]), (0, 2, 5, [(8, 1)]), (0, 3, 3, [(8, 1), (9, 1), (10, 1)]), (0, 3, 4, [(8, 1), (9, 1)]), (1, 2, 2, [(12, 1), (13, 1), (14, 1), (15, 1), (16, 1)]), (1, 2, 5, [(12, 1), (13, 1)]), (1, 3, 3, [(12, 1), (13, 1), (14, 1), (15, 1)]), (1, 3, 4, [(12, 1), (13, 1), (14, 1)]), (2, 3, 3, [(19, 1), (20, 1)]), (2, 3, 4, [(19, 1)]), (3, 2, 2, [(26, 1)]), (3, 2, 5, [(35, 1)])])
def m6_diag_full_order_pf_24 : ConeProof :=
  (ConeProof.split 34 35 m6_diag_full_order_pf_22 m6_diag_full_order_pf_23)
def m6_diag_full_order_pf_25 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 3] [(0, 2, 3, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 2, 4, [(7, 1), (8, 1), (9, 1)]), (0, 3, 2, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 3, 5, [(7, 1), (8, 1)]), (1, 2, 3, [(13, 1), (14, 1), (15, 1)]), (1, 2, 4, [(13, 1), (14, 1)]), (1, 3, 2, [(13, 1), (14, 1), (15, 1), (16, 1)]), (1, 3, 5, [(13, 1)]), (2, 3, 2, [(21, 1)]), (2, 3, 5, [(33, 1)]), (3, 2, 3, [(24, 1), (25, 1)]), (3, 2, 4, [(24, 1)])])
def m6_diag_full_order_pf_26 : ConeProof :=
  (ConeProof.split 32 33 m6_diag_full_order_pf_24 m6_diag_full_order_pf_25)
def m6_diag_full_order_proof : ConeProof :=
  m6_diag_full_order_pf_26

def m6_diag_full_order_baseP : List Nat := [0]
def m6_diag_full_order_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31]

def m6_diag_discordant_tail_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1]) (BTree.node (some [(-1), 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m6_diag_discordant_tail_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) (BTree.node (some [1, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1]) .empty .empty)) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1)]) (BTree.node (some [1, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [1, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m6_diag_discordant_tail_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m6_diag_discordant_tail_bt_0 m6_diag_discordant_tail_bt_1)
def m6_diag_discordant_tail_rows : BTree (List Int) :=
  m6_diag_discordant_tail_bt_2

def m6_diag_discordant_tail_pf_0 : ConeProof :=
  (ConeProof.farkas [(38, 1), (36, 1)] [(7, 1), (8, 1), (10, 1), (11, 1)])
def m6_diag_discordant_tail_pf_1 : ConeProof :=
  (ConeProof.farkas [(40, 1), (36, 1)] [(7, 1), (8, 1), (11, 1)])
def m6_diag_discordant_tail_pf_2 : ConeProof :=
  (ConeProof.farkas [(42, 1), (36, 1)] [(7, 1), (8, 1)])
def m6_diag_discordant_tail_pf_3 : ConeProof :=
  (ConeProof.farkas [(31, 1), (30, 1)] [])
def m6_diag_discordant_tail_pf_4 : ConeProof :=
  (ConeProof.farkas [(44, 1), (30, 1)] [(16, 1)])
def m6_diag_discordant_tail_pf_5 : ConeProof :=
  (ConeProof.farkas [(46, 1), (30, 1)] [(15, 1), (16, 1)])
def m6_diag_discordant_tail_pf_6 : ConeProof :=
  (ConeProof.farkas [(48, 1), (34, 1)] [(23, 1), (25, 1)])
def m6_diag_discordant_tail_pf_7 : ConeProof :=
  (ConeProof.farkas [(52, 1), (50, 1)] [(23, 1)])
def m6_diag_discordant_tail_pf_8 : ConeProof :=
  (ConeProof.witness [0, 2, 1, 3, 1, 3] [(0, 1, 2, [(39, 1)]), (0, 1, 4, [(7, 1), (8, 1)]), (0, 3, 3, [(39, 1)]), (0, 3, 5, [(43, 1)]), (1, 3, 3, [(30, 1)]), (1, 3, 5, [(16, 1)]), (2, 1, 2, [(18, 1), (19, 1)]), (2, 1, 4, [(18, 1)]), (2, 3, 3, [(18, 1), (19, 1), (20, 1)]), (2, 3, 5, [(18, 1), (19, 1), (20, 1), (21, 1)]), (3, 1, 2, [(26, 1)]), (3, 1, 4, [(53, 1)])])
def m6_diag_discordant_tail_pf_9 : ConeProof :=
  (ConeProof.split 52 53 m6_diag_discordant_tail_pf_7 m6_diag_discordant_tail_pf_8)
def m6_diag_discordant_tail_pf_10 : ConeProof :=
  (ConeProof.farkas [(54, 1), (34, 1)] [(23, 1)])
def m6_diag_discordant_tail_pf_11 : ConeProof :=
  (ConeProof.witness [0, 3, 1, 2, 2, 2] [(0, 2, 3, [(39, 1)]), (0, 2, 4, [(41, 1)]), (0, 2, 5, [(43, 1)]), (1, 2, 3, [(30, 1)]), (1, 2, 4, [(45, 1)]), (1, 2, 5, [(47, 1)]), (3, 2, 3, [(49, 1)]), (3, 2, 4, [(51, 1)]), (3, 2, 5, [(55, 1)])])
def m6_diag_discordant_tail_pf_12 : ConeProof :=
  (ConeProof.split 54 55 m6_diag_discordant_tail_pf_10 m6_diag_discordant_tail_pf_11)
def m6_diag_discordant_tail_pf_13 : ConeProof :=
  (ConeProof.split 50 51 m6_diag_discordant_tail_pf_9 m6_diag_discordant_tail_pf_12)
def m6_diag_discordant_tail_pf_14 : ConeProof :=
  (ConeProof.split 48 49 m6_diag_discordant_tail_pf_6 m6_diag_discordant_tail_pf_13)
def m6_diag_discordant_tail_pf_15 : ConeProof :=
  (ConeProof.split 46 47 m6_diag_discordant_tail_pf_5 m6_diag_discordant_tail_pf_14)
def m6_diag_discordant_tail_pf_16 : ConeProof :=
  (ConeProof.split 44 45 m6_diag_discordant_tail_pf_4 m6_diag_discordant_tail_pf_15)
def m6_diag_discordant_tail_pf_17 : ConeProof :=
  (ConeProof.split 31 30 m6_diag_discordant_tail_pf_3 m6_diag_discordant_tail_pf_16)
def m6_diag_discordant_tail_pf_18 : ConeProof :=
  (ConeProof.split 42 43 m6_diag_discordant_tail_pf_2 m6_diag_discordant_tail_pf_17)
def m6_diag_discordant_tail_pf_19 : ConeProof :=
  (ConeProof.split 40 41 m6_diag_discordant_tail_pf_1 m6_diag_discordant_tail_pf_18)
def m6_diag_discordant_tail_pf_20 : ConeProof :=
  (ConeProof.split 38 39 m6_diag_discordant_tail_pf_0 m6_diag_discordant_tail_pf_19)
def m6_diag_discordant_tail_pf_21 : ConeProof :=
  (ConeProof.witness [1, 3, 2, 0, 0, 2] [(0, 2, 2, [(11, 1)]), (0, 2, 5, [(37, 1)]), (1, 0, 3, [(12, 1), (13, 1), (14, 1), (15, 1)]), (1, 0, 4, [(12, 1), (13, 1), (14, 1), (15, 1), (16, 1)]), (1, 2, 2, [(12, 1), (13, 1), (14, 1)]), (1, 2, 5, [(12, 1), (13, 1)]), (2, 0, 3, [(19, 1)]), (2, 0, 4, [(21, 1)]), (3, 0, 3, [(23, 1), (24, 1), (25, 1), (26, 1)]), (3, 0, 4, [(23, 1), (24, 1)]), (3, 2, 2, [(23, 1), (24, 1), (25, 1)]), (3, 2, 5, [(23, 1)])])
def m6_diag_discordant_tail_pf_22 : ConeProof :=
  (ConeProof.split 36 37 m6_diag_discordant_tail_pf_20 m6_diag_discordant_tail_pf_21)
def m6_diag_discordant_tail_pf_23 : ConeProof :=
  (ConeProof.witness [0, 2, 1, 3, 3, 1] [(0, 1, 2, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 1, 5, [(7, 1), (8, 1)]), (0, 3, 3, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 3, 4, [(7, 1), (8, 1), (9, 1)]), (1, 3, 3, [(15, 1)]), (1, 3, 4, [(15, 1), (16, 1)]), (2, 1, 2, [(18, 1), (19, 1), (20, 1)]), (2, 1, 5, [(18, 1)]), (2, 3, 3, [(18, 1), (19, 1)]), (2, 3, 4, [(18, 1), (19, 1), (20, 1), (21, 1)]), (3, 1, 2, [(25, 1)]), (3, 1, 5, [(35, 1)])])
def m6_diag_discordant_tail_pf_24 : ConeProof :=
  (ConeProof.split 34 35 m6_diag_discordant_tail_pf_22 m6_diag_discordant_tail_pf_23)
def m6_diag_discordant_tail_pf_25 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 3] [(0, 2, 3, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 2, 4, [(7, 1), (8, 1), (9, 1)]), (0, 3, 2, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 3, 5, [(7, 1), (8, 1)]), (1, 2, 3, [(13, 1), (14, 1), (15, 1)]), (1, 2, 4, [(13, 1), (14, 1), (15, 1), (16, 1)]), (1, 3, 2, [(13, 1), (14, 1)]), (1, 3, 5, [(13, 1)]), (2, 3, 2, [(20, 1)]), (2, 3, 5, [(33, 1)]), (3, 2, 3, [(26, 1)]), (3, 2, 4, [(24, 1)])])
def m6_diag_discordant_tail_pf_26 : ConeProof :=
  (ConeProof.split 32 33 m6_diag_discordant_tail_pf_24 m6_diag_discordant_tail_pf_25)
def m6_diag_discordant_tail_pf_27 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 2, 1, 1] [(0, 1, 4, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 1, 5, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 2, 2, [(7, 1), (8, 1), (9, 1)]), (0, 2, 3, [(7, 1), (8, 1)]), (1, 2, 2, [(16, 1)]), (1, 2, 3, [(31, 1)]), (2, 1, 4, [(19, 1), (20, 1)]), (2, 1, 5, [(19, 1)]), (3, 1, 4, [(23, 1), (24, 1), (25, 1)]), (3, 1, 5, [(23, 1), (24, 1), (25, 1), (26, 1)]), (3, 2, 2, [(23, 1), (24, 1)]), (3, 2, 3, [(23, 1)])])
def m6_diag_discordant_tail_pf_28 : ConeProof :=
  (ConeProof.split 30 31 m6_diag_discordant_tail_pf_26 m6_diag_discordant_tail_pf_27)
def m6_diag_discordant_tail_proof : ConeProof :=
  m6_diag_discordant_tail_pf_28

def m6_diag_discordant_tail_baseP : List Nat := [0]
def m6_diag_discordant_tail_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29]

def m7_diag_discordant_plateau_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, (-8)]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0]) .empty .empty))))
def m7_diag_discordant_plateau_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0]) .empty .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [7, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1]) .empty .empty))))
def m7_diag_discordant_plateau_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m7_diag_discordant_plateau_bt_0 m7_diag_discordant_plateau_bt_1)
def m7_diag_discordant_plateau_rows : BTree (List Int) :=
  m7_diag_discordant_plateau_bt_2

def m7_diag_discordant_plateau_pf_0 : ConeProof :=
  (ConeProof.farkas [(38, 7)] [(13, 7), (14, 7), (16, 1), (35, 1)])
def m7_diag_discordant_plateau_pf_1 : ConeProof :=
  (ConeProof.farkas [(40, 7)] [(13, 7), (16, 1), (35, 1)])
def m7_diag_discordant_plateau_pf_2 : ConeProof :=
  (ConeProof.farkas [(42, 112)] [(3, 16), (7, 35), (9, 16), (10, 32), (11, 48), (12, 64), (19, 77), (21, 96), (22, 80), (23, 64), (32, 51), (34, 10), (36, 6)])
def m7_diag_discordant_plateau_pf_3 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 3, 2, 1] [(0, 1, 3, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1)]), (0, 1, 6, [(7, 1), (8, 1), (9, 1)]), (0, 2, 2, [(7, 1), (8, 1), (9, 1), (10, 1), (11, 1)]), (0, 2, 5, [(7, 1), (8, 1)]), (0, 3, 1, [(7, 1), (8, 1), (9, 1), (10, 1)]), (0, 3, 4, [(7, 1)]), (1, 2, 2, [(17, 1)]), (1, 2, 5, [(39, 1)]), (1, 3, 1, [(17, 1), (18, 1)]), (1, 3, 4, [(41, 1)]), (2, 1, 3, [(21, 1), (22, 1), (23, 1)]), (2, 1, 6, [(21, 1)]), (2, 3, 1, [(21, 1), (22, 1)]), (2, 3, 4, [(43, 1)]), (3, 1, 3, [(30, 1)]), (3, 1, 6, [(26, 1), (27, 1)]), (3, 2, 2, [(26, 1), (27, 1), (28, 1)]), (3, 2, 5, [(26, 1)])])
def m7_diag_discordant_plateau_pf_4 : ConeProof :=
  (ConeProof.split 42 43 m7_diag_discordant_plateau_pf_2 m7_diag_discordant_plateau_pf_3)
def m7_diag_discordant_plateau_pf_5 : ConeProof :=
  (ConeProof.split 40 41 m7_diag_discordant_plateau_pf_1 m7_diag_discordant_plateau_pf_4)
def m7_diag_discordant_plateau_pf_6 : ConeProof :=
  (ConeProof.split 38 39 m7_diag_discordant_plateau_pf_0 m7_diag_discordant_plateau_pf_5)
def m7_diag_discordant_plateau_proof : ConeProof :=
  m7_diag_discordant_plateau_pf_6

def m7_diag_discordant_plateau_baseP : List Nat := [0]
def m7_diag_discordant_plateau_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]

def m7_champion_3mega_dust_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0]) .empty .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty))))
def m7_champion_3mega_dust_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty))))
def m7_champion_3mega_dust_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m7_champion_3mega_dust_bt_0 m7_champion_3mega_dust_bt_1)
def m7_champion_3mega_dust_rows : BTree (List Int) :=
  m7_champion_3mega_dust_bt_2

def m7_champion_3mega_dust_pf_0 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3] [(0, 3, 3, [(31, 1)]), (0, 3, 4, [(31, 1)]), (0, 3, 5, [(31, 1)]), (0, 3, 6, [(31, 1)]), (1, 3, 3, [(32, 1)]), (1, 3, 4, [(32, 1)]), (1, 3, 5, [(32, 1)]), (1, 3, 6, [(32, 1)]), (2, 3, 3, [(33, 1)]), (2, 3, 4, [(33, 1)]), (2, 3, 5, [(33, 1)]), (2, 3, 6, [(33, 1)])])
def m7_champion_3mega_dust_pf_1 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1] [(0, 1, 1, [(31, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(31, 1)]), (0, 3, 4, [(31, 1)]), (0, 3, 5, [(31, 1)]), (1, 3, 3, [(32, 1)]), (1, 3, 4, [(32, 1)]), (1, 3, 5, [(32, 1)]), (2, 1, 1, [(33, 1)]), (2, 1, 6, [(19, 1), (20, 1)]), (2, 3, 3, [(33, 1)]), (2, 3, 4, [(33, 1)]), (2, 3, 5, [(33, 1)]), (3, 1, 1, [(30, 1)]), (3, 1, 6, [(35, 1)])])
def m7_champion_3mega_dust_pf_2 : ConeProof :=
  (ConeProof.split 34 35 m7_champion_3mega_dust_pf_0 m7_champion_3mega_dust_pf_1)
def m7_champion_3mega_dust_proof : ConeProof :=
  m7_champion_3mega_dust_pf_2

def m7_champion_3mega_dust_baseP : List Nat := [0]
def m7_champion_3mega_dust_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33]

def m8_diag_heavy_top_vA_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-2)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m8_diag_heavy_top_vA_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1]) .empty .empty) .empty))))
def m8_diag_heavy_top_vA_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m8_diag_heavy_top_vA_bt_0 m8_diag_heavy_top_vA_bt_1)
def m8_diag_heavy_top_vA_rows : BTree (List Int) :=
  m8_diag_heavy_top_vA_bt_2

def m8_diag_heavy_top_vA_pf_0 : ConeProof :=
  (ConeProof.witness [3, 2, 0, 2, 0, 1, 1, 1] [(0, 1, 5, [(9, 1), (10, 1), (11, 2), (12, 2), (13, 1)]), (0, 1, 6, [(9, 1), (10, 1), (11, 2), (12, 1), (13, 1)]), (0, 1, 7, [(9, 1), (10, 1), (11, 2), (12, 1)]), (0, 2, 1, [(9, 1)]), (0, 2, 3, [(9, 1), (10, 1), (11, 2), (12, 2), (13, 2), (41, 1)]), (1, 0, 2, [(15, 1), (16, 1), (17, 1), (20, 1), (43, 1)]), (1, 0, 4, [(15, 1), (20, 1), (43, 1)]), (1, 2, 1, [(15, 1), (16, 1), (20, 1), (43, 1)]), (1, 2, 3, [(20, 1), (43, 1)]), (2, 0, 2, [(24, 1)]), (2, 0, 4, [(22, 1)]), (2, 1, 5, [(22, 1), (23, 1), (24, 2), (25, 2), (26, 2), (27, 1)]), (2, 1, 6, [(22, 1), (23, 1), (24, 2), (25, 2), (26, 1), (27, 1)]), (2, 1, 7, [(22, 1), (23, 1), (24, 2), (25, 2), (26, 1)]), (3, 0, 2, [(46, 1)]), (3, 0, 4, [(29, 1), (46, 1)]), (3, 1, 5, [(46, 1)]), (3, 1, 6, [(46, 1)]), (3, 1, 7, [(46, 1)]), (3, 2, 1, [(46, 1)]), (3, 2, 3, [(28, 1)])])
def m8_diag_heavy_top_vA_proof : ConeProof :=
  m8_diag_heavy_top_vA_pf_0

def m8_diag_heavy_top_vA_baseP : List Nat := [0]
def m8_diag_heavy_top_vA_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

def m8_diag_plateau_vB_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [1, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, (-9)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, (-1)]) .empty .empty))))
def m8_diag_plateau_vB_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m8_diag_plateau_vB_bt_0 (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m8_diag_plateau_vB_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [8, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m8_diag_plateau_vB_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m8_diag_plateau_vB_bt_1 m8_diag_plateau_vB_bt_2)
def m8_diag_plateau_vB_rows : BTree (List Int) :=
  m8_diag_plateau_vB_bt_3

def m8_diag_plateau_vB_pf_0 : ConeProof :=
  (ConeProof.farkas [(44, 8)] [(7, 8), (9, 1), (10, 1), (11, 1), (12, 1), (13, 9), (40, 1)])
def m8_diag_plateau_vB_pf_1 : ConeProof :=
  (ConeProof.farkas [(46, 8)] [(9, 1), (10, 1), (11, 1), (12, 1), (13, 9), (40, 1)])
def m8_diag_plateau_vB_pf_2 : ConeProof :=
  (ConeProof.farkas [(48, 8)] [(15, 1), (16, 1), (17, 1), (18, 9), (19, 9), (20, 9), (41, 1)])
def m8_diag_plateau_vB_pf_3 : ConeProof :=
  (ConeProof.farkas [(50, 8)] [(28, 8), (29, 8), (33, 1), (34, 1), (43, 1)])
def m8_diag_plateau_vB_pf_4 : ConeProof :=
  (ConeProof.farkas [(52, 1)] [(51, 1), (30, 1), (31, 1)])
def m8_diag_plateau_vB_pf_5 : ConeProof :=
  (ConeProof.farkas [(54, 8)] [(28, 8), (33, 1), (34, 1), (43, 1)])
def m8_diag_plateau_vB_pf_6 : ConeProof :=
  (ConeProof.farkas [(56, 1)] [(51, 1), (30, 1)])
def m8_diag_plateau_vB_pf_7 : ConeProof :=
  (ConeProof.farkas [(58, 8)] [(33, 1), (34, 1), (43, 1)])
def m8_diag_plateau_vB_pf_8 : ConeProof :=
  (ConeProof.witness [2, 1, 0, 2, 1, 3, 0, 3] [(0, 1, 1, [(9, 1), (10, 1)]), (0, 1, 4, [(45, 1)]), (0, 2, 0, [(9, 1)]), (0, 2, 3, [(47, 1)]), (0, 3, 5, [(13, 1)]), (0, 3, 7, [(9, 1), (10, 1), (11, 1)]), (1, 0, 2, [(18, 1), (19, 1)]), (1, 0, 6, [(15, 1)]), (1, 2, 0, [(15, 1), (16, 1)]), (1, 2, 3, [(49, 1)]), (1, 3, 5, [(18, 1), (19, 1), (20, 1)]), (1, 3, 7, [(18, 1)]), (2, 0, 2, [(24, 1), (25, 1), (26, 1)]), (2, 0, 6, [(21, 1), (22, 1)]), (2, 1, 1, [(24, 1)]), (2, 1, 4, [(21, 1)]), (2, 3, 5, [(24, 1), (25, 1), (26, 1), (27, 1)]), (2, 3, 7, [(24, 1), (25, 1)]), (3, 0, 2, [(33, 1)]), (3, 0, 6, [(51, 1)]), (3, 1, 1, [(53, 1)]), (3, 1, 4, [(55, 1)]), (3, 2, 0, [(57, 1)]), (3, 2, 3, [(59, 1)])])
def m8_diag_plateau_vB_pf_9 : ConeProof :=
  (ConeProof.split 58 59 m8_diag_plateau_vB_pf_7 m8_diag_plateau_vB_pf_8)
def m8_diag_plateau_vB_pf_10 : ConeProof :=
  (ConeProof.split 56 57 m8_diag_plateau_vB_pf_6 m8_diag_plateau_vB_pf_9)
def m8_diag_plateau_vB_pf_11 : ConeProof :=
  (ConeProof.split 54 55 m8_diag_plateau_vB_pf_5 m8_diag_plateau_vB_pf_10)
def m8_diag_plateau_vB_pf_12 : ConeProof :=
  (ConeProof.split 52 53 m8_diag_plateau_vB_pf_4 m8_diag_plateau_vB_pf_11)
def m8_diag_plateau_vB_pf_13 : ConeProof :=
  (ConeProof.split 50 51 m8_diag_plateau_vB_pf_3 m8_diag_plateau_vB_pf_12)
def m8_diag_plateau_vB_pf_14 : ConeProof :=
  (ConeProof.split 48 49 m8_diag_plateau_vB_pf_2 m8_diag_plateau_vB_pf_13)
def m8_diag_plateau_vB_pf_15 : ConeProof :=
  (ConeProof.split 46 47 m8_diag_plateau_vB_pf_1 m8_diag_plateau_vB_pf_14)
def m8_diag_plateau_vB_pf_16 : ConeProof :=
  (ConeProof.split 44 45 m8_diag_plateau_vB_pf_0 m8_diag_plateau_vB_pf_15)
def m8_diag_plateau_vB_proof : ConeProof :=
  m8_diag_plateau_vB_pf_16

def m8_diag_plateau_vB_baseP : List Nat := [0]
def m8_diag_plateau_vB_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43]

def m8_champion_3mega_dust_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0]) .empty .empty))))
def m8_champion_3mega_dust_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m8_champion_3mega_dust_bt_0 (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1]) .empty .empty) .empty))))
def m8_champion_3mega_dust_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1)]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1)]) .empty .empty) .empty))))
def m8_champion_3mega_dust_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m8_champion_3mega_dust_bt_1 m8_champion_3mega_dust_bt_2)
def m8_champion_3mega_dust_rows : BTree (List Int) :=
  m8_champion_3mega_dust_bt_3

def m8_champion_3mega_dust_pf_0 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_1 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 0, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 0, 0, [(36, 1)]), (1, 0, 4, [(14, 1), (15, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 0, 0, [(24, 1), (37, 1)]), (2, 0, 4, [(21, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)]), (3, 0, 0, [(31, 1)]), (3, 0, 4, [(43, 1)])])
def m8_champion_3mega_dust_pf_2 : ConeProof :=
  (ConeProof.split 42 43 m8_champion_3mega_dust_pf_0 m8_champion_3mega_dust_pf_1)
def m8_champion_3mega_dust_pf_3 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_4 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_5 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_6 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_7 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1] [(0, 1, 3, [(35, 1)]), (0, 1, 4, [(35, 1)]), (0, 1, 5, [(35, 1)]), (0, 1, 6, [(35, 1)]), (0, 1, 7, [(35, 1)]), (2, 1, 3, [(37, 1)]), (2, 1, 4, [(37, 1)]), (2, 1, 5, [(37, 1)]), (2, 1, 6, [(37, 1)]), (2, 1, 7, [(37, 1)]), (3, 1, 3, [(41, 1)]), (3, 1, 4, [(45, 1)]), (3, 1, 5, [(47, 1)]), (3, 1, 6, [(49, 1)]), (3, 1, 7, [(51, 1)])])
def m8_champion_3mega_dust_pf_8 : ConeProof :=
  (ConeProof.split 50 51 m8_champion_3mega_dust_pf_6 m8_champion_3mega_dust_pf_7)
def m8_champion_3mega_dust_pf_9 : ConeProof :=
  (ConeProof.split 48 49 m8_champion_3mega_dust_pf_5 m8_champion_3mega_dust_pf_8)
def m8_champion_3mega_dust_pf_10 : ConeProof :=
  (ConeProof.split 46 47 m8_champion_3mega_dust_pf_4 m8_champion_3mega_dust_pf_9)
def m8_champion_3mega_dust_pf_11 : ConeProof :=
  (ConeProof.split 44 45 m8_champion_3mega_dust_pf_3 m8_champion_3mega_dust_pf_10)
def m8_champion_3mega_dust_pf_12 : ConeProof :=
  (ConeProof.split 40 41 m8_champion_3mega_dust_pf_2 m8_champion_3mega_dust_pf_11)
def m8_champion_3mega_dust_pf_13 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_14 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_15 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_16 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3] [(0, 3, 3, [(35, 1)]), (0, 3, 4, [(35, 1)]), (0, 3, 5, [(35, 1)]), (0, 3, 6, [(35, 1)]), (0, 3, 7, [(35, 1)]), (1, 3, 3, [(36, 1)]), (1, 3, 4, [(36, 1)]), (1, 3, 5, [(36, 1)]), (1, 3, 6, [(36, 1)]), (1, 3, 7, [(36, 1)]), (2, 3, 3, [(37, 1)]), (2, 3, 4, [(37, 1)]), (2, 3, 5, [(37, 1)]), (2, 3, 6, [(37, 1)]), (2, 3, 7, [(37, 1)])])
def m8_champion_3mega_dust_pf_17 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 1] [(0, 1, 1, [(13, 1)]), (0, 1, 7, [(39, 1)]), (1, 0, 3, [(36, 1)]), (1, 0, 4, [(36, 1)]), (1, 0, 5, [(36, 1)]), (1, 0, 6, [(36, 1)]), (2, 0, 3, [(37, 1)]), (2, 0, 4, [(37, 1)]), (2, 0, 5, [(37, 1)]), (2, 0, 6, [(37, 1)]), (2, 1, 1, [(27, 1), (37, 1)]), (2, 1, 7, [(21, 1), (22, 1)]), (3, 0, 3, [(53, 1)]), (3, 0, 4, [(55, 1)]), (3, 0, 5, [(57, 1)]), (3, 0, 6, [(59, 1)]), (3, 1, 1, [(28, 1), (29, 1), (30, 1), (31, 1), (32, 1), (33, 1), (34, 1)]), (3, 1, 7, [(28, 1), (29, 1)])])
def m8_champion_3mega_dust_pf_18 : ConeProof :=
  (ConeProof.split 58 59 m8_champion_3mega_dust_pf_16 m8_champion_3mega_dust_pf_17)
def m8_champion_3mega_dust_pf_19 : ConeProof :=
  (ConeProof.split 56 57 m8_champion_3mega_dust_pf_15 m8_champion_3mega_dust_pf_18)
def m8_champion_3mega_dust_pf_20 : ConeProof :=
  (ConeProof.split 54 55 m8_champion_3mega_dust_pf_14 m8_champion_3mega_dust_pf_19)
def m8_champion_3mega_dust_pf_21 : ConeProof :=
  (ConeProof.split 52 53 m8_champion_3mega_dust_pf_13 m8_champion_3mega_dust_pf_20)
def m8_champion_3mega_dust_pf_22 : ConeProof :=
  (ConeProof.split 38 39 m8_champion_3mega_dust_pf_12 m8_champion_3mega_dust_pf_21)
def m8_champion_3mega_dust_proof : ConeProof :=
  m8_champion_3mega_dust_pf_22

def m8_champion_3mega_dust_baseP : List Nat := [0]
def m8_champion_3mega_dust_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37]

def m9_diag_heavy_top_vA_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-2)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m9_diag_heavy_top_vA_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))))
def m9_diag_heavy_top_vA_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m9_diag_heavy_top_vA_bt_0 m9_diag_heavy_top_vA_bt_1)
def m9_diag_heavy_top_vA_rows : BTree (List Int) :=
  m9_diag_heavy_top_vA_bt_2

def m9_diag_heavy_top_vA_pf_0 : ConeProof :=
  (ConeProof.witness [0, 2, 2, 3, 1, 1, 3, 3, 1] [(0, 1, 4, [(44, 1)]), (0, 1, 5, [(44, 1)]), (0, 1, 8, [(44, 1)]), (0, 2, 1, [(44, 1)]), (0, 2, 2, [(7, 1)]), (0, 3, 3, [(44, 1)]), (0, 3, 6, [(44, 1)]), (0, 3, 7, [(44, 1)]), (1, 2, 1, [(16, 1), (20, 1), (21, 1), (22, 1), (47, 1)]), (1, 2, 2, [(20, 1), (21, 1), (22, 1), (47, 1)]), (1, 3, 3, [(19, 1), (20, 2), (21, 1)]), (1, 3, 6, [(16, 1), (17, 1), (19, 1), (20, 2), (21, 2), (22, 1), (47, 1)]), (1, 3, 7, [(16, 1), (17, 1), (19, 1), (20, 2), (21, 1), (22, 1), (47, 1)]), (2, 1, 4, [(24, 1), (25, 2), (26, 2), (27, 2), (28, 1), (29, 1), (30, 1)]), (2, 1, 5, [(24, 1), (25, 2), (26, 2), (27, 1), (28, 1), (29, 1), (30, 1)]), (2, 1, 8, [(24, 1), (25, 2), (26, 2), (27, 1)]), (2, 3, 3, [(24, 1), (25, 2), (26, 2), (27, 2), (28, 2), (29, 1)]), (2, 3, 6, [(24, 1), (25, 2), (26, 1), (27, 1), (28, 1), (29, 1)]), (2, 3, 7, [(24, 1), (25, 2), (26, 1), (27, 1), (28, 1)]), (3, 1, 4, [(34, 1), (35, 1), (38, 1)]), (3, 1, 5, [(34, 1), (38, 1)]), (3, 1, 8, [(32, 1), (33, 1), (34, 2), (35, 1), (37, 1), (38, 2), (51, 1)]), (3, 2, 1, [(32, 1), (37, 1), (38, 2), (51, 1)]), (3, 2, 2, [(37, 1), (38, 2), (51, 1)])])
def m9_diag_heavy_top_vA_pf_1 : ConeProof :=
  (ConeProof.witness [1, 0, 0, 3, 2, 2, 3, 3, 2] [(0, 2, 4, [(8, 1), (9, 2), (10, 2), (11, 2), (12, 1), (13, 1), (14, 1)]), (0, 2, 5, [(8, 1), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1)]), (0, 2, 8, [(8, 1), (9, 2), (10, 2), (11, 1)]), (0, 3, 3, [(8, 1), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1)]), (0, 3, 6, [(8, 1), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1)]), (0, 3, 7, [(8, 1), (9, 2), (10, 1), (11, 1), (12, 1)]), (1, 0, 1, [(46, 1)]), (1, 0, 2, [(15, 1)]), (1, 2, 4, [(46, 1)]), (1, 2, 5, [(46, 1)]), (1, 2, 8, [(46, 1)]), (1, 3, 3, [(46, 1)]), (1, 3, 6, [(46, 1)]), (1, 3, 7, [(46, 1)]), (2, 0, 1, [(24, 1), (28, 1), (29, 1), (30, 1), (49, 1)]), (2, 0, 2, [(28, 1), (29, 1), (30, 1), (49, 1)]), (2, 3, 3, [(27, 1), (28, 2), (29, 1)]), (2, 3, 6, [(24, 1), (25, 1), (27, 1), (28, 2), (29, 2), (30, 1), (49, 1)]), (2, 3, 7, [(24, 1), (25, 1), (27, 1), (28, 2), (29, 1), (30, 1), (49, 1)]), (3, 0, 1, [(32, 1), (37, 1), (38, 2), (51, 1)]), (3, 0, 2, [(37, 1), (38, 2), (51, 1)]), (3, 2, 4, [(34, 1), (35, 1), (38, 1)]), (3, 2, 5, [(34, 1), (38, 1)]), (3, 2, 8, [(32, 1), (33, 1), (34, 2), (35, 1), (37, 1), (38, 2), (51, 1)])])
def m9_diag_heavy_top_vA_pf_2 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 2, 1, 3, 3, 1, 1] [(0, 1, 4, [(44, 1)]), (0, 1, 7, [(44, 1)]), (0, 1, 8, [(44, 1)]), (0, 2, 2, [(44, 1)]), (0, 2, 3, [(44, 1)]), (0, 3, 1, [(44, 1)]), (0, 3, 5, [(44, 1)]), (0, 3, 6, [(44, 1)]), (1, 2, 2, [(16, 1), (17, 1), (22, 1), (47, 1)]), (1, 2, 3, [(16, 1), (22, 1), (47, 1)]), (1, 3, 1, [(16, 1), (17, 1), (18, 1), (19, 2), (20, 1), (22, 1), (47, 1)]), (1, 3, 5, [(19, 1), (20, 1), (22, 1), (47, 1)]), (1, 3, 6, [(19, 1), (22, 1), (47, 1)]), (2, 1, 4, [(25, 1), (26, 2), (27, 2), (28, 2), (29, 2), (30, 1)]), (2, 1, 7, [(25, 1), (26, 2), (27, 1), (28, 1), (29, 1), (30, 1)]), (2, 1, 8, [(25, 1), (26, 2), (27, 1), (28, 1), (29, 1)]), (2, 3, 1, [(25, 1), (26, 2), (27, 2), (28, 1)]), (2, 3, 5, [(53, 1)]), (2, 3, 6, [(55, 1)]), (3, 1, 4, [(36, 1), (37, 2), (38, 1)]), (3, 1, 7, [(32, 1), (33, 1), (34, 1), (37, 1), (38, 1)]), (3, 1, 8, [(32, 1), (33, 1), (34, 1), (37, 1)]), (3, 2, 2, [(32, 1), (33, 1)]), (3, 2, 3, [(32, 1)])])
def m9_diag_heavy_top_vA_pf_3 : ConeProof :=
  (ConeProof.split 54 55 m9_diag_heavy_top_vA_pf_1 m9_diag_heavy_top_vA_pf_2)
def m9_diag_heavy_top_vA_pf_4 : ConeProof :=
  (ConeProof.split 52 53 m9_diag_heavy_top_vA_pf_0 m9_diag_heavy_top_vA_pf_3)
def m9_diag_heavy_top_vA_proof : ConeProof :=
  m9_diag_heavy_top_vA_pf_4

def m9_diag_heavy_top_vA_baseP : List Nat := [0]
def m9_diag_heavy_top_vA_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]

def m9_diag_plateau_vB_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1)]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, (-9)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, (-1), (-1)]) .empty .empty))))
def m9_diag_plateau_vB_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1)]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, (-1), (-1)]) .empty .empty))))
def m9_diag_plateau_vB_bt_2 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m9_diag_plateau_vB_bt_0 m9_diag_plateau_vB_bt_1)
def m9_diag_plateau_vB_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [8, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 1, 1]) .empty .empty))))
def m9_diag_plateau_vB_bt_4 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 1, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1]) .empty .empty))))
def m9_diag_plateau_vB_bt_5 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m9_diag_plateau_vB_bt_3 m9_diag_plateau_vB_bt_4)
def m9_diag_plateau_vB_bt_6 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m9_diag_plateau_vB_bt_2 m9_diag_plateau_vB_bt_5)
def m9_diag_plateau_vB_rows : BTree (List Int) :=
  m9_diag_plateau_vB_bt_6

def m9_diag_plateau_vB_pf_0 : ConeProof :=
  (ConeProof.farkas [(48, 8)] [(16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 9), (22, 9), (45, 1)])
def m9_diag_plateau_vB_pf_1 : ConeProof :=
  (ConeProof.farkas [(50, 8)] [(23, 8), (24, 8), (26, 1), (27, 9), (28, 9), (29, 9), (30, 9), (46, 1)])
def m9_diag_plateau_vB_pf_2 : ConeProof :=
  (ConeProof.farkas [(52, 8)] [(26, 1), (27, 9), (28, 9), (29, 9), (30, 9), (46, 1)])
def m9_diag_plateau_vB_pf_3 : ConeProof :=
  (ConeProof.farkas [(54, 1)] [(53, 1), (23, 1)])
def m9_diag_plateau_vB_pf_4 : ConeProof :=
  (ConeProof.farkas [(56, 8)] [(31, 8), (32, 8), (38, 1), (47, 1)])
def m9_diag_plateau_vB_pf_5 : ConeProof :=
  (ConeProof.farkas [(58, 8)] [(38, 1), (47, 1)])
def m9_diag_plateau_vB_pf_6 : ConeProof :=
  (ConeProof.farkas [(60, 8)] [(31, 8), (38, 1), (47, 1)])
def m9_diag_plateau_vB_pf_7 : ConeProof :=
  (ConeProof.farkas [(62, 1)] [(57, 1), (33, 1), (34, 1)])
def m9_diag_plateau_vB_pf_8 : ConeProof :=
  (ConeProof.farkas [(64, 1)] [(57, 1), (33, 1)])
def m9_diag_plateau_vB_pf_9 : ConeProof :=
  (ConeProof.witness [0, 1, 0, 2, 2, 3, 1, 3, 3] [(0, 1, 1, [(9, 1), (10, 1), (11, 1), (12, 1)]), (0, 1, 6, [(7, 1)]), (0, 2, 3, [(9, 1), (10, 1)]), (0, 2, 4, [(9, 1)]), (0, 3, 5, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 1)]), (0, 3, 7, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 1), (13, 1), (14, 1)]), (0, 3, 8, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 1), (13, 1)]), (1, 0, 0, [(16, 1)]), (1, 0, 2, [(49, 1)]), (1, 2, 3, [(16, 1), (17, 1), (18, 1)]), (1, 2, 4, [(16, 1), (17, 1)]), (1, 3, 5, [(16, 1), (17, 1), (18, 1), (19, 1), (20, 1), (21, 2), (22, 1)]), (1, 3, 7, [(16, 1), (17, 1), (18, 1), (19, 1), (21, 1), (22, 1)]), (1, 3, 8, [(16, 1), (17, 1), (18, 1), (19, 1), (21, 1)]), (2, 0, 0, [(51, 1)]), (2, 0, 2, [(53, 1)]), (2, 1, 1, [(27, 1), (28, 1)]), (2, 1, 6, [(55, 1)]), (2, 3, 5, [(26, 1), (27, 2), (28, 2), (29, 2), (30, 1)]), (2, 3, 7, [(26, 1), (27, 2), (28, 1), (29, 1), (30, 1)]), (2, 3, 8, [(26, 1), (27, 2), (28, 1), (29, 1)]), (3, 0, 0, [(57, 1)]), (3, 0, 2, [(59, 1)]), (3, 1, 1, [(36, 1)]), (3, 1, 6, [(61, 1)]), (3, 2, 3, [(63, 1)]), (3, 2, 4, [(65, 1)])])
def m9_diag_plateau_vB_pf_10 : ConeProof :=
  (ConeProof.split 64 65 m9_diag_plateau_vB_pf_8 m9_diag_plateau_vB_pf_9)
def m9_diag_plateau_vB_pf_11 : ConeProof :=
  (ConeProof.split 62 63 m9_diag_plateau_vB_pf_7 m9_diag_plateau_vB_pf_10)
def m9_diag_plateau_vB_pf_12 : ConeProof :=
  (ConeProof.split 60 61 m9_diag_plateau_vB_pf_6 m9_diag_plateau_vB_pf_11)
def m9_diag_plateau_vB_pf_13 : ConeProof :=
  (ConeProof.split 58 59 m9_diag_plateau_vB_pf_5 m9_diag_plateau_vB_pf_12)
def m9_diag_plateau_vB_pf_14 : ConeProof :=
  (ConeProof.split 56 57 m9_diag_plateau_vB_pf_4 m9_diag_plateau_vB_pf_13)
def m9_diag_plateau_vB_pf_15 : ConeProof :=
  (ConeProof.split 54 55 m9_diag_plateau_vB_pf_3 m9_diag_plateau_vB_pf_14)
def m9_diag_plateau_vB_pf_16 : ConeProof :=
  (ConeProof.split 52 53 m9_diag_plateau_vB_pf_2 m9_diag_plateau_vB_pf_15)
def m9_diag_plateau_vB_pf_17 : ConeProof :=
  (ConeProof.split 50 51 m9_diag_plateau_vB_pf_1 m9_diag_plateau_vB_pf_16)
def m9_diag_plateau_vB_pf_18 : ConeProof :=
  (ConeProof.split 48 49 m9_diag_plateau_vB_pf_0 m9_diag_plateau_vB_pf_17)
def m9_diag_plateau_vB_proof : ConeProof :=
  m9_diag_plateau_vB_pf_18

def m9_diag_plateau_vB_baseP : List Nat := [0]
def m9_diag_plateau_vB_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47]

def m9_champion_3mega_dust_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 1, 1]) .empty .empty) .empty))) (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1, 1]) .empty .empty) .empty))))
def m9_champion_3mega_dust_bt_1 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), (-1)]) .empty .empty) .empty))) (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), (-1), (-1)]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), (-1)]) .empty .empty) .empty))))
def m9_champion_3mega_dust_bt_2 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m9_champion_3mega_dust_bt_0 m9_champion_3mega_dust_bt_1)
def m9_champion_3mega_dust_rows : BTree (List Int) :=
  m9_champion_3mega_dust_bt_2

def m9_champion_3mega_dust_pf_0 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_1 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_2 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_3 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_4 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_5 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_6 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 2, 3, 3, 3, 1] [(0, 1, 1, [(39, 1)]), (0, 1, 8, [(7, 1)]), (0, 2, 2, [(39, 1)]), (0, 2, 4, [(7, 1), (8, 1)]), (0, 3, 3, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (1, 2, 2, [(18, 1), (40, 1)]), (1, 2, 4, [(15, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (2, 1, 1, [(30, 1), (41, 1)]), (2, 1, 8, [(23, 1), (24, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (3, 1, 1, [(38, 1)]), (3, 1, 8, [(53, 1)]), (3, 2, 2, [(34, 1)]), (3, 2, 4, [(55, 1)])])
def m9_champion_3mega_dust_pf_7 : ConeProof :=
  (ConeProof.split 54 55 m9_champion_3mega_dust_pf_5 m9_champion_3mega_dust_pf_6)
def m9_champion_3mega_dust_pf_8 : ConeProof :=
  (ConeProof.split 52 53 m9_champion_3mega_dust_pf_4 m9_champion_3mega_dust_pf_7)
def m9_champion_3mega_dust_pf_9 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(39, 1)]), (0, 3, 4, [(39, 1)]), (0, 3, 5, [(39, 1)]), (0, 3, 6, [(39, 1)]), (0, 3, 7, [(39, 1)]), (0, 3, 8, [(39, 1)]), (1, 3, 3, [(40, 1)]), (1, 3, 4, [(40, 1)]), (1, 3, 5, [(40, 1)]), (1, 3, 6, [(40, 1)]), (1, 3, 7, [(40, 1)]), (1, 3, 8, [(40, 1)]), (2, 3, 3, [(41, 1)]), (2, 3, 4, [(41, 1)]), (2, 3, 5, [(41, 1)]), (2, 3, 6, [(41, 1)]), (2, 3, 7, [(41, 1)]), (2, 3, 8, [(41, 1)])])
def m9_champion_3mega_dust_pf_10 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 0] [(1, 0, 3, [(40, 1)]), (1, 0, 4, [(40, 1)]), (1, 0, 5, [(40, 1)]), (1, 0, 6, [(40, 1)]), (1, 0, 7, [(40, 1)]), (1, 0, 8, [(40, 1)]), (2, 0, 3, [(41, 1)]), (2, 0, 4, [(41, 1)]), (2, 0, 5, [(41, 1)]), (2, 0, 6, [(41, 1)]), (2, 0, 7, [(41, 1)]), (2, 0, 8, [(41, 1)]), (3, 0, 3, [(43, 1)]), (3, 0, 4, [(45, 1)]), (3, 0, 5, [(47, 1)]), (3, 0, 6, [(49, 1)]), (3, 0, 7, [(51, 1)]), (3, 0, 8, [(57, 1)])])
def m9_champion_3mega_dust_pf_11 : ConeProof :=
  (ConeProof.split 56 57 m9_champion_3mega_dust_pf_9 m9_champion_3mega_dust_pf_10)
def m9_champion_3mega_dust_pf_12 : ConeProof :=
  (ConeProof.split 50 51 m9_champion_3mega_dust_pf_8 m9_champion_3mega_dust_pf_11)
def m9_champion_3mega_dust_pf_13 : ConeProof :=
  (ConeProof.split 48 49 m9_champion_3mega_dust_pf_3 m9_champion_3mega_dust_pf_12)
def m9_champion_3mega_dust_pf_14 : ConeProof :=
  (ConeProof.split 46 47 m9_champion_3mega_dust_pf_2 m9_champion_3mega_dust_pf_13)
def m9_champion_3mega_dust_pf_15 : ConeProof :=
  (ConeProof.split 44 45 m9_champion_3mega_dust_pf_1 m9_champion_3mega_dust_pf_14)
def m9_champion_3mega_dust_pf_16 : ConeProof :=
  (ConeProof.split 42 43 m9_champion_3mega_dust_pf_0 m9_champion_3mega_dust_pf_15)
def m9_champion_3mega_dust_proof : ConeProof :=
  m9_champion_3mega_dust_pf_16

def m9_champion_3mega_dust_baseP : List Nat := [0]
def m9_champion_3mega_dust_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41]

def m10_diag_heavy_top_vA_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-2)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_heavy_top_vA_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 1, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, (-2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_heavy_top_vA_bt_2 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_heavy_top_vA_bt_0 m10_diag_heavy_top_vA_bt_1)
def m10_diag_heavy_top_vA_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [(-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, (-1), 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_heavy_top_vA_bt_4 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, (-1), 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_heavy_top_vA_bt_5 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_heavy_top_vA_bt_3 m10_diag_heavy_top_vA_bt_4)
def m10_diag_heavy_top_vA_bt_6 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_heavy_top_vA_bt_2 m10_diag_heavy_top_vA_bt_5)
def m10_diag_heavy_top_vA_rows : BTree (List Int) :=
  m10_diag_heavy_top_vA_bt_6

def m10_diag_heavy_top_vA_pf_0 : ConeProof :=
  (ConeProof.witness [3, 0, 2, 1, 1, 2, 2, 1, 0, 0] [(0, 1, 3, [(8, 2), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 1, 4, [(8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 1, 7, [(8, 2), (9, 2), (10, 1), (15, 1), (49, 1)]), (0, 2, 2, [(8, 2), (9, 2), (10, 2), (11, 2), (12, 1), (15, 1), (49, 1)]), (0, 2, 5, [(8, 2), (9, 1), (10, 1), (11, 1), (12, 1), (15, 1), (49, 1)]), (0, 2, 6, [(8, 2), (9, 1), (10, 1), (11, 1), (15, 1), (49, 1)]), (1, 0, 1, [(20, 1), (21, 1), (22, 1), (23, 2), (24, 1)]), (1, 0, 8, [(19, 1), (20, 2), (21, 2), (22, 2), (23, 3), (24, 3), (51, 1)]), (1, 0, 9, [(19, 1), (20, 2), (21, 2), (22, 2), (23, 3), (24, 2), (51, 1)]), (1, 2, 2, [(19, 1), (20, 2), (21, 1)]), (1, 2, 5, [(17, 1), (19, 1), (20, 2), (21, 2), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 2, 6, [(17, 1), (19, 1), (20, 2), (21, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (2, 0, 1, [(30, 1), (31, 2), (32, 2), (33, 1)]), (2, 0, 8, [(27, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 3), (53, 1)]), (2, 0, 9, [(27, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 2), (53, 1)]), (2, 1, 3, [(27, 1), (28, 1), (31, 1)]), (2, 1, 4, [(27, 1), (31, 1)]), (2, 1, 7, [(26, 1), (27, 2), (28, 1), (30, 1), (31, 2), (32, 2), (33, 2), (53, 1)]), (3, 0, 1, [(54, 1)]), (3, 0, 8, [(54, 1)]), (3, 0, 9, [(54, 1)]), (3, 1, 3, [(54, 1)]), (3, 1, 4, [(54, 1)]), (3, 1, 7, [(54, 1)]), (3, 2, 2, [(54, 1)]), (3, 2, 5, [(54, 1)]), (3, 2, 6, [(54, 1)])])
def m10_diag_heavy_top_vA_pf_1 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 2, 2, 1, 1, 3, 3] [(0, 1, 3, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 1, 7, [(48, 1)]), (0, 2, 2, [(48, 1)]), (0, 2, 4, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 2, [(17, 1), (18, 1), (19, 2), (20, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 2, 4, [(17, 1), (19, 1), (20, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 2, 5, [(17, 1), (19, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 3, 1, [(22, 1), (23, 2), (24, 1)]), (1, 3, 8, [(19, 1), (20, 1), (21, 1), (22, 2), (23, 3), (24, 3), (51, 1)]), (1, 3, 9, [(19, 1), (20, 1), (21, 1), (22, 2), (23, 3), (24, 2), (51, 1)]), (2, 1, 3, [(29, 1), (30, 2), (31, 1)]), (2, 1, 6, [(27, 1), (30, 1), (31, 1)]), (2, 1, 7, [(27, 1), (30, 1)]), (2, 3, 1, [(29, 1), (30, 2), (31, 2), (32, 2), (33, 1)]), (2, 3, 8, [(27, 1), (28, 1), (29, 2), (30, 3), (31, 3), (32, 3), (33, 3), (53, 1)]), (2, 3, 9, [(27, 1), (28, 1), (29, 2), (30, 3), (31, 3), (32, 3), (33, 2), (53, 1)]), (3, 1, 3, [(35, 2), (36, 2), (37, 2), (38, 2), (39, 2), (40, 1), (42, 1), (55, 1)]), (3, 1, 6, [(35, 2), (36, 2), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 1, 7, [(35, 2), (36, 2), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 2, 2, [(35, 2), (36, 2), (37, 2), (38, 1), (42, 1), (55, 1)]), (3, 2, 4, [(35, 2), (36, 1), (37, 1), (38, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 2), (36, 1), (37, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_2 : ConeProof :=
  (ConeProof.witness [3, 1, 0, 2, 2, 1, 2, 1, 0, 0] [(0, 1, 1, [(8, 1), (9, 2), (10, 2), (11, 2), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 1, 5, [(9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 1, 7, [(9, 1), (10, 1), (11, 1), (15, 1), (49, 1)]), (0, 2, 3, [(8, 1), (9, 2), (10, 2), (11, 1), (12, 1), (15, 1), (49, 1)]), (0, 2, 4, [(8, 1), (9, 2), (10, 1), (11, 1), (12, 1), (15, 1), (49, 1)]), (0, 2, 6, [(8, 1), (9, 2), (10, 1), (15, 1), (49, 1)]), (1, 0, 2, [(21, 1), (22, 1), (23, 2), (24, 1)]), (1, 0, 8, [(17, 1), (23, 1), (24, 1)]), (1, 0, 9, [(17, 1), (23, 1)]), (1, 2, 3, [(17, 1), (18, 1), (19, 1), (21, 1)]), (1, 2, 4, [(17, 1), (18, 1), (21, 1)]), (1, 2, 6, [(17, 2), (18, 2), (19, 1), (21, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (2, 0, 2, [(29, 1), (30, 1), (31, 2), (32, 2), (33, 1)]), (2, 0, 8, [(59, 1), (28, 1), (29, 2), (30, 2), (31, 4), (32, 3), (33, 2)]), (2, 0, 9, [(59, 1), (28, 1), (29, 2), (30, 2), (31, 4), (32, 3), (33, 1)]), (2, 1, 1, [(29, 1), (31, 1)]), (2, 1, 5, [(28, 1), (29, 2), (30, 2), (31, 3), (32, 2), (33, 2), (53, 1)]), (2, 1, 7, [(28, 1), (29, 2), (30, 1), (31, 2), (32, 2), (33, 2), (53, 1)]), (3, 0, 2, [(54, 1)]), (3, 0, 8, [(54, 1)]), (3, 0, 9, [(54, 1)]), (3, 1, 1, [(54, 1)]), (3, 1, 5, [(54, 1)]), (3, 1, 7, [(54, 1)]), (3, 2, 3, [(54, 1)]), (3, 2, 4, [(54, 1)]), (3, 2, 6, [(54, 1)])])
def m10_diag_heavy_top_vA_pf_3 : ConeProof :=
  (ConeProof.witness [2, 0, 1, 3, 1, 1, 3, 3, 0, 0] [(0, 1, 2, [(8, 2), (9, 2), (10, 2), (11, 1), (15, 1), (49, 1)]), (0, 1, 4, [(8, 2), (9, 1), (10, 1), (11, 1), (15, 1), (49, 1)]), (0, 1, 5, [(8, 2), (9, 1), (10, 1), (15, 1), (49, 1)]), (0, 3, 3, [(8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1), (15, 1), (49, 1)]), (0, 3, 6, [(8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 3, 7, [(8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (15, 1), (49, 1)]), (1, 0, 1, [(20, 1), (21, 2), (22, 2), (23, 2), (24, 1)]), (1, 0, 8, [(18, 1), (19, 1), (20, 2), (21, 3), (22, 3), (23, 3), (24, 3), (51, 1)]), (1, 0, 9, [(18, 1), (19, 1), (20, 2), (21, 3), (22, 3), (23, 3), (24, 2), (51, 1)]), (1, 3, 3, [(20, 1), (21, 2), (22, 1)]), (1, 3, 6, [(18, 1), (21, 1), (22, 1)]), (1, 3, 7, [(18, 1), (21, 1)]), (2, 0, 1, [(52, 1)]), (2, 0, 8, [(52, 1)]), (2, 0, 9, [(52, 1)]), (2, 1, 2, [(52, 1)]), (2, 1, 4, [(52, 1)]), (2, 1, 5, [(52, 1)]), (2, 3, 3, [(52, 1)]), (2, 3, 6, [(52, 1)]), (2, 3, 7, [(52, 1)]), (3, 0, 1, [(40, 1), (41, 2), (42, 1)]), (3, 0, 8, [(37, 1), (38, 1), (39, 1), (40, 2), (41, 3), (42, 3), (55, 1)]), (3, 0, 9, [(37, 1), (38, 1), (39, 1), (40, 2), (41, 3), (42, 2), (55, 1)]), (3, 1, 2, [(35, 1), (36, 1), (37, 2), (38, 1), (40, 1), (41, 2), (42, 2), (55, 1)]), (3, 1, 4, [(35, 1), (37, 1), (38, 1), (40, 1), (41, 2), (42, 2), (55, 1)]), (3, 1, 5, [(35, 1), (37, 1), (40, 1), (41, 2), (42, 2), (55, 1)])])
def m10_diag_heavy_top_vA_pf_4 : ConeProof :=
  (ConeProof.witness [2, 0, 1, 3, 1, 1, 3, 3, 0, 0] [(0, 1, 2, [(8, 2), (9, 2), (10, 2), (11, 1), (15, 1), (49, 1)]), (0, 1, 4, [(8, 2), (9, 1), (10, 1), (11, 1), (15, 1), (49, 1)]), (0, 1, 5, [(8, 2), (9, 1), (10, 1), (15, 1), (49, 1)]), (0, 3, 3, [(8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1), (15, 1), (49, 1)]), (0, 3, 6, [(8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1), (15, 1), (49, 1)]), (0, 3, 7, [(8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (15, 1), (49, 1)]), (1, 0, 1, [(20, 1), (21, 2), (22, 2), (23, 2), (24, 1)]), (1, 0, 8, [(18, 1), (19, 1), (20, 2), (21, 3), (22, 3), (23, 3), (24, 3), (51, 1)]), (1, 0, 9, [(18, 1), (19, 1), (20, 2), (21, 3), (22, 3), (23, 3), (24, 2), (51, 1)]), (1, 3, 3, [(20, 1), (21, 2), (22, 1)]), (1, 3, 6, [(18, 1), (21, 1), (22, 1)]), (1, 3, 7, [(18, 1), (21, 1)]), (2, 0, 1, [(52, 1)]), (2, 0, 8, [(52, 1)]), (2, 0, 9, [(52, 1)]), (2, 1, 2, [(52, 1)]), (2, 1, 4, [(61, 1), (52, 1)]), (2, 1, 5, [(52, 1)]), (2, 3, 3, [(52, 1)]), (2, 3, 6, [(52, 1)]), (2, 3, 7, [(52, 1)]), (3, 0, 1, [(40, 1), (41, 2), (42, 1)]), (3, 0, 8, [(37, 1), (38, 1), (39, 1), (40, 2), (41, 3), (42, 3), (55, 1)]), (3, 0, 9, [(37, 1), (38, 1), (39, 1), (40, 2), (41, 3), (42, 2), (55, 1)]), (3, 1, 2, [(35, 1), (36, 1), (37, 2), (38, 1), (40, 1), (41, 2), (42, 2), (55, 1)]), (3, 1, 4, [(35, 1), (37, 1), (38, 1), (40, 1), (41, 2), (42, 2), (55, 1)]), (3, 1, 5, [(35, 1), (37, 1), (40, 1), (41, 2), (42, 2), (55, 1)])])
def m10_diag_heavy_top_vA_pf_5 : ConeProof :=
  (ConeProof.farkas [(68, 1), (66, 1)] [(27, 1)])
def m10_diag_heavy_top_vA_pf_6 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 3, 2, 2, 1, 1, 3] [(0, 1, 1, [(48, 1)]), (0, 1, 7, [(48, 1)]), (0, 1, 8, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 6, [(48, 1)]), (0, 3, 2, [(48, 1)]), (0, 3, 4, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(17, 2), (18, 2), (19, 2), (20, 2), (21, 1), (23, 1), (24, 2), (51, 1)]), (1, 2, 5, [(17, 2), (18, 2), (19, 1), (20, 1), (21, 1), (23, 1), (24, 2), (51, 1)]), (1, 2, 6, [(17, 2), (18, 2), (19, 1), (20, 1), (23, 1), (24, 2), (51, 1)]), (1, 3, 2, [(17, 1), (18, 1), (19, 1), (24, 1)]), (1, 3, 4, [(17, 1), (24, 1)]), (1, 3, 9, [(17, 2), (18, 1), (19, 1), (23, 1), (24, 2), (51, 1)]), (2, 1, 1, [(30, 1), (31, 2), (32, 1)]), (2, 1, 7, [(28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 2), (53, 1)]), (2, 1, 8, [(28, 1), (29, 1), (30, 2), (31, 3), (32, 2), (33, 2), (53, 1)]), (2, 3, 2, [(28, 1), (31, 1), (32, 1), (33, 1)]), (2, 3, 4, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 4), (32, 3), (33, 2)]), (2, 3, 9, [(59, 1), (28, 1), (30, 1), (31, 3), (32, 2), (33, 1)]), (3, 1, 1, [(36, 1), (37, 1), (38, 2), (39, 2), (40, 2), (41, 1)]), (3, 1, 7, [(36, 1), (37, 1), (38, 2), (39, 2), (40, 2), (41, 2), (42, 1), (55, 1)]), (3, 1, 8, [(36, 1), (37, 1), (38, 2), (39, 2), (40, 2), (41, 1), (42, 1), (55, 1)]), (3, 2, 3, [(36, 1), (37, 1), (38, 2), (39, 1)]), (3, 2, 5, [(36, 1), (38, 1), (39, 1)]), (3, 2, 6, [(36, 1), (38, 1)])])
def m10_diag_heavy_top_vA_pf_7 : ConeProof :=
  (ConeProof.witness [0, 3, 1, 2, 1, 2, 1, 2, 3, 3] [(0, 1, 2, [(48, 1)]), (0, 1, 4, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(20, 1), (22, 1)]), (1, 2, 5, [(18, 1), (22, 1)]), (1, 2, 7, [(18, 1), (20, 1)]), (1, 3, 1, [(20, 1), (21, 1), (22, 2), (23, 2), (24, 1)]), (1, 3, 8, [(18, 1), (19, 1), (20, 2), (21, 2), (22, 3), (23, 3), (24, 3), (51, 1)]), (1, 3, 9, [(18, 1), (19, 1), (20, 2), (21, 2), (22, 3), (23, 3), (24, 2), (51, 1)]), (2, 1, 2, [(28, 1), (30, 1)]), (2, 1, 4, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 2), (32, 2), (33, 1)]), (2, 1, 6, [(59, 1), (28, 1), (30, 1), (31, 2), (32, 2), (33, 1)]), (2, 3, 1, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 3, 8, [(28, 1), (29, 1), (30, 2), (31, 2), (32, 3), (33, 3), (53, 1)]), (2, 3, 9, [(28, 1), (29, 1), (30, 2), (31, 2), (32, 3), (33, 2), (53, 1)]), (3, 1, 2, [(35, 2), (36, 2), (37, 2), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 4, [(35, 2), (36, 1), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 6, [(35, 2), (36, 1), (37, 1), (42, 1), (55, 1)]), (3, 2, 3, [(35, 2), (36, 2), (37, 2), (38, 2), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 2), (36, 2), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 7, [(35, 2), (36, 2), (37, 1), (38, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_8 : ConeProof :=
  (ConeProof.witness [0, 3, 1, 2, 1, 2, 1, 2, 3, 3] [(0, 1, 2, [(48, 1)]), (0, 1, 4, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(20, 1), (22, 1)]), (1, 2, 5, [(18, 1), (22, 1)]), (1, 2, 7, [(18, 1), (20, 1)]), (1, 3, 1, [(20, 1), (21, 1), (22, 2), (23, 2), (24, 1)]), (1, 3, 8, [(18, 1), (19, 1), (20, 2), (21, 2), (22, 3), (23, 3), (24, 3), (51, 1)]), (1, 3, 9, [(18, 1), (19, 1), (20, 2), (21, 2), (22, 3), (23, 3), (24, 2), (51, 1)]), (2, 1, 2, [(28, 1), (30, 1)]), (2, 1, 4, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 2), (32, 2), (33, 1)]), (2, 1, 6, [(59, 1), (28, 1), (30, 1), (31, 2), (32, 2), (33, 1)]), (2, 3, 1, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 3, 8, [(28, 1), (29, 1), (30, 2), (31, 2), (32, 3), (33, 3), (53, 1)]), (2, 3, 9, [(28, 1), (29, 1), (30, 2), (31, 2), (32, 3), (33, 2), (53, 1)]), (3, 1, 2, [(35, 2), (36, 2), (37, 2), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 4, [(35, 2), (36, 1), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 6, [(35, 2), (36, 1), (37, 1), (42, 1), (55, 1)]), (3, 2, 3, [(35, 2), (36, 2), (37, 2), (38, 2), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 2), (36, 2), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 7, [(35, 2), (36, 2), (37, 1), (38, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_9 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 1, 2, 1, 2, 3, 3] [(0, 1, 1, [(48, 1)]), (0, 1, 4, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 3, 2, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(20, 1), (22, 1)]), (1, 2, 5, [(17, 1), (18, 1), (22, 1)]), (1, 2, 7, [(17, 1), (18, 1), (20, 1)]), (1, 3, 2, [(20, 1), (21, 1), (22, 2), (23, 2), (24, 1)]), (1, 3, 8, [(17, 1), (22, 1), (23, 1), (24, 1)]), (1, 3, 9, [(17, 1), (22, 1), (23, 1)]), (2, 1, 1, [(28, 1), (30, 1)]), (2, 1, 4, [(28, 1), (29, 1), (30, 2), (31, 1), (32, 2), (33, 2), (53, 1)]), (2, 1, 6, [(28, 1), (30, 1), (31, 1), (32, 2), (33, 2), (53, 1)]), (2, 3, 2, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 3, 8, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 2)]), (2, 3, 9, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 1)]), (3, 1, 1, [(35, 1), (36, 2), (37, 2), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 4, [(36, 1), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 6, [(36, 1), (37, 1), (42, 1), (55, 1)]), (3, 2, 3, [(35, 1), (36, 2), (37, 2), (38, 2), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 1), (36, 2), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 7, [(35, 1), (36, 2), (37, 1), (38, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_10 : ConeProof :=
  (ConeProof.farkas [(80, 1)] [(79, 1), (18, 1), (20, 1)])
def m10_diag_heavy_top_vA_pf_11 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 1, 2, 1, 2, 3, 3] [(0, 1, 1, [(48, 1)]), (0, 1, 4, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 3, 2, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(20, 1), (22, 1)]), (1, 2, 5, [(17, 1), (18, 1), (22, 1)]), (1, 2, 7, [(17, 1), (18, 1), (20, 1)]), (1, 3, 2, [(20, 1), (21, 1), (22, 2), (23, 2), (24, 1)]), (1, 3, 8, [(17, 1), (22, 1), (23, 1), (24, 1)]), (1, 3, 9, [(17, 1), (22, 1), (23, 1)]), (2, 1, 1, [(28, 1), (30, 1)]), (2, 1, 4, [(28, 1), (29, 1), (30, 2), (31, 1), (32, 2), (33, 2), (53, 1)]), (2, 1, 6, [(28, 1), (30, 1), (31, 1), (32, 2), (33, 2), (53, 1)]), (2, 3, 2, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 3, 8, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 2)]), (2, 3, 9, [(59, 1), (28, 1), (29, 1), (30, 2), (31, 3), (32, 3), (33, 1)]), (3, 1, 1, [(35, 1), (36, 2), (37, 2), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 4, [(36, 1), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 1, 6, [(36, 1), (37, 1), (42, 1), (55, 1)]), (3, 2, 3, [(35, 1), (36, 2), (37, 2), (38, 2), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 1), (36, 2), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 2, 7, [(35, 1), (36, 2), (37, 1), (38, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_12 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 3, 2, 3, 2, 1, 1] [(0, 1, 3, [(48, 1)]), (0, 1, 8, [(48, 1)]), (0, 1, 9, [(48, 1)]), (0, 2, 2, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 4, [(48, 1)]), (0, 3, 6, [(48, 1)]), (1, 2, 2, [(75, 1), (19, 1), (20, 2), (21, 1), (22, 2)]), (1, 2, 5, [(77, 1), (19, 1), (20, 1), (21, 1), (22, 2)]), (1, 2, 7, [(77, 1), (19, 1), (20, 1), (22, 1)]), (1, 3, 1, [(75, 1), (19, 1), (20, 1), (21, 1), (22, 1)]), (1, 3, 4, [(19, 1), (20, 1), (21, 1), (24, 1), (51, 1)]), (1, 3, 6, [(19, 1), (24, 1), (51, 1)]), (2, 1, 3, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 1, 8, [(27, 1), (32, 1), (33, 1)]), (2, 1, 9, [(27, 1), (32, 1)]), (2, 3, 1, [(71, 1), (65, 1)]), (2, 3, 4, [(69, 1), (30, 1), (32, 2), (33, 3), (53, 2)]), (2, 3, 6, [(27, 1), (28, 1), (30, 1), (31, 1), (32, 2), (33, 2), (53, 1)]), (3, 1, 3, [(38, 1), (39, 1), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(35, 1), (36, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(35, 1), (36, 1), (40, 1), (41, 1)]), (3, 2, 2, [(38, 1), (40, 1)]), (3, 2, 5, [(35, 1), (40, 1)]), (3, 2, 7, [(35, 1), (38, 1)])])
def m10_diag_heavy_top_vA_pf_13 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 3, 2, 3, 2, 1, 1, 1] [(0, 1, 7, [(48, 1)]), (0, 1, 8, [(48, 1)]), (0, 1, 9, [(48, 1)]), (0, 2, 2, [(48, 1)]), (0, 2, 4, [(48, 1)]), (0, 2, 6, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 3, [(48, 1)]), (0, 3, 5, [(48, 1)]), (1, 2, 2, [(75, 1)]), (1, 2, 4, [(77, 1)]), (1, 2, 6, [(79, 1)]), (1, 3, 1, [(81, 1)]), (1, 3, 3, [(83, 1)]), (1, 3, 5, [(85, 1)]), (2, 1, 7, [(29, 1), (30, 1), (31, 2), (32, 2), (33, 1)]), (2, 1, 8, [(29, 1), (30, 1), (31, 2), (32, 1), (33, 1)]), (2, 1, 9, [(29, 1), (30, 1), (31, 2), (32, 1)]), (2, 3, 1, [(27, 1), (29, 1)]), (2, 3, 3, [(69, 1), (29, 1), (31, 1), (32, 2), (33, 3), (53, 2)]), (2, 3, 5, [(27, 1), (29, 1), (30, 1), (31, 2), (32, 2), (33, 2), (53, 1)]), (3, 1, 7, [(37, 1), (38, 1), (39, 2), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(37, 1), (38, 1), (39, 2), (40, 2), (41, 1), (42, 1)]), (3, 1, 9, [(37, 1), (38, 1), (39, 2), (40, 2), (41, 1)]), (3, 2, 2, [(37, 1), (39, 1)]), (3, 2, 4, [(35, 1), (39, 1)]), (3, 2, 6, [(35, 1), (37, 1)])])
def m10_diag_heavy_top_vA_pf_14 : ConeProof :=
  (ConeProof.split 84 85 m10_diag_heavy_top_vA_pf_12 m10_diag_heavy_top_vA_pf_13)
def m10_diag_heavy_top_vA_pf_15 : ConeProof :=
  (ConeProof.split 82 83 m10_diag_heavy_top_vA_pf_11 m10_diag_heavy_top_vA_pf_14)
def m10_diag_heavy_top_vA_pf_16 : ConeProof :=
  (ConeProof.split 80 81 m10_diag_heavy_top_vA_pf_10 m10_diag_heavy_top_vA_pf_15)
def m10_diag_heavy_top_vA_pf_17 : ConeProof :=
  (ConeProof.split 78 79 m10_diag_heavy_top_vA_pf_9 m10_diag_heavy_top_vA_pf_16)
def m10_diag_heavy_top_vA_pf_18 : ConeProof :=
  (ConeProof.split 76 77 m10_diag_heavy_top_vA_pf_8 m10_diag_heavy_top_vA_pf_17)
def m10_diag_heavy_top_vA_pf_19 : ConeProof :=
  (ConeProof.split 74 75 m10_diag_heavy_top_vA_pf_7 m10_diag_heavy_top_vA_pf_18)
def m10_diag_heavy_top_vA_pf_20 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 1, 1, 3, 3] [(0, 1, 1, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 1, 7, [(48, 1)]), (0, 2, 3, [(48, 1)]), (0, 2, 4, [(48, 1)]), (0, 2, 5, [(48, 1)]), (0, 3, 2, [(48, 1)]), (0, 3, 8, [(48, 1)]), (0, 3, 9, [(48, 1)]), (1, 2, 3, [(17, 2), (18, 2), (19, 2), (20, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 2, 4, [(17, 2), (18, 2), (19, 1), (20, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 2, 5, [(17, 2), (18, 2), (19, 1), (22, 1), (23, 2), (24, 2), (51, 1)]), (1, 3, 2, [(22, 1), (23, 2), (24, 1)]), (1, 3, 8, [(17, 1), (23, 1), (24, 1)]), (1, 3, 9, [(17, 1), (23, 1)]), (2, 1, 1, [(29, 1), (30, 2), (31, 1)]), (2, 1, 6, [(28, 1), (29, 2), (30, 3), (31, 3), (32, 2), (33, 2), (53, 1)]), (2, 1, 7, [(28, 1), (29, 2), (30, 3), (31, 2), (32, 2), (33, 2), (53, 1)]), (2, 3, 2, [(29, 1), (30, 2), (31, 2), (32, 2), (33, 1)]), (2, 3, 8, [(59, 1), (28, 1), (29, 2), (30, 3), (31, 4), (32, 3), (33, 2)]), (2, 3, 9, [(59, 1), (28, 1), (29, 2), (30, 3), (31, 4), (32, 3), (33, 1)]), (3, 1, 1, [(35, 1), (36, 2), (37, 2), (38, 2), (39, 2), (40, 1), (42, 1), (55, 1)]), (3, 1, 6, [(36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (42, 1), (55, 1)]), (3, 1, 7, [(36, 1), (37, 1), (38, 1), (39, 1), (42, 1), (55, 1)]), (3, 2, 3, [(35, 1), (36, 2), (37, 2), (38, 1), (42, 1), (55, 1)]), (3, 2, 4, [(35, 1), (36, 2), (37, 1), (38, 1), (42, 1), (55, 1)]), (3, 2, 5, [(35, 1), (36, 2), (37, 1), (42, 1), (55, 1)])])
def m10_diag_heavy_top_vA_pf_21 : ConeProof :=
  (ConeProof.witness [0, 2, 2, 3, 3, 3, 1, 1, 1, 1] [(0, 1, 6, [(48, 1)]), (0, 1, 7, [(48, 1)]), (0, 1, 8, [(48, 1)]), (0, 1, 9, [(48, 1)]), (0, 2, 1, [(48, 1)]), (0, 2, 2, [(7, 1)]), (0, 3, 3, [(48, 1)]), (0, 3, 4, [(48, 1)]), (0, 3, 5, [(48, 1)]), (1, 2, 1, [(17, 1), (24, 1), (51, 1)]), (1, 2, 2, [(24, 1), (51, 1)]), (1, 3, 3, [(17, 2), (18, 2), (19, 2), (20, 1), (22, 1), (23, 2), (24, 3), (51, 2)]), (1, 3, 4, [(17, 2), (18, 2), (19, 1), (20, 1), (22, 1), (23, 2), (24, 3), (51, 2)]), (1, 3, 5, [(17, 2), (18, 2), (19, 1), (22, 1), (23, 2), (24, 3), (51, 2)]), (2, 1, 6, [(69, 1)]), (2, 1, 7, [(71, 1)]), (2, 1, 8, [(73, 1)]), (2, 1, 9, [(87, 1)]), (2, 3, 3, [(26, 1), (27, 2), (28, 2), (29, 1)]), (2, 3, 4, [(26, 1), (27, 2), (28, 1), (29, 1)]), (2, 3, 5, [(26, 1), (27, 2), (28, 1)]), (3, 1, 6, [(37, 1), (38, 2), (39, 3), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(37, 1), (38, 2), (39, 3), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(37, 1), (38, 2), (39, 3), (40, 2), (41, 1), (42, 1)]), (3, 1, 9, [(37, 1), (38, 2), (39, 3), (40, 2), (41, 1)]), (3, 2, 1, [(35, 1), (38, 1), (39, 2), (40, 2), (41, 2), (42, 2), (55, 1)]), (3, 2, 2, [(38, 1), (39, 2), (40, 2), (41, 2), (42, 2), (55, 1)])])
def m10_diag_heavy_top_vA_pf_22 : ConeProof :=
  (ConeProof.split 86 87 m10_diag_heavy_top_vA_pf_20 m10_diag_heavy_top_vA_pf_21)
def m10_diag_heavy_top_vA_pf_23 : ConeProof :=
  (ConeProof.split 72 73 m10_diag_heavy_top_vA_pf_19 m10_diag_heavy_top_vA_pf_22)
def m10_diag_heavy_top_vA_pf_24 : ConeProof :=
  (ConeProof.split 70 71 m10_diag_heavy_top_vA_pf_6 m10_diag_heavy_top_vA_pf_23)
def m10_diag_heavy_top_vA_pf_25 : ConeProof :=
  (ConeProof.split 68 69 m10_diag_heavy_top_vA_pf_5 m10_diag_heavy_top_vA_pf_24)
def m10_diag_heavy_top_vA_pf_26 : ConeProof :=
  (ConeProof.witness [0, 3, 1, 3, 3, 1, 1, 2, 2, 2] [(0, 1, 2, [(48, 1)]), (0, 1, 5, [(48, 1)]), (0, 1, 6, [(48, 1)]), (0, 2, 7, [(48, 1)]), (0, 2, 8, [(48, 1)]), (0, 2, 9, [(48, 1)]), (0, 3, 1, [(48, 1)]), (0, 3, 3, [(48, 1)]), (0, 3, 4, [(48, 1)]), (1, 2, 7, [(21, 1), (22, 2), (23, 2), (24, 1)]), (1, 2, 8, [(21, 1), (22, 2), (23, 1), (24, 1)]), (1, 2, 9, [(21, 1), (22, 2), (23, 1)]), (1, 3, 1, [(17, 1), (18, 2), (19, 1), (21, 1), (22, 2), (23, 2), (24, 2), (51, 1)]), (1, 3, 3, [(18, 1), (19, 1), (21, 1), (22, 2), (23, 2), (24, 2), (51, 1)]), (1, 3, 4, [(18, 1), (21, 1), (22, 2), (23, 2), (24, 2), (51, 1)]), (2, 1, 2, [(57, 1)]), (2, 1, 5, [(59, 1)]), (2, 1, 6, [(61, 1)]), (2, 3, 1, [(63, 1)]), (2, 3, 3, [(65, 1)]), (2, 3, 4, [(67, 1)]), (3, 1, 2, [(37, 1), (38, 2), (39, 1)]), (3, 1, 5, [(35, 1), (38, 1), (39, 1)]), (3, 1, 6, [(35, 1), (38, 1)]), (3, 2, 7, [(37, 1), (38, 2), (39, 2), (40, 2), (41, 2), (42, 1)]), (3, 2, 8, [(37, 1), (38, 2), (39, 2), (40, 2), (41, 1), (42, 1)]), (3, 2, 9, [(37, 1), (38, 2), (39, 2), (40, 2), (41, 1)])])
def m10_diag_heavy_top_vA_pf_27 : ConeProof :=
  (ConeProof.split 66 67 m10_diag_heavy_top_vA_pf_25 m10_diag_heavy_top_vA_pf_26)
def m10_diag_heavy_top_vA_pf_28 : ConeProof :=
  (ConeProof.split 64 65 m10_diag_heavy_top_vA_pf_4 m10_diag_heavy_top_vA_pf_27)
def m10_diag_heavy_top_vA_pf_29 : ConeProof :=
  (ConeProof.split 62 63 m10_diag_heavy_top_vA_pf_3 m10_diag_heavy_top_vA_pf_28)
def m10_diag_heavy_top_vA_pf_30 : ConeProof :=
  (ConeProof.split 60 61 m10_diag_heavy_top_vA_pf_2 m10_diag_heavy_top_vA_pf_29)
def m10_diag_heavy_top_vA_pf_31 : ConeProof :=
  (ConeProof.split 58 59 m10_diag_heavy_top_vA_pf_1 m10_diag_heavy_top_vA_pf_30)
def m10_diag_heavy_top_vA_pf_32 : ConeProof :=
  (ConeProof.split 56 57 m10_diag_heavy_top_vA_pf_0 m10_diag_heavy_top_vA_pf_31)
def m10_diag_heavy_top_vA_proof : ConeProof :=
  m10_diag_heavy_top_vA_pf_32

def m10_diag_heavy_top_vA_baseP : List Nat := [0]
def m10_diag_heavy_top_vA_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55]

def m10_diag_plateau_vB_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, (-1), (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, (-9)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_plateau_vB_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_plateau_vB_bt_2 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_plateau_vB_bt_0 m10_diag_plateau_vB_bt_1)
def m10_diag_plateau_vB_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [8, 0, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 1, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_plateau_vB_bt_4 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, (-9), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 1, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_plateau_vB_bt_5 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_plateau_vB_bt_3 m10_diag_plateau_vB_bt_4)
def m10_diag_plateau_vB_bt_6 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_plateau_vB_bt_2 m10_diag_plateau_vB_bt_5)
def m10_diag_plateau_vB_rows : BTree (List Int) :=
  m10_diag_plateau_vB_bt_6

def m10_diag_plateau_vB_pf_0 : ConeProof :=
  (ConeProof.farkas [(52, 8)] [(16, 8), (24, 1), (49, 1)])
def m10_diag_plateau_vB_pf_1 : ConeProof :=
  (ConeProof.farkas [(54, 8)] [(24, 1), (49, 1)])
def m10_diag_plateau_vB_pf_2 : ConeProof :=
  (ConeProof.farkas [(56, 1)] [(53, 1), (17, 1)])
def m10_diag_plateau_vB_pf_3 : ConeProof :=
  (ConeProof.farkas [(58, 8)] [(16, 8), (17, 8), (18, 8), (19, 8), (20, 16), (21, 16), (22, 8), (24, 1), (49, 1)])
def m10_diag_plateau_vB_pf_4 : ConeProof :=
  (ConeProof.farkas [(60, 16)] [(59, 7), (16, 16), (17, 16), (18, 16), (20, 2), (21, 2), (22, 9), (24, 9), (49, 2)])
def m10_diag_plateau_vB_pf_5 : ConeProof :=
  (ConeProof.farkas [(62, 8)] [(16, 8), (17, 8), (18, 8), (20, 8), (21, 8), (24, 1), (49, 1)])
def m10_diag_plateau_vB_pf_6 : ConeProof :=
  (ConeProof.farkas [(64, 8)] [(25, 8), (27, 1), (28, 1), (29, 1), (30, 9), (31, 9), (32, 9), (33, 9), (50, 1)])
def m10_diag_plateau_vB_pf_7 : ConeProof :=
  (ConeProof.farkas [(66, 8)] [(27, 1), (28, 1), (29, 1), (30, 9), (31, 9), (32, 9), (33, 9), (50, 1)])
def m10_diag_plateau_vB_pf_8 : ConeProof :=
  (ConeProof.farkas [(68, 8)] [(34, 8), (40, 1), (41, 9), (42, 9), (51, 1)])
def m10_diag_plateau_vB_pf_9 : ConeProof :=
  (ConeProof.farkas [(70, 8)] [(40, 1), (41, 9), (42, 9), (51, 1)])
def m10_diag_plateau_vB_pf_10 : ConeProof :=
  (ConeProof.farkas [(72, 1)] [(69, 1), (35, 1)])
def m10_diag_plateau_vB_pf_11 : ConeProof :=
  (ConeProof.witness [0, 0, 2, 3, 1, 2, 3, 3, 1, 1] [(0, 1, 4, [(7, 1), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 1)]), (0, 1, 8, [(7, 1), (8, 2), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]), (0, 1, 9, [(7, 1), (8, 2), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1), (14, 1)]), (0, 2, 2, [(8, 1), (9, 1), (10, 1), (11, 1)]), (0, 2, 5, [(8, 1)]), (0, 3, 3, [(7, 1), (8, 2), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1)]), (0, 3, 6, [(7, 1), (8, 2), (9, 2), (10, 1), (11, 1), (12, 1), (13, 1)]), (0, 3, 7, [(7, 1), (8, 2), (9, 2), (10, 1), (11, 1), (12, 1)]), (1, 0, 0, [(53, 1)]), (1, 0, 1, [(55, 1)]), (1, 2, 2, [(20, 1)]), (1, 2, 5, [(57, 1)]), (1, 3, 3, [(59, 1)]), (1, 3, 6, [(61, 1)]), (1, 3, 7, [(63, 1)]), (2, 0, 0, [(65, 1)]), (2, 0, 1, [(67, 1)]), (2, 1, 4, [(27, 1), (28, 1), (29, 1), (30, 2), (31, 2), (32, 2), (33, 1)]), (2, 1, 8, [(27, 1), (28, 1), (30, 1), (31, 1), (32, 1), (33, 1)]), (2, 1, 9, [(27, 1), (28, 1), (30, 1), (31, 1), (32, 1)]), (2, 3, 3, [(27, 1), (28, 1), (29, 1), (30, 2), (31, 1)]), (2, 3, 6, [(27, 1), (30, 1), (31, 1)]), (2, 3, 7, [(27, 1), (30, 1)]), (3, 0, 0, [(69, 1)]), (3, 0, 1, [(71, 1)]), (3, 1, 4, [(40, 1), (41, 2), (42, 1)]), (3, 1, 8, [(37, 1), (41, 1), (42, 1)]), (3, 1, 9, [(37, 1), (41, 1)]), (3, 2, 2, [(37, 1), (38, 1)]), (3, 2, 5, [(73, 1)])])
def m10_diag_plateau_vB_pf_12 : ConeProof :=
  (ConeProof.split 72 73 m10_diag_plateau_vB_pf_10 m10_diag_plateau_vB_pf_11)
def m10_diag_plateau_vB_pf_13 : ConeProof :=
  (ConeProof.split 70 71 m10_diag_plateau_vB_pf_9 m10_diag_plateau_vB_pf_12)
def m10_diag_plateau_vB_pf_14 : ConeProof :=
  (ConeProof.split 68 69 m10_diag_plateau_vB_pf_8 m10_diag_plateau_vB_pf_13)
def m10_diag_plateau_vB_pf_15 : ConeProof :=
  (ConeProof.split 66 67 m10_diag_plateau_vB_pf_7 m10_diag_plateau_vB_pf_14)
def m10_diag_plateau_vB_pf_16 : ConeProof :=
  (ConeProof.split 64 65 m10_diag_plateau_vB_pf_6 m10_diag_plateau_vB_pf_15)
def m10_diag_plateau_vB_pf_17 : ConeProof :=
  (ConeProof.split 62 63 m10_diag_plateau_vB_pf_5 m10_diag_plateau_vB_pf_16)
def m10_diag_plateau_vB_pf_18 : ConeProof :=
  (ConeProof.split 60 61 m10_diag_plateau_vB_pf_4 m10_diag_plateau_vB_pf_17)
def m10_diag_plateau_vB_pf_19 : ConeProof :=
  (ConeProof.split 58 59 m10_diag_plateau_vB_pf_3 m10_diag_plateau_vB_pf_18)
def m10_diag_plateau_vB_pf_20 : ConeProof :=
  (ConeProof.split 56 57 m10_diag_plateau_vB_pf_2 m10_diag_plateau_vB_pf_19)
def m10_diag_plateau_vB_pf_21 : ConeProof :=
  (ConeProof.split 54 55 m10_diag_plateau_vB_pf_1 m10_diag_plateau_vB_pf_20)
def m10_diag_plateau_vB_pf_22 : ConeProof :=
  (ConeProof.split 52 53 m10_diag_plateau_vB_pf_0 m10_diag_plateau_vB_pf_21)
def m10_diag_plateau_vB_proof : ConeProof :=
  m10_diag_plateau_vB_pf_22

def m10_diag_plateau_vB_baseP : List Nat := [0]
def m10_diag_plateau_vB_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51]

def m10_champion_3mega_dust_bt_0 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 0, 1, 1]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 1]) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 1, 1, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, (-1), 1, 0, 1, 1, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, (-1), 0]) (BTree.node (some [0, (-1), 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_1 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, (-1), 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 1, 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, (-1), 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 1, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_2 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_0 m10_champion_3mega_dust_bt_1)
def m10_champion_3mega_dust_bt_3 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, 0, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 0, 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, (-1), 1, 0, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, (-1), 1, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_4 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 1, 1]) (BTree.node (some [0, 0, (-1), 0, 1, 1, 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 1, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, (-1), 1, 1, 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_5 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_3 m10_champion_3mega_dust_bt_4)
def m10_champion_3mega_dust_bt_6 : BTree (List Int) :=
  (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_2 m10_champion_3mega_dust_bt_5)
def m10_champion_3mega_dust_bt_7 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1, 1, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 1, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 0, 1, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, (-1), 1, 1, 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), (-1), 0, (-1), 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 1, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 1, 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 0, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 1, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_8 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), 1, 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, (-1), 0, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 0, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_9 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_7 m10_champion_3mega_dust_bt_8)
def m10_champion_3mega_dust_bt_10 : BTree (List Int) :=
  (BTree.node (some [(-1), 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 1, 0, 1]) .empty .empty) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 1, 1, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, 0, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, (-1), 1, 1, 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, (-1), 1, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_11 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 1, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 1, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 0, 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, (-1), 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, 0, 1, 0]) (BTree.node (some [0, (-1), 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, (-1), 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 1, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_12 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_10 m10_champion_3mega_dust_bt_11)
def m10_champion_3mega_dust_bt_13 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_9 m10_champion_3mega_dust_bt_12)
def m10_champion_3mega_dust_bt_14 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_6 m10_champion_3mega_dust_bt_13)
def m10_champion_3mega_dust_bt_15 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1, 0, 1]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, 0, 0, 1]) .empty .empty)) (BTree.node (some [0, 1, 0, (-1), 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 1, 1, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, (-1), 1, 1, 0, 1, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), (-1), 0, (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 1, 1, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_16 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), 0, 1, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 1, 0, (-1), 0, (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, (-1), 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_17 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_15 m10_champion_3mega_dust_bt_16)
def m10_champion_3mega_dust_bt_18 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0]) (BTree.node (some [0, (-1), 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, 1, 1]) .empty .empty) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, (-1), 1, 1, 1, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 1, 0, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, (-1), 1, 1, 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, (-1), 1, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_19 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 0, 1]) (BTree.node (some [0, 0, (-1), 1, 0, 1, 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 1, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, (-1), 1, 1, 1, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 1, (-1), 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_20 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_18 m10_champion_3mega_dust_bt_19)
def m10_champion_3mega_dust_bt_21 : BTree (List Int) :=
  (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_17 m10_champion_3mega_dust_bt_20)
def m10_champion_3mega_dust_bt_22 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 1, (-1), (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, (-1), 1, 1, 1, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, (-1), 1, 1, 1, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 1, 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, (-1), 0, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 0, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_23 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0, 0, 1]) .empty .empty))) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, (-1), 1, 0, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, 0, (-1)]) .empty .empty)) (BTree.node (some [1, 0, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 1, 0, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_24 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_22 m10_champion_3mega_dust_bt_23)
def m10_champion_3mega_dust_bt_25 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 1, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 1, 0, 0, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 1, 0, 0, 1]) .empty .empty) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, (-1), 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_26 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 0, 1, 1, 1, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, 0, (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 1, (-1), 0, (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, (-1), 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), 0, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 0, 1, 1, 1]) .empty .empty))))
def m10_champion_3mega_dust_bt_27 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_25 m10_champion_3mega_dust_bt_26)
def m10_champion_3mega_dust_bt_28 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_24 m10_champion_3mega_dust_bt_27)
def m10_champion_3mega_dust_bt_29 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) m10_champion_3mega_dust_bt_21 m10_champion_3mega_dust_bt_28)
def m10_champion_3mega_dust_bt_30 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_14 m10_champion_3mega_dust_bt_29)
def m10_champion_3mega_dust_bt_31 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1), 0, (-1)]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 0, 0, (-1)]) .empty .empty)) (BTree.node (some [0, (-1), 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, (-1), (-1), 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 1, (-1), (-1), 0, (-1), (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 0, 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 0, 1, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), (-1), (-1), 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_32 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), 0, (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 0, (-1), 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, (-1), 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 1, 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 0, (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_33 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_31 m10_champion_3mega_dust_bt_32)
def m10_champion_3mega_dust_bt_34 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0]) (BTree.node (some [0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, (-1), (-1)]) .empty .empty) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, (-1), 0, (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 1, (-1), (-1), 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 1, (-1), 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_35 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), 0, (-1)]) (BTree.node (some [0, 0, 1, (-1), 0, (-1), (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 1, (-1), (-1), (-1), 0]) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), (-1), 1, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_36 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_34 m10_champion_3mega_dust_bt_35)
def m10_champion_3mega_dust_bt_37 : BTree (List Int) :=
  (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_33 m10_champion_3mega_dust_bt_36)
def m10_champion_3mega_dust_bt_38 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, (-1), 1, 1, 1]) .empty .empty)) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0, 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, (-1), (-1), (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 1, 0, (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), 0, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_39 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, 0, (-1)]) .empty .empty))) (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 1, (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, 0, 1]) .empty .empty)) (BTree.node (some [(-1), 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), (-1), 0, (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_40 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_38 m10_champion_3mega_dust_bt_39)
def m10_champion_3mega_dust_bt_41 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), 0, 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, (-1), 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), (-1), 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 0, 1, 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, (-1), 0, 0, (-1)]) .empty .empty) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), 1, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_42 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, 0, (-1), (-1), (-1), (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 0, 1, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, (-1), (-1), 0]) .empty .empty)) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 0, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, (-1), 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, 1, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), 0, (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_43 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_41 m10_champion_3mega_dust_bt_42)
def m10_champion_3mega_dust_bt_44 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_40 m10_champion_3mega_dust_bt_43)
def m10_champion_3mega_dust_bt_45 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_37 m10_champion_3mega_dust_bt_44)
def m10_champion_3mega_dust_bt_46 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, (-1), 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), (-1), (-1), 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, (-1), 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, (-1), 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), 0, (-1), 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 1, (-1), (-1), (-1), 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 1, 1, 0, 1, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, (-1), 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), 0, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, (-1), 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_47 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, (-1), 0, 1]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 1, 0, (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), (-1), 0, (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), 1, (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), 0, (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_48 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_46 m10_champion_3mega_dust_bt_47)
def m10_champion_3mega_dust_bt_49 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1]) (BTree.node (some [0, 1, 0, (-1), 0, 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, (-1), 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, (-1), 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, (-1), 1, 1, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), (-1), (-1), (-1), (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 0, 0, (-1), (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 1, (-1), (-1), (-1), 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, 1, (-1), 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_50 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), (-1), 0]) (BTree.node (some [0, 0, 1, (-1), (-1), 0, (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 0, (-1), 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 0, 1, 1]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, 0, (-1), 0]) (BTree.node (some [0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, (-1), 1, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_51 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_49 m10_champion_3mega_dust_bt_50)
def m10_champion_3mega_dust_bt_52 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_48 m10_champion_3mega_dust_bt_51)
def m10_champion_3mega_dust_bt_53 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1, 1, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 0, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 0, 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, (-1), 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), 0, (-1), (-1), (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 1, (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, 0, (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 1, (-1), 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_54 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, (-1), (-1)]) (BTree.node (some [0, 0, 1, 0, (-1), (-1), (-1), (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), (-1), (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, (-1), (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 1, (-1), (-1), 0, (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 0, 0, 1]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [1, 0, (-1), 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, (-1), 0, 0]) .empty .empty))))
def m10_champion_3mega_dust_bt_55 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_53 m10_champion_3mega_dust_bt_54)
def m10_champion_3mega_dust_bt_56 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 1, 1, 1, 1, 1]) (BTree.node (some [0, 1, 0, (-1), (-1), 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, (-1), 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), (-1), 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, 0, (-1)]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, (-1), 0, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), (-1), 0, 1, (-1), (-1)]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, (-1), (-1), (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_57 : BTree (List Int) :=
  (BTree.node (some [1, (-1), 0, 0, 0, 0, 0, 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 1, (-1), 0, (-1), (-1), (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, 1, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 1, 1, 1, (-1), 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 1, 0]) (BTree.node (some [0, 1, 0, (-1), (-1), (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), (-1), (-1), (-1), 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, 0, 0, 0, 0, 0, (-1)]) (BTree.node (some [0, (-1), 0, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), (-1), (-1), 0, (-1)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 1, 0, 1, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 0, (-1), (-1), 0, (-1), (-1)]) .empty .empty))))
def m10_champion_3mega_dust_bt_58 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_56 m10_champion_3mega_dust_bt_57)
def m10_champion_3mega_dust_bt_59 : BTree (List Int) :=
  (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_55 m10_champion_3mega_dust_bt_58)
def m10_champion_3mega_dust_bt_60 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) m10_champion_3mega_dust_bt_52 m10_champion_3mega_dust_bt_59)
def m10_champion_3mega_dust_bt_61 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_45 m10_champion_3mega_dust_bt_60)
def m10_champion_3mega_dust_bt_62 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_champion_3mega_dust_bt_30 m10_champion_3mega_dust_bt_61)
def m10_champion_3mega_dust_rows : BTree (List Int) :=
  m10_champion_3mega_dust_bt_62

def m10_champion_3mega_dust_pf_0 : ConeProof :=
  (ConeProof.farkas [(50, 1), (48, 1)] [(19, 1)])
def m10_champion_3mega_dust_pf_1 : ConeProof :=
  (ConeProof.farkas [(49, 1), (48, 1)] [])
def m10_champion_3mega_dust_pf_2 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_3 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_4 : ConeProof :=
  (ConeProof.farkas [(58, 1), (52, 1)] [(17, 1), (44, 1)])
def m10_champion_3mega_dust_pf_5 : ConeProof :=
  (ConeProof.farkas [(72, 1), (66, 1), (64, 1)] [(10, 1)])
def m10_champion_3mega_dust_pf_6 : ConeProof :=
  (ConeProof.farkas [(74, 1), (66, 1), (64, 1)] [])
def m10_champion_3mega_dust_pf_7 : ConeProof :=
  (ConeProof.farkas [(76, 1), (62, 1)] [(12, 1), (13, 2), (14, 2), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_8 : ConeProof :=
  (ConeProof.farkas [(78, 2), (62, 1)] [(77, 1), (12, 1), (14, 2), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_9 : ConeProof :=
  (ConeProof.farkas [(80, 2), (62, 1)] [(77, 1), (12, 1), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_10 : ConeProof :=
  (ConeProof.farkas [(82, 1), (62, 1)] [(12, 1), (13, 1), (14, 1), (43, 1)])
def m10_champion_3mega_dust_pf_11 : ConeProof :=
  (ConeProof.farkas [(53, 1), (52, 1)] [])
def m10_champion_3mega_dust_pf_12 : ConeProof :=
  (ConeProof.farkas [(84, 1), (70, 1)] [(34, 1), (40, 1)])
def m10_champion_3mega_dust_pf_13 : ConeProof :=
  (ConeProof.farkas [(86, 1), (70, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_14 : ConeProof :=
  (ConeProof.farkas [(88, 1), (70, 1)] [(34, 1), (39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_15 : ConeProof :=
  (ConeProof.farkas [(90, 1), (70, 1)] [(34, 1), (39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_16 : ConeProof :=
  (ConeProof.witness [3, 0, 2, 1, 1, 2, 1, 1, 1, 1] [(0, 1, 3, [(73, 1)]), (0, 1, 4, [(75, 1)]), (0, 1, 6, [(77, 1)]), (0, 1, 7, [(79, 1)]), (0, 1, 8, [(81, 1)]), (0, 1, 9, [(83, 1)]), (0, 2, 2, [(8, 1), (9, 1), (10, 1), (11, 1)]), (0, 2, 5, [(8, 1)]), (1, 2, 2, [(20, 1)]), (1, 2, 5, [(52, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1), (34, 1), (35, 1)]), (3, 1, 4, [(46, 1), (34, 1), (35, 1)]), (3, 1, 6, [(85, 1)]), (3, 1, 7, [(87, 1)]), (3, 1, 8, [(89, 1)]), (3, 1, 9, [(91, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (38, 1)]), (3, 2, 5, [(34, 1)])])
def m10_champion_3mega_dust_pf_17 : ConeProof :=
  (ConeProof.split 90 91 m10_champion_3mega_dust_pf_15 m10_champion_3mega_dust_pf_16)
def m10_champion_3mega_dust_pf_18 : ConeProof :=
  (ConeProof.split 88 89 m10_champion_3mega_dust_pf_14 m10_champion_3mega_dust_pf_17)
def m10_champion_3mega_dust_pf_19 : ConeProof :=
  (ConeProof.split 86 87 m10_champion_3mega_dust_pf_13 m10_champion_3mega_dust_pf_18)
def m10_champion_3mega_dust_pf_20 : ConeProof :=
  (ConeProof.split 84 85 m10_champion_3mega_dust_pf_12 m10_champion_3mega_dust_pf_19)
def m10_champion_3mega_dust_pf_21 : ConeProof :=
  (ConeProof.split 53 52 m10_champion_3mega_dust_pf_11 m10_champion_3mega_dust_pf_20)
def m10_champion_3mega_dust_pf_22 : ConeProof :=
  (ConeProof.split 82 83 m10_champion_3mega_dust_pf_10 m10_champion_3mega_dust_pf_21)
def m10_champion_3mega_dust_pf_23 : ConeProof :=
  (ConeProof.split 80 81 m10_champion_3mega_dust_pf_9 m10_champion_3mega_dust_pf_22)
def m10_champion_3mega_dust_pf_24 : ConeProof :=
  (ConeProof.split 78 79 m10_champion_3mega_dust_pf_8 m10_champion_3mega_dust_pf_23)
def m10_champion_3mega_dust_pf_25 : ConeProof :=
  (ConeProof.split 76 77 m10_champion_3mega_dust_pf_7 m10_champion_3mega_dust_pf_24)
def m10_champion_3mega_dust_pf_26 : ConeProof :=
  (ConeProof.split 74 75 m10_champion_3mega_dust_pf_6 m10_champion_3mega_dust_pf_25)
def m10_champion_3mega_dust_pf_27 : ConeProof :=
  (ConeProof.split 72 73 m10_champion_3mega_dust_pf_5 m10_champion_3mega_dust_pf_26)
def m10_champion_3mega_dust_pf_28 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 3, 3] [(0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(71, 1)])])
def m10_champion_3mega_dust_pf_29 : ConeProof :=
  (ConeProof.split 70 71 m10_champion_3mega_dust_pf_27 m10_champion_3mega_dust_pf_28)
def m10_champion_3mega_dust_pf_30 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 1, 2, 2, 2, 2, 2] [(0, 1, 1, [(43, 1)]), (0, 1, 4, [(7, 1)]), (0, 2, 3, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (0, 2, 9, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (1, 2, 9, [(44, 1)]), (2, 1, 1, [(28, 1)]), (2, 1, 4, [(69, 1)]), (3, 1, 1, [(55, 1), (35, 1)]), (3, 1, 4, [(35, 1)]), (3, 2, 3, [(46, 1), (35, 1)]), (3, 2, 5, [(46, 1), (35, 1)]), (3, 2, 6, [(46, 1), (35, 1)]), (3, 2, 7, [(46, 1), (35, 1)]), (3, 2, 8, [(46, 1), (35, 1)]), (3, 2, 9, [(46, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_31 : ConeProof :=
  (ConeProof.split 68 69 m10_champion_3mega_dust_pf_29 m10_champion_3mega_dust_pf_30)
def m10_champion_3mega_dust_pf_32 : ConeProof :=
  (ConeProof.farkas [(92, 1), (64, 1)] [(10, 1)])
def m10_champion_3mega_dust_pf_33 : ConeProof :=
  (ConeProof.farkas [(94, 1), (64, 1)] [])
def m10_champion_3mega_dust_pf_34 : ConeProof :=
  (ConeProof.farkas [(96, 1), (62, 1)] [(67, 1), (43, 1)])
def m10_champion_3mega_dust_pf_35 : ConeProof :=
  (ConeProof.farkas [(98, 1), (62, 1)] [(67, 1), (43, 1)])
def m10_champion_3mega_dust_pf_36 : ConeProof :=
  (ConeProof.farkas [(100, 1), (62, 1)] [(67, 1), (43, 1)])
def m10_champion_3mega_dust_pf_37 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_38 : ConeProof :=
  (ConeProof.farkas [(104, 1)] [(103, 1), (25, 1), (26, 1)])
def m10_champion_3mega_dust_pf_39 : ConeProof :=
  (ConeProof.farkas [(108, 1), (106, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_40 : ConeProof :=
  (ConeProof.farkas [(110, 1), (106, 1)] [(34, 1), (39, 1)])
def m10_champion_3mega_dust_pf_41 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 3, 0, 3] [(0, 2, 2, [(43, 1)]), (0, 2, 6, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 8, [(16, 1), (17, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 8, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(41, 1)]), (3, 0, 8, [(109, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(111, 1)])])
def m10_champion_3mega_dust_pf_42 : ConeProof :=
  (ConeProof.split 110 111 m10_champion_3mega_dust_pf_40 m10_champion_3mega_dust_pf_41)
def m10_champion_3mega_dust_pf_43 : ConeProof :=
  (ConeProof.split 108 109 m10_champion_3mega_dust_pf_39 m10_champion_3mega_dust_pf_42)
def m10_champion_3mega_dust_pf_44 : ConeProof :=
  (ConeProof.farkas [(70, 1), (112, 1)] [(34, 1), (40, 1)])
def m10_champion_3mega_dust_pf_45 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 3, 3] [(0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(71, 1)])])
def m10_champion_3mega_dust_pf_46 : ConeProof :=
  (ConeProof.split 70 71 m10_champion_3mega_dust_pf_44 m10_champion_3mega_dust_pf_45)
def m10_champion_3mega_dust_pf_47 : ConeProof :=
  (ConeProof.farkas [(70, 1), (114, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_48 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 3, 3] [(0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(71, 1)])])
def m10_champion_3mega_dust_pf_49 : ConeProof :=
  (ConeProof.split 70 71 m10_champion_3mega_dust_pf_47 m10_champion_3mega_dust_pf_48)
def m10_champion_3mega_dust_pf_50 : ConeProof :=
  (ConeProof.witness [3, 1, 0, 2, 2, 2, 2, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(67, 1)]), (0, 2, 3, [(93, 1)]), (0, 2, 4, [(95, 1)]), (0, 2, 5, [(97, 1)]), (0, 2, 6, [(99, 1)]), (0, 2, 7, [(101, 1)]), (1, 0, 2, [(23, 1), (44, 1)]), (1, 0, 8, [(16, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (2, 0, 2, [(32, 1)]), (2, 0, 8, [(103, 1)]), (2, 1, 1, [(32, 1), (33, 1)]), (2, 1, 9, [(105, 1)]), (3, 0, 2, [(46, 1), (34, 1), (35, 1), (41, 1)]), (3, 0, 8, [(34, 1)]), (3, 1, 1, [(46, 1), (34, 1), (35, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 3, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(46, 1), (34, 1), (35, 1)]), (3, 2, 5, [(107, 1)]), (3, 2, 6, [(113, 1)]), (3, 2, 7, [(115, 1)])])
def m10_champion_3mega_dust_pf_51 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_49 m10_champion_3mega_dust_pf_50)
def m10_champion_3mega_dust_pf_52 : ConeProof :=
  (ConeProof.split 112 113 m10_champion_3mega_dust_pf_46 m10_champion_3mega_dust_pf_51)
def m10_champion_3mega_dust_pf_53 : ConeProof :=
  (ConeProof.split 106 107 m10_champion_3mega_dust_pf_43 m10_champion_3mega_dust_pf_52)
def m10_champion_3mega_dust_pf_54 : ConeProof :=
  (ConeProof.split 104 105 m10_champion_3mega_dust_pf_38 m10_champion_3mega_dust_pf_53)
def m10_champion_3mega_dust_pf_55 : ConeProof :=
  (ConeProof.split 102 103 m10_champion_3mega_dust_pf_37 m10_champion_3mega_dust_pf_54)
def m10_champion_3mega_dust_pf_56 : ConeProof :=
  (ConeProof.split 100 101 m10_champion_3mega_dust_pf_36 m10_champion_3mega_dust_pf_55)
def m10_champion_3mega_dust_pf_57 : ConeProof :=
  (ConeProof.split 98 99 m10_champion_3mega_dust_pf_35 m10_champion_3mega_dust_pf_56)
def m10_champion_3mega_dust_pf_58 : ConeProof :=
  (ConeProof.split 96 97 m10_champion_3mega_dust_pf_34 m10_champion_3mega_dust_pf_57)
def m10_champion_3mega_dust_pf_59 : ConeProof :=
  (ConeProof.split 94 95 m10_champion_3mega_dust_pf_33 m10_champion_3mega_dust_pf_58)
def m10_champion_3mega_dust_pf_60 : ConeProof :=
  (ConeProof.split 92 93 m10_champion_3mega_dust_pf_32 m10_champion_3mega_dust_pf_59)
def m10_champion_3mega_dust_pf_61 : ConeProof :=
  (ConeProof.split 66 67 m10_champion_3mega_dust_pf_31 m10_champion_3mega_dust_pf_60)
def m10_champion_3mega_dust_pf_62 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_63 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_61 m10_champion_3mega_dust_pf_62)
def m10_champion_3mega_dust_pf_64 : ConeProof :=
  (ConeProof.farkas [(120, 1), (52, 1)] [(21, 1), (22, 1), (23, 1), (24, 1), (44, 1)])
def m10_champion_3mega_dust_pf_65 : ConeProof :=
  (ConeProof.farkas [(122, 1), (52, 1)] [(21, 1), (22, 1), (23, 1), (44, 1)])
def m10_champion_3mega_dust_pf_66 : ConeProof :=
  (ConeProof.farkas [(126, 1), (118, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_67 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 2, 3, 3, 3, 3] [(0, 2, 2, [(11, 1), (43, 1)]), (0, 2, 5, [(63, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(20, 1), (44, 1)]), (1, 2, 5, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(38, 1)]), (3, 2, 5, [(127, 1)])])
def m10_champion_3mega_dust_pf_68 : ConeProof :=
  (ConeProof.split 126 127 m10_champion_3mega_dust_pf_66 m10_champion_3mega_dust_pf_67)
def m10_champion_3mega_dust_pf_69 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_70 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 2] [(0, 2, 2, [(43, 1)]), (0, 2, 8, [(63, 1), (8, 1)]), (0, 2, 9, [(63, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(121, 1)]), (1, 2, 9, [(123, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 2, 2, [(40, 1), (41, 2), (42, 1)]), (3, 2, 8, [(125, 1)]), (3, 2, 9, [(129, 1)])])
def m10_champion_3mega_dust_pf_71 : ConeProof :=
  (ConeProof.split 128 129 m10_champion_3mega_dust_pf_69 m10_champion_3mega_dust_pf_70)
def m10_champion_3mega_dust_pf_72 : ConeProof :=
  (ConeProof.split 124 125 m10_champion_3mega_dust_pf_68 m10_champion_3mega_dust_pf_71)
def m10_champion_3mega_dust_pf_73 : ConeProof :=
  (ConeProof.split 122 123 m10_champion_3mega_dust_pf_65 m10_champion_3mega_dust_pf_72)
def m10_champion_3mega_dust_pf_74 : ConeProof :=
  (ConeProof.split 120 121 m10_champion_3mega_dust_pf_64 m10_champion_3mega_dust_pf_73)
def m10_champion_3mega_dust_pf_75 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_76 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_77 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_78 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_79 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 0, 0] [(1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(119, 1)]), (3, 0, 6, [(131, 1)]), (3, 0, 7, [(133, 1)]), (3, 0, 8, [(135, 1)]), (3, 0, 9, [(137, 1)])])
def m10_champion_3mega_dust_pf_80 : ConeProof :=
  (ConeProof.split 136 137 m10_champion_3mega_dust_pf_78 m10_champion_3mega_dust_pf_79)
def m10_champion_3mega_dust_pf_81 : ConeProof :=
  (ConeProof.split 134 135 m10_champion_3mega_dust_pf_77 m10_champion_3mega_dust_pf_80)
def m10_champion_3mega_dust_pf_82 : ConeProof :=
  (ConeProof.split 132 133 m10_champion_3mega_dust_pf_76 m10_champion_3mega_dust_pf_81)
def m10_champion_3mega_dust_pf_83 : ConeProof :=
  (ConeProof.split 130 131 m10_champion_3mega_dust_pf_75 m10_champion_3mega_dust_pf_82)
def m10_champion_3mega_dust_pf_84 : ConeProof :=
  (ConeProof.split 118 119 m10_champion_3mega_dust_pf_74 m10_champion_3mega_dust_pf_83)
def m10_champion_3mega_dust_pf_85 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_86 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_84 m10_champion_3mega_dust_pf_85)
def m10_champion_3mega_dust_pf_87 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_88 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_89 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_87 m10_champion_3mega_dust_pf_88)
def m10_champion_3mega_dust_pf_90 : ConeProof :=
  (ConeProof.farkas [(144, 1), (56, 1)] [(39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_91 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 3, 3] [(0, 1, 1, [(13, 1), (43, 1)]), (0, 1, 7, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(31, 1), (45, 1)]), (2, 1, 7, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1)]), (3, 1, 7, [(145, 1)])])
def m10_champion_3mega_dust_pf_92 : ConeProof :=
  (ConeProof.split 144 145 m10_champion_3mega_dust_pf_90 m10_champion_3mega_dust_pf_91)
def m10_champion_3mega_dust_pf_93 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_94 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_95 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_96 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_97 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 0, 0] [(1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(119, 1)]), (3, 0, 6, [(131, 1)]), (3, 0, 7, [(133, 1)]), (3, 0, 8, [(135, 1)]), (3, 0, 9, [(137, 1)])])
def m10_champion_3mega_dust_pf_98 : ConeProof :=
  (ConeProof.split 136 137 m10_champion_3mega_dust_pf_96 m10_champion_3mega_dust_pf_97)
def m10_champion_3mega_dust_pf_99 : ConeProof :=
  (ConeProof.split 134 135 m10_champion_3mega_dust_pf_95 m10_champion_3mega_dust_pf_98)
def m10_champion_3mega_dust_pf_100 : ConeProof :=
  (ConeProof.split 132 133 m10_champion_3mega_dust_pf_94 m10_champion_3mega_dust_pf_99)
def m10_champion_3mega_dust_pf_101 : ConeProof :=
  (ConeProof.split 130 131 m10_champion_3mega_dust_pf_93 m10_champion_3mega_dust_pf_100)
def m10_champion_3mega_dust_pf_102 : ConeProof :=
  (ConeProof.split 118 119 m10_champion_3mega_dust_pf_92 m10_champion_3mega_dust_pf_101)
def m10_champion_3mega_dust_pf_103 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 2, 0, 0, 0, 0, 0, 0] [(0, 2, 2, [(141, 1)]), (0, 2, 3, [(143, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 3, [(16, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(55, 1), (34, 1), (35, 1)]), (3, 0, 6, [(55, 1), (34, 1), (35, 1)]), (3, 0, 7, [(55, 1), (34, 1), (35, 1)]), (3, 0, 8, [(55, 1), (34, 1), (35, 1)]), (3, 0, 9, [(55, 1), (34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1)]), (3, 2, 3, [(34, 1)])])
def m10_champion_3mega_dust_pf_104 : ConeProof :=
  (ConeProof.split 142 143 m10_champion_3mega_dust_pf_102 m10_champion_3mega_dust_pf_103)
def m10_champion_3mega_dust_pf_105 : ConeProof :=
  (ConeProof.split 140 141 m10_champion_3mega_dust_pf_89 m10_champion_3mega_dust_pf_104)
def m10_champion_3mega_dust_pf_106 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_107 : ConeProof :=
  (ConeProof.farkas [(120, 1), (52, 1)] [(21, 1), (22, 1), (23, 1), (24, 1), (44, 1)])
def m10_champion_3mega_dust_pf_108 : ConeProof :=
  (ConeProof.farkas [(122, 1), (52, 1)] [(21, 1), (22, 1), (23, 1), (44, 1)])
def m10_champion_3mega_dust_pf_109 : ConeProof :=
  (ConeProof.farkas [(64, 1), (150, 1)] [(10, 1)])
def m10_champion_3mega_dust_pf_110 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_111 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_109 m10_champion_3mega_dust_pf_110)
def m10_champion_3mega_dust_pf_112 : ConeProof :=
  (ConeProof.farkas [(64, 1), (152, 1)] [])
def m10_champion_3mega_dust_pf_113 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_114 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_112 m10_champion_3mega_dust_pf_113)
def m10_champion_3mega_dust_pf_115 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_116 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_117 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_115 m10_champion_3mega_dust_pf_116)
def m10_champion_3mega_dust_pf_118 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_119 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(63, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_120 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_118 m10_champion_3mega_dust_pf_119)
def m10_champion_3mega_dust_pf_121 : ConeProof :=
  (ConeProof.farkas [(53, 1), (52, 1)] [])
def m10_champion_3mega_dust_pf_122 : ConeProof :=
  (ConeProof.farkas [(164, 1), (148, 2)] [(147, 1), (28, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_123 : ConeProof :=
  (ConeProof.farkas [(166, 1), (148, 2)] [(147, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_124 : ConeProof :=
  (ConeProof.farkas [(168, 1), (148, 2)] [(147, 1), (30, 1), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_125 : ConeProof :=
  (ConeProof.farkas [(170, 2), (148, 2)] [(169, 1), (147, 1), (30, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_126 : ConeProof :=
  (ConeProof.farkas [(172, 1), (148, 1)] [(30, 1), (31, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_127 : ConeProof :=
  (ConeProof.farkas [(174, 1), (148, 1)] [(30, 1), (31, 1), (45, 1)])
def m10_champion_3mega_dust_pf_128 : ConeProof :=
  (ConeProof.farkas [(57, 1), (56, 1)] [])
def m10_champion_3mega_dust_pf_129 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 1, 3, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 5, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 5, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(38, 1)]), (3, 1, 5, [(56, 1)])])
def m10_champion_3mega_dust_pf_130 : ConeProof :=
  (ConeProof.split 57 56 m10_champion_3mega_dust_pf_128 m10_champion_3mega_dust_pf_129)
def m10_champion_3mega_dust_pf_131 : ConeProof :=
  (ConeProof.farkas [(178, 1), (124, 1)] [(39, 2), (40, 3), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_132 : ConeProof :=
  (ConeProof.farkas [(180, 3), (124, 1)] [(179, 2), (39, 2), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_133 : ConeProof :=
  (ConeProof.farkas [(182, 3), (124, 1)] [(179, 2), (39, 2), (42, 2)])
def m10_champion_3mega_dust_pf_134 : ConeProof :=
  (ConeProof.farkas [(184, 2), (124, 1)] [(179, 1), (39, 2), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_135 : ConeProof :=
  (ConeProof.witness [0, 2, 3, 1, 1, 3, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (0, 3, 2, [(11, 1), (43, 1)]), (0, 3, 5, [(63, 1), (8, 1)]), (1, 3, 2, [(20, 1)]), (1, 3, 5, [(52, 1)]), (2, 1, 3, [(165, 1)]), (2, 1, 4, [(167, 1)]), (2, 1, 6, [(169, 1)]), (2, 1, 7, [(171, 1)]), (2, 1, 8, [(173, 1)]), (2, 1, 9, [(175, 1)]), (2, 3, 2, [(27, 1), (28, 1), (29, 1)]), (2, 3, 5, [(177, 1)]), (3, 1, 3, [(55, 1), (35, 1)]), (3, 1, 4, [(46, 1), (35, 1)]), (3, 1, 6, [(179, 1)]), (3, 1, 7, [(181, 1)]), (3, 1, 8, [(183, 1)]), (3, 1, 9, [(185, 1)])])
def m10_champion_3mega_dust_pf_136 : ConeProof :=
  (ConeProof.split 184 185 m10_champion_3mega_dust_pf_134 m10_champion_3mega_dust_pf_135)
def m10_champion_3mega_dust_pf_137 : ConeProof :=
  (ConeProof.split 182 183 m10_champion_3mega_dust_pf_133 m10_champion_3mega_dust_pf_136)
def m10_champion_3mega_dust_pf_138 : ConeProof :=
  (ConeProof.split 180 181 m10_champion_3mega_dust_pf_132 m10_champion_3mega_dust_pf_137)
def m10_champion_3mega_dust_pf_139 : ConeProof :=
  (ConeProof.split 178 179 m10_champion_3mega_dust_pf_131 m10_champion_3mega_dust_pf_138)
def m10_champion_3mega_dust_pf_140 : ConeProof :=
  (ConeProof.split 176 177 m10_champion_3mega_dust_pf_130 m10_champion_3mega_dust_pf_139)
def m10_champion_3mega_dust_pf_141 : ConeProof :=
  (ConeProof.split 174 175 m10_champion_3mega_dust_pf_127 m10_champion_3mega_dust_pf_140)
def m10_champion_3mega_dust_pf_142 : ConeProof :=
  (ConeProof.split 172 173 m10_champion_3mega_dust_pf_126 m10_champion_3mega_dust_pf_141)
def m10_champion_3mega_dust_pf_143 : ConeProof :=
  (ConeProof.split 170 171 m10_champion_3mega_dust_pf_125 m10_champion_3mega_dust_pf_142)
def m10_champion_3mega_dust_pf_144 : ConeProof :=
  (ConeProof.split 168 169 m10_champion_3mega_dust_pf_124 m10_champion_3mega_dust_pf_143)
def m10_champion_3mega_dust_pf_145 : ConeProof :=
  (ConeProof.split 166 167 m10_champion_3mega_dust_pf_123 m10_champion_3mega_dust_pf_144)
def m10_champion_3mega_dust_pf_146 : ConeProof :=
  (ConeProof.split 164 165 m10_champion_3mega_dust_pf_122 m10_champion_3mega_dust_pf_145)
def m10_champion_3mega_dust_pf_147 : ConeProof :=
  (ConeProof.split 53 52 m10_champion_3mega_dust_pf_121 m10_champion_3mega_dust_pf_146)
def m10_champion_3mega_dust_pf_148 : ConeProof :=
  (ConeProof.farkas [(186, 1), (124, 1)] [(34, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_149 : ConeProof :=
  (ConeProof.farkas [(188, 2), (124, 1)] [(187, 1), (34, 1), (39, 1), (42, 1)])
def m10_champion_3mega_dust_pf_150 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_151 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_152 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_150 m10_champion_3mega_dust_pf_151)
def m10_champion_3mega_dust_pf_153 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 1, 0, 0, 0, 0, 0] [(0, 1, 1, [(10, 1)]), (0, 1, 4, [(193, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(28, 1), (45, 1)]), (2, 1, 4, [(147, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 1, 1, [(187, 1), (37, 1)]), (3, 1, 4, [(34, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_154 : ConeProof :=
  (ConeProof.split 192 193 m10_champion_3mega_dust_pf_152 m10_champion_3mega_dust_pf_153)
def m10_champion_3mega_dust_pf_155 : ConeProof :=
  (ConeProof.farkas [(53, 1), (52, 1)] [])
def m10_champion_3mega_dust_pf_156 : ConeProof :=
  (ConeProof.farkas [(164, 1), (148, 2)] [(147, 1), (28, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_157 : ConeProof :=
  (ConeProof.farkas [(166, 1), (148, 2)] [(147, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_158 : ConeProof :=
  (ConeProof.farkas [(168, 1), (148, 2)] [(147, 1), (30, 1), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_159 : ConeProof :=
  (ConeProof.farkas [(170, 2), (148, 2)] [(169, 1), (147, 1), (30, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_160 : ConeProof :=
  (ConeProof.farkas [(172, 1), (148, 1)] [(30, 1), (31, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_161 : ConeProof :=
  (ConeProof.farkas [(174, 1), (148, 1)] [(30, 1), (31, 1), (45, 1)])
def m10_champion_3mega_dust_pf_162 : ConeProof :=
  (ConeProof.farkas [(158, 1), (194, 1), (56, 1)] [(191, 1), (39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_163 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(117, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(169, 1), (147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_164 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_162 m10_champion_3mega_dust_pf_163)
def m10_champion_3mega_dust_pf_165 : ConeProof :=
  (ConeProof.farkas [(178, 1), (194, 2), (124, 1)] [(191, 2), (39, 2), (40, 3), (41, 1)])
def m10_champion_3mega_dust_pf_166 : ConeProof :=
  (ConeProof.farkas [(180, 3), (194, 2), (124, 1)] [(179, 2), (191, 2), (39, 2), (41, 1)])
def m10_champion_3mega_dust_pf_167 : ConeProof :=
  (ConeProof.farkas [(182, 3), (124, 1)] [(179, 2), (39, 2), (42, 2)])
def m10_champion_3mega_dust_pf_168 : ConeProof :=
  (ConeProof.farkas [(184, 2), (124, 1)] [(179, 1), (39, 2), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_169 : ConeProof :=
  (ConeProof.witness [0, 2, 3, 1, 1, 3, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (0, 3, 2, [(43, 1)]), (0, 3, 5, [(63, 1), (8, 1)]), (1, 3, 2, [(20, 1)]), (1, 3, 5, [(52, 1)]), (2, 1, 3, [(165, 1)]), (2, 1, 4, [(167, 1)]), (2, 1, 6, [(169, 1)]), (2, 1, 7, [(171, 1)]), (2, 1, 8, [(173, 1)]), (2, 1, 9, [(175, 1)]), (2, 3, 2, [(27, 1), (28, 1), (29, 1)]), (2, 3, 5, [(177, 1)]), (3, 1, 3, [(55, 1), (35, 1)]), (3, 1, 4, [(46, 1), (35, 1)]), (3, 1, 6, [(179, 1)]), (3, 1, 7, [(181, 1)]), (3, 1, 8, [(183, 1)]), (3, 1, 9, [(185, 1)])])
def m10_champion_3mega_dust_pf_170 : ConeProof :=
  (ConeProof.split 184 185 m10_champion_3mega_dust_pf_168 m10_champion_3mega_dust_pf_169)
def m10_champion_3mega_dust_pf_171 : ConeProof :=
  (ConeProof.split 182 183 m10_champion_3mega_dust_pf_167 m10_champion_3mega_dust_pf_170)
def m10_champion_3mega_dust_pf_172 : ConeProof :=
  (ConeProof.split 180 181 m10_champion_3mega_dust_pf_166 m10_champion_3mega_dust_pf_171)
def m10_champion_3mega_dust_pf_173 : ConeProof :=
  (ConeProof.split 178 179 m10_champion_3mega_dust_pf_165 m10_champion_3mega_dust_pf_172)
def m10_champion_3mega_dust_pf_174 : ConeProof :=
  (ConeProof.split 176 177 m10_champion_3mega_dust_pf_164 m10_champion_3mega_dust_pf_173)
def m10_champion_3mega_dust_pf_175 : ConeProof :=
  (ConeProof.split 174 175 m10_champion_3mega_dust_pf_161 m10_champion_3mega_dust_pf_174)
def m10_champion_3mega_dust_pf_176 : ConeProof :=
  (ConeProof.split 172 173 m10_champion_3mega_dust_pf_160 m10_champion_3mega_dust_pf_175)
def m10_champion_3mega_dust_pf_177 : ConeProof :=
  (ConeProof.split 170 171 m10_champion_3mega_dust_pf_159 m10_champion_3mega_dust_pf_176)
def m10_champion_3mega_dust_pf_178 : ConeProof :=
  (ConeProof.split 168 169 m10_champion_3mega_dust_pf_158 m10_champion_3mega_dust_pf_177)
def m10_champion_3mega_dust_pf_179 : ConeProof :=
  (ConeProof.split 166 167 m10_champion_3mega_dust_pf_157 m10_champion_3mega_dust_pf_178)
def m10_champion_3mega_dust_pf_180 : ConeProof :=
  (ConeProof.split 164 165 m10_champion_3mega_dust_pf_156 m10_champion_3mega_dust_pf_179)
def m10_champion_3mega_dust_pf_181 : ConeProof :=
  (ConeProof.split 53 52 m10_champion_3mega_dust_pf_155 m10_champion_3mega_dust_pf_180)
def m10_champion_3mega_dust_pf_182 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 1, 0, 2, 0, 2] [(0, 1, 1, [(11, 1)]), (0, 1, 5, [(157, 1)]), (0, 2, 2, [(13, 1), (15, 1)]), (0, 2, 7, [(161, 1)]), (0, 2, 9, [(163, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(121, 1)]), (1, 2, 9, [(16, 1), (21, 1), (22, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 5, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(187, 1)]), (3, 0, 8, [(189, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1), (38, 1)]), (3, 1, 5, [(34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (40, 1), (42, 1)]), (3, 2, 7, [(191, 1)]), (3, 2, 9, [(195, 1)])])
def m10_champion_3mega_dust_pf_183 : ConeProof :=
  (ConeProof.split 194 195 m10_champion_3mega_dust_pf_181 m10_champion_3mega_dust_pf_182)
def m10_champion_3mega_dust_pf_184 : ConeProof :=
  (ConeProof.split 190 191 m10_champion_3mega_dust_pf_154 m10_champion_3mega_dust_pf_183)
def m10_champion_3mega_dust_pf_185 : ConeProof :=
  (ConeProof.split 188 189 m10_champion_3mega_dust_pf_149 m10_champion_3mega_dust_pf_184)
def m10_champion_3mega_dust_pf_186 : ConeProof :=
  (ConeProof.split 186 187 m10_champion_3mega_dust_pf_148 m10_champion_3mega_dust_pf_185)
def m10_champion_3mega_dust_pf_187 : ConeProof :=
  (ConeProof.split 162 163 m10_champion_3mega_dust_pf_147 m10_champion_3mega_dust_pf_186)
def m10_champion_3mega_dust_pf_188 : ConeProof :=
  (ConeProof.split 160 161 m10_champion_3mega_dust_pf_120 m10_champion_3mega_dust_pf_187)
def m10_champion_3mega_dust_pf_189 : ConeProof :=
  (ConeProof.split 156 157 m10_champion_3mega_dust_pf_117 m10_champion_3mega_dust_pf_188)
def m10_champion_3mega_dust_pf_190 : ConeProof :=
  (ConeProof.farkas [(53, 1), (52, 1)] [])
def m10_champion_3mega_dust_pf_191 : ConeProof :=
  (ConeProof.farkas [(164, 1), (148, 2)] [(147, 1), (28, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_192 : ConeProof :=
  (ConeProof.farkas [(166, 1), (148, 2)] [(147, 1), (29, 1), (30, 2), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_193 : ConeProof :=
  (ConeProof.farkas [(168, 1), (148, 2)] [(147, 1), (30, 1), (31, 2), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_194 : ConeProof :=
  (ConeProof.farkas [(170, 2), (148, 2)] [(169, 1), (147, 1), (30, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_195 : ConeProof :=
  (ConeProof.farkas [(172, 1), (148, 1)] [(30, 1), (31, 1), (33, 1), (45, 1)])
def m10_champion_3mega_dust_pf_196 : ConeProof :=
  (ConeProof.farkas [(174, 1), (148, 1)] [(30, 1), (31, 1), (45, 1)])
def m10_champion_3mega_dust_pf_197 : ConeProof :=
  (ConeProof.farkas [(198, 1), (56, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_198 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1)]), (3, 1, 6, [(199, 1)])])
def m10_champion_3mega_dust_pf_199 : ConeProof :=
  (ConeProof.split 198 199 m10_champion_3mega_dust_pf_197 m10_champion_3mega_dust_pf_198)
def m10_champion_3mega_dust_pf_200 : ConeProof :=
  (ConeProof.farkas [(178, 1), (124, 1)] [(39, 2), (40, 3), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_201 : ConeProof :=
  (ConeProof.farkas [(180, 3), (124, 1)] [(179, 2), (39, 2), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_202 : ConeProof :=
  (ConeProof.farkas [(182, 3), (124, 1)] [(179, 2), (39, 2), (42, 2)])
def m10_champion_3mega_dust_pf_203 : ConeProof :=
  (ConeProof.farkas [(184, 2), (124, 1)] [(179, 1), (39, 2), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_204 : ConeProof :=
  (ConeProof.witness [0, 2, 3, 1, 1, 3, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (0, 3, 2, [(11, 1), (43, 1)]), (0, 3, 5, [(63, 1), (8, 1)]), (1, 3, 2, [(20, 1)]), (1, 3, 5, [(52, 1)]), (2, 1, 3, [(165, 1)]), (2, 1, 4, [(167, 1)]), (2, 1, 6, [(169, 1)]), (2, 1, 7, [(171, 1)]), (2, 1, 8, [(173, 1)]), (2, 1, 9, [(175, 1)]), (2, 3, 2, [(27, 1), (28, 1), (29, 1)]), (2, 3, 5, [(177, 1)]), (3, 1, 3, [(55, 1), (35, 1)]), (3, 1, 4, [(46, 1), (35, 1)]), (3, 1, 6, [(179, 1)]), (3, 1, 7, [(181, 1)]), (3, 1, 8, [(183, 1)]), (3, 1, 9, [(185, 1)])])
def m10_champion_3mega_dust_pf_205 : ConeProof :=
  (ConeProof.split 184 185 m10_champion_3mega_dust_pf_203 m10_champion_3mega_dust_pf_204)
def m10_champion_3mega_dust_pf_206 : ConeProof :=
  (ConeProof.split 182 183 m10_champion_3mega_dust_pf_202 m10_champion_3mega_dust_pf_205)
def m10_champion_3mega_dust_pf_207 : ConeProof :=
  (ConeProof.split 180 181 m10_champion_3mega_dust_pf_201 m10_champion_3mega_dust_pf_206)
def m10_champion_3mega_dust_pf_208 : ConeProof :=
  (ConeProof.split 178 179 m10_champion_3mega_dust_pf_200 m10_champion_3mega_dust_pf_207)
def m10_champion_3mega_dust_pf_209 : ConeProof :=
  (ConeProof.split 176 177 m10_champion_3mega_dust_pf_199 m10_champion_3mega_dust_pf_208)
def m10_champion_3mega_dust_pf_210 : ConeProof :=
  (ConeProof.split 174 175 m10_champion_3mega_dust_pf_196 m10_champion_3mega_dust_pf_209)
def m10_champion_3mega_dust_pf_211 : ConeProof :=
  (ConeProof.split 172 173 m10_champion_3mega_dust_pf_195 m10_champion_3mega_dust_pf_210)
def m10_champion_3mega_dust_pf_212 : ConeProof :=
  (ConeProof.split 170 171 m10_champion_3mega_dust_pf_194 m10_champion_3mega_dust_pf_211)
def m10_champion_3mega_dust_pf_213 : ConeProof :=
  (ConeProof.split 168 169 m10_champion_3mega_dust_pf_193 m10_champion_3mega_dust_pf_212)
def m10_champion_3mega_dust_pf_214 : ConeProof :=
  (ConeProof.split 166 167 m10_champion_3mega_dust_pf_192 m10_champion_3mega_dust_pf_213)
def m10_champion_3mega_dust_pf_215 : ConeProof :=
  (ConeProof.split 164 165 m10_champion_3mega_dust_pf_191 m10_champion_3mega_dust_pf_214)
def m10_champion_3mega_dust_pf_216 : ConeProof :=
  (ConeProof.split 53 52 m10_champion_3mega_dust_pf_190 m10_champion_3mega_dust_pf_215)
def m10_champion_3mega_dust_pf_217 : ConeProof :=
  (ConeProof.farkas [(202, 1), (200, 1)] [])
def m10_champion_3mega_dust_pf_218 : ConeProof :=
  (ConeProof.farkas [(204, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_219 : ConeProof :=
  (ConeProof.farkas [(206, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_220 : ConeProof :=
  (ConeProof.farkas [(208, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_221 : ConeProof :=
  (ConeProof.farkas [(210, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_222 : ConeProof :=
  (ConeProof.farkas [(212, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_223 : ConeProof :=
  (ConeProof.farkas [(214, 1), (60, 1)] [(45, 1)])
def m10_champion_3mega_dust_pf_224 : ConeProof :=
  (ConeProof.farkas [(57, 1), (56, 1)] [])
def m10_champion_3mega_dust_pf_225 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 1, 3, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 5, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 5, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(38, 1)]), (3, 1, 5, [(56, 1)])])
def m10_champion_3mega_dust_pf_226 : ConeProof :=
  (ConeProof.split 57 56 m10_champion_3mega_dust_pf_224 m10_champion_3mega_dust_pf_225)
def m10_champion_3mega_dust_pf_227 : ConeProof :=
  (ConeProof.farkas [(192, 1), (74, 1)] [])
def m10_champion_3mega_dust_pf_228 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 1, 0, 0, 0, 0, 0] [(0, 1, 1, [(10, 1)]), (0, 1, 4, [(193, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(28, 1), (45, 1)]), (2, 1, 4, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1)]), (3, 1, 4, [(34, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_229 : ConeProof :=
  (ConeProof.split 192 193 m10_champion_3mega_dust_pf_227 m10_champion_3mega_dust_pf_228)
def m10_champion_3mega_dust_pf_230 : ConeProof :=
  (ConeProof.farkas [(217, 1), (76, 1), (200, 2)] [(197, 1), (155, 1), (14, 1), (15, 1)])
def m10_champion_3mega_dust_pf_231 : ConeProof :=
  (ConeProof.farkas [(219, 1), (200, 1)] [])
def m10_champion_3mega_dust_pf_232 : ConeProof :=
  (ConeProof.farkas [(221, 1), (124, 1)] [(34, 1), (39, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_233 : ConeProof :=
  (ConeProof.farkas [(223, 1), (124, 1)] [(34, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_234 : ConeProof :=
  (ConeProof.farkas [(114, 1), (124, 1)] [(34, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_235 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(218, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(220, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(123, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(147, 1), (33, 1)]), (2, 1, 9, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(222, 1)]), (3, 0, 6, [(224, 1)]), (3, 0, 8, [(115, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_236 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_234 m10_champion_3mega_dust_pf_235)
def m10_champion_3mega_dust_pf_237 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_233 m10_champion_3mega_dust_pf_236)
def m10_champion_3mega_dust_pf_238 : ConeProof :=
  (ConeProof.split 221 222 m10_champion_3mega_dust_pf_232 m10_champion_3mega_dust_pf_237)
def m10_champion_3mega_dust_pf_239 : ConeProof :=
  (ConeProof.split 219 220 m10_champion_3mega_dust_pf_231 m10_champion_3mega_dust_pf_238)
def m10_champion_3mega_dust_pf_240 : ConeProof :=
  (ConeProof.split 217 218 m10_champion_3mega_dust_pf_230 m10_champion_3mega_dust_pf_239)
def m10_champion_3mega_dust_pf_241 : ConeProof :=
  (ConeProof.farkas [(217, 1), (78, 1), (200, 1)] [(155, 1), (14, 1), (15, 1)])
def m10_champion_3mega_dust_pf_242 : ConeProof :=
  (ConeProof.farkas [(219, 1), (200, 1)] [])
def m10_champion_3mega_dust_pf_243 : ConeProof :=
  (ConeProof.farkas [(221, 1), (124, 1)] [(34, 1), (39, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_244 : ConeProof :=
  (ConeProof.farkas [(223, 1), (124, 1)] [(34, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_245 : ConeProof :=
  (ConeProof.farkas [(114, 1), (124, 1)] [(34, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_246 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(218, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(220, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(123, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(222, 1)]), (3, 0, 6, [(224, 1)]), (3, 0, 8, [(115, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_247 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_245 m10_champion_3mega_dust_pf_246)
def m10_champion_3mega_dust_pf_248 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_244 m10_champion_3mega_dust_pf_247)
def m10_champion_3mega_dust_pf_249 : ConeProof :=
  (ConeProof.split 221 222 m10_champion_3mega_dust_pf_243 m10_champion_3mega_dust_pf_248)
def m10_champion_3mega_dust_pf_250 : ConeProof :=
  (ConeProof.split 219 220 m10_champion_3mega_dust_pf_242 m10_champion_3mega_dust_pf_249)
def m10_champion_3mega_dust_pf_251 : ConeProof :=
  (ConeProof.split 217 218 m10_champion_3mega_dust_pf_241 m10_champion_3mega_dust_pf_250)
def m10_champion_3mega_dust_pf_252 : ConeProof :=
  (ConeProof.farkas [(217, 1), (80, 1), (200, 1)] [(155, 1), (15, 1)])
def m10_champion_3mega_dust_pf_253 : ConeProof :=
  (ConeProof.farkas [(219, 1), (200, 1)] [])
def m10_champion_3mega_dust_pf_254 : ConeProof :=
  (ConeProof.farkas [(221, 1), (124, 1)] [(34, 1), (39, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_255 : ConeProof :=
  (ConeProof.farkas [(223, 1), (124, 1)] [(34, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_256 : ConeProof :=
  (ConeProof.farkas [(114, 1), (124, 1)] [(34, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_257 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(218, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(220, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(222, 1)]), (3, 0, 6, [(224, 1)]), (3, 0, 8, [(115, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (39, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_258 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_256 m10_champion_3mega_dust_pf_257)
def m10_champion_3mega_dust_pf_259 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_255 m10_champion_3mega_dust_pf_258)
def m10_champion_3mega_dust_pf_260 : ConeProof :=
  (ConeProof.split 221 222 m10_champion_3mega_dust_pf_254 m10_champion_3mega_dust_pf_259)
def m10_champion_3mega_dust_pf_261 : ConeProof :=
  (ConeProof.split 219 220 m10_champion_3mega_dust_pf_253 m10_champion_3mega_dust_pf_260)
def m10_champion_3mega_dust_pf_262 : ConeProof :=
  (ConeProof.split 217 218 m10_champion_3mega_dust_pf_252 m10_champion_3mega_dust_pf_261)
def m10_champion_3mega_dust_pf_263 : ConeProof :=
  (ConeProof.farkas [(217, 1), (82, 1), (200, 1)] [(155, 1)])
def m10_champion_3mega_dust_pf_264 : ConeProof :=
  (ConeProof.farkas [(219, 1), (200, 1)] [])
def m10_champion_3mega_dust_pf_265 : ConeProof :=
  (ConeProof.farkas [(221, 1), (124, 1)] [(34, 1), (39, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_266 : ConeProof :=
  (ConeProof.farkas [(223, 1), (124, 1)] [(34, 1), (40, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_267 : ConeProof :=
  (ConeProof.farkas [(114, 1), (124, 1)] [(34, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_268 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(218, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(220, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(123, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(147, 1), (33, 1)]), (2, 1, 9, [(147, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 4, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(222, 1)]), (3, 0, 6, [(224, 1)]), (3, 0, 8, [(115, 1)]), (3, 1, 1, [(55, 1), (34, 1), (35, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (39, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_269 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_267 m10_champion_3mega_dust_pf_268)
def m10_champion_3mega_dust_pf_270 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_266 m10_champion_3mega_dust_pf_269)
def m10_champion_3mega_dust_pf_271 : ConeProof :=
  (ConeProof.split 221 222 m10_champion_3mega_dust_pf_265 m10_champion_3mega_dust_pf_270)
def m10_champion_3mega_dust_pf_272 : ConeProof :=
  (ConeProof.split 219 220 m10_champion_3mega_dust_pf_264 m10_champion_3mega_dust_pf_271)
def m10_champion_3mega_dust_pf_273 : ConeProof :=
  (ConeProof.split 217 218 m10_champion_3mega_dust_pf_263 m10_champion_3mega_dust_pf_272)
def m10_champion_3mega_dust_pf_274 : ConeProof :=
  (ConeProof.farkas [(144, 1), (56, 1)] [(39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_275 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 3, 3] [(0, 1, 1, [(75, 1), (117, 1)]), (0, 1, 7, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1)]), (3, 1, 7, [(145, 1)])])
def m10_champion_3mega_dust_pf_276 : ConeProof :=
  (ConeProof.split 144 145 m10_champion_3mega_dust_pf_274 m10_champion_3mega_dust_pf_275)
def m10_champion_3mega_dust_pf_277 : ConeProof :=
  (ConeProof.farkas [(226, 1), (52, 1)] [(17, 1)])
def m10_champion_3mega_dust_pf_278 : ConeProof :=
  (ConeProof.farkas [(228, 1), (124, 1)] [(34, 1), (39, 2), (40, 3), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_279 : ConeProof :=
  (ConeProof.farkas [(230, 3), (124, 1)] [(229, 2), (34, 1), (39, 2), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_280 : ConeProof :=
  (ConeProof.farkas [(232, 3), (124, 1)] [(229, 2), (34, 1), (39, 2), (42, 2)])
def m10_champion_3mega_dust_pf_281 : ConeProof :=
  (ConeProof.farkas [(234, 2), (124, 1)] [(229, 1), (34, 1), (39, 2), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_282 : ConeProof :=
  (ConeProof.witness [3, 0, 2, 1, 1, 3, 1, 1, 1, 1] [(0, 1, 3, [(73, 1)]), (0, 1, 4, [(75, 1)]), (0, 1, 6, [(77, 1)]), (0, 1, 7, [(79, 1)]), (0, 1, 8, [(81, 1)]), (0, 1, 9, [(83, 1)]), (0, 3, 0, [(197, 1), (8, 1), (10, 1), (11, 1), (14, 1), (15, 1)]), (0, 3, 5, [(225, 1)]), (1, 3, 0, [(20, 1)]), (1, 3, 5, [(227, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (2, 3, 0, [(45, 1)]), (2, 3, 5, [(25, 1)]), (3, 1, 3, [(55, 1), (34, 1), (35, 1)]), (3, 1, 4, [(46, 1), (34, 1), (35, 1)]), (3, 1, 6, [(229, 1)]), (3, 1, 7, [(231, 1)]), (3, 1, 8, [(233, 1)]), (3, 1, 9, [(235, 1)])])
def m10_champion_3mega_dust_pf_283 : ConeProof :=
  (ConeProof.split 234 235 m10_champion_3mega_dust_pf_281 m10_champion_3mega_dust_pf_282)
def m10_champion_3mega_dust_pf_284 : ConeProof :=
  (ConeProof.split 232 233 m10_champion_3mega_dust_pf_280 m10_champion_3mega_dust_pf_283)
def m10_champion_3mega_dust_pf_285 : ConeProof :=
  (ConeProof.split 230 231 m10_champion_3mega_dust_pf_279 m10_champion_3mega_dust_pf_284)
def m10_champion_3mega_dust_pf_286 : ConeProof :=
  (ConeProof.split 228 229 m10_champion_3mega_dust_pf_278 m10_champion_3mega_dust_pf_285)
def m10_champion_3mega_dust_pf_287 : ConeProof :=
  (ConeProof.split 226 227 m10_champion_3mega_dust_pf_277 m10_champion_3mega_dust_pf_286)
def m10_champion_3mega_dust_pf_288 : ConeProof :=
  (ConeProof.split 7 225 m10_champion_3mega_dust_pf_276 m10_champion_3mega_dust_pf_287)
def m10_champion_3mega_dust_pf_289 : ConeProof :=
  (ConeProof.split 82 83 m10_champion_3mega_dust_pf_273 m10_champion_3mega_dust_pf_288)
def m10_champion_3mega_dust_pf_290 : ConeProof :=
  (ConeProof.split 80 81 m10_champion_3mega_dust_pf_262 m10_champion_3mega_dust_pf_289)
def m10_champion_3mega_dust_pf_291 : ConeProof :=
  (ConeProof.split 78 79 m10_champion_3mega_dust_pf_251 m10_champion_3mega_dust_pf_290)
def m10_champion_3mega_dust_pf_292 : ConeProof :=
  (ConeProof.split 76 77 m10_champion_3mega_dust_pf_240 m10_champion_3mega_dust_pf_291)
def m10_champion_3mega_dust_pf_293 : ConeProof :=
  (ConeProof.split 74 75 m10_champion_3mega_dust_pf_229 m10_champion_3mega_dust_pf_292)
def m10_champion_3mega_dust_pf_294 : ConeProof :=
  (ConeProof.split 72 73 m10_champion_3mega_dust_pf_226 m10_champion_3mega_dust_pf_293)
def m10_champion_3mega_dust_pf_295 : ConeProof :=
  (ConeProof.farkas [(236, 1), (124, 1)] [(39, 1), (40, 1), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_296 : ConeProof :=
  (ConeProof.farkas [(238, 1), (124, 1)] [(40, 1), (41, 3), (42, 2)])
def m10_champion_3mega_dust_pf_297 : ConeProof :=
  (ConeProof.farkas [(240, 1), (124, 1)] [(41, 2), (42, 2)])
def m10_champion_3mega_dust_pf_298 : ConeProof :=
  (ConeProof.farkas [(242, 2), (124, 1)] [(241, 1), (41, 2)])
def m10_champion_3mega_dust_pf_299 : ConeProof :=
  (ConeProof.witness [2, 1, 3, 0, 0, 0, 0, 3, 0, 0] [(0, 3, 2, [(13, 1)]), (0, 3, 7, [(203, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 3, 2, [(44, 1)]), (1, 3, 7, [(16, 1)]), (2, 0, 3, [(205, 1)]), (2, 0, 4, [(207, 1)]), (2, 0, 5, [(209, 1)]), (2, 0, 6, [(211, 1)]), (2, 0, 8, [(213, 1)]), (2, 0, 9, [(215, 1)]), (2, 3, 2, [(26, 1), (27, 1), (28, 1), (29, 1), (30, 1), (31, 1)]), (2, 3, 7, [(216, 1)]), (3, 0, 3, [(55, 1), (35, 1)]), (3, 0, 4, [(46, 1), (35, 1)]), (3, 0, 5, [(237, 1)]), (3, 0, 6, [(239, 1)]), (3, 0, 8, [(241, 1)]), (3, 0, 9, [(243, 1)])])
def m10_champion_3mega_dust_pf_300 : ConeProof :=
  (ConeProof.split 242 243 m10_champion_3mega_dust_pf_298 m10_champion_3mega_dust_pf_299)
def m10_champion_3mega_dust_pf_301 : ConeProof :=
  (ConeProof.split 240 241 m10_champion_3mega_dust_pf_297 m10_champion_3mega_dust_pf_300)
def m10_champion_3mega_dust_pf_302 : ConeProof :=
  (ConeProof.split 238 239 m10_champion_3mega_dust_pf_296 m10_champion_3mega_dust_pf_301)
def m10_champion_3mega_dust_pf_303 : ConeProof :=
  (ConeProof.split 236 237 m10_champion_3mega_dust_pf_295 m10_champion_3mega_dust_pf_302)
def m10_champion_3mega_dust_pf_304 : ConeProof :=
  (ConeProof.split 25 216 m10_champion_3mega_dust_pf_294 m10_champion_3mega_dust_pf_303)
def m10_champion_3mega_dust_pf_305 : ConeProof :=
  (ConeProof.split 214 215 m10_champion_3mega_dust_pf_223 m10_champion_3mega_dust_pf_304)
def m10_champion_3mega_dust_pf_306 : ConeProof :=
  (ConeProof.split 212 213 m10_champion_3mega_dust_pf_222 m10_champion_3mega_dust_pf_305)
def m10_champion_3mega_dust_pf_307 : ConeProof :=
  (ConeProof.split 210 211 m10_champion_3mega_dust_pf_221 m10_champion_3mega_dust_pf_306)
def m10_champion_3mega_dust_pf_308 : ConeProof :=
  (ConeProof.split 208 209 m10_champion_3mega_dust_pf_220 m10_champion_3mega_dust_pf_307)
def m10_champion_3mega_dust_pf_309 : ConeProof :=
  (ConeProof.split 206 207 m10_champion_3mega_dust_pf_219 m10_champion_3mega_dust_pf_308)
def m10_champion_3mega_dust_pf_310 : ConeProof :=
  (ConeProof.split 204 205 m10_champion_3mega_dust_pf_218 m10_champion_3mega_dust_pf_309)
def m10_champion_3mega_dust_pf_311 : ConeProof :=
  (ConeProof.split 202 203 m10_champion_3mega_dust_pf_217 m10_champion_3mega_dust_pf_310)
def m10_champion_3mega_dust_pf_312 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_313 : ConeProof :=
  (ConeProof.farkas [(248, 1), (124, 1)] [(39, 1), (40, 1), (41, 1), (42, 2)])
def m10_champion_3mega_dust_pf_314 : ConeProof :=
  (ConeProof.farkas [(250, 1), (124, 1)] [(40, 1), (41, 1), (42, 2)])
def m10_champion_3mega_dust_pf_315 : ConeProof :=
  (ConeProof.farkas [(252, 1), (124, 1)] [(41, 1), (42, 2)])
def m10_champion_3mega_dust_pf_316 : ConeProof :=
  (ConeProof.farkas [(129, 1), (124, 1)] [(42, 1)])
def m10_champion_3mega_dust_pf_317 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 2, 2, 3, 2] [(0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 9, [(43, 1)]), (0, 3, 2, [(43, 1)]), (0, 3, 8, [(7, 1), (8, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 9, [(44, 1)]), (1, 3, 2, [(44, 1)]), (1, 3, 8, [(16, 1)]), (2, 3, 2, [(32, 1)]), (2, 3, 8, [(247, 1)]), (3, 2, 3, [(55, 1), (35, 1)]), (3, 2, 4, [(46, 1), (35, 1)]), (3, 2, 5, [(249, 1)]), (3, 2, 6, [(251, 1)]), (3, 2, 7, [(253, 1)]), (3, 2, 9, [(128, 1)])])
def m10_champion_3mega_dust_pf_318 : ConeProof :=
  (ConeProof.split 129 128 m10_champion_3mega_dust_pf_316 m10_champion_3mega_dust_pf_317)
def m10_champion_3mega_dust_pf_319 : ConeProof :=
  (ConeProof.split 252 253 m10_champion_3mega_dust_pf_315 m10_champion_3mega_dust_pf_318)
def m10_champion_3mega_dust_pf_320 : ConeProof :=
  (ConeProof.split 250 251 m10_champion_3mega_dust_pf_314 m10_champion_3mega_dust_pf_319)
def m10_champion_3mega_dust_pf_321 : ConeProof :=
  (ConeProof.split 248 249 m10_champion_3mega_dust_pf_313 m10_champion_3mega_dust_pf_320)
def m10_champion_3mega_dust_pf_322 : ConeProof :=
  (ConeProof.split 246 247 m10_champion_3mega_dust_pf_312 m10_champion_3mega_dust_pf_321)
def m10_champion_3mega_dust_pf_323 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_324 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(63, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_325 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_323 m10_champion_3mega_dust_pf_324)
def m10_champion_3mega_dust_pf_326 : ConeProof :=
  (ConeProof.farkas [(254, 1)] [(103, 1), (25, 1)])
def m10_champion_3mega_dust_pf_327 : ConeProof :=
  (ConeProof.farkas [(256, 1), (124, 1)] [(34, 1), (42, 1)])
def m10_champion_3mega_dust_pf_328 : ConeProof :=
  (ConeProof.farkas [(258, 1), (124, 1)] [(34, 1), (42, 1)])
def m10_champion_3mega_dust_pf_329 : ConeProof :=
  (ConeProof.farkas [(260, 1), (124, 1)] [(34, 1), (42, 1)])
def m10_champion_3mega_dust_pf_330 : ConeProof :=
  (ConeProof.witness [3, 1, 0, 2, 2, 2, 2, 2, 3, 0] [(0, 2, 3, [(151, 1)]), (0, 2, 4, [(153, 1)]), (0, 2, 5, [(155, 1)]), (0, 2, 6, [(197, 1)]), (0, 2, 7, [(201, 1)]), (0, 3, 0, [(9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1)]), (0, 3, 8, [(245, 1)]), (1, 0, 2, [(121, 1), (48, 1)]), (1, 0, 9, [(16, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 3, 0, [(123, 1)]), (1, 3, 8, [(123, 1), (17, 1)]), (2, 0, 2, [(32, 1), (33, 1)]), (2, 0, 9, [(103, 1)]), (2, 3, 0, [(32, 1)]), (2, 3, 8, [(255, 1)]), (3, 0, 2, [(42, 1)]), (3, 0, 9, [(34, 1)]), (3, 2, 3, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(46, 1), (34, 1), (35, 1)]), (3, 2, 5, [(257, 1)]), (3, 2, 6, [(259, 1)]), (3, 2, 7, [(261, 1)])])
def m10_champion_3mega_dust_pf_331 : ConeProof :=
  (ConeProof.split 260 261 m10_champion_3mega_dust_pf_329 m10_champion_3mega_dust_pf_330)
def m10_champion_3mega_dust_pf_332 : ConeProof :=
  (ConeProof.split 258 259 m10_champion_3mega_dust_pf_328 m10_champion_3mega_dust_pf_331)
def m10_champion_3mega_dust_pf_333 : ConeProof :=
  (ConeProof.split 256 257 m10_champion_3mega_dust_pf_327 m10_champion_3mega_dust_pf_332)
def m10_champion_3mega_dust_pf_334 : ConeProof :=
  (ConeProof.split 254 255 m10_champion_3mega_dust_pf_326 m10_champion_3mega_dust_pf_333)
def m10_champion_3mega_dust_pf_335 : ConeProof :=
  (ConeProof.split 102 103 m10_champion_3mega_dust_pf_325 m10_champion_3mega_dust_pf_334)
def m10_champion_3mega_dust_pf_336 : ConeProof :=
  (ConeProof.split 244 245 m10_champion_3mega_dust_pf_322 m10_champion_3mega_dust_pf_335)
def m10_champion_3mega_dust_pf_337 : ConeProof :=
  (ConeProof.split 200 201 m10_champion_3mega_dust_pf_311 m10_champion_3mega_dust_pf_336)
def m10_champion_3mega_dust_pf_338 : ConeProof :=
  (ConeProof.split 196 197 m10_champion_3mega_dust_pf_216 m10_champion_3mega_dust_pf_337)
def m10_champion_3mega_dust_pf_339 : ConeProof :=
  (ConeProof.split 154 155 m10_champion_3mega_dust_pf_189 m10_champion_3mega_dust_pf_338)
def m10_champion_3mega_dust_pf_340 : ConeProof :=
  (ConeProof.split 152 153 m10_champion_3mega_dust_pf_114 m10_champion_3mega_dust_pf_339)
def m10_champion_3mega_dust_pf_341 : ConeProof :=
  (ConeProof.split 150 151 m10_champion_3mega_dust_pf_111 m10_champion_3mega_dust_pf_340)
def m10_champion_3mega_dust_pf_342 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(63, 1), (15, 1)]), (0, 2, 9, [(139, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(121, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(125, 1)]), (3, 2, 9, [(125, 1)])])
def m10_champion_3mega_dust_pf_343 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 2] [(0, 2, 2, [(43, 1)]), (0, 2, 8, [(63, 1), (8, 1)]), (0, 2, 9, [(63, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(121, 1)]), (1, 2, 9, [(123, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 2, 2, [(40, 1), (41, 2), (42, 1)]), (3, 2, 8, [(125, 1)]), (3, 2, 9, [(129, 1)])])
def m10_champion_3mega_dust_pf_344 : ConeProof :=
  (ConeProof.split 128 129 m10_champion_3mega_dust_pf_342 m10_champion_3mega_dust_pf_343)
def m10_champion_3mega_dust_pf_345 : ConeProof :=
  (ConeProof.split 124 125 m10_champion_3mega_dust_pf_341 m10_champion_3mega_dust_pf_344)
def m10_champion_3mega_dust_pf_346 : ConeProof :=
  (ConeProof.split 122 123 m10_champion_3mega_dust_pf_108 m10_champion_3mega_dust_pf_345)
def m10_champion_3mega_dust_pf_347 : ConeProof :=
  (ConeProof.split 120 121 m10_champion_3mega_dust_pf_107 m10_champion_3mega_dust_pf_346)
def m10_champion_3mega_dust_pf_348 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_349 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(149, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_350 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_348 m10_champion_3mega_dust_pf_349)
def m10_champion_3mega_dust_pf_351 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_352 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(63, 1), (15, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(149, 1)]), (2, 1, 9, [(149, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(265, 1), (46, 1)]), (3, 1, 9, [(265, 1)])])
def m10_champion_3mega_dust_pf_353 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_354 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(63, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(147, 1)]), (2, 1, 8, [(149, 1)]), (2, 1, 9, [(263, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(38, 1), (39, 2), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(265, 1)]), (3, 1, 8, [(267, 1)]), (3, 1, 9, [(269, 1)])])
def m10_champion_3mega_dust_pf_355 : ConeProof :=
  (ConeProof.split 268 269 m10_champion_3mega_dust_pf_353 m10_champion_3mega_dust_pf_354)
def m10_champion_3mega_dust_pf_356 : ConeProof :=
  (ConeProof.split 266 267 m10_champion_3mega_dust_pf_352 m10_champion_3mega_dust_pf_355)
def m10_champion_3mega_dust_pf_357 : ConeProof :=
  (ConeProof.split 264 265 m10_champion_3mega_dust_pf_351 m10_champion_3mega_dust_pf_356)
def m10_champion_3mega_dust_pf_358 : ConeProof :=
  (ConeProof.split 262 263 m10_champion_3mega_dust_pf_350 m10_champion_3mega_dust_pf_357)
def m10_champion_3mega_dust_pf_359 : ConeProof :=
  (ConeProof.split 148 149 m10_champion_3mega_dust_pf_347 m10_champion_3mega_dust_pf_358)
def m10_champion_3mega_dust_pf_360 : ConeProof :=
  (ConeProof.split 146 147 m10_champion_3mega_dust_pf_106 m10_champion_3mega_dust_pf_359)
def m10_champion_3mega_dust_pf_361 : ConeProof :=
  (ConeProof.split 138 139 m10_champion_3mega_dust_pf_105 m10_champion_3mega_dust_pf_360)
def m10_champion_3mega_dust_pf_362 : ConeProof :=
  (ConeProof.split 116 117 m10_champion_3mega_dust_pf_86 m10_champion_3mega_dust_pf_361)
def m10_champion_3mega_dust_pf_363 : ConeProof :=
  (ConeProof.split 62 63 m10_champion_3mega_dust_pf_63 m10_champion_3mega_dust_pf_362)
def m10_champion_3mega_dust_pf_364 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_365 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_366 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_367 : ConeProof :=
  (ConeProof.farkas [(158, 1), (274, 1), (56, 1)] [(126, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_368 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1), (33, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_369 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_367 m10_champion_3mega_dust_pf_368)
def m10_champion_3mega_dust_pf_370 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_371 : ConeProof :=
  (ConeProof.farkas [(158, 1), (276, 1), (56, 1)] [(126, 1), (42, 1)])
def m10_champion_3mega_dust_pf_372 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_373 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_371 m10_champion_3mega_dust_pf_372)
def m10_champion_3mega_dust_pf_374 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_375 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 2, 2, 2, 2] [(0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (0, 2, 9, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (1, 2, 9, [(44, 1)]), (3, 2, 3, [(55, 1), (35, 1)]), (3, 2, 4, [(46, 1), (35, 1)]), (3, 2, 5, [(126, 1)]), (3, 2, 6, [(275, 1)]), (3, 2, 7, [(70, 1)]), (3, 2, 8, [(277, 1)]), (3, 2, 9, [(279, 1)])])
def m10_champion_3mega_dust_pf_376 : ConeProof :=
  (ConeProof.split 278 279 m10_champion_3mega_dust_pf_374 m10_champion_3mega_dust_pf_375)
def m10_champion_3mega_dust_pf_377 : ConeProof :=
  (ConeProof.split 276 277 m10_champion_3mega_dust_pf_373 m10_champion_3mega_dust_pf_376)
def m10_champion_3mega_dust_pf_378 : ConeProof :=
  (ConeProof.split 71 70 m10_champion_3mega_dust_pf_370 m10_champion_3mega_dust_pf_377)
def m10_champion_3mega_dust_pf_379 : ConeProof :=
  (ConeProof.split 274 275 m10_champion_3mega_dust_pf_369 m10_champion_3mega_dust_pf_378)
def m10_champion_3mega_dust_pf_380 : ConeProof :=
  (ConeProof.split 127 126 m10_champion_3mega_dust_pf_366 m10_champion_3mega_dust_pf_379)
def m10_champion_3mega_dust_pf_381 : ConeProof :=
  (ConeProof.farkas [(158, 1), (56, 1)] [(39, 1), (40, 1), (41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_382 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(273, 1)]), (2, 1, 9, [(273, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_383 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_381 m10_champion_3mega_dust_pf_382)
def m10_champion_3mega_dust_pf_384 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_385 : ConeProof :=
  (ConeProof.farkas [(72, 1), (64, 1)] [(8, 1), (10, 1)])
def m10_champion_3mega_dust_pf_386 : ConeProof :=
  (ConeProof.farkas [(74, 1), (64, 1)] [(8, 1)])
def m10_champion_3mega_dust_pf_387 : ConeProof :=
  (ConeProof.farkas [(76, 1), (116, 2)] [(63, 1), (12, 1), (13, 2), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_388 : ConeProof :=
  (ConeProof.farkas [(78, 2), (116, 2)] [(77, 1), (63, 1), (12, 1), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_389 : ConeProof :=
  (ConeProof.farkas [(80, 1), (116, 1)] [(12, 1), (13, 1), (15, 1), (43, 1)])
def m10_champion_3mega_dust_pf_390 : ConeProof :=
  (ConeProof.farkas [(82, 1), (116, 1)] [(12, 1), (13, 1), (43, 1)])
def m10_champion_3mega_dust_pf_391 : ConeProof :=
  (ConeProof.farkas [(53, 1), (52, 1)] [])
def m10_champion_3mega_dust_pf_392 : ConeProof :=
  (ConeProof.farkas [(57, 1), (56, 1)] [])
def m10_champion_3mega_dust_pf_393 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 1, 3, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 5, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(29, 1), (45, 1)]), (2, 1, 5, [(273, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(38, 1)]), (3, 1, 5, [(56, 1)])])
def m10_champion_3mega_dust_pf_394 : ConeProof :=
  (ConeProof.split 57 56 m10_champion_3mega_dust_pf_392 m10_champion_3mega_dust_pf_393)
def m10_champion_3mega_dust_pf_395 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_396 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_397 : ConeProof :=
  (ConeProof.farkas [(131, 1), (90, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_398 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 0, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(21, 1), (44, 1)]), (1, 0, 6, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(273, 1)]), (2, 0, 6, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(39, 1)]), (3, 0, 6, [(130, 1)])])
def m10_champion_3mega_dust_pf_399 : ConeProof :=
  (ConeProof.split 131 130 m10_champion_3mega_dust_pf_397 m10_champion_3mega_dust_pf_398)
def m10_champion_3mega_dust_pf_400 : ConeProof :=
  (ConeProof.witness [3, 0, 2, 1, 1, 2, 1, 1, 1, 1] [(0, 1, 3, [(73, 1)]), (0, 1, 4, [(75, 1)]), (0, 1, 6, [(77, 1)]), (0, 1, 7, [(79, 1)]), (0, 1, 8, [(81, 1)]), (0, 1, 9, [(83, 1)]), (0, 2, 2, [(8, 1), (9, 1), (10, 1), (11, 1)]), (0, 2, 5, [(8, 1)]), (1, 2, 2, [(20, 1)]), (1, 2, 5, [(52, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1), (34, 1), (35, 1)]), (3, 1, 4, [(46, 1), (34, 1), (35, 1)]), (3, 1, 6, [(85, 1)]), (3, 1, 7, [(87, 1)]), (3, 1, 8, [(89, 1)]), (3, 1, 9, [(91, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1), (38, 1)]), (3, 2, 5, [(34, 1)])])
def m10_champion_3mega_dust_pf_401 : ConeProof :=
  (ConeProof.split 90 91 m10_champion_3mega_dust_pf_399 m10_champion_3mega_dust_pf_400)
def m10_champion_3mega_dust_pf_402 : ConeProof :=
  (ConeProof.split 88 89 m10_champion_3mega_dust_pf_396 m10_champion_3mega_dust_pf_401)
def m10_champion_3mega_dust_pf_403 : ConeProof :=
  (ConeProof.split 86 87 m10_champion_3mega_dust_pf_395 m10_champion_3mega_dust_pf_402)
def m10_champion_3mega_dust_pf_404 : ConeProof :=
  (ConeProof.split 84 85 m10_champion_3mega_dust_pf_394 m10_champion_3mega_dust_pf_403)
def m10_champion_3mega_dust_pf_405 : ConeProof :=
  (ConeProof.split 53 52 m10_champion_3mega_dust_pf_391 m10_champion_3mega_dust_pf_404)
def m10_champion_3mega_dust_pf_406 : ConeProof :=
  (ConeProof.split 82 83 m10_champion_3mega_dust_pf_390 m10_champion_3mega_dust_pf_405)
def m10_champion_3mega_dust_pf_407 : ConeProof :=
  (ConeProof.split 80 81 m10_champion_3mega_dust_pf_389 m10_champion_3mega_dust_pf_406)
def m10_champion_3mega_dust_pf_408 : ConeProof :=
  (ConeProof.split 78 79 m10_champion_3mega_dust_pf_388 m10_champion_3mega_dust_pf_407)
def m10_champion_3mega_dust_pf_409 : ConeProof :=
  (ConeProof.split 76 77 m10_champion_3mega_dust_pf_387 m10_champion_3mega_dust_pf_408)
def m10_champion_3mega_dust_pf_410 : ConeProof :=
  (ConeProof.split 74 75 m10_champion_3mega_dust_pf_386 m10_champion_3mega_dust_pf_409)
def m10_champion_3mega_dust_pf_411 : ConeProof :=
  (ConeProof.split 72 73 m10_champion_3mega_dust_pf_385 m10_champion_3mega_dust_pf_410)
def m10_champion_3mega_dust_pf_412 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_413 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 1] [(0, 1, 1, [(63, 1)]), (0, 1, 8, [(63, 1)]), (0, 1, 9, [(63, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 8, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(40, 1), (41, 2), (42, 1)]), (3, 1, 8, [(285, 1)]), (3, 1, 9, [(287, 1)])])
def m10_champion_3mega_dust_pf_414 : ConeProof :=
  (ConeProof.split 286 287 m10_champion_3mega_dust_pf_412 m10_champion_3mega_dust_pf_413)
def m10_champion_3mega_dust_pf_415 : ConeProof :=
  (ConeProof.split 284 285 m10_champion_3mega_dust_pf_411 m10_champion_3mega_dust_pf_414)
def m10_champion_3mega_dust_pf_416 : ConeProof :=
  (ConeProof.farkas [(288, 1), (56, 1)] [(39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_417 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 3] [(0, 1, 1, [(63, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 8, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(289, 1)])])
def m10_champion_3mega_dust_pf_418 : ConeProof :=
  (ConeProof.split 288 289 m10_champion_3mega_dust_pf_416 m10_champion_3mega_dust_pf_417)
def m10_champion_3mega_dust_pf_419 : ConeProof :=
  (ConeProof.farkas [(198, 1), (56, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_420 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(30, 1), (45, 1)]), (2, 1, 6, [(281, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1)]), (3, 1, 6, [(199, 1)])])
def m10_champion_3mega_dust_pf_421 : ConeProof :=
  (ConeProof.split 198 199 m10_champion_3mega_dust_pf_419 m10_champion_3mega_dust_pf_420)
def m10_champion_3mega_dust_pf_422 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_423 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_424 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(63, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(147, 1)]), (2, 1, 8, [(273, 1), (31, 1)]), (2, 1, 9, [(281, 1), (31, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(38, 1), (39, 2), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(265, 1)]), (3, 1, 8, [(267, 1)]), (3, 1, 9, [(269, 1)])])
def m10_champion_3mega_dust_pf_425 : ConeProof :=
  (ConeProof.split 268 269 m10_champion_3mega_dust_pf_423 m10_champion_3mega_dust_pf_424)
def m10_champion_3mega_dust_pf_426 : ConeProof :=
  (ConeProof.split 266 267 m10_champion_3mega_dust_pf_422 m10_champion_3mega_dust_pf_425)
def m10_champion_3mega_dust_pf_427 : ConeProof :=
  (ConeProof.split 264 265 m10_champion_3mega_dust_pf_421 m10_champion_3mega_dust_pf_426)
def m10_champion_3mega_dust_pf_428 : ConeProof :=
  (ConeProof.split 138 139 m10_champion_3mega_dust_pf_418 m10_champion_3mega_dust_pf_427)
def m10_champion_3mega_dust_pf_429 : ConeProof :=
  (ConeProof.split 116 117 m10_champion_3mega_dust_pf_415 m10_champion_3mega_dust_pf_428)
def m10_champion_3mega_dust_pf_430 : ConeProof :=
  (ConeProof.split 62 63 m10_champion_3mega_dust_pf_384 m10_champion_3mega_dust_pf_429)
def m10_champion_3mega_dust_pf_431 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(46, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 2, 2, [(55, 1), (34, 1), (35, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_432 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_430 m10_champion_3mega_dust_pf_431)
def m10_champion_3mega_dust_pf_433 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(43, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(283, 1), (34, 1)])])
def m10_champion_3mega_dust_pf_434 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_435 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 6, [(293, 1)]), (0, 1, 9, [(295, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(147, 1)]), (2, 1, 9, [(281, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(39, 1), (42, 1)]), (3, 1, 6, [(283, 1), (34, 1), (35, 1), (42, 1)]), (3, 1, 9, [(283, 1), (34, 1), (35, 1), (39, 1)])])
def m10_champion_3mega_dust_pf_436 : ConeProof :=
  (ConeProof.split 294 295 m10_champion_3mega_dust_pf_434 m10_champion_3mega_dust_pf_435)
def m10_champion_3mega_dust_pf_437 : ConeProof :=
  (ConeProof.split 292 293 m10_champion_3mega_dust_pf_433 m10_champion_3mega_dust_pf_436)
def m10_champion_3mega_dust_pf_438 : ConeProof :=
  (ConeProof.farkas [(296, 3), (56, 4), (46, 6)] [(291, 2), (34, 2), (35, 2), (37, 3), (39, 1), (41, 2), (42, 1)])
def m10_champion_3mega_dust_pf_439 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_440 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_441 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(12, 1), (43, 1)]), (0, 2, 6, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1), (33, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(301, 1)]), (3, 1, 9, [(301, 1)]), (3, 2, 2, [(301, 1)]), (3, 2, 6, [(291, 1), (34, 1)])])
def m10_champion_3mega_dust_pf_442 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 1, 0, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 6, [(7, 1), (12, 1), (13, 1), (14, 2), (15, 1)]), (0, 1, 8, [(7, 1), (12, 1), (14, 1), (15, 1)]), (0, 1, 9, [(7, 1), (12, 1), (14, 1)]), (0, 3, 3, [(10, 1), (43, 1)]), (0, 3, 4, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(16, 1), (17, 1), (22, 1)]), (1, 0, 7, [(59, 1)]), (1, 3, 3, [(19, 1), (44, 1)]), (1, 3, 4, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 5, [(61, 1)]), (2, 0, 7, [(271, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(147, 1)]), (2, 1, 8, [(273, 1)]), (2, 1, 9, [(281, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (3, 0, 0, [(37, 1), (38, 2), (39, 1), (40, 1)]), (3, 0, 5, [(283, 1)]), (3, 0, 7, [(291, 1)]), (3, 1, 1, [(297, 1)]), (3, 1, 6, [(299, 1)]), (3, 1, 8, [(301, 1)]), (3, 1, 9, [(303, 1)])])
def m10_champion_3mega_dust_pf_443 : ConeProof :=
  (ConeProof.split 302 303 m10_champion_3mega_dust_pf_441 m10_champion_3mega_dust_pf_442)
def m10_champion_3mega_dust_pf_444 : ConeProof :=
  (ConeProof.split 300 301 m10_champion_3mega_dust_pf_440 m10_champion_3mega_dust_pf_443)
def m10_champion_3mega_dust_pf_445 : ConeProof :=
  (ConeProof.split 298 299 m10_champion_3mega_dust_pf_439 m10_champion_3mega_dust_pf_444)
def m10_champion_3mega_dust_pf_446 : ConeProof :=
  (ConeProof.split 296 297 m10_champion_3mega_dust_pf_438 m10_champion_3mega_dust_pf_445)
def m10_champion_3mega_dust_pf_447 : ConeProof :=
  (ConeProof.split 290 291 m10_champion_3mega_dust_pf_437 m10_champion_3mega_dust_pf_446)
def m10_champion_3mega_dust_pf_448 : ConeProof :=
  (ConeProof.split 282 283 m10_champion_3mega_dust_pf_432 m10_champion_3mega_dust_pf_447)
def m10_champion_3mega_dust_pf_449 : ConeProof :=
  (ConeProof.split 280 281 m10_champion_3mega_dust_pf_383 m10_champion_3mega_dust_pf_448)
def m10_champion_3mega_dust_pf_450 : ConeProof :=
  (ConeProof.split 272 273 m10_champion_3mega_dust_pf_380 m10_champion_3mega_dust_pf_449)
def m10_champion_3mega_dust_pf_451 : ConeProof :=
  (ConeProof.split 146 147 m10_champion_3mega_dust_pf_365 m10_champion_3mega_dust_pf_450)
def m10_champion_3mega_dust_pf_452 : ConeProof :=
  (ConeProof.split 270 271 m10_champion_3mega_dust_pf_364 m10_champion_3mega_dust_pf_451)
def m10_champion_3mega_dust_pf_453 : ConeProof :=
  (ConeProof.split 60 61 m10_champion_3mega_dust_pf_363 m10_champion_3mega_dust_pf_452)
def m10_champion_3mega_dust_pf_454 : ConeProof :=
  (ConeProof.split 58 59 m10_champion_3mega_dust_pf_4 m10_champion_3mega_dust_pf_453)
def m10_champion_3mega_dust_pf_455 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_456 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_457 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 1, 0, 0, 0, 0, 0] [(0, 1, 1, [(10, 1)]), (0, 1, 4, [(193, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(28, 1), (45, 1)]), (2, 1, 4, [(25, 1), (26, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 5, [(46, 1), (34, 1), (35, 1)]), (3, 0, 6, [(198, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 1, 1, [(198, 1), (34, 1), (35, 1), (37, 1)]), (3, 1, 4, [(34, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_458 : ConeProof :=
  (ConeProof.split 192 193 m10_champion_3mega_dust_pf_456 m10_champion_3mega_dust_pf_457)
def m10_champion_3mega_dust_pf_459 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_460 : ConeProof :=
  (ConeProof.farkas [(158, 1), (159, 1)] [])
def m10_champion_3mega_dust_pf_461 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_462 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_460 m10_champion_3mega_dust_pf_461)
def m10_champion_3mega_dust_pf_463 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1)]), (3, 1, 4, [(46, 1)]), (3, 1, 5, [(57, 1)]), (3, 1, 6, [(198, 1)]), (3, 1, 7, [(144, 1)]), (3, 1, 8, [(288, 1)]), (3, 1, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_464 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_462 m10_champion_3mega_dust_pf_463)
def m10_champion_3mega_dust_pf_465 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_459 m10_champion_3mega_dust_pf_464)
def m10_champion_3mega_dust_pf_466 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_458 m10_champion_3mega_dust_pf_465)
def m10_champion_3mega_dust_pf_467 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_455 m10_champion_3mega_dust_pf_466)
def m10_champion_3mega_dust_pf_468 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_454 m10_champion_3mega_dust_pf_467)
def m10_champion_3mega_dust_pf_469 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_3 m10_champion_3mega_dust_pf_468)
def m10_champion_3mega_dust_pf_470 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_2 m10_champion_3mega_dust_pf_469)
def m10_champion_3mega_dust_pf_471 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_472 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_473 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_474 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_475 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 1, 0, 0, 0, 0, 0] [(0, 1, 1, [(10, 1)]), (0, 1, 4, [(193, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(28, 1), (45, 1)]), (2, 1, 4, [(25, 1), (26, 1)]), (3, 0, 3, [(55, 1), (34, 1), (35, 1)]), (3, 0, 5, [(57, 1), (34, 1), (35, 1)]), (3, 0, 6, [(46, 1), (34, 1), (35, 1)]), (3, 0, 7, [(46, 1), (34, 1), (35, 1)]), (3, 0, 8, [(46, 1), (34, 1), (35, 1)]), (3, 0, 9, [(46, 1), (34, 1), (35, 1)]), (3, 1, 1, [(57, 1), (34, 1), (35, 1), (37, 1)]), (3, 1, 4, [(34, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_476 : ConeProof :=
  (ConeProof.split 192 193 m10_champion_3mega_dust_pf_474 m10_champion_3mega_dust_pf_475)
def m10_champion_3mega_dust_pf_477 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_478 : ConeProof :=
  (ConeProof.farkas [(158, 1), (289, 1)] [(42, 1)])
def m10_champion_3mega_dust_pf_479 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_480 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_478 m10_champion_3mega_dust_pf_479)
def m10_champion_3mega_dust_pf_481 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_482 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1)]), (3, 1, 4, [(46, 1)]), (3, 1, 5, [(57, 1)]), (3, 1, 6, [(198, 1)]), (3, 1, 7, [(144, 1)]), (3, 1, 8, [(288, 1)]), (3, 1, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_483 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_481 m10_champion_3mega_dust_pf_482)
def m10_champion_3mega_dust_pf_484 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_480 m10_champion_3mega_dust_pf_483)
def m10_champion_3mega_dust_pf_485 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_477 m10_champion_3mega_dust_pf_484)
def m10_champion_3mega_dust_pf_486 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_476 m10_champion_3mega_dust_pf_485)
def m10_champion_3mega_dust_pf_487 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_473 m10_champion_3mega_dust_pf_486)
def m10_champion_3mega_dust_pf_488 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_472 m10_champion_3mega_dust_pf_487)
def m10_champion_3mega_dust_pf_489 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_471 m10_champion_3mega_dust_pf_488)
def m10_champion_3mega_dust_pf_490 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_491 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_492 : ConeProof :=
  (ConeProof.farkas [(314, 1), (64, 1)] [(8, 1), (10, 1)])
def m10_champion_3mega_dust_pf_493 : ConeProof :=
  (ConeProof.farkas [(316, 1), (64, 1)] [(8, 1)])
def m10_champion_3mega_dust_pf_494 : ConeProof :=
  (ConeProof.farkas [(318, 1), (82, 1)] [])
def m10_champion_3mega_dust_pf_495 : ConeProof :=
  (ConeProof.farkas [(320, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_496 : ConeProof :=
  (ConeProof.farkas [(322, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_497 : ConeProof :=
  (ConeProof.farkas [(324, 1), (82, 1)] [(12, 1), (13, 1), (14, 1), (43, 1)])
def m10_champion_3mega_dust_pf_498 : ConeProof :=
  (ConeProof.farkas [(119, 1), (90, 1)] [])
def m10_champion_3mega_dust_pf_499 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(20, 1), (44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(118, 1)])])
def m10_champion_3mega_dust_pf_500 : ConeProof :=
  (ConeProof.split 119 118 m10_champion_3mega_dust_pf_498 m10_champion_3mega_dust_pf_499)
def m10_champion_3mega_dust_pf_501 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_502 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_503 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(319, 1), (43, 1)]), (0, 1, 9, [(325, 1)]), (0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 8, [(25, 1), (26, 1), (32, 1), (33, 1)]), (2, 1, 9, [(25, 1), (26, 1), (32, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(39, 1), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(327, 1)]), (3, 1, 9, [(329, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(331, 1)])])
def m10_champion_3mega_dust_pf_504 : ConeProof :=
  (ConeProof.split 330 331 m10_champion_3mega_dust_pf_502 m10_champion_3mega_dust_pf_503)
def m10_champion_3mega_dust_pf_505 : ConeProof :=
  (ConeProof.split 328 329 m10_champion_3mega_dust_pf_501 m10_champion_3mega_dust_pf_504)
def m10_champion_3mega_dust_pf_506 : ConeProof :=
  (ConeProof.split 326 327 m10_champion_3mega_dust_pf_500 m10_champion_3mega_dust_pf_505)
def m10_champion_3mega_dust_pf_507 : ConeProof :=
  (ConeProof.split 324 325 m10_champion_3mega_dust_pf_497 m10_champion_3mega_dust_pf_506)
def m10_champion_3mega_dust_pf_508 : ConeProof :=
  (ConeProof.farkas [(334, 1), (332, 1)] [(34, 1), (35, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_509 : ConeProof :=
  (ConeProof.farkas [(336, 1), (332, 1)] [(34, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_510 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(23, 1), (44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(33, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(41, 1), (42, 1)]), (3, 1, 9, [(335, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(337, 1)])])
def m10_champion_3mega_dust_pf_511 : ConeProof :=
  (ConeProof.split 336 337 m10_champion_3mega_dust_pf_509 m10_champion_3mega_dust_pf_510)
def m10_champion_3mega_dust_pf_512 : ConeProof :=
  (ConeProof.split 334 335 m10_champion_3mega_dust_pf_508 m10_champion_3mega_dust_pf_511)
def m10_champion_3mega_dust_pf_513 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_514 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_515 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 2, 3, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 5, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 5, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(341, 1)]), (3, 2, 2, [(38, 1)]), (3, 2, 5, [(343, 1)])])
def m10_champion_3mega_dust_pf_516 : ConeProof :=
  (ConeProof.split 342 343 m10_champion_3mega_dust_pf_514 m10_champion_3mega_dust_pf_515)
def m10_champion_3mega_dust_pf_517 : ConeProof :=
  (ConeProof.split 340 341 m10_champion_3mega_dust_pf_513 m10_champion_3mega_dust_pf_516)
def m10_champion_3mega_dust_pf_518 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_519 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 3] [(0, 1, 1, [(14, 1), (43, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(347, 1), (41, 1)])])
def m10_champion_3mega_dust_pf_520 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 1, 3, 3] [(0, 1, 1, [(13, 1), (43, 1)]), (0, 1, 7, [(7, 1)]), (0, 2, 2, [(12, 1), (43, 1)]), (0, 2, 6, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(21, 1), (44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(31, 1)]), (2, 1, 7, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1), (40, 1)]), (3, 1, 7, [(347, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(349, 1)])])
def m10_champion_3mega_dust_pf_521 : ConeProof :=
  (ConeProof.split 348 349 m10_champion_3mega_dust_pf_519 m10_champion_3mega_dust_pf_520)
def m10_champion_3mega_dust_pf_522 : ConeProof :=
  (ConeProof.split 346 347 m10_champion_3mega_dust_pf_518 m10_champion_3mega_dust_pf_521)
def m10_champion_3mega_dust_pf_523 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(319, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (3, 0, 3, [(321, 1)]), (3, 0, 4, [(323, 1)]), (3, 0, 5, [(91, 1)]), (3, 0, 6, [(333, 1)]), (3, 0, 7, [(339, 1)]), (3, 0, 8, [(345, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)])])
def m10_champion_3mega_dust_pf_524 : ConeProof :=
  (ConeProof.split 344 345 m10_champion_3mega_dust_pf_522 m10_champion_3mega_dust_pf_523)
def m10_champion_3mega_dust_pf_525 : ConeProof :=
  (ConeProof.split 338 339 m10_champion_3mega_dust_pf_517 m10_champion_3mega_dust_pf_524)
def m10_champion_3mega_dust_pf_526 : ConeProof :=
  (ConeProof.split 332 333 m10_champion_3mega_dust_pf_512 m10_champion_3mega_dust_pf_525)
def m10_champion_3mega_dust_pf_527 : ConeProof :=
  (ConeProof.split 90 91 m10_champion_3mega_dust_pf_507 m10_champion_3mega_dust_pf_526)
def m10_champion_3mega_dust_pf_528 : ConeProof :=
  (ConeProof.split 322 323 m10_champion_3mega_dust_pf_496 m10_champion_3mega_dust_pf_527)
def m10_champion_3mega_dust_pf_529 : ConeProof :=
  (ConeProof.split 320 321 m10_champion_3mega_dust_pf_495 m10_champion_3mega_dust_pf_528)
def m10_champion_3mega_dust_pf_530 : ConeProof :=
  (ConeProof.split 318 319 m10_champion_3mega_dust_pf_494 m10_champion_3mega_dust_pf_529)
def m10_champion_3mega_dust_pf_531 : ConeProof :=
  (ConeProof.farkas [(351, 1), (350, 1)] [])
def m10_champion_3mega_dust_pf_532 : ConeProof :=
  (ConeProof.farkas [(352, 1), (350, 1)] [(8, 1)])
def m10_champion_3mega_dust_pf_533 : ConeProof :=
  (ConeProof.farkas [(354, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_534 : ConeProof :=
  (ConeProof.farkas [(356, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_535 : ConeProof :=
  (ConeProof.farkas [(126, 1), (358, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_536 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 2, 3, 3, 3, 3] [(0, 2, 2, [(43, 1)]), (0, 2, 5, [(353, 1), (43, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 5, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(38, 1)]), (3, 2, 5, [(127, 1)])])
def m10_champion_3mega_dust_pf_537 : ConeProof :=
  (ConeProof.split 126 127 m10_champion_3mega_dust_pf_535 m10_champion_3mega_dust_pf_536)
def m10_champion_3mega_dust_pf_538 : ConeProof :=
  (ConeProof.farkas [(334, 1), (223, 1)] [(34, 1), (35, 1), (41, 1)])
def m10_champion_3mega_dust_pf_539 : ConeProof :=
  (ConeProof.farkas [(336, 1), (223, 1)] [(34, 1), (41, 1)])
def m10_champion_3mega_dust_pf_540 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(14, 1), (43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(33, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(41, 1), (42, 1)]), (3, 1, 9, [(335, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(337, 1)])])
def m10_champion_3mega_dust_pf_541 : ConeProof :=
  (ConeProof.split 336 337 m10_champion_3mega_dust_pf_539 m10_champion_3mega_dust_pf_540)
def m10_champion_3mega_dust_pf_542 : ConeProof :=
  (ConeProof.split 334 335 m10_champion_3mega_dust_pf_538 m10_champion_3mega_dust_pf_541)
def m10_champion_3mega_dust_pf_543 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_544 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 2, 0, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(350, 1)]), (0, 2, 2, [(12, 1)]), (0, 2, 6, [(353, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (3, 0, 3, [(355, 1)]), (3, 0, 4, [(357, 1)]), (3, 0, 5, [(359, 1)]), (3, 0, 7, [(224, 1)]), (3, 0, 8, [(113, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1)]), (3, 2, 6, [(34, 1)])])
def m10_champion_3mega_dust_pf_545 : ConeProof :=
  (ConeProof.split 112 113 m10_champion_3mega_dust_pf_543 m10_champion_3mega_dust_pf_544)
def m10_champion_3mega_dust_pf_546 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_542 m10_champion_3mega_dust_pf_545)
def m10_champion_3mega_dust_pf_547 : ConeProof :=
  (ConeProof.split 358 359 m10_champion_3mega_dust_pf_537 m10_champion_3mega_dust_pf_546)
def m10_champion_3mega_dust_pf_548 : ConeProof :=
  (ConeProof.split 356 357 m10_champion_3mega_dust_pf_534 m10_champion_3mega_dust_pf_547)
def m10_champion_3mega_dust_pf_549 : ConeProof :=
  (ConeProof.split 354 355 m10_champion_3mega_dust_pf_533 m10_champion_3mega_dust_pf_548)
def m10_champion_3mega_dust_pf_550 : ConeProof :=
  (ConeProof.split 352 353 m10_champion_3mega_dust_pf_532 m10_champion_3mega_dust_pf_549)
def m10_champion_3mega_dust_pf_551 : ConeProof :=
  (ConeProof.split 351 350 m10_champion_3mega_dust_pf_531 m10_champion_3mega_dust_pf_550)
def m10_champion_3mega_dust_pf_552 : ConeProof :=
  (ConeProof.farkas [(217, 1), (218, 1)] [])
def m10_champion_3mega_dust_pf_553 : ConeProof :=
  (ConeProof.farkas [(219, 1), (218, 1)] [(8, 1)])
def m10_champion_3mega_dust_pf_554 : ConeProof :=
  (ConeProof.farkas [(360, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_555 : ConeProof :=
  (ConeProof.farkas [(362, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_556 : ConeProof :=
  (ConeProof.farkas [(198, 1), (221, 1)] [(34, 1), (35, 1), (39, 1)])
def m10_champion_3mega_dust_pf_557 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 3] [(0, 1, 1, [(12, 1), (43, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1)]), (3, 1, 6, [(199, 1)])])
def m10_champion_3mega_dust_pf_558 : ConeProof :=
  (ConeProof.split 198 199 m10_champion_3mega_dust_pf_556 m10_champion_3mega_dust_pf_557)
def m10_champion_3mega_dust_pf_559 : ConeProof :=
  (ConeProof.farkas [(113, 1), (221, 1)] [(39, 1), (41, 1)])
def m10_champion_3mega_dust_pf_560 : ConeProof :=
  (ConeProof.farkas [(368, 1), (221, 1)] [(34, 1), (35, 1), (39, 1), (41, 1)])
def m10_champion_3mega_dust_pf_561 : ConeProof :=
  (ConeProof.farkas [(370, 1), (221, 1)] [(34, 1), (39, 1), (41, 1)])
def m10_champion_3mega_dust_pf_562 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 0, 3, 1, 2] [(0, 1, 1, [(14, 1), (43, 1)]), (0, 1, 8, [(7, 1)]), (0, 2, 2, [(15, 1), (43, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 6, [(365, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 0, 0, [(30, 1), (45, 1)]), (2, 0, 6, [(25, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 0, 0, [(39, 1)]), (3, 0, 6, [(112, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(369, 1)]), (3, 2, 2, [(41, 1), (42, 1)]), (3, 2, 9, [(371, 1)])])
def m10_champion_3mega_dust_pf_563 : ConeProof :=
  (ConeProof.split 370 371 m10_champion_3mega_dust_pf_561 m10_champion_3mega_dust_pf_562)
def m10_champion_3mega_dust_pf_564 : ConeProof :=
  (ConeProof.split 368 369 m10_champion_3mega_dust_pf_560 m10_champion_3mega_dust_pf_563)
def m10_champion_3mega_dust_pf_565 : ConeProof :=
  (ConeProof.split 113 112 m10_champion_3mega_dust_pf_559 m10_champion_3mega_dust_pf_564)
def m10_champion_3mega_dust_pf_566 : ConeProof :=
  (ConeProof.farkas [(158, 1), (221, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_567 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_568 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_566 m10_champion_3mega_dust_pf_567)
def m10_champion_3mega_dust_pf_569 : ConeProof :=
  (ConeProof.farkas [(198, 1), (221, 1)] [(34, 1), (35, 1), (39, 1)])
def m10_champion_3mega_dust_pf_570 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1)]), (3, 1, 6, [(199, 1)])])
def m10_champion_3mega_dust_pf_571 : ConeProof :=
  (ConeProof.split 198 199 m10_champion_3mega_dust_pf_569 m10_champion_3mega_dust_pf_570)
def m10_champion_3mega_dust_pf_572 : ConeProof :=
  (ConeProof.farkas [(70, 1), (221, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_573 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 3, 3] [(0, 2, 2, [(43, 1)]), (0, 2, 7, [(375, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(71, 1)])])
def m10_champion_3mega_dust_pf_574 : ConeProof :=
  (ConeProof.split 70 71 m10_champion_3mega_dust_pf_572 m10_champion_3mega_dust_pf_573)
def m10_champion_3mega_dust_pf_575 : ConeProof :=
  (ConeProof.farkas [(382, 1), (221, 1)] [(34, 1), (39, 1)])
def m10_champion_3mega_dust_pf_576 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 6, [(375, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(377, 1), (48, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(379, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(383, 1)])])
def m10_champion_3mega_dust_pf_577 : ConeProof :=
  (ConeProof.split 382 383 m10_champion_3mega_dust_pf_575 m10_champion_3mega_dust_pf_576)
def m10_champion_3mega_dust_pf_578 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_579 : ConeProof :=
  (ConeProof.farkas [(115, 1), (221, 1)] [(39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_580 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 0, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(375, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 0, 0, [(23, 1), (44, 1)]), (1, 0, 8, [(365, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 8, [(25, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 0, 0, [(379, 1)]), (3, 0, 8, [(114, 1)]), (3, 1, 1, [(385, 1)]), (3, 1, 9, [(379, 1)]), (3, 2, 2, [(381, 1)]), (3, 2, 7, [(385, 1)])])
def m10_champion_3mega_dust_pf_581 : ConeProof :=
  (ConeProof.split 115 114 m10_champion_3mega_dust_pf_579 m10_champion_3mega_dust_pf_580)
def m10_champion_3mega_dust_pf_582 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 1, 1, 2] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(218, 1), (14, 1), (43, 1)]), (0, 1, 8, [(218, 1), (43, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 6, [(220, 1), (43, 1)]), (0, 2, 9, [(375, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1), (24, 1)]), (1, 2, 9, [(377, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(25, 1), (26, 1), (31, 1), (32, 1)]), (2, 1, 8, [(25, 1), (26, 1), (31, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (3, 1, 1, [(38, 1), (39, 2), (40, 2), (41, 1)]), (3, 1, 7, [(379, 1)]), (3, 1, 8, [(381, 1)]), (3, 2, 2, [(38, 1), (39, 2), (40, 1), (41, 1), (42, 1)]), (3, 2, 6, [(385, 1)]), (3, 2, 9, [(387, 1)])])
def m10_champion_3mega_dust_pf_583 : ConeProof :=
  (ConeProof.split 386 387 m10_champion_3mega_dust_pf_581 m10_champion_3mega_dust_pf_582)
def m10_champion_3mega_dust_pf_584 : ConeProof :=
  (ConeProof.split 384 385 m10_champion_3mega_dust_pf_578 m10_champion_3mega_dust_pf_583)
def m10_champion_3mega_dust_pf_585 : ConeProof :=
  (ConeProof.split 380 381 m10_champion_3mega_dust_pf_577 m10_champion_3mega_dust_pf_584)
def m10_champion_3mega_dust_pf_586 : ConeProof :=
  (ConeProof.split 378 379 m10_champion_3mega_dust_pf_574 m10_champion_3mega_dust_pf_585)
def m10_champion_3mega_dust_pf_587 : ConeProof :=
  (ConeProof.split 376 377 m10_champion_3mega_dust_pf_571 m10_champion_3mega_dust_pf_586)
def m10_champion_3mega_dust_pf_588 : ConeProof :=
  (ConeProof.split 374 375 m10_champion_3mega_dust_pf_568 m10_champion_3mega_dust_pf_587)
def m10_champion_3mega_dust_pf_589 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_590 : ConeProof :=
  (ConeProof.farkas [(333, 1), (221, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_591 : ConeProof :=
  (ConeProof.farkas [(390, 1), (221, 1)] [(34, 1), (35, 1), (39, 1)])
def m10_champion_3mega_dust_pf_592 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 0, 3, 3, 1] [(0, 1, 1, [(15, 1), (43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 0, 0, [(365, 1)]), (1, 0, 6, [(365, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 0, 0, [(373, 1)]), (2, 0, 6, [(25, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(373, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 0, 0, [(39, 1)]), (3, 0, 6, [(332, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(391, 1)])])
def m10_champion_3mega_dust_pf_593 : ConeProof :=
  (ConeProof.split 390 391 m10_champion_3mega_dust_pf_591 m10_champion_3mega_dust_pf_592)
def m10_champion_3mega_dust_pf_594 : ConeProof :=
  (ConeProof.split 333 332 m10_champion_3mega_dust_pf_590 m10_champion_3mega_dust_pf_593)
def m10_champion_3mega_dust_pf_595 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_596 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 0, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(365, 1)]), (1, 0, 6, [(367, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 5, [(373, 1)]), (2, 0, 6, [(271, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(37, 1), (38, 2), (39, 1)]), (3, 0, 5, [(389, 1)]), (3, 0, 6, [(228, 1)])])
def m10_champion_3mega_dust_pf_597 : ConeProof :=
  (ConeProof.split 229 228 m10_champion_3mega_dust_pf_595 m10_champion_3mega_dust_pf_596)
def m10_champion_3mega_dust_pf_598 : ConeProof :=
  (ConeProof.split 388 389 m10_champion_3mega_dust_pf_594 m10_champion_3mega_dust_pf_597)
def m10_champion_3mega_dust_pf_599 : ConeProof :=
  (ConeProof.split 270 271 m10_champion_3mega_dust_pf_589 m10_champion_3mega_dust_pf_598)
def m10_champion_3mega_dust_pf_600 : ConeProof :=
  (ConeProof.split 372 373 m10_champion_3mega_dust_pf_588 m10_champion_3mega_dust_pf_599)
def m10_champion_3mega_dust_pf_601 : ConeProof :=
  (ConeProof.split 366 367 m10_champion_3mega_dust_pf_565 m10_champion_3mega_dust_pf_600)
def m10_champion_3mega_dust_pf_602 : ConeProof :=
  (ConeProof.split 364 365 m10_champion_3mega_dust_pf_558 m10_champion_3mega_dust_pf_601)
def m10_champion_3mega_dust_pf_603 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_604 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_605 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(218, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(220, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (3, 0, 3, [(361, 1)]), (3, 0, 4, [(363, 1)]), (3, 0, 5, [(222, 1)]), (3, 0, 6, [(224, 1)]), (3, 0, 8, [(115, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_606 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_604 m10_champion_3mega_dust_pf_605)
def m10_champion_3mega_dust_pf_607 : ConeProof :=
  (ConeProof.split 223 224 m10_champion_3mega_dust_pf_603 m10_champion_3mega_dust_pf_606)
def m10_champion_3mega_dust_pf_608 : ConeProof :=
  (ConeProof.split 221 222 m10_champion_3mega_dust_pf_602 m10_champion_3mega_dust_pf_607)
def m10_champion_3mega_dust_pf_609 : ConeProof :=
  (ConeProof.split 362 363 m10_champion_3mega_dust_pf_555 m10_champion_3mega_dust_pf_608)
def m10_champion_3mega_dust_pf_610 : ConeProof :=
  (ConeProof.split 360 361 m10_champion_3mega_dust_pf_554 m10_champion_3mega_dust_pf_609)
def m10_champion_3mega_dust_pf_611 : ConeProof :=
  (ConeProof.split 219 220 m10_champion_3mega_dust_pf_553 m10_champion_3mega_dust_pf_610)
def m10_champion_3mega_dust_pf_612 : ConeProof :=
  (ConeProof.split 217 218 m10_champion_3mega_dust_pf_552 m10_champion_3mega_dust_pf_611)
def m10_champion_3mega_dust_pf_613 : ConeProof :=
  (ConeProof.farkas [(393, 1), (392, 1)] [])
def m10_champion_3mega_dust_pf_614 : ConeProof :=
  (ConeProof.farkas [(394, 1), (392, 1)] [(8, 1)])
def m10_champion_3mega_dust_pf_615 : ConeProof :=
  (ConeProof.farkas [(396, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_616 : ConeProof :=
  (ConeProof.farkas [(398, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_617 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_618 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_619 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_620 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 2, 1] [(0, 1, 1, [(14, 1), (15, 1)]), (0, 1, 9, [(392, 1)]), (0, 2, 2, [(14, 1)]), (0, 2, 8, [(395, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (3, 0, 3, [(397, 1)]), (3, 0, 4, [(399, 1)]), (3, 0, 5, [(107, 1)]), (3, 0, 6, [(113, 1)]), (3, 0, 7, [(115, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1)]), (3, 2, 8, [(34, 1)])])
def m10_champion_3mega_dust_pf_621 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_619 m10_champion_3mega_dust_pf_620)
def m10_champion_3mega_dust_pf_622 : ConeProof :=
  (ConeProof.split 112 113 m10_champion_3mega_dust_pf_618 m10_champion_3mega_dust_pf_621)
def m10_champion_3mega_dust_pf_623 : ConeProof :=
  (ConeProof.split 106 107 m10_champion_3mega_dust_pf_617 m10_champion_3mega_dust_pf_622)
def m10_champion_3mega_dust_pf_624 : ConeProof :=
  (ConeProof.split 398 399 m10_champion_3mega_dust_pf_616 m10_champion_3mega_dust_pf_623)
def m10_champion_3mega_dust_pf_625 : ConeProof :=
  (ConeProof.split 396 397 m10_champion_3mega_dust_pf_615 m10_champion_3mega_dust_pf_624)
def m10_champion_3mega_dust_pf_626 : ConeProof :=
  (ConeProof.split 394 395 m10_champion_3mega_dust_pf_614 m10_champion_3mega_dust_pf_625)
def m10_champion_3mega_dust_pf_627 : ConeProof :=
  (ConeProof.split 393 392 m10_champion_3mega_dust_pf_613 m10_champion_3mega_dust_pf_626)
def m10_champion_3mega_dust_pf_628 : ConeProof :=
  (ConeProof.farkas [(311, 1), (310, 1)] [])
def m10_champion_3mega_dust_pf_629 : ConeProof :=
  (ConeProof.farkas [(320, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_630 : ConeProof :=
  (ConeProof.farkas [(322, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_631 : ConeProof :=
  (ConeProof.farkas [(275, 1), (90, 1)] [(34, 1), (39, 1)])
def m10_champion_3mega_dust_pf_632 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 3, 3, 3] [(0, 2, 2, [(12, 1), (43, 1)]), (0, 2, 6, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(274, 1)])])
def m10_champion_3mega_dust_pf_633 : ConeProof :=
  (ConeProof.split 275 274 m10_champion_3mega_dust_pf_631 m10_champion_3mega_dust_pf_632)
def m10_champion_3mega_dust_pf_634 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_635 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_636 : ConeProof :=
  (ConeProof.farkas [(400, 1)] [(88, 1), (34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_637 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 1, 3] [(0, 1, 1, [(63, 1), (83, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(20, 1), (44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 5, [(25, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(88, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(401, 1)])])
def m10_champion_3mega_dust_pf_638 : ConeProof :=
  (ConeProof.split 400 401 m10_champion_3mega_dust_pf_636 m10_champion_3mega_dust_pf_637)
def m10_champion_3mega_dust_pf_639 : ConeProof :=
  (ConeProof.split 89 88 m10_champion_3mega_dust_pf_635 m10_champion_3mega_dust_pf_638)
def m10_champion_3mega_dust_pf_640 : ConeProof :=
  (ConeProof.farkas [(279, 1), (90, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_641 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(15, 1), (43, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_642 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_640 m10_champion_3mega_dust_pf_641)
def m10_champion_3mega_dust_pf_643 : ConeProof :=
  (ConeProof.farkas [(279, 1), (90, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_644 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(43, 1)]), (0, 2, 9, [(139, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(24, 1), (44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_645 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_643 m10_champion_3mega_dust_pf_644)
def m10_champion_3mega_dust_pf_646 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_647 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_648 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_649 : ConeProof :=
  (ConeProof.farkas [(275, 1), (90, 1)] [(34, 1), (39, 1)])
def m10_champion_3mega_dust_pf_650 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 3, 3, 3] [(0, 2, 2, [(12, 1), (43, 1)]), (0, 2, 6, [(117, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(274, 1)])])
def m10_champion_3mega_dust_pf_651 : ConeProof :=
  (ConeProof.split 275 274 m10_champion_3mega_dust_pf_649 m10_champion_3mega_dust_pf_650)
def m10_champion_3mega_dust_pf_652 : ConeProof :=
  (ConeProof.farkas [(279, 1), (90, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_653 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(117, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(24, 1), (44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(411, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_654 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_652 m10_champion_3mega_dust_pf_653)
def m10_champion_3mega_dust_pf_655 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 2, 1, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(63, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 2, 2, [(12, 1), (43, 1)]), (0, 2, 6, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 6, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(403, 1)]), (2, 1, 8, [(405, 1)]), (2, 1, 9, [(407, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (3, 1, 1, [(37, 1), (38, 2), (39, 3), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(409, 1)]), (3, 1, 8, [(411, 1)]), (3, 1, 9, [(413, 1)]), (3, 2, 2, [(39, 1)]), (3, 2, 6, [(415, 1)])])
def m10_champion_3mega_dust_pf_656 : ConeProof :=
  (ConeProof.split 414 415 m10_champion_3mega_dust_pf_654 m10_champion_3mega_dust_pf_655)
def m10_champion_3mega_dust_pf_657 : ConeProof :=
  (ConeProof.split 412 413 m10_champion_3mega_dust_pf_651 m10_champion_3mega_dust_pf_656)
def m10_champion_3mega_dust_pf_658 : ConeProof :=
  (ConeProof.split 410 411 m10_champion_3mega_dust_pf_648 m10_champion_3mega_dust_pf_657)
def m10_champion_3mega_dust_pf_659 : ConeProof :=
  (ConeProof.split 408 409 m10_champion_3mega_dust_pf_647 m10_champion_3mega_dust_pf_658)
def m10_champion_3mega_dust_pf_660 : ConeProof :=
  (ConeProof.split 406 407 m10_champion_3mega_dust_pf_646 m10_champion_3mega_dust_pf_659)
def m10_champion_3mega_dust_pf_661 : ConeProof :=
  (ConeProof.split 404 405 m10_champion_3mega_dust_pf_645 m10_champion_3mega_dust_pf_660)
def m10_champion_3mega_dust_pf_662 : ConeProof :=
  (ConeProof.split 402 403 m10_champion_3mega_dust_pf_642 m10_champion_3mega_dust_pf_661)
def m10_champion_3mega_dust_pf_663 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_664 : ConeProof :=
  (ConeProof.farkas [(279, 1), (90, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_665 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(63, 1)]), (0, 2, 9, [(63, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_666 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_664 m10_champion_3mega_dust_pf_665)
def m10_champion_3mega_dust_pf_667 : ConeProof :=
  (ConeProof.farkas [(279, 1), (90, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_668 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(63, 1)]), (0, 2, 9, [(139, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(24, 1), (44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_669 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_667 m10_champion_3mega_dust_pf_668)
def m10_champion_3mega_dust_pf_670 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_671 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 1] [(0, 1, 1, [(117, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(63, 1)]), (0, 2, 8, [(117, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(123, 1), (307, 1)]), (1, 2, 8, [(123, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 9, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(41, 1), (42, 1)]), (3, 1, 9, [(252, 1), (35, 1), (42, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(252, 1), (42, 1)])])
def m10_champion_3mega_dust_pf_672 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 2, 3] [(0, 2, 2, [(139, 1), (317, 1)]), (0, 2, 7, [(63, 1), (8, 1)]), (0, 2, 8, [(117, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(123, 1)]), (1, 2, 8, [(417, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(39, 1), (40, 2), (41, 1)]), (3, 2, 7, [(252, 1)]), (3, 2, 8, [(240, 1)])])
def m10_champion_3mega_dust_pf_673 : ConeProof :=
  (ConeProof.split 241 240 m10_champion_3mega_dust_pf_671 m10_champion_3mega_dust_pf_672)
def m10_champion_3mega_dust_pf_674 : ConeProof :=
  (ConeProof.split 253 252 m10_champion_3mega_dust_pf_670 m10_champion_3mega_dust_pf_673)
def m10_champion_3mega_dust_pf_675 : ConeProof :=
  (ConeProof.split 416 417 m10_champion_3mega_dust_pf_669 m10_champion_3mega_dust_pf_674)
def m10_champion_3mega_dust_pf_676 : ConeProof :=
  (ConeProof.split 122 123 m10_champion_3mega_dust_pf_666 m10_champion_3mega_dust_pf_675)
def m10_champion_3mega_dust_pf_677 : ConeProof :=
  (ConeProof.farkas [(119, 1), (90, 1)] [])
def m10_champion_3mega_dust_pf_678 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(20, 1), (44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(118, 1)])])
def m10_champion_3mega_dust_pf_679 : ConeProof :=
  (ConeProof.split 119 118 m10_champion_3mega_dust_pf_677 m10_champion_3mega_dust_pf_678)
def m10_champion_3mega_dust_pf_680 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_681 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 3, 3] [(0, 1, 1, [(117, 1)]), (0, 1, 7, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(263, 1)]), (2, 1, 7, [(147, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1)]), (3, 1, 7, [(267, 1)])])
def m10_champion_3mega_dust_pf_682 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(63, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(147, 1)]), (2, 1, 8, [(149, 1)]), (2, 1, 9, [(263, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(38, 1), (39, 2), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(265, 1)]), (3, 1, 8, [(267, 1)]), (3, 1, 9, [(269, 1)])])
def m10_champion_3mega_dust_pf_683 : ConeProof :=
  (ConeProof.split 268 269 m10_champion_3mega_dust_pf_681 m10_champion_3mega_dust_pf_682)
def m10_champion_3mega_dust_pf_684 : ConeProof :=
  (ConeProof.split 266 267 m10_champion_3mega_dust_pf_680 m10_champion_3mega_dust_pf_683)
def m10_champion_3mega_dust_pf_685 : ConeProof :=
  (ConeProof.split 264 265 m10_champion_3mega_dust_pf_679 m10_champion_3mega_dust_pf_684)
def m10_champion_3mega_dust_pf_686 : ConeProof :=
  (ConeProof.split 262 263 m10_champion_3mega_dust_pf_676 m10_champion_3mega_dust_pf_685)
def m10_champion_3mega_dust_pf_687 : ConeProof :=
  (ConeProof.split 148 149 m10_champion_3mega_dust_pf_663 m10_champion_3mega_dust_pf_686)
def m10_champion_3mega_dust_pf_688 : ConeProof :=
  (ConeProof.split 146 147 m10_champion_3mega_dust_pf_662 m10_champion_3mega_dust_pf_687)
def m10_champion_3mega_dust_pf_689 : ConeProof :=
  (ConeProof.split 138 139 m10_champion_3mega_dust_pf_639 m10_champion_3mega_dust_pf_688)
def m10_champion_3mega_dust_pf_690 : ConeProof :=
  (ConeProof.split 116 117 m10_champion_3mega_dust_pf_634 m10_champion_3mega_dust_pf_689)
def m10_champion_3mega_dust_pf_691 : ConeProof :=
  (ConeProof.split 62 63 m10_champion_3mega_dust_pf_633 m10_champion_3mega_dust_pf_690)
def m10_champion_3mega_dust_pf_692 : ConeProof :=
  (ConeProof.farkas [(198, 1), (332, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_693 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 1, 3, 3, 3] [(0, 1, 1, [(12, 1), (43, 1)]), (0, 1, 6, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 6, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(39, 1)]), (3, 1, 6, [(199, 1)])])
def m10_champion_3mega_dust_pf_694 : ConeProof :=
  (ConeProof.split 198 199 m10_champion_3mega_dust_pf_692 m10_champion_3mega_dust_pf_693)
def m10_champion_3mega_dust_pf_695 : ConeProof :=
  (ConeProof.farkas [(288, 1), (338, 1)] [(34, 1), (35, 1), (41, 1)])
def m10_champion_3mega_dust_pf_696 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(289, 1)])])
def m10_champion_3mega_dust_pf_697 : ConeProof :=
  (ConeProof.split 288 289 m10_champion_3mega_dust_pf_695 m10_champion_3mega_dust_pf_696)
def m10_champion_3mega_dust_pf_698 : ConeProof :=
  (ConeProof.farkas [(288, 1), (344, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_699 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 3] [(0, 1, 1, [(14, 1), (43, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(289, 1)])])
def m10_champion_3mega_dust_pf_700 : ConeProof :=
  (ConeProof.split 288 289 m10_champion_3mega_dust_pf_698 m10_champion_3mega_dust_pf_699)
def m10_champion_3mega_dust_pf_701 : ConeProof :=
  (ConeProof.witness [3, 0, 2, 1, 1, 1, 1, 1, 1, 2] [(0, 1, 3, [(315, 1)]), (0, 1, 4, [(317, 1)]), (0, 1, 5, [(83, 1)]), (0, 1, 6, [(351, 1)]), (0, 1, 7, [(217, 1)]), (0, 1, 8, [(393, 1)]), (0, 2, 2, [(8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1), (14, 1), (15, 1)]), (0, 2, 9, [(8, 1)]), (1, 2, 2, [(24, 1)]), (1, 2, 9, [(310, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (3, 1, 3, [(321, 1)]), (3, 1, 4, [(323, 1)]), (3, 1, 5, [(91, 1)]), (3, 1, 6, [(333, 1)]), (3, 1, 7, [(339, 1)]), (3, 1, 8, [(345, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 2, 9, [(34, 1)])])
def m10_champion_3mega_dust_pf_702 : ConeProof :=
  (ConeProof.split 344 345 m10_champion_3mega_dust_pf_700 m10_champion_3mega_dust_pf_701)
def m10_champion_3mega_dust_pf_703 : ConeProof :=
  (ConeProof.split 338 339 m10_champion_3mega_dust_pf_697 m10_champion_3mega_dust_pf_702)
def m10_champion_3mega_dust_pf_704 : ConeProof :=
  (ConeProof.split 332 333 m10_champion_3mega_dust_pf_694 m10_champion_3mega_dust_pf_703)
def m10_champion_3mega_dust_pf_705 : ConeProof :=
  (ConeProof.split 90 91 m10_champion_3mega_dust_pf_691 m10_champion_3mega_dust_pf_704)
def m10_champion_3mega_dust_pf_706 : ConeProof :=
  (ConeProof.split 322 323 m10_champion_3mega_dust_pf_630 m10_champion_3mega_dust_pf_705)
def m10_champion_3mega_dust_pf_707 : ConeProof :=
  (ConeProof.split 320 321 m10_champion_3mega_dust_pf_629 m10_champion_3mega_dust_pf_706)
def m10_champion_3mega_dust_pf_708 : ConeProof :=
  (ConeProof.split 311 310 m10_champion_3mega_dust_pf_628 m10_champion_3mega_dust_pf_707)
def m10_champion_3mega_dust_pf_709 : ConeProof :=
  (ConeProof.split 392 393 m10_champion_3mega_dust_pf_627 m10_champion_3mega_dust_pf_708)
def m10_champion_3mega_dust_pf_710 : ConeProof :=
  (ConeProof.split 218 217 m10_champion_3mega_dust_pf_612 m10_champion_3mega_dust_pf_709)
def m10_champion_3mega_dust_pf_711 : ConeProof :=
  (ConeProof.split 350 351 m10_champion_3mega_dust_pf_551 m10_champion_3mega_dust_pf_710)
def m10_champion_3mega_dust_pf_712 : ConeProof :=
  (ConeProof.split 82 83 m10_champion_3mega_dust_pf_530 m10_champion_3mega_dust_pf_711)
def m10_champion_3mega_dust_pf_713 : ConeProof :=
  (ConeProof.split 316 317 m10_champion_3mega_dust_pf_493 m10_champion_3mega_dust_pf_712)
def m10_champion_3mega_dust_pf_714 : ConeProof :=
  (ConeProof.split 314 315 m10_champion_3mega_dust_pf_492 m10_champion_3mega_dust_pf_713)
def m10_champion_3mega_dust_pf_715 : ConeProof :=
  (ConeProof.farkas [(418, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_716 : ConeProof :=
  (ConeProof.farkas [(420, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_717 : ConeProof :=
  (ConeProof.farkas [(422, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_718 : ConeProof :=
  (ConeProof.farkas [(424, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_719 : ConeProof :=
  (ConeProof.farkas [(426, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_720 : ConeProof :=
  (ConeProof.farkas [(322, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_721 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(419, 1)]), (3, 0, 5, [(421, 1)]), (3, 0, 6, [(423, 1)]), (3, 0, 7, [(425, 1)]), (3, 0, 8, [(427, 1)]), (3, 0, 9, [(323, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_722 : ConeProof :=
  (ConeProof.split 322 323 m10_champion_3mega_dust_pf_720 m10_champion_3mega_dust_pf_721)
def m10_champion_3mega_dust_pf_723 : ConeProof :=
  (ConeProof.split 426 427 m10_champion_3mega_dust_pf_719 m10_champion_3mega_dust_pf_722)
def m10_champion_3mega_dust_pf_724 : ConeProof :=
  (ConeProof.split 424 425 m10_champion_3mega_dust_pf_718 m10_champion_3mega_dust_pf_723)
def m10_champion_3mega_dust_pf_725 : ConeProof :=
  (ConeProof.split 422 423 m10_champion_3mega_dust_pf_717 m10_champion_3mega_dust_pf_724)
def m10_champion_3mega_dust_pf_726 : ConeProof :=
  (ConeProof.split 420 421 m10_champion_3mega_dust_pf_716 m10_champion_3mega_dust_pf_725)
def m10_champion_3mega_dust_pf_727 : ConeProof :=
  (ConeProof.split 418 419 m10_champion_3mega_dust_pf_715 m10_champion_3mega_dust_pf_726)
def m10_champion_3mega_dust_pf_728 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_714 m10_champion_3mega_dust_pf_727)
def m10_champion_3mega_dust_pf_729 : ConeProof :=
  (ConeProof.farkas [(396, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_730 : ConeProof :=
  (ConeProof.farkas [(398, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_731 : ConeProof :=
  (ConeProof.farkas [(158, 1), (106, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_732 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_733 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_731 m10_champion_3mega_dust_pf_732)
def m10_champion_3mega_dust_pf_734 : ConeProof :=
  (ConeProof.farkas [(131, 1), (112, 1)] [])
def m10_champion_3mega_dust_pf_735 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 0, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 6, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 6, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(39, 1)]), (3, 0, 6, [(130, 1)])])
def m10_champion_3mega_dust_pf_736 : ConeProof :=
  (ConeProof.split 131 130 m10_champion_3mega_dust_pf_734 m10_champion_3mega_dust_pf_735)
def m10_champion_3mega_dust_pf_737 : ConeProof :=
  (ConeProof.farkas [(133, 1), (114, 1)] [])
def m10_champion_3mega_dust_pf_738 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 0, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(22, 1), (44, 1)]), (1, 0, 7, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(31, 1), (45, 1)]), (2, 0, 7, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(40, 1)]), (3, 0, 7, [(132, 1)])])
def m10_champion_3mega_dust_pf_739 : ConeProof :=
  (ConeProof.split 133 132 m10_champion_3mega_dust_pf_737 m10_champion_3mega_dust_pf_738)
def m10_champion_3mega_dust_pf_740 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 0, 2, 1] [(0, 1, 1, [(14, 1), (15, 1)]), (0, 1, 9, [(313, 1), (15, 1)]), (0, 2, 2, [(14, 1)]), (0, 2, 8, [(313, 1), (8, 1), (15, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 2, 2, [(23, 1), (44, 1)]), (1, 2, 8, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(25, 1), (26, 1)]), (3, 0, 3, [(397, 1)]), (3, 0, 4, [(399, 1)]), (3, 0, 5, [(107, 1)]), (3, 0, 6, [(113, 1)]), (3, 0, 7, [(115, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1)]), (3, 2, 8, [(34, 1)])])
def m10_champion_3mega_dust_pf_741 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_739 m10_champion_3mega_dust_pf_740)
def m10_champion_3mega_dust_pf_742 : ConeProof :=
  (ConeProof.split 112 113 m10_champion_3mega_dust_pf_736 m10_champion_3mega_dust_pf_741)
def m10_champion_3mega_dust_pf_743 : ConeProof :=
  (ConeProof.split 106 107 m10_champion_3mega_dust_pf_733 m10_champion_3mega_dust_pf_742)
def m10_champion_3mega_dust_pf_744 : ConeProof :=
  (ConeProof.split 398 399 m10_champion_3mega_dust_pf_730 m10_champion_3mega_dust_pf_743)
def m10_champion_3mega_dust_pf_745 : ConeProof :=
  (ConeProof.split 396 397 m10_champion_3mega_dust_pf_729 m10_champion_3mega_dust_pf_744)
def m10_champion_3mega_dust_pf_746 : ConeProof :=
  (ConeProof.farkas [(418, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_747 : ConeProof :=
  (ConeProof.farkas [(420, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_748 : ConeProof :=
  (ConeProof.farkas [(422, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_749 : ConeProof :=
  (ConeProof.farkas [(424, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_750 : ConeProof :=
  (ConeProof.farkas [(426, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_751 : ConeProof :=
  (ConeProof.farkas [(322, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_752 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(419, 1)]), (3, 0, 5, [(421, 1)]), (3, 0, 6, [(423, 1)]), (3, 0, 7, [(425, 1)]), (3, 0, 8, [(427, 1)]), (3, 0, 9, [(323, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_753 : ConeProof :=
  (ConeProof.split 322 323 m10_champion_3mega_dust_pf_751 m10_champion_3mega_dust_pf_752)
def m10_champion_3mega_dust_pf_754 : ConeProof :=
  (ConeProof.split 426 427 m10_champion_3mega_dust_pf_750 m10_champion_3mega_dust_pf_753)
def m10_champion_3mega_dust_pf_755 : ConeProof :=
  (ConeProof.split 424 425 m10_champion_3mega_dust_pf_749 m10_champion_3mega_dust_pf_754)
def m10_champion_3mega_dust_pf_756 : ConeProof :=
  (ConeProof.split 422 423 m10_champion_3mega_dust_pf_748 m10_champion_3mega_dust_pf_755)
def m10_champion_3mega_dust_pf_757 : ConeProof :=
  (ConeProof.split 420 421 m10_champion_3mega_dust_pf_747 m10_champion_3mega_dust_pf_756)
def m10_champion_3mega_dust_pf_758 : ConeProof :=
  (ConeProof.split 418 419 m10_champion_3mega_dust_pf_746 m10_champion_3mega_dust_pf_757)
def m10_champion_3mega_dust_pf_759 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_745 m10_champion_3mega_dust_pf_758)
def m10_champion_3mega_dust_pf_760 : ConeProof :=
  (ConeProof.farkas [(434, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_761 : ConeProof :=
  (ConeProof.farkas [(424, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_762 : ConeProof :=
  (ConeProof.farkas [(436, 1), (86, 1)] [(34, 1), (35, 1), (39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_763 : ConeProof :=
  (ConeProof.farkas [(438, 1), (86, 1)] [(34, 1), (39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_764 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 1, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(7, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1), (41, 1)]), (3, 1, 8, [(437, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(439, 1)])])
def m10_champion_3mega_dust_pf_765 : ConeProof :=
  (ConeProof.split 438 439 m10_champion_3mega_dust_pf_763 m10_champion_3mega_dust_pf_764)
def m10_champion_3mega_dust_pf_766 : ConeProof :=
  (ConeProof.split 436 437 m10_champion_3mega_dust_pf_762 m10_champion_3mega_dust_pf_765)
def m10_champion_3mega_dust_pf_767 : ConeProof :=
  (ConeProof.farkas [(277, 1), (440, 1)] [(34, 1), (41, 1)])
def m10_champion_3mega_dust_pf_768 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 3] [(0, 2, 2, [(313, 1), (43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(276, 1)])])
def m10_champion_3mega_dust_pf_769 : ConeProof :=
  (ConeProof.split 277 276 m10_champion_3mega_dust_pf_767 m10_champion_3mega_dust_pf_768)
def m10_champion_3mega_dust_pf_770 : ConeProof :=
  (ConeProof.farkas [(277, 1), (442, 1)] [(34, 1)])
def m10_champion_3mega_dust_pf_771 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 3] [(0, 2, 2, [(43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(23, 1), (44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(276, 1)])])
def m10_champion_3mega_dust_pf_772 : ConeProof :=
  (ConeProof.split 277 276 m10_champion_3mega_dust_pf_770 m10_champion_3mega_dust_pf_771)
def m10_champion_3mega_dust_pf_773 : ConeProof :=
  (ConeProof.farkas [(277, 1), (338, 1)] [(34, 1), (41, 1)])
def m10_champion_3mega_dust_pf_774 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 3] [(0, 2, 2, [(14, 1), (43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(276, 1)])])
def m10_champion_3mega_dust_pf_775 : ConeProof :=
  (ConeProof.split 277 276 m10_champion_3mega_dust_pf_773 m10_champion_3mega_dust_pf_774)
def m10_champion_3mega_dust_pf_776 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 0] [(0, 2, 2, [(13, 1)]), (0, 2, 7, [(429, 1), (8, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(435, 1)]), (3, 0, 4, [(425, 1)]), (3, 0, 5, [(87, 1)]), (3, 0, 6, [(441, 1)]), (3, 0, 8, [(443, 1)]), (3, 0, 9, [(339, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_777 : ConeProof :=
  (ConeProof.split 338 339 m10_champion_3mega_dust_pf_775 m10_champion_3mega_dust_pf_776)
def m10_champion_3mega_dust_pf_778 : ConeProof :=
  (ConeProof.split 442 443 m10_champion_3mega_dust_pf_772 m10_champion_3mega_dust_pf_777)
def m10_champion_3mega_dust_pf_779 : ConeProof :=
  (ConeProof.split 440 441 m10_champion_3mega_dust_pf_769 m10_champion_3mega_dust_pf_778)
def m10_champion_3mega_dust_pf_780 : ConeProof :=
  (ConeProof.split 86 87 m10_champion_3mega_dust_pf_766 m10_champion_3mega_dust_pf_779)
def m10_champion_3mega_dust_pf_781 : ConeProof :=
  (ConeProof.split 424 425 m10_champion_3mega_dust_pf_761 m10_champion_3mega_dust_pf_780)
def m10_champion_3mega_dust_pf_782 : ConeProof :=
  (ConeProof.split 434 435 m10_champion_3mega_dust_pf_760 m10_champion_3mega_dust_pf_781)
def m10_champion_3mega_dust_pf_783 : ConeProof :=
  (ConeProof.farkas [(418, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_784 : ConeProof :=
  (ConeProof.farkas [(420, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_785 : ConeProof :=
  (ConeProof.farkas [(422, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_786 : ConeProof :=
  (ConeProof.farkas [(424, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_787 : ConeProof :=
  (ConeProof.farkas [(426, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_788 : ConeProof :=
  (ConeProof.farkas [(322, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_789 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 0, 0] [(0, 2, 2, [(10, 1)]), (0, 2, 4, [(65, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 0, 9, [(45, 1)]), (3, 0, 3, [(419, 1)]), (3, 0, 5, [(421, 1)]), (3, 0, 6, [(423, 1)]), (3, 0, 7, [(425, 1)]), (3, 0, 8, [(427, 1)]), (3, 0, 9, [(323, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_790 : ConeProof :=
  (ConeProof.split 322 323 m10_champion_3mega_dust_pf_788 m10_champion_3mega_dust_pf_789)
def m10_champion_3mega_dust_pf_791 : ConeProof :=
  (ConeProof.split 426 427 m10_champion_3mega_dust_pf_787 m10_champion_3mega_dust_pf_790)
def m10_champion_3mega_dust_pf_792 : ConeProof :=
  (ConeProof.split 424 425 m10_champion_3mega_dust_pf_786 m10_champion_3mega_dust_pf_791)
def m10_champion_3mega_dust_pf_793 : ConeProof :=
  (ConeProof.split 422 423 m10_champion_3mega_dust_pf_785 m10_champion_3mega_dust_pf_792)
def m10_champion_3mega_dust_pf_794 : ConeProof :=
  (ConeProof.split 420 421 m10_champion_3mega_dust_pf_784 m10_champion_3mega_dust_pf_793)
def m10_champion_3mega_dust_pf_795 : ConeProof :=
  (ConeProof.split 418 419 m10_champion_3mega_dust_pf_783 m10_champion_3mega_dust_pf_794)
def m10_champion_3mega_dust_pf_796 : ConeProof :=
  (ConeProof.split 64 65 m10_champion_3mega_dust_pf_782 m10_champion_3mega_dust_pf_795)
def m10_champion_3mega_dust_pf_797 : ConeProof :=
  (ConeProof.farkas [(444, 1)] [(433, 1), (8, 1)])
def m10_champion_3mega_dust_pf_798 : ConeProof :=
  (ConeProof.farkas [(446, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_799 : ConeProof :=
  (ConeProof.farkas [(448, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_800 : ConeProof :=
  (ConeProof.farkas [(450, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_801 : ConeProof :=
  (ConeProof.farkas [(452, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_802 : ConeProof :=
  (ConeProof.farkas [(398, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_803 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 2, 0, 0, 0, 1, 0] [(0, 1, 1, [(14, 1)]), (0, 1, 8, [(433, 1)]), (0, 2, 2, [(10, 1)]), (0, 2, 4, [(445, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 7, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(19, 1), (44, 1)]), (1, 2, 4, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 7, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 8, [(25, 1), (26, 1)]), (3, 0, 3, [(447, 1)]), (3, 0, 5, [(449, 1)]), (3, 0, 6, [(451, 1)]), (3, 0, 7, [(453, 1)]), (3, 0, 9, [(399, 1)]), (3, 1, 1, [(34, 1), (35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1)]), (3, 1, 8, [(34, 1), (35, 1)]), (3, 2, 2, [(34, 1), (35, 1), (36, 1), (37, 1)]), (3, 2, 4, [(34, 1)])])
def m10_champion_3mega_dust_pf_804 : ConeProof :=
  (ConeProof.split 398 399 m10_champion_3mega_dust_pf_802 m10_champion_3mega_dust_pf_803)
def m10_champion_3mega_dust_pf_805 : ConeProof :=
  (ConeProof.split 452 453 m10_champion_3mega_dust_pf_801 m10_champion_3mega_dust_pf_804)
def m10_champion_3mega_dust_pf_806 : ConeProof :=
  (ConeProof.split 450 451 m10_champion_3mega_dust_pf_800 m10_champion_3mega_dust_pf_805)
def m10_champion_3mega_dust_pf_807 : ConeProof :=
  (ConeProof.split 448 449 m10_champion_3mega_dust_pf_799 m10_champion_3mega_dust_pf_806)
def m10_champion_3mega_dust_pf_808 : ConeProof :=
  (ConeProof.split 446 447 m10_champion_3mega_dust_pf_798 m10_champion_3mega_dust_pf_807)
def m10_champion_3mega_dust_pf_809 : ConeProof :=
  (ConeProof.split 444 445 m10_champion_3mega_dust_pf_797 m10_champion_3mega_dust_pf_808)
def m10_champion_3mega_dust_pf_810 : ConeProof :=
  (ConeProof.split 432 433 m10_champion_3mega_dust_pf_796 m10_champion_3mega_dust_pf_809)
def m10_champion_3mega_dust_pf_811 : ConeProof :=
  (ConeProof.farkas [(456, 1), (46, 1)] [(35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_812 : ConeProof :=
  (ConeProof.farkas [(458, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_813 : ConeProof :=
  (ConeProof.farkas [(292, 2)] [(313, 1), (7, 1), (15, 2), (43, 1)])
def m10_champion_3mega_dust_pf_814 : ConeProof :=
  (ConeProof.farkas [(324, 1)] [(313, 1), (43, 1)])
def m10_champion_3mega_dust_pf_815 : ConeProof :=
  (ConeProof.farkas [(70, 1), (127, 1)] [(39, 1), (40, 1)])
def m10_champion_3mega_dust_pf_816 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 3, 3] [(0, 2, 2, [(13, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(71, 1)])])
def m10_champion_3mega_dust_pf_817 : ConeProof :=
  (ConeProof.split 70 71 m10_champion_3mega_dust_pf_815 m10_champion_3mega_dust_pf_816)
def m10_champion_3mega_dust_pf_818 : ConeProof :=
  (ConeProof.farkas [(126, 1), (127, 1)] [])
def m10_champion_3mega_dust_pf_819 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 2, 3, 3, 3, 3] [(0, 2, 2, [(11, 1), (43, 1)]), (0, 2, 5, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 5, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 2, 2, [(38, 1)]), (3, 2, 5, [(127, 1)])])
def m10_champion_3mega_dust_pf_820 : ConeProof :=
  (ConeProof.split 126 127 m10_champion_3mega_dust_pf_818 m10_champion_3mega_dust_pf_819)
def m10_champion_3mega_dust_pf_821 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_822 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 2, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(293, 1)]), (0, 1, 9, [(325, 1)]), (0, 2, 2, [(429, 1), (43, 1)]), (0, 2, 7, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 8, [(431, 1), (33, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(39, 1), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(327, 1)]), (3, 1, 9, [(329, 1)]), (3, 2, 2, [(40, 1)]), (3, 2, 7, [(331, 1)])])
def m10_champion_3mega_dust_pf_823 : ConeProof :=
  (ConeProof.split 330 331 m10_champion_3mega_dust_pf_821 m10_champion_3mega_dust_pf_822)
def m10_champion_3mega_dust_pf_824 : ConeProof :=
  (ConeProof.split 328 329 m10_champion_3mega_dust_pf_820 m10_champion_3mega_dust_pf_823)
def m10_champion_3mega_dust_pf_825 : ConeProof :=
  (ConeProof.split 326 327 m10_champion_3mega_dust_pf_817 m10_champion_3mega_dust_pf_824)
def m10_champion_3mega_dust_pf_826 : ConeProof :=
  (ConeProof.split 324 325 m10_champion_3mega_dust_pf_814 m10_champion_3mega_dust_pf_825)
def m10_champion_3mega_dust_pf_827 : ConeProof :=
  (ConeProof.split 292 293 m10_champion_3mega_dust_pf_813 m10_champion_3mega_dust_pf_826)
def m10_champion_3mega_dust_pf_828 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_829 : ConeProof :=
  (ConeProof.farkas [(279, 1), (71, 1)] [(41, 1), (42, 1)])
def m10_champion_3mega_dust_pf_830 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 2] [(0, 2, 2, [(15, 1), (43, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(278, 1)])])
def m10_champion_3mega_dust_pf_831 : ConeProof :=
  (ConeProof.split 279 278 m10_champion_3mega_dust_pf_829 m10_champion_3mega_dust_pf_830)
def m10_champion_3mega_dust_pf_832 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_833 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 0, 1] [(0, 1, 1, [(15, 1)]), (0, 1, 9, [(429, 1), (15, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(429, 1), (8, 1), (15, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 8, [(44, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 8, [(45, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(431, 1)]), (3, 0, 3, [(457, 1), (34, 1)]), (3, 0, 4, [(459, 1), (34, 1)]), (3, 0, 5, [(126, 1), (34, 1)]), (3, 0, 6, [(275, 1), (34, 1)]), (3, 0, 8, [(277, 1), (34, 1)]), (3, 1, 1, [(126, 1), (34, 1), (42, 1)]), (3, 1, 9, [(34, 1), (35, 1)]), (3, 2, 2, [(277, 1), (34, 1), (40, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_834 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 2, 2, 2, 2] [(0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (0, 2, 9, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (1, 2, 9, [(44, 1)]), (3, 2, 3, [(457, 1)]), (3, 2, 4, [(459, 1)]), (3, 2, 5, [(126, 1)]), (3, 2, 6, [(275, 1)]), (3, 2, 7, [(70, 1)]), (3, 2, 8, [(277, 1)]), (3, 2, 9, [(279, 1)])])
def m10_champion_3mega_dust_pf_835 : ConeProof :=
  (ConeProof.split 278 279 m10_champion_3mega_dust_pf_833 m10_champion_3mega_dust_pf_834)
def m10_champion_3mega_dust_pf_836 : ConeProof :=
  (ConeProof.split 276 277 m10_champion_3mega_dust_pf_832 m10_champion_3mega_dust_pf_835)
def m10_champion_3mega_dust_pf_837 : ConeProof :=
  (ConeProof.split 71 70 m10_champion_3mega_dust_pf_831 m10_champion_3mega_dust_pf_836)
def m10_champion_3mega_dust_pf_838 : ConeProof :=
  (ConeProof.split 274 275 m10_champion_3mega_dust_pf_828 m10_champion_3mega_dust_pf_837)
def m10_champion_3mega_dust_pf_839 : ConeProof :=
  (ConeProof.split 127 126 m10_champion_3mega_dust_pf_827 m10_champion_3mega_dust_pf_838)
def m10_champion_3mega_dust_pf_840 : ConeProof :=
  (ConeProof.split 458 459 m10_champion_3mega_dust_pf_812 m10_champion_3mega_dust_pf_839)
def m10_champion_3mega_dust_pf_841 : ConeProof :=
  (ConeProof.split 456 457 m10_champion_3mega_dust_pf_811 m10_champion_3mega_dust_pf_840)
def m10_champion_3mega_dust_pf_842 : ConeProof :=
  (ConeProof.farkas [(460, 1), (46, 1)] [(34, 1), (35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_843 : ConeProof :=
  (ConeProof.farkas [(452, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_844 : ConeProof :=
  (ConeProof.farkas [(116, 3)] [(429, 1), (313, 1), (7, 1), (15, 3), (43, 2)])
def m10_champion_3mega_dust_pf_845 : ConeProof :=
  (ConeProof.farkas [(138, 2)] [(117, 1), (313, 1), (43, 1)])
def m10_champion_3mega_dust_pf_846 : ConeProof :=
  (ConeProof.farkas [(91, 1), (462, 1)] [(42, 1)])
def m10_champion_3mega_dust_pf_847 : ConeProof :=
  (ConeProof.farkas [(342, 1), (462, 1)] [(34, 1), (42, 1)])
def m10_champion_3mega_dust_pf_848 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 3, 2] [(0, 2, 2, [(117, 1)]), (0, 2, 9, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 9, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 0, 0, [(29, 1), (45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(90, 1)]), (3, 2, 2, [(42, 1)]), (3, 2, 9, [(343, 1)])])
def m10_champion_3mega_dust_pf_849 : ConeProof :=
  (ConeProof.split 342 343 m10_champion_3mega_dust_pf_847 m10_champion_3mega_dust_pf_848)
def m10_champion_3mega_dust_pf_850 : ConeProof :=
  (ConeProof.split 91 90 m10_champion_3mega_dust_pf_846 m10_champion_3mega_dust_pf_849)
def m10_champion_3mega_dust_pf_851 : ConeProof :=
  (ConeProof.farkas [(119, 1), (462, 1)] [])
def m10_champion_3mega_dust_pf_852 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(29, 1), (45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(118, 1)])])
def m10_champion_3mega_dust_pf_853 : ConeProof :=
  (ConeProof.split 119 118 m10_champion_3mega_dust_pf_851 m10_champion_3mega_dust_pf_852)
def m10_champion_3mega_dust_pf_854 : ConeProof :=
  (ConeProof.farkas [(119, 1), (462, 1)] [])
def m10_champion_3mega_dust_pf_855 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(29, 1), (45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(118, 1)])])
def m10_champion_3mega_dust_pf_856 : ConeProof :=
  (ConeProof.split 119 118 m10_champion_3mega_dust_pf_854 m10_champion_3mega_dust_pf_855)
def m10_champion_3mega_dust_pf_857 : ConeProof :=
  (ConeProof.farkas [(108, 1), (462, 1)] [(39, 1)])
def m10_champion_3mega_dust_pf_858 : ConeProof :=
  (ConeProof.farkas [(110, 1), (462, 1)] [(34, 1), (39, 1)])
def m10_champion_3mega_dust_pf_859 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 0, 3, 2, 3] [(0, 2, 2, [(313, 1), (43, 1)]), (0, 2, 8, [(7, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(21, 1), (44, 1)]), (1, 0, 6, [(16, 1), (17, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(45, 1)]), (2, 0, 6, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(39, 1)]), (3, 0, 6, [(109, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(111, 1)])])
def m10_champion_3mega_dust_pf_860 : ConeProof :=
  (ConeProof.split 110 111 m10_champion_3mega_dust_pf_858 m10_champion_3mega_dust_pf_859)
def m10_champion_3mega_dust_pf_861 : ConeProof :=
  (ConeProof.split 108 109 m10_champion_3mega_dust_pf_857 m10_champion_3mega_dust_pf_860)
def m10_champion_3mega_dust_pf_862 : ConeProof :=
  (ConeProof.farkas [(463, 1), (462, 1)] [])
def m10_champion_3mega_dust_pf_863 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(147, 1)]), (2, 1, 8, [(147, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(40, 1), (41, 2), (42, 1)]), (3, 1, 8, [(462, 1), (34, 1), (35, 1), (39, 1), (40, 1), (41, 2), (42, 2)]), (3, 1, 9, [(462, 1), (34, 1), (35, 1), (39, 1), (40, 1), (41, 2), (42, 1)])])
def m10_champion_3mega_dust_pf_864 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 2, 3] [(0, 1, 1, [(117, 1)]), (0, 1, 7, [(7, 1)]), (0, 2, 2, [(14, 1), (43, 1)]), (0, 2, 8, [(117, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 2, 2, [(123, 1), (51, 1)]), (1, 2, 8, [(123, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(31, 1), (45, 1)]), (2, 1, 7, [(149, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1)]), (3, 1, 7, [(465, 1), (35, 1)]), (3, 2, 2, [(465, 1)]), (3, 2, 8, [(465, 1)])])
def m10_champion_3mega_dust_pf_865 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 0, 3, 2, 2, 3] [(0, 2, 2, [(43, 1)]), (0, 2, 7, [(139, 1), (8, 1)]), (0, 2, 8, [(139, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 0, 0, [(44, 1)]), (1, 0, 5, [(16, 1), (17, 1)]), (1, 2, 2, [(44, 1)]), (1, 2, 7, [(123, 1)]), (1, 2, 8, [(417, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 0, 0, [(29, 1), (45, 1)]), (2, 0, 5, [(25, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 0, 0, [(38, 1)]), (3, 0, 5, [(462, 1)]), (3, 2, 2, [(38, 1), (39, 1), (40, 2), (41, 1)]), (3, 2, 7, [(465, 1)]), (3, 2, 8, [(467, 1)])])
def m10_champion_3mega_dust_pf_866 : ConeProof :=
  (ConeProof.split 466 467 m10_champion_3mega_dust_pf_864 m10_champion_3mega_dust_pf_865)
def m10_champion_3mega_dust_pf_867 : ConeProof :=
  (ConeProof.split 464 465 m10_champion_3mega_dust_pf_863 m10_champion_3mega_dust_pf_866)
def m10_champion_3mega_dust_pf_868 : ConeProof :=
  (ConeProof.split 463 462 m10_champion_3mega_dust_pf_862 m10_champion_3mega_dust_pf_867)
def m10_champion_3mega_dust_pf_869 : ConeProof :=
  (ConeProof.split 416 417 m10_champion_3mega_dust_pf_861 m10_champion_3mega_dust_pf_868)
def m10_champion_3mega_dust_pf_870 : ConeProof :=
  (ConeProof.split 122 123 m10_champion_3mega_dust_pf_856 m10_champion_3mega_dust_pf_869)
def m10_champion_3mega_dust_pf_871 : ConeProof :=
  (ConeProof.farkas [(288, 1), (462, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_872 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 3] [(0, 1, 1, [(313, 1), (43, 1)]), (0, 1, 8, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(32, 1), (45, 1)]), (2, 1, 8, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(41, 1)]), (3, 1, 8, [(289, 1)])])
def m10_champion_3mega_dust_pf_873 : ConeProof :=
  (ConeProof.split 288 289 m10_champion_3mega_dust_pf_871 m10_champion_3mega_dust_pf_872)
def m10_champion_3mega_dust_pf_874 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_875 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(147, 1), (33, 1)]), (2, 1, 9, [(455, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(265, 1)]), (3, 1, 9, [(265, 1)])])
def m10_champion_3mega_dust_pf_876 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 7, [(313, 1), (15, 1), (43, 1)]), (0, 1, 8, [(117, 1)]), (0, 1, 9, [(139, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(147, 1)]), (2, 1, 8, [(149, 1)]), (2, 1, 9, [(263, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (3, 1, 1, [(38, 1), (39, 2), (40, 3), (41, 2), (42, 1)]), (3, 1, 7, [(265, 1)]), (3, 1, 8, [(267, 1)]), (3, 1, 9, [(269, 1)])])
def m10_champion_3mega_dust_pf_877 : ConeProof :=
  (ConeProof.split 268 269 m10_champion_3mega_dust_pf_875 m10_champion_3mega_dust_pf_876)
def m10_champion_3mega_dust_pf_878 : ConeProof :=
  (ConeProof.split 266 267 m10_champion_3mega_dust_pf_874 m10_champion_3mega_dust_pf_877)
def m10_champion_3mega_dust_pf_879 : ConeProof :=
  (ConeProof.split 264 265 m10_champion_3mega_dust_pf_873 m10_champion_3mega_dust_pf_878)
def m10_champion_3mega_dust_pf_880 : ConeProof :=
  (ConeProof.split 262 263 m10_champion_3mega_dust_pf_870 m10_champion_3mega_dust_pf_879)
def m10_champion_3mega_dust_pf_881 : ConeProof :=
  (ConeProof.split 148 149 m10_champion_3mega_dust_pf_853 m10_champion_3mega_dust_pf_880)
def m10_champion_3mega_dust_pf_882 : ConeProof :=
  (ConeProof.split 146 147 m10_champion_3mega_dust_pf_850 m10_champion_3mega_dust_pf_881)
def m10_champion_3mega_dust_pf_883 : ConeProof :=
  (ConeProof.split 138 139 m10_champion_3mega_dust_pf_845 m10_champion_3mega_dust_pf_882)
def m10_champion_3mega_dust_pf_884 : ConeProof :=
  (ConeProof.split 116 117 m10_champion_3mega_dust_pf_844 m10_champion_3mega_dust_pf_883)
def m10_champion_3mega_dust_pf_885 : ConeProof :=
  (ConeProof.farkas [(292, 2)] [(313, 1), (7, 1), (15, 2), (43, 1)])
def m10_champion_3mega_dust_pf_886 : ConeProof :=
  (ConeProof.farkas [(324, 2)] [(313, 1), (7, 1), (43, 1)])
def m10_champion_3mega_dust_pf_887 : ConeProof :=
  (ConeProof.farkas [(284, 1), (468, 1)] [(34, 1), (35, 1), (40, 1), (41, 2), (42, 2)])
def m10_champion_3mega_dust_pf_888 : ConeProof :=
  (ConeProof.farkas [(286, 2), (468, 1)] [(285, 1), (34, 1), (35, 1), (40, 1), (41, 2)])
def m10_champion_3mega_dust_pf_889 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(293, 1)]), (0, 1, 9, [(325, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 8, [(431, 1), (33, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(40, 1), (41, 2), (42, 1)]), (3, 1, 8, [(285, 1)]), (3, 1, 9, [(287, 1)])])
def m10_champion_3mega_dust_pf_890 : ConeProof :=
  (ConeProof.split 286 287 m10_champion_3mega_dust_pf_888 m10_champion_3mega_dust_pf_889)
def m10_champion_3mega_dust_pf_891 : ConeProof :=
  (ConeProof.split 284 285 m10_champion_3mega_dust_pf_887 m10_champion_3mega_dust_pf_890)
def m10_champion_3mega_dust_pf_892 : ConeProof :=
  (ConeProof.split 324 325 m10_champion_3mega_dust_pf_886 m10_champion_3mega_dust_pf_891)
def m10_champion_3mega_dust_pf_893 : ConeProof :=
  (ConeProof.split 292 293 m10_champion_3mega_dust_pf_885 m10_champion_3mega_dust_pf_892)
def m10_champion_3mega_dust_pf_894 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_895 : ConeProof :=
  (ConeProof.farkas [(470, 1), (46, 1)] [(34, 1), (35, 1)])
def m10_champion_3mega_dust_pf_896 : ConeProof :=
  (ConeProof.farkas [(292, 2)] [(313, 1), (7, 1), (15, 2), (43, 1)])
def m10_champion_3mega_dust_pf_897 : ConeProof :=
  (ConeProof.farkas [(324, 2)] [(313, 1), (7, 1), (43, 1)])
def m10_champion_3mega_dust_pf_898 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_899 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_900 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_901 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 2, 1, 0] [(0, 1, 1, [(313, 1)]), (0, 1, 8, [(313, 1)]), (0, 2, 2, [(13, 1)]), (0, 2, 7, [(313, 1), (8, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 9, [(44, 1)]), (1, 2, 2, [(22, 1), (44, 1)]), (1, 2, 7, [(16, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(431, 1)]), (2, 1, 8, [(431, 1)]), (3, 0, 3, [(461, 1)]), (3, 0, 4, [(453, 1)]), (3, 0, 5, [(463, 1)]), (3, 0, 6, [(469, 1)]), (3, 0, 9, [(115, 1)]), (3, 1, 1, [(471, 1)]), (3, 1, 8, [(34, 1), (35, 1)]), (3, 2, 2, [(471, 1)]), (3, 2, 7, [(34, 1)])])
def m10_champion_3mega_dust_pf_902 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_903 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_904 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_905 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1)]), (3, 1, 4, [(46, 1)]), (3, 1, 5, [(57, 1)]), (3, 1, 6, [(198, 1)]), (3, 1, 7, [(144, 1)]), (3, 1, 8, [(288, 1)]), (3, 1, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_906 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_904 m10_champion_3mega_dust_pf_905)
def m10_champion_3mega_dust_pf_907 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_903 m10_champion_3mega_dust_pf_906)
def m10_champion_3mega_dust_pf_908 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_902 m10_champion_3mega_dust_pf_907)
def m10_champion_3mega_dust_pf_909 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_901 m10_champion_3mega_dust_pf_908)
def m10_champion_3mega_dust_pf_910 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_900 m10_champion_3mega_dust_pf_909)
def m10_champion_3mega_dust_pf_911 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_899 m10_champion_3mega_dust_pf_910)
def m10_champion_3mega_dust_pf_912 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_898 m10_champion_3mega_dust_pf_911)
def m10_champion_3mega_dust_pf_913 : ConeProof :=
  (ConeProof.farkas [(478, 1), (46, 1)] [(35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_914 : ConeProof :=
  (ConeProof.farkas [(480, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_915 : ConeProof :=
  (ConeProof.farkas [(334, 1), (343, 1)] [(35, 1), (39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_916 : ConeProof :=
  (ConeProof.farkas [(336, 1), (343, 1)] [(39, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_917 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 2, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 2, [(313, 1), (43, 1)]), (0, 2, 8, [(325, 1), (8, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (1, 2, 2, [(23, 1), (44, 1)]), (1, 2, 8, [(16, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (2, 1, 1, [(475, 1), (45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (3, 1, 1, [(41, 1), (42, 1)]), (3, 1, 9, [(335, 1)]), (3, 2, 2, [(41, 1)]), (3, 2, 8, [(337, 1)])])
def m10_champion_3mega_dust_pf_918 : ConeProof :=
  (ConeProof.split 336 337 m10_champion_3mega_dust_pf_916 m10_champion_3mega_dust_pf_917)
def m10_champion_3mega_dust_pf_919 : ConeProof :=
  (ConeProof.split 334 335 m10_champion_3mega_dust_pf_915 m10_champion_3mega_dust_pf_918)
def m10_champion_3mega_dust_pf_920 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_921 : ConeProof :=
  (ConeProof.farkas [(158, 1), (482, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_922 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(293, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(475, 1), (45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_923 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_921 m10_champion_3mega_dust_pf_922)
def m10_champion_3mega_dust_pf_924 : ConeProof :=
  (ConeProof.farkas [(158, 1), (337, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_925 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(293, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_926 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_924 m10_champion_3mega_dust_pf_925)
def m10_champion_3mega_dust_pf_927 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 2, 2, 2, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (2, 1, 1, [(33, 1)]), (2, 1, 9, [(475, 1)]), (3, 1, 1, [(35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(35, 1)]), (3, 2, 3, [(479, 1)]), (3, 2, 4, [(481, 1)]), (3, 2, 5, [(342, 1)]), (3, 2, 6, [(382, 1)]), (3, 2, 7, [(483, 1)]), (3, 2, 8, [(336, 1)])])
def m10_champion_3mega_dust_pf_928 : ConeProof :=
  (ConeProof.split 337 336 m10_champion_3mega_dust_pf_926 m10_champion_3mega_dust_pf_927)
def m10_champion_3mega_dust_pf_929 : ConeProof :=
  (ConeProof.split 482 483 m10_champion_3mega_dust_pf_923 m10_champion_3mega_dust_pf_928)
def m10_champion_3mega_dust_pf_930 : ConeProof :=
  (ConeProof.split 383 382 m10_champion_3mega_dust_pf_920 m10_champion_3mega_dust_pf_929)
def m10_champion_3mega_dust_pf_931 : ConeProof :=
  (ConeProof.split 343 342 m10_champion_3mega_dust_pf_919 m10_champion_3mega_dust_pf_930)
def m10_champion_3mega_dust_pf_932 : ConeProof :=
  (ConeProof.split 480 481 m10_champion_3mega_dust_pf_914 m10_champion_3mega_dust_pf_931)
def m10_champion_3mega_dust_pf_933 : ConeProof :=
  (ConeProof.split 478 479 m10_champion_3mega_dust_pf_913 m10_champion_3mega_dust_pf_932)
def m10_champion_3mega_dust_pf_934 : ConeProof :=
  (ConeProof.farkas [(478, 1), (46, 1)] [(35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_935 : ConeProof :=
  (ConeProof.farkas [(480, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_936 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_937 : ConeProof :=
  (ConeProof.farkas [(144, 1), (383, 1)] [(35, 1), (40, 1)])
def m10_champion_3mega_dust_pf_938 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 1, 3, 3] [(0, 1, 1, [(13, 1), (43, 1)]), (0, 1, 7, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(31, 1), (45, 1)]), (2, 1, 7, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(40, 1)]), (3, 1, 7, [(145, 1)])])
def m10_champion_3mega_dust_pf_939 : ConeProof :=
  (ConeProof.split 144 145 m10_champion_3mega_dust_pf_937 m10_champion_3mega_dust_pf_938)
def m10_champion_3mega_dust_pf_940 : ConeProof :=
  (ConeProof.farkas [(158, 1), (482, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_941 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(293, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(33, 1), (45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_942 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_940 m10_champion_3mega_dust_pf_941)
def m10_champion_3mega_dust_pf_943 : ConeProof :=
  (ConeProof.farkas [(158, 1), (337, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_944 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_945 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_943 m10_champion_3mega_dust_pf_944)
def m10_champion_3mega_dust_pf_946 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 2, 2, 2, 1] [(0, 1, 1, [(293, 1)]), (0, 1, 9, [(7, 1)]), (0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (2, 1, 1, [(33, 1)]), (2, 1, 9, [(475, 1)]), (3, 1, 1, [(35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(35, 1)]), (3, 2, 3, [(479, 1)]), (3, 2, 4, [(481, 1)]), (3, 2, 5, [(342, 1)]), (3, 2, 6, [(382, 1)]), (3, 2, 7, [(483, 1)]), (3, 2, 8, [(336, 1)])])
def m10_champion_3mega_dust_pf_947 : ConeProof :=
  (ConeProof.split 337 336 m10_champion_3mega_dust_pf_945 m10_champion_3mega_dust_pf_946)
def m10_champion_3mega_dust_pf_948 : ConeProof :=
  (ConeProof.split 482 483 m10_champion_3mega_dust_pf_942 m10_champion_3mega_dust_pf_947)
def m10_champion_3mega_dust_pf_949 : ConeProof :=
  (ConeProof.split 383 382 m10_champion_3mega_dust_pf_939 m10_champion_3mega_dust_pf_948)
def m10_champion_3mega_dust_pf_950 : ConeProof :=
  (ConeProof.split 343 342 m10_champion_3mega_dust_pf_936 m10_champion_3mega_dust_pf_949)
def m10_champion_3mega_dust_pf_951 : ConeProof :=
  (ConeProof.split 480 481 m10_champion_3mega_dust_pf_935 m10_champion_3mega_dust_pf_950)
def m10_champion_3mega_dust_pf_952 : ConeProof :=
  (ConeProof.split 478 479 m10_champion_3mega_dust_pf_934 m10_champion_3mega_dust_pf_951)
def m10_champion_3mega_dust_pf_953 : ConeProof :=
  (ConeProof.farkas [(486, 1), (46, 1)] [(35, 1), (37, 1)])
def m10_champion_3mega_dust_pf_954 : ConeProof :=
  (ConeProof.farkas [(488, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_955 : ConeProof :=
  (ConeProof.farkas [(490, 1), (472, 1)] [(115, 1), (35, 1), (40, 2), (41, 1)])
def m10_champion_3mega_dust_pf_956 : ConeProof :=
  (ConeProof.farkas [(387, 1), (472, 1)] [(115, 1), (35, 1), (40, 1), (41, 1)])
def m10_champion_3mega_dust_pf_957 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 2, 2, 3, 2, 1, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 8, [(293, 1)]), (0, 1, 9, [(325, 1)]), (0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 3, 2, [(12, 1), (43, 1)]), (0, 3, 6, [(7, 1), (8, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 4, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 3, 2, [(44, 1)]), (1, 3, 6, [(16, 1)]), (2, 1, 1, [(30, 1), (31, 1), (32, 2), (33, 1)]), (2, 1, 8, [(475, 1)]), (2, 1, 9, [(477, 1)]), (2, 3, 2, [(30, 1)]), (2, 3, 6, [(485, 1)]), (3, 1, 1, [(35, 1), (36, 1), (37, 1), (38, 1), (39, 1), (40, 2), (41, 2), (42, 1)]), (3, 1, 8, [(35, 1), (40, 1), (41, 1), (42, 1)]), (3, 1, 9, [(35, 1), (40, 1), (41, 1)]), (3, 2, 3, [(487, 1)]), (3, 2, 4, [(489, 1)]), (3, 2, 5, [(491, 1)]), (3, 2, 7, [(386, 1)])])
def m10_champion_3mega_dust_pf_958 : ConeProof :=
  (ConeProof.split 387 386 m10_champion_3mega_dust_pf_956 m10_champion_3mega_dust_pf_957)
def m10_champion_3mega_dust_pf_959 : ConeProof :=
  (ConeProof.split 490 491 m10_champion_3mega_dust_pf_955 m10_champion_3mega_dust_pf_958)
def m10_champion_3mega_dust_pf_960 : ConeProof :=
  (ConeProof.split 488 489 m10_champion_3mega_dust_pf_954 m10_champion_3mega_dust_pf_959)
def m10_champion_3mega_dust_pf_961 : ConeProof :=
  (ConeProof.split 486 487 m10_champion_3mega_dust_pf_953 m10_champion_3mega_dust_pf_960)
def m10_champion_3mega_dust_pf_962 : ConeProof :=
  (ConeProof.split 484 485 m10_champion_3mega_dust_pf_952 m10_champion_3mega_dust_pf_961)
def m10_champion_3mega_dust_pf_963 : ConeProof :=
  (ConeProof.split 476 477 m10_champion_3mega_dust_pf_933 m10_champion_3mega_dust_pf_962)
def m10_champion_3mega_dust_pf_964 : ConeProof :=
  (ConeProof.split 474 475 m10_champion_3mega_dust_pf_912 m10_champion_3mega_dust_pf_963)
def m10_champion_3mega_dust_pf_965 : ConeProof :=
  (ConeProof.split 324 325 m10_champion_3mega_dust_pf_897 m10_champion_3mega_dust_pf_964)
def m10_champion_3mega_dust_pf_966 : ConeProof :=
  (ConeProof.split 292 293 m10_champion_3mega_dust_pf_896 m10_champion_3mega_dust_pf_965)
def m10_champion_3mega_dust_pf_967 : ConeProof :=
  (ConeProof.farkas [(492, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_968 : ConeProof :=
  (ConeProof.farkas [(494, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_969 : ConeProof :=
  (ConeProof.farkas [(496, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_970 : ConeProof :=
  (ConeProof.farkas [(498, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_971 : ConeProof :=
  (ConeProof.farkas [(500, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_972 : ConeProof :=
  (ConeProof.farkas [(480, 1), (46, 1)] [(35, 1)])
def m10_champion_3mega_dust_pf_973 : ConeProof :=
  (ConeProof.witness [0, 1, 3, 2, 1, 2, 2, 2, 2, 2] [(0, 1, 1, [(43, 1)]), (0, 1, 4, [(7, 1)]), (0, 2, 3, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (0, 2, 9, [(43, 1)]), (1, 2, 3, [(44, 1)]), (1, 2, 5, [(44, 1)]), (1, 2, 6, [(44, 1)]), (1, 2, 7, [(44, 1)]), (1, 2, 8, [(44, 1)]), (1, 2, 9, [(44, 1)]), (2, 1, 1, [(28, 1)]), (2, 1, 4, [(69, 1)]), (3, 1, 1, [(35, 1), (36, 1), (37, 1)]), (3, 1, 4, [(35, 1)]), (3, 2, 3, [(493, 1)]), (3, 2, 5, [(495, 1)]), (3, 2, 6, [(497, 1)]), (3, 2, 7, [(499, 1)]), (3, 2, 8, [(501, 1)]), (3, 2, 9, [(481, 1)])])
def m10_champion_3mega_dust_pf_974 : ConeProof :=
  (ConeProof.split 480 481 m10_champion_3mega_dust_pf_972 m10_champion_3mega_dust_pf_973)
def m10_champion_3mega_dust_pf_975 : ConeProof :=
  (ConeProof.split 500 501 m10_champion_3mega_dust_pf_971 m10_champion_3mega_dust_pf_974)
def m10_champion_3mega_dust_pf_976 : ConeProof :=
  (ConeProof.split 498 499 m10_champion_3mega_dust_pf_970 m10_champion_3mega_dust_pf_975)
def m10_champion_3mega_dust_pf_977 : ConeProof :=
  (ConeProof.split 496 497 m10_champion_3mega_dust_pf_969 m10_champion_3mega_dust_pf_976)
def m10_champion_3mega_dust_pf_978 : ConeProof :=
  (ConeProof.split 494 495 m10_champion_3mega_dust_pf_968 m10_champion_3mega_dust_pf_977)
def m10_champion_3mega_dust_pf_979 : ConeProof :=
  (ConeProof.split 492 493 m10_champion_3mega_dust_pf_967 m10_champion_3mega_dust_pf_978)
def m10_champion_3mega_dust_pf_980 : ConeProof :=
  (ConeProof.split 68 69 m10_champion_3mega_dust_pf_966 m10_champion_3mega_dust_pf_979)
def m10_champion_3mega_dust_pf_981 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_982 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_983 : ConeProof :=
  (ConeProof.farkas [(56, 1), (158, 1), (502, 1)] [(473, 1), (39, 1), (40, 1), (42, 1)])
def m10_champion_3mega_dust_pf_984 : ConeProof :=
  (ConeProof.farkas [(199, 1), (158, 1), (502, 1)] [(473, 1), (40, 1), (42, 1)])
def m10_champion_3mega_dust_pf_985 : ConeProof :=
  (ConeProof.farkas [(145, 1), (158, 1), (502, 1)] [(473, 1), (42, 1)])
def m10_champion_3mega_dust_pf_986 : ConeProof :=
  (ConeProof.farkas [(289, 1), (158, 1)] [(42, 1)])
def m10_champion_3mega_dust_pf_987 : ConeProof :=
  (ConeProof.farkas [(159, 1), (158, 1)] [])
def m10_champion_3mega_dust_pf_988 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1)]), (3, 1, 4, [(46, 1)]), (3, 1, 5, [(57, 1)]), (3, 1, 6, [(198, 1)]), (3, 1, 7, [(144, 1)]), (3, 1, 8, [(288, 1)]), (3, 1, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_989 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_987 m10_champion_3mega_dust_pf_988)
def m10_champion_3mega_dust_pf_990 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_986 m10_champion_3mega_dust_pf_989)
def m10_champion_3mega_dust_pf_991 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_985 m10_champion_3mega_dust_pf_990)
def m10_champion_3mega_dust_pf_992 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_984 m10_champion_3mega_dust_pf_991)
def m10_champion_3mega_dust_pf_993 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_983 m10_champion_3mega_dust_pf_992)
def m10_champion_3mega_dust_pf_994 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_982 m10_champion_3mega_dust_pf_993)
def m10_champion_3mega_dust_pf_995 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_981 m10_champion_3mega_dust_pf_994)
def m10_champion_3mega_dust_pf_996 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 1] [(0, 1, 1, [(43, 1)]), (0, 1, 9, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 9, [(431, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (3, 1, 1, [(42, 1)]), (3, 1, 9, [(159, 1)])])
def m10_champion_3mega_dust_pf_997 : ConeProof :=
  (ConeProof.split 158 159 m10_champion_3mega_dust_pf_995 m10_champion_3mega_dust_pf_996)
def m10_champion_3mega_dust_pf_998 : ConeProof :=
  (ConeProof.witness [3, 1, 2, 0, 0, 0, 0, 1, 1, 0] [(0, 1, 1, [(12, 1), (13, 2), (14, 1)]), (0, 1, 7, [(313, 1)]), (0, 1, 8, [(429, 1)]), (1, 0, 3, [(44, 1)]), (1, 0, 4, [(44, 1)]), (1, 0, 5, [(44, 1)]), (1, 0, 6, [(44, 1)]), (1, 0, 9, [(44, 1)]), (2, 0, 3, [(45, 1)]), (2, 0, 4, [(45, 1)]), (2, 0, 5, [(45, 1)]), (2, 0, 6, [(45, 1)]), (2, 0, 9, [(45, 1)]), (2, 1, 1, [(45, 1)]), (2, 1, 7, [(431, 1)]), (2, 1, 8, [(455, 1)]), (3, 0, 3, [(461, 1)]), (3, 0, 4, [(453, 1)]), (3, 0, 5, [(463, 1)]), (3, 0, 6, [(469, 1)]), (3, 0, 9, [(115, 1)]), (3, 1, 1, [(471, 1)]), (3, 1, 7, [(473, 1)]), (3, 1, 8, [(503, 1)])])
def m10_champion_3mega_dust_pf_999 : ConeProof :=
  (ConeProof.split 502 503 m10_champion_3mega_dust_pf_997 m10_champion_3mega_dust_pf_998)
def m10_champion_3mega_dust_pf_1000 : ConeProof :=
  (ConeProof.split 472 473 m10_champion_3mega_dust_pf_980 m10_champion_3mega_dust_pf_999)
def m10_champion_3mega_dust_pf_1001 : ConeProof :=
  (ConeProof.split 470 471 m10_champion_3mega_dust_pf_895 m10_champion_3mega_dust_pf_1000)
def m10_champion_3mega_dust_pf_1002 : ConeProof :=
  (ConeProof.split 114 115 m10_champion_3mega_dust_pf_894 m10_champion_3mega_dust_pf_1001)
def m10_champion_3mega_dust_pf_1003 : ConeProof :=
  (ConeProof.split 468 469 m10_champion_3mega_dust_pf_893 m10_champion_3mega_dust_pf_1002)
def m10_champion_3mega_dust_pf_1004 : ConeProof :=
  (ConeProof.split 462 463 m10_champion_3mega_dust_pf_884 m10_champion_3mega_dust_pf_1003)
def m10_champion_3mega_dust_pf_1005 : ConeProof :=
  (ConeProof.split 452 453 m10_champion_3mega_dust_pf_843 m10_champion_3mega_dust_pf_1004)
def m10_champion_3mega_dust_pf_1006 : ConeProof :=
  (ConeProof.split 460 461 m10_champion_3mega_dust_pf_842 m10_champion_3mega_dust_pf_1005)
def m10_champion_3mega_dust_pf_1007 : ConeProof :=
  (ConeProof.split 454 455 m10_champion_3mega_dust_pf_841 m10_champion_3mega_dust_pf_1006)
def m10_champion_3mega_dust_pf_1008 : ConeProof :=
  (ConeProof.split 430 431 m10_champion_3mega_dust_pf_810 m10_champion_3mega_dust_pf_1007)
def m10_champion_3mega_dust_pf_1009 : ConeProof :=
  (ConeProof.split 428 429 m10_champion_3mega_dust_pf_759 m10_champion_3mega_dust_pf_1008)
def m10_champion_3mega_dust_pf_1010 : ConeProof :=
  (ConeProof.split 312 313 m10_champion_3mega_dust_pf_728 m10_champion_3mega_dust_pf_1009)
def m10_champion_3mega_dust_pf_1011 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_1012 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1013 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1014 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1015 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1016 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1017 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1018 : ConeProof :=
  (ConeProof.witness [0, 3, 1, 2, 2, 2, 2, 2, 2, 2] [(0, 2, 3, [(43, 1)]), (0, 2, 4, [(43, 1)]), (0, 2, 5, [(43, 1)]), (0, 2, 6, [(43, 1)]), (0, 2, 7, [(43, 1)]), (0, 2, 8, [(43, 1)]), (0, 2, 9, [(43, 1)]), (1, 2, 3, [(51, 1)]), (1, 2, 4, [(48, 1)]), (1, 2, 5, [(53, 1)]), (1, 2, 6, [(305, 1)]), (1, 2, 7, [(307, 1)]), (1, 2, 8, [(309, 1)]), (1, 2, 9, [(311, 1)]), (3, 2, 3, [(55, 1)]), (3, 2, 4, [(46, 1)]), (3, 2, 5, [(57, 1)]), (3, 2, 6, [(198, 1)]), (3, 2, 7, [(144, 1)]), (3, 2, 8, [(288, 1)]), (3, 2, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_1019 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_1017 m10_champion_3mega_dust_pf_1018)
def m10_champion_3mega_dust_pf_1020 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_1016 m10_champion_3mega_dust_pf_1019)
def m10_champion_3mega_dust_pf_1021 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_1015 m10_champion_3mega_dust_pf_1020)
def m10_champion_3mega_dust_pf_1022 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_1014 m10_champion_3mega_dust_pf_1021)
def m10_champion_3mega_dust_pf_1023 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_1013 m10_champion_3mega_dust_pf_1022)
def m10_champion_3mega_dust_pf_1024 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_1012 m10_champion_3mega_dust_pf_1023)
def m10_champion_3mega_dust_pf_1025 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_1011 m10_champion_3mega_dust_pf_1024)
def m10_champion_3mega_dust_pf_1026 : ConeProof :=
  (ConeProof.split 310 311 m10_champion_3mega_dust_pf_1010 m10_champion_3mega_dust_pf_1025)
def m10_champion_3mega_dust_pf_1027 : ConeProof :=
  (ConeProof.split 308 309 m10_champion_3mega_dust_pf_491 m10_champion_3mega_dust_pf_1026)
def m10_champion_3mega_dust_pf_1028 : ConeProof :=
  (ConeProof.split 306 307 m10_champion_3mega_dust_pf_490 m10_champion_3mega_dust_pf_1027)
def m10_champion_3mega_dust_pf_1029 : ConeProof :=
  (ConeProof.split 304 305 m10_champion_3mega_dust_pf_489 m10_champion_3mega_dust_pf_1028)
def m10_champion_3mega_dust_pf_1030 : ConeProof :=
  (ConeProof.split 52 53 m10_champion_3mega_dust_pf_470 m10_champion_3mega_dust_pf_1029)
def m10_champion_3mega_dust_pf_1031 : ConeProof :=
  (ConeProof.split 49 48 m10_champion_3mega_dust_pf_1 m10_champion_3mega_dust_pf_1030)
def m10_champion_3mega_dust_pf_1032 : ConeProof :=
  (ConeProof.split 50 51 m10_champion_3mega_dust_pf_0 m10_champion_3mega_dust_pf_1031)
def m10_champion_3mega_dust_pf_1033 : ConeProof :=
  (ConeProof.farkas [(504, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1034 : ConeProof :=
  (ConeProof.farkas [(506, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1035 : ConeProof :=
  (ConeProof.farkas [(508, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1036 : ConeProof :=
  (ConeProof.farkas [(510, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1037 : ConeProof :=
  (ConeProof.farkas [(512, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1038 : ConeProof :=
  (ConeProof.farkas [(514, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1039 : ConeProof :=
  (ConeProof.farkas [(54, 1), (46, 1)] [(37, 1)])
def m10_champion_3mega_dust_pf_1040 : ConeProof :=
  (ConeProof.farkas [(47, 1), (46, 1)] [])
def m10_champion_3mega_dust_pf_1041 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1042 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1043 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1044 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1045 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 3, 3, 3, 3, 3, 3] [(0, 3, 3, [(43, 1)]), (0, 3, 4, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 4, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 4, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)])])
def m10_champion_3mega_dust_pf_1046 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 1, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 4, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 4, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(55, 1)]), (3, 1, 4, [(46, 1)]), (3, 1, 5, [(57, 1)]), (3, 1, 6, [(198, 1)]), (3, 1, 7, [(144, 1)]), (3, 1, 8, [(288, 1)]), (3, 1, 9, [(158, 1)])])
def m10_champion_3mega_dust_pf_1047 : ConeProof :=
  (ConeProof.split 159 158 m10_champion_3mega_dust_pf_1045 m10_champion_3mega_dust_pf_1046)
def m10_champion_3mega_dust_pf_1048 : ConeProof :=
  (ConeProof.split 289 288 m10_champion_3mega_dust_pf_1044 m10_champion_3mega_dust_pf_1047)
def m10_champion_3mega_dust_pf_1049 : ConeProof :=
  (ConeProof.split 145 144 m10_champion_3mega_dust_pf_1043 m10_champion_3mega_dust_pf_1048)
def m10_champion_3mega_dust_pf_1050 : ConeProof :=
  (ConeProof.split 199 198 m10_champion_3mega_dust_pf_1042 m10_champion_3mega_dust_pf_1049)
def m10_champion_3mega_dust_pf_1051 : ConeProof :=
  (ConeProof.split 56 57 m10_champion_3mega_dust_pf_1041 m10_champion_3mega_dust_pf_1050)
def m10_champion_3mega_dust_pf_1052 : ConeProof :=
  (ConeProof.split 47 46 m10_champion_3mega_dust_pf_1040 m10_champion_3mega_dust_pf_1051)
def m10_champion_3mega_dust_pf_1053 : ConeProof :=
  (ConeProof.split 54 55 m10_champion_3mega_dust_pf_1039 m10_champion_3mega_dust_pf_1052)
def m10_champion_3mega_dust_pf_1054 : ConeProof :=
  (ConeProof.witness [0, 3, 2, 1, 2, 1, 1, 1, 1, 1] [(0, 1, 3, [(43, 1)]), (0, 1, 5, [(43, 1)]), (0, 1, 6, [(43, 1)]), (0, 1, 7, [(43, 1)]), (0, 1, 8, [(43, 1)]), (0, 1, 9, [(43, 1)]), (0, 2, 2, [(43, 1)]), (0, 2, 4, [(7, 1), (8, 1)]), (1, 2, 2, [(19, 1)]), (1, 2, 4, [(49, 1)]), (2, 1, 3, [(45, 1)]), (2, 1, 5, [(45, 1)]), (2, 1, 6, [(45, 1)]), (2, 1, 7, [(45, 1)]), (2, 1, 8, [(45, 1)]), (2, 1, 9, [(45, 1)]), (3, 1, 3, [(505, 1)]), (3, 1, 5, [(507, 1)]), (3, 1, 6, [(509, 1)]), (3, 1, 7, [(511, 1)]), (3, 1, 8, [(513, 1)]), (3, 1, 9, [(515, 1)]), (3, 2, 2, [(36, 1), (37, 1)]), (3, 2, 4, [(516, 1)])])
def m10_champion_3mega_dust_pf_1055 : ConeProof :=
  (ConeProof.split 35 516 m10_champion_3mega_dust_pf_1053 m10_champion_3mega_dust_pf_1054)
def m10_champion_3mega_dust_pf_1056 : ConeProof :=
  (ConeProof.split 514 515 m10_champion_3mega_dust_pf_1038 m10_champion_3mega_dust_pf_1055)
def m10_champion_3mega_dust_pf_1057 : ConeProof :=
  (ConeProof.split 512 513 m10_champion_3mega_dust_pf_1037 m10_champion_3mega_dust_pf_1056)
def m10_champion_3mega_dust_pf_1058 : ConeProof :=
  (ConeProof.split 510 511 m10_champion_3mega_dust_pf_1036 m10_champion_3mega_dust_pf_1057)
def m10_champion_3mega_dust_pf_1059 : ConeProof :=
  (ConeProof.split 508 509 m10_champion_3mega_dust_pf_1035 m10_champion_3mega_dust_pf_1058)
def m10_champion_3mega_dust_pf_1060 : ConeProof :=
  (ConeProof.split 506 507 m10_champion_3mega_dust_pf_1034 m10_champion_3mega_dust_pf_1059)
def m10_champion_3mega_dust_pf_1061 : ConeProof :=
  (ConeProof.split 504 505 m10_champion_3mega_dust_pf_1033 m10_champion_3mega_dust_pf_1060)
def m10_champion_3mega_dust_pf_1062 : ConeProof :=
  (ConeProof.split 48 49 m10_champion_3mega_dust_pf_1032 m10_champion_3mega_dust_pf_1061)
def m10_champion_3mega_dust_pf_1063 : ConeProof :=
  (ConeProof.witness [0, 1, 2, 3, 1, 3, 3, 3, 3, 3] [(0, 1, 1, [(43, 1)]), (0, 1, 4, [(7, 1)]), (0, 3, 3, [(43, 1)]), (0, 3, 5, [(43, 1)]), (0, 3, 6, [(43, 1)]), (0, 3, 7, [(43, 1)]), (0, 3, 8, [(43, 1)]), (0, 3, 9, [(43, 1)]), (1, 3, 3, [(44, 1)]), (1, 3, 5, [(44, 1)]), (1, 3, 6, [(44, 1)]), (1, 3, 7, [(44, 1)]), (1, 3, 8, [(44, 1)]), (1, 3, 9, [(44, 1)]), (2, 1, 1, [(28, 1), (45, 1)]), (2, 1, 4, [(25, 1), (26, 1)]), (2, 3, 3, [(45, 1)]), (2, 3, 5, [(45, 1)]), (2, 3, 6, [(45, 1)]), (2, 3, 7, [(45, 1)]), (2, 3, 8, [(45, 1)]), (2, 3, 9, [(45, 1)]), (3, 1, 1, [(37, 1)]), (3, 1, 4, [(47, 1)])])
def m10_champion_3mega_dust_pf_1064 : ConeProof :=
  (ConeProof.split 46 47 m10_champion_3mega_dust_pf_1062 m10_champion_3mega_dust_pf_1063)
def m10_champion_3mega_dust_proof : ConeProof :=
  m10_champion_3mega_dust_pf_1064

def m10_champion_3mega_dust_baseP : List Nat := [0]
def m10_champion_3mega_dust_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45]

def m10_diag_discordant_plateau_bt_0 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), (-1), 0, (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), (-1), 0, (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_discordant_plateau_bt_1 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1)]) (BTree.node (some [0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), (-1), 0, (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, (-8)]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), (-1), 0, (-1), 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, (-1), 0, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, (-1), 1, (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_discordant_plateau_bt_2 : BTree (List Int) :=
  (BTree.node (some [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_discordant_plateau_bt_0 m10_diag_discordant_plateau_bt_1)
def m10_diag_discordant_plateau_bt_3 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 1, 0, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, (-1)]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 1, 0, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [(-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, (-1), 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_discordant_plateau_bt_4 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]) (BTree.node (some [0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 1, 1, 0, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, (-1), 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0]) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 1, 1, 0, 1, 0, 0]) .empty .empty) .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 0, 0, 0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty)) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) (BTree.node (some [7, 0, 0, 0, 0, 0, 0, 0, 0, (-8), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty) (BTree.node (some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, (-1), (-1), 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) .empty .empty))))
def m10_diag_discordant_plateau_bt_5 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_discordant_plateau_bt_3 m10_diag_discordant_plateau_bt_4)
def m10_diag_discordant_plateau_bt_6 : BTree (List Int) :=
  (BTree.node (some [(-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), (-1), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) m10_diag_discordant_plateau_bt_2 m10_diag_discordant_plateau_bt_5)
def m10_diag_discordant_plateau_rows : BTree (List Int) :=
  m10_diag_discordant_plateau_bt_6

def m10_diag_discordant_plateau_pf_0 : ConeProof :=
  (ConeProof.farkas [(50, 7)] [(17, 1), (18, 1), (19, 8), (47, 1)])
def m10_diag_discordant_plateau_pf_1 : ConeProof :=
  (ConeProof.farkas [(52, 7)] [(25, 7), (26, 7), (31, 1), (32, 1), (33, 1), (48, 1)])
def m10_diag_discordant_plateau_pf_2 : ConeProof :=
  (ConeProof.farkas [(54, 7)] [(31, 1), (32, 1), (33, 1), (48, 1)])
def m10_diag_discordant_plateau_pf_3 : ConeProof :=
  (ConeProof.farkas [(56, 1)] [(53, 1), (27, 1)])
def m10_diag_discordant_plateau_pf_4 : ConeProof :=
  (ConeProof.farkas [(58, 7)] [(25, 7), (31, 1), (32, 1), (33, 1), (48, 1)])
def m10_diag_discordant_plateau_pf_5 : ConeProof :=
  (ConeProof.farkas [(60, 13)] [(57, 6), (25, 7), (26, 7), (27, 7), (28, 13), (30, 7), (31, 14), (32, 14), (33, 1), (48, 1)])
def m10_diag_discordant_plateau_pf_6 : ConeProof :=
  (ConeProof.farkas [(62, 14)] [(61, 7), (25, 7), (26, 7), (27, 7), (28, 7), (30, 7), (31, 14), (33, 1), (48, 1)])
def m10_diag_discordant_plateau_pf_7 : ConeProof :=
  (ConeProof.farkas [(64, 7)] [(34, 7), (35, 7), (38, 1), (39, 8), (49, 1)])
def m10_diag_discordant_plateau_pf_8 : ConeProof :=
  (ConeProof.farkas [(66, 7)] [(38, 1), (39, 8), (49, 1)])
def m10_diag_discordant_plateau_pf_9 : ConeProof :=
  (ConeProof.farkas [(68, 1)] [(65, 1), (36, 1)])
def m10_diag_discordant_plateau_pf_10 : ConeProof :=
  (ConeProof.farkas [(70, 1)] [(67, 1), (34, 1)])
def m10_diag_discordant_plateau_pf_11 : ConeProof :=
  (ConeProof.witness [0, 1, 0, 1, 3, 3, 2, 3, 2, 2] [(0, 1, 1, [(9, 1)]), (0, 1, 3, [(7, 1)]), (0, 2, 6, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 2), (13, 2), (14, 2), (15, 1)]), (0, 2, 8, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1), (14, 1), (15, 1)]), (0, 2, 9, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 2), (13, 1), (14, 1)]), (0, 3, 4, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 2), (12, 1), (13, 1)]), (0, 3, 5, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 1), (12, 1), (13, 1)]), (0, 3, 7, [(7, 1), (8, 1), (9, 2), (10, 2), (11, 1)]), (1, 0, 0, [(17, 1)]), (1, 0, 2, [(51, 1)]), (1, 2, 6, [(17, 1), (18, 1), (19, 2), (20, 1)]), (1, 2, 8, [(17, 1), (18, 1), (19, 2), (20, 1), (21, 1), (22, 1)]), (1, 2, 9, [(17, 1), (18, 1), (19, 2), (20, 2), (21, 1), (22, 1)]), (1, 3, 4, [(17, 1), (18, 1), (19, 2), (20, 2), (21, 2), (22, 1), (23, 1)]), (1, 3, 5, [(17, 1), (18, 1), (19, 2), (20, 2), (21, 2), (22, 1), (23, 1), (24, 1)]), (1, 3, 7, [(17, 1), (18, 1), (19, 2), (20, 2), (21, 2), (22, 2), (23, 2), (24, 1)]), (2, 0, 0, [(53, 1)]), (2, 0, 2, [(55, 1)]), (2, 1, 1, [(57, 1)]), (2, 1, 3, [(59, 1)]), (2, 3, 4, [(30, 1), (31, 2), (32, 1)]), (2, 3, 5, [(61, 1)]), (2, 3, 7, [(63, 1)]), (3, 0, 0, [(65, 1)]), (3, 0, 2, [(67, 1)]), (3, 1, 1, [(69, 1)]), (3, 1, 3, [(71, 1)]), (3, 2, 6, [(39, 1), (41, 1), (42, 1)]), (3, 2, 8, [(39, 1), (41, 1)]), (3, 2, 9, [(39, 1), (40, 1), (41, 2), (42, 1)])])
def m10_diag_discordant_plateau_pf_12 : ConeProof :=
  (ConeProof.split 70 71 m10_diag_discordant_plateau_pf_10 m10_diag_discordant_plateau_pf_11)
def m10_diag_discordant_plateau_pf_13 : ConeProof :=
  (ConeProof.split 68 69 m10_diag_discordant_plateau_pf_9 m10_diag_discordant_plateau_pf_12)
def m10_diag_discordant_plateau_pf_14 : ConeProof :=
  (ConeProof.split 66 67 m10_diag_discordant_plateau_pf_8 m10_diag_discordant_plateau_pf_13)
def m10_diag_discordant_plateau_pf_15 : ConeProof :=
  (ConeProof.split 64 65 m10_diag_discordant_plateau_pf_7 m10_diag_discordant_plateau_pf_14)
def m10_diag_discordant_plateau_pf_16 : ConeProof :=
  (ConeProof.split 62 63 m10_diag_discordant_plateau_pf_6 m10_diag_discordant_plateau_pf_15)
def m10_diag_discordant_plateau_pf_17 : ConeProof :=
  (ConeProof.split 60 61 m10_diag_discordant_plateau_pf_5 m10_diag_discordant_plateau_pf_16)
def m10_diag_discordant_plateau_pf_18 : ConeProof :=
  (ConeProof.split 58 59 m10_diag_discordant_plateau_pf_4 m10_diag_discordant_plateau_pf_17)
def m10_diag_discordant_plateau_pf_19 : ConeProof :=
  (ConeProof.split 56 57 m10_diag_discordant_plateau_pf_3 m10_diag_discordant_plateau_pf_18)
def m10_diag_discordant_plateau_pf_20 : ConeProof :=
  (ConeProof.split 54 55 m10_diag_discordant_plateau_pf_2 m10_diag_discordant_plateau_pf_19)
def m10_diag_discordant_plateau_pf_21 : ConeProof :=
  (ConeProof.split 52 53 m10_diag_discordant_plateau_pf_1 m10_diag_discordant_plateau_pf_20)
def m10_diag_discordant_plateau_pf_22 : ConeProof :=
  (ConeProof.split 50 51 m10_diag_discordant_plateau_pf_0 m10_diag_discordant_plateau_pf_21)
def m10_diag_discordant_plateau_proof : ConeProof :=
  m10_diag_discordant_plateau_pf_22

def m10_diag_discordant_plateau_baseP : List Nat := [0]
def m10_diag_discordant_plateau_baseQ : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49]

/-! ### Adversarial Tampered Certificates (Must Evaluate to `false` in Kernel) -/

-- Tamper 1: Zero strict-inequality multiplier (`sum λ = 0`) on `m10_plateau_vB`
def tamper1_zero_strict_proof : ConeProof :=
  ConeProof.farkas [] [(0, 1)]

-- Tamper 2: Negative combined coordinate on `m10_champion_3mega_dust`
def tamper2_bad_farkas_proof : ConeProof :=
  ConeProof.farkas [(0, 1)] []

-- Tamper 3: Invalid allocation owner index (`owner = 4 >= n`) on `m10_diag_plateau_vB`
def tamper3_bad_alloc_proof : ConeProof :=
  ConeProof.witness [4, 0, 1, 2, 3, 0, 1, 2, 3, 0] []

-- Tamper 4: Non-negated split row pair (`rId == negRId`) on `m9_diag_plateau_vB`
def tamper4_bad_split_proof : ConeProof :=
  ConeProof.split 0 0 m9_diag_plateau_vB_proof m9_diag_plateau_vB_proof

-- Tamper 5: Missing weak Farkas multipliers on `m10_diag_heavy_top_vA` allocation witness
def tamper5_missing_witness_proof : ConeProof :=
  ConeProof.witness [0, 1, 2, 3, 1, 2, 3, 1, 2, 3] []

end EFX4Lean
