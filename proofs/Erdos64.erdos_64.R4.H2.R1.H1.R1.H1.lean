import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1

/-!
# Unconditional Proof of `Erdos64.erdos_64.R4.H2.R1.H1.R1.H1` (Cubic Bipartite VT Girth-6 Graphs)

Every connected cubic vertex-transitive bipartite `{C4, C8}`-free graph `G` containing a `6`-cycle
contains a cycle of length `2^k` for some `k ≥ 2`.
-/

namespace Erdos64R4H1Proof

open SimpleGraph Finset Function

/- ### Decidable Finite Helpers (proven before `open scoped Classical`) -/

section DecidableHelpers

private lemma fin2_bool_ne : ∀ x y : Fin 2, x ≠ y → decide (x = 1) ≠ decide (y = 1) := by decide

private lemma bool_ne_iff_not : ∀ x y : Bool, x ≠ y ↔ x = !y := by decide

private lemma fin6_cycle_step : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 1) := by decide

private lemma fin6_cycle_prev : ∀ i : Fin 6, (cycleGraph 6).Adj i (i + 5) := by decide

private lemma fin6_shift_adj :
    ∀ k i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (i + k) (j + k) := by decide

private lemma fin6_rev_adj :
    ∀ i j : Fin 6, (cycleGraph 6).Adj i j → (cycleGraph 6).Adj (-i) (-j) := by decide

private lemma fin6_cases_diff :
    ∀ i j : Fin 6, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 ∨ j = i + 4 ∨ j = i + 5 := by
  decide

private lemma fin6_ne_add_two : ∀ k : Fin 6, k ≠ k + 2 := by decide

private lemma fin6_step_ne_prev : ∀ i : Fin 6, i + 1 ≠ i + 5 := by decide

private lemma fin6_add_four_eq : ∀ i : Fin 6, i + 4 = (i + 2) + 2 := by decide

private lemma fin6_shift_comm3 : ∀ i i0 : Fin 6, i + i0 + 3 = i + 3 + i0 := by decide

private lemma fin6_shift_comm3' : ∀ i i0 : Fin 6, i + 3 + i0 = i + i0 + 3 := by decide

private lemma fin6_sub_add_cancel : ∀ k i0 : Fin 6, k - i0 + i0 = k := by decide

private lemma fin6_zero_add : ∀ i0 : Fin 6, (0 : Fin 6) + i0 = i0 := by decide

private lemma fin6_three_add : ∀ i0 : Fin 6, (3 : Fin 6) + i0 = i0 + 3 := by decide

private lemma fin6_eq_four_of_add3_eq1 : ∀ k : Fin 6, (1 : Fin 6) = k + 3 → k = 4 := by decide

/-- Adjacency of the 17-vertex 4-hexagon model graph on `Fin 17`. -/
private def patchAdj (x y : Fin 17) : Bool :=
  (x == 16 && (y == 0 || y == 8 || y == 12)) ||
  (y == 16 && (x == 0 || x == 8 || x == 12)) ||
  (x == 1 && y == 6) || (x == 6 && y == 1) ||
  (x.val < 16 && y.val < 16 && ((x.val + 1) % 16 == y.val || (y.val + 1) % 16 == x.val))

private def patchCol (x : Fin 17) : Bool :=
  decide (x.val = 16 ∨ x.val % 2 = 1)

private def patchEdges : List (Fin 17 × Fin 17) :=
  [(0, 1), (0, 15), (0, 16), (1, 2), (1, 6), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7),
   (7, 8), (8, 9), (8, 16), (9, 10), (10, 11), (11, 12), (12, 13), (12, 16), (13, 14), (14, 15)]

private def patchDist2Pairs : List (Fin 17 × Fin 17) :=
  [(0, 2), (0, 6), (0, 8), (0, 12), (0, 14), (1, 3), (1, 5), (1, 7), (1, 15), (1, 16),
   (2, 4), (2, 6), (3, 5), (4, 6), (5, 7), (6, 8), (7, 9), (7, 16), (8, 10), (8, 12),
   (9, 11), (9, 16), (10, 12), (11, 13), (11, 16), (12, 14), (13, 15), (13, 16), (15, 16)]

private def dist6Table : List (Fin 17 × Fin 17) :=
  [(2, 10), (3, 9), (3, 11), (3, 13), (4, 10), (4, 12), (4, 14), (5, 11), (5, 13)]

private def patchWitness (a b : Fin 17) : Sum (Fin 17) (Fin 17 × Fin 17 × Fin 17) :=
  match a.val, b.val with
  | 0, 2 => Sum.inl 1
  | 0, 6 => Sum.inl 1
  | 0, 8 => Sum.inl 16
  | 0, 12 => Sum.inl 16
  | 0, 14 => Sum.inl 15
  | 1, 3 => Sum.inl 2
  | 1, 5 => Sum.inl 6
  | 1, 7 => Sum.inl 6
  | 1, 15 => Sum.inl 0
  | 1, 16 => Sum.inl 0
  | 2, 4 => Sum.inl 3
  | 2, 6 => Sum.inl 1
  | 3, 5 => Sum.inl 4
  | 4, 6 => Sum.inl 5
  | 5, 7 => Sum.inl 6
  | 6, 8 => Sum.inl 7
  | 7, 9 => Sum.inl 8
  | 7, 16 => Sum.inl 8
  | 8, 10 => Sum.inl 9
  | 8, 12 => Sum.inl 16
  | 9, 11 => Sum.inl 10
  | 9, 16 => Sum.inl 8
  | 10, 12 => Sum.inl 11
  | 11, 13 => Sum.inl 12
  | 11, 16 => Sum.inl 12
  | 12, 14 => Sum.inl 13
  | 13, 15 => Sum.inl 14
  | 13, 16 => Sum.inl 12
  | 15, 16 => Sum.inl 0
  | 0, 4 => Sum.inr (1, 2, 3)
  | 0, 10 => Sum.inr (16, 8, 9)
  | 1, 9 => Sum.inr (0, 16, 8)
  | 1, 11 => Sum.inr (0, 16, 12)
  | 1, 13 => Sum.inr (0, 15, 14)
  | 2, 8 => Sum.inr (1, 0, 16)
  | 2, 12 => Sum.inr (1, 0, 16)
  | 2, 14 => Sum.inr (1, 0, 15)
  | 3, 7 => Sum.inr (2, 1, 6)
  | 3, 15 => Sum.inr (2, 1, 0)
  | 3, 16 => Sum.inr (2, 1, 0)
  | 4, 8 => Sum.inr (5, 6, 7)
  | 5, 9 => Sum.inr (6, 7, 8)
  | 5, 15 => Sum.inr (6, 1, 0)
  | 5, 16 => Sum.inr (6, 1, 0)
  | 6, 10 => Sum.inr (7, 8, 9)
  | 6, 12 => Sum.inr (1, 0, 16)
  | 6, 14 => Sum.inr (1, 0, 15)
  | 7, 11 => Sum.inr (8, 9, 10)
  | 7, 13 => Sum.inr (8, 16, 12)
  | 7, 15 => Sum.inr (6, 1, 0)
  | 8, 14 => Sum.inr (16, 0, 15)
  | 9, 13 => Sum.inr (8, 16, 12)
  | 9, 15 => Sum.inr (8, 16, 0)
  | 10, 14 => Sum.inr (11, 12, 13)
  | 11, 15 => Sum.inr (12, 13, 14)
  | _, _ => Sum.inl 0

private def validWitness (a b : Fin 17) : Bool :=
  match patchWitness a b with
  | Sum.inl m => patchAdj m a && patchAdj m b
  | Sum.inr (x, m, y) =>
    patchAdj a x && patchAdj x m && patchAdj m y && patchAdj y b &&
    decide (a ≠ m) && decide (x ≠ y)

private lemma patchAdj_symm : ∀ x y : Fin 17, patchAdj x y = true → patchAdj y x = true := by
  decide

private lemma patchAdj_bipartite :
    ∀ x y : Fin 17, patchAdj x y = true → patchCol x ≠ patchCol y := by
  decide

private lemma patchAdj_mem_edges :
    ∀ x y : Fin 17, patchAdj x y = true → (x, y) ∈ patchEdges ∨ (y, x) ∈ patchEdges := by
  decide

private lemma patchDist2_mem_pairs :
    ∀ m a b : Fin 17, patchAdj m a = true → patchAdj m b = true → a < b →
      (a, b) ∈ patchDist2Pairs := by
  decide

private lemma patch_same_col_valid :
    ∀ a b : Fin 17, a < b → patchCol a = patchCol b → (a, b) ∉ dist6Table →
      validWitness a b = true := by
  decide

private def validDist6Path (p0 p1 p2 p3 p4 p5 p6 : Fin 17) : Bool :=
  patchAdj p0 p1 && patchAdj p1 p2 && patchAdj p2 p3 &&
  patchAdj p3 p4 && patchAdj p4 p5 && patchAdj p5 p6 &&
  decide (p1 ≠ p3 ∧ p1 ≠ p5 ∧ p3 ≠ p5 ∧ p0 ≠ p2 ∧ p0 ≠ p4 ∧ p2 ≠ p4) &&
  decide ((min p1 p3, max p1 p3) ∉ dist6Table ∧
          (min p1 p5, max p1 p5) ∉ dist6Table ∧
          (min p3 p5, max p3 p5) ∉ dist6Table ∧
          (min p0 p2, max p0 p2) ∉ dist6Table ∧
          (min p0 p4, max p0 p4) ∉ dist6Table ∧
          (min p2 p4, max p2 p4) ∉ dist6Table)

/- Decidable short/long arc helpers on `Fin 6` for Section 3 -/

private def fin6ShortDist (x y : Fin 6) : ℕ :=
  match (y - x).val with
  | 1 => 1 | 5 => 1
  | 2 => 2 | 4 => 2
  | 3 => 3
  | _ => 0

private def fin6ShortArc (x y : Fin 6) : List (Fin 6) :=
  match (y - x).val with
  | 1 => [x, y]
  | 5 => [x, y]
  | 2 => [x, x + 1, y]
  | 4 => [x, x + 5, y]
  | 3 => [x, x + 1, x + 2, y]
  | _ => [x]

private def fin6LongArc (x y : Fin 6) : List (Fin 6) :=
  match (y - x).val with
  | 1 => [x, x + 5, x + 4, x + 3, x + 2, y]
  | 5 => [x, x + 1, x + 2, x + 3, x + 4, y]
  | 2 => [x, x + 5, x + 4, x + 3, y]
  | 4 => [x, x + 1, x + 2, x + 3, y]
  | 3 => [x, x + 5, x + 4, y]
  | _ => [x]

private def fin6Arc (useLong : Bool) (x y : Fin 6) : List (Fin 6) :=
  if useLong then fin6LongArc x y else fin6ShortArc x y

private lemma fin6ShortDist_bounds :
    ∀ x y : Fin 6, x ≠ y →
      fin6ShortDist x y = 1 ∨ fin6ShortDist x y = 2 ∨ fin6ShortDist x y = 3 := by
  decide

private lemma fin6ShortDist_add1 : ∀ x : Fin 6, fin6ShortDist x (x + 1) = 1 := by decide
private lemma fin6ShortDist_add2 : ∀ x : Fin 6, fin6ShortDist x (x + 2) = 2 := by decide
private lemma fin6_ne_add1 : ∀ x : Fin 6, x ≠ x + 1 := by decide
private lemma fin6_ne_add2 : ∀ x : Fin 6, x ≠ x + 2 := by decide

private lemma fin6Arc_nonempty :
    ∀ (b : Bool) (x y : Fin 6), fin6Arc b x y ≠ [] := by
  decide

private lemma fin6Arc_head :
    ∀ (b : Bool) (x y : Fin 6) (h : fin6Arc b x y ≠ []),
      (fin6Arc b x y).head h = x := by
  decide

private lemma fin6Arc_getLast :
    ∀ (b : Bool) (x y : Fin 6) (h : fin6Arc b x y ≠ []),
      x ≠ y → (fin6Arc b x y).getLast h = y := by
  decide

private lemma fin6Arc_nodup :
    ∀ (b : Bool) (x y : Fin 6), x ≠ y → (fin6Arc b x y).Nodup := by
  decide

private lemma fin6Arc_isChain :
    ∀ (b : Bool) (x y : Fin 6), x ≠ y → (fin6Arc b x y).IsChain (cycleGraph 6).Adj := by
  decide

private lemma fin6Arc_length_short :
    ∀ x y : Fin 6, x ≠ y → (fin6Arc false x y).length = fin6ShortDist x y + 1 := by
  decide

private lemma fin6Arc_length_long :
    ∀ x y : Fin 6, x ≠ y → (fin6Arc true x y).length = 7 - fin6ShortDist x y := by
  decide

private lemma fin6ShortArc_second_mem :
    ∀ x y : Fin 6, x ≠ y →
      ∃ z : Fin 6, (fin6ShortArc x y)[1]? = some z ∧ (z = x + 1 ∨ z = x + 5) := by
  decide

end DecidableHelpers

open scoped Classical

/- ### Basic Bipartite & Copy Constructors -/

private lemma exists_bool_coloring {V : Type} {G : SimpleGraph V} (hbip : G.IsBipartite) :
    ∃ col : V → Bool, ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b := by
  obtain ⟨c⟩ := hbip
  exact ⟨fun v => decide (c v = 1), fun _ _ hab => fin2_bool_ne _ _ (c.valid hab)⟩

private lemma col_eq_not_of_adj {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b : V} (hab : G.Adj a b) :
    col a = !(col b) :=
  (bool_ne_iff_not (col a) (col b)).mp (hcol hab)

private lemma col_eq_of_adj2 {V : Type} {G : SimpleGraph V} {col : V → Bool}
    (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b) {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) : col a = col c := by
  rw [col_eq_not_of_adj hcol hab, col_eq_not_of_adj hcol hbc, Bool.not_not]

private def hexVec {V : Type} (v0 v1 v2 v3 v4 v5 : V) (i : Fin 6) : V :=
  match i.val with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | 3 => v3
  | 4 => v4
  | _ => v5

/-- Explicit constructor for a `6`-cycle copy in a bipartite graph with fast vertex evaluation. -/
private def mkHexCopy {V : Type} {G : SimpleGraph V}
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h24 : v2 ≠ v4)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h35 : v3 ≠ v5) :
    (cycleGraph 6).Copy G := by
  let f : Fin 6 → V := hexVec v0 v1 v2 v3 v4 v5
  have hc02 : col v0 = col v2 := col_eq_of_adj2 hcol e01 e12
  have hc24 : col v2 = col v4 := col_eq_of_adj2 hcol e23 e34
  have hc04 : col v0 = col v4 := hc02.trans hc24
  have hc13 : col v1 = col v3 := col_eq_of_adj2 hcol e12 e23
  have hc35 : col v3 = col v5 := col_eq_of_adj2 hcol e34 e45
  have hc15 : col v1 = col v5 := hc13.trans hc35
  have hdiff : ∀ {a b : V}, col a = col v0 → col b = col v1 → a ≠ b := by
    intro a b ha hb hab
    apply hcol e01
    rw [← ha, hab, hb]
  have hinj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [f, hexVec] at hij ⊢
    all_goals first
      | rfl
      | exact absurd hij h02 | exact absurd hij h02.symm
      | exact absurd hij h04 | exact absurd hij h04.symm
      | exact absurd hij h24 | exact absurd hij h24.symm
      | exact absurd hij h13 | exact absurd hij h13.symm
      | exact absurd hij h15 | exact absurd hij h15.symm
      | exact absurd hij h35 | exact absurd hij h35.symm
      | exact absurd hij (hdiff rfl rfl) | exact absurd hij.symm (hdiff rfl rfl)
      | exact absurd hij (hdiff rfl hc13.symm) | exact absurd hij.symm (hdiff rfl hc13.symm)
      | exact absurd hij (hdiff rfl hc15.symm) | exact absurd hij.symm (hdiff rfl hc15.symm)
      | exact absurd hij (hdiff hc02.symm rfl) | exact absurd hij.symm (hdiff hc02.symm rfl)
      | exact absurd hij (hdiff hc02.symm hc13.symm) | exact absurd hij.symm (hdiff hc02.symm hc13.symm)
      | exact absurd hij (hdiff hc02.symm hc15.symm) | exact absurd hij.symm (hdiff hc02.symm hc15.symm)
      | exact absurd hij (hdiff hc04.symm rfl) | exact absurd hij.symm (hdiff hc04.symm rfl)
      | exact absurd hij (hdiff hc04.symm hc13.symm) | exact absurd hij.symm (hdiff hc04.symm hc13.symm)
      | exact absurd hij (hdiff hc04.symm hc15.symm) | exact absurd hij.symm (hdiff hc04.symm hc15.symm)
  refine ⟨⟨f, ?_⟩, hinj⟩
  intro i j hadj
  fin_cases i <;> fin_cases j <;> dsimp [f, hexVec]
  all_goals first
    | exact e01 | exact e01.symm
    | exact e12 | exact e12.symm
    | exact e23 | exact e23.symm
    | exact e34 | exact e34.symm
    | exact e45 | exact e45.symm
    | exact e50 | exact e50.symm
    | exact absurd hadj (by decide)

@[simp]
private lemma mkHexCopy_apply {V : Type} {G : SimpleGraph V}
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h24 : v2 ≠ v4)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h35 : v3 ≠ v5) (i : Fin 6) :
    mkHexCopy hcol v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50 h02 h04 h24 h13 h15 h35 i =
      hexVec v0 v1 v2 v3 v4 v5 i := rfl

private def shiftHexCopy {V : Type} {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (k : Fin 6) : (cycleGraph 6).Copy G :=
  ⟨⟨fun i => c (i + k), fun {_ _} h => c.toHom.map_rel' (fin6_shift_adj k _ _ h)⟩,
   fun _ _ h => add_right_cancel (c.injective h)⟩

@[simp]
private lemma shiftHexCopy_apply {V : Type} {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (k i : Fin 6) :
    shiftHexCopy c k i = c (i + k) := rfl

private def revHexCopy {V : Type} {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) : (cycleGraph 6).Copy G :=
  ⟨⟨fun i => c (-i), fun {_ _} h => c.toHom.map_rel' (fin6_rev_adj _ _ h)⟩,
   fun _ _ h => neg_injective (c.injective h)⟩

@[simp]
private lemma revHexCopy_apply {V : Type} {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (i : Fin 6) :
    revHexCopy c i = c (-i) := rfl

private lemma copy_eight_bipartite {V : Type} {G : SimpleGraph V}
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (h02 : v0 ≠ v2) (h04 : v0 ≠ v4) (h06 : v0 ≠ v6)
    (h24 : v2 ≠ v4) (h26 : v2 ≠ v6) (h46 : v4 ≠ v6)
    (h13 : v1 ≠ v3) (h15 : v1 ≠ v5) (h17 : v1 ≠ v7)
    (h35 : v3 ≠ v5) (h37 : v3 ≠ v7) (h57 : v5 ≠ v7) :
    cycleGraph 8 ⊑ G := by
  have hc02 : col v0 = col v2 := col_eq_of_adj2 hcol e01 e12
  have hc24 : col v2 = col v4 := col_eq_of_adj2 hcol e23 e34
  have hc46 : col v4 = col v6 := col_eq_of_adj2 hcol e45 e56
  have hc04 : col v0 = col v4 := hc02.trans hc24
  have hc06 : col v0 = col v6 := hc04.trans hc46
  have hc13 : col v1 = col v3 := col_eq_of_adj2 hcol e12 e23
  have hc35 : col v3 = col v5 := col_eq_of_adj2 hcol e34 e45
  have hc57 : col v5 = col v7 := col_eq_of_adj2 hcol e56 e67
  have hc15 : col v1 = col v5 := hc13.trans hc35
  have hc17 : col v1 = col v7 := hc15.trans hc57
  have hdiff : ∀ {a b : V}, col a = col v0 → col b = col v1 → a ≠ b := by
    intro a b ha hb hab
    apply hcol e01
    rw [← ha, hab, hb]
  have hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup := by
    simp [hdiff rfl rfl, h02, hdiff rfl hc13.symm, h04, hdiff rfl hc15.symm, h06,
      hdiff rfl hc17.symm, (hdiff hc02.symm rfl).symm, h13, (hdiff hc04.symm rfl).symm, h15,
      (hdiff hc06.symm rfl).symm, h17, hdiff hc02.symm hc13.symm, h24,
      hdiff hc02.symm hc15.symm, h26, hdiff hc02.symm hc17.symm,
      (hdiff hc04.symm hc13.symm).symm, h35, (hdiff hc06.symm hc13.symm).symm, h37,
      hdiff hc04.symm hc15.symm, h46, hdiff hc04.symm hc17.symm,
      (hdiff hc06.symm hc15.symm).symm, h57, hdiff hc06.symm hc17.symm]
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using hring

/- ## Section 1: Collar Geometry, Zero Spoke Chords, and Wedge Uniqueness -/

section CollarAndWedges

private lemma deg3_mem_three {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {x a b d z : V}
    (ha : G.Adj x a) (hb : G.Adj x b) (hd : G.Adj x d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) (hz : G.Adj x z) :
    z = a ∨ z = b ∨ z = d := by
  have hsub : ({a, b, d} : Finset V) ⊆ G.neighborFinset x := by
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simpa [SimpleGraph.mem_neighborFinset]
  have hcard3 : ({a, b, d} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, had]),
        Finset.card_insert_of_notMem (by simp [hbd]), Finset.card_singleton]
  have heq : ({a, b, d} : Finset V) = G.neighborFinset x :=
    Finset.eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg x, hcard3])
  have hmem : z ∈ ({a, b, d} : Finset V) := by
    rw [heq]; exact (SimpleGraph.mem_neighborFinset G x z).mpr hz
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma deg3_three_neighbors {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) (x : V) :
    ∃ n0 n1 n2 : V, n0 ≠ n1 ∧ n0 ≠ n2 ∧ n1 ≠ n2 ∧
      G.Adj x n0 ∧ G.Adj x n1 ∧ G.Adj x n2 ∧
      G.neighborFinset x = {n0, n1, n2} := by
  have hc : (G.neighborFinset x).card = 3 := by rw [card_neighborFinset_eq_degree, hdeg x]
  rw [Finset.card_eq_three] at hc
  rcases hc with ⟨n0, n1, n2, h01, h02, h12, heq⟩
  have hmem : ∀ u ∈ ({n0, n1, n2} : Finset V), G.Adj x u := by
    intro u hu
    rw [← heq] at hu
    exact (SimpleGraph.mem_neighborFinset G x u).mp hu
  exact ⟨n0, n1, n2, h01, h02, h12,
    hmem n0 (by simp), hmem n1 (by simp), hmem n2 (by simp), heq⟩

private lemma deg3_third_neighbor {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {x a b : V} (_ha : G.Adj x a) (_hb : G.Adj x b) (_hab : a ≠ b) :
    ∃ d : V, G.Adj x d ∧ d ≠ a ∧ d ≠ b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _⟩ := deg3_three_neighbors hdeg x
  have hsub : ¬ G.neighborFinset x ⊆ {a, b} := by
    intro hs
    have hle := Finset.card_le_card hs
    rw [card_neighborFinset_eq_degree, hdeg x] at hle
    have hc2 : ({a, b} : Finset V).card ≤ 2 := Finset.card_insert_le a {b}
    omega
  obtain ⟨d, hd_mem, hd_not⟩ := Finset.not_subset.mp hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hd_not
  exact ⟨d, (SimpleGraph.mem_neighborFinset G x d).mp hd_mem, hd_not.1, hd_not.2⟩

private lemma hex_neighbor_cases {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw : ∀ i j, c i ≠ w j) (hw_adj : ∀ i, G.Adj (c i) (w i))
    (i : Fin 6) {z : V} (hz : G.Adj (c i) z) :
    z = c (i + 1) ∨ z = c (i + 5) ∨ z = w i := by
  have hc1 : G.Adj (c i) (c (i + 1)) := c.toHom.map_rel' (fin6_cycle_step i)
  have hc5 : G.Adj (c i) (c (i + 5)) := c.toHom.map_rel' (fin6_cycle_prev i)
  exact deg3_mem_three hdeg hc1 hc5 (hw_adj i)
    (fun h => fin6_step_ne_prev i (c.injective h))
    (hcw _ _) (hcw _ _) hz

private lemma unique_common_neighbor {V : Type} {G : SimpleGraph V}
    (hc4 : ¬ cycleGraph 4 ⊑ G) {a b x y : V} (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b) :
    x = y := by
  by_contra hxy
  exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hxa hya.symm hyb hxb.symm hxy hab)

private def HexWedge {V : Type} (G : SimpleGraph V) (a v b : V) : Prop :=
  a ≠ b ∧ G.Adj v a ∧ G.Adj v b ∧
    ∃ c : (cycleGraph 6).Copy G, c 5 = a ∧ c 0 = v ∧ c 1 = b

private lemma hexWedge_symm {V : Type} {G : SimpleGraph V} {a v b : V}
    (h : HexWedge G a v b) : HexWedge G b v a := by
  rcases h with ⟨hab, hva, hvb, c, hc5, hc0, hc1⟩
  refine ⟨hab.symm, hvb, hva, revHexCopy c, ?_, ?_, ?_⟩
  · change c (-(5 : Fin 6)) = b; exact hc1
  · change c (-(0 : Fin 6)) = v; exact hc0
  · change c (-(1 : Fin 6)) = a; exact hc5

private lemma hexWedge_map {V : Type} {G : SimpleGraph V} (g : G ≃g G) {a v b : V}
    (h : HexWedge G a v b) : HexWedge G (g a) (g v) (g b) := by
  rcases h with ⟨hab, hva, hvb, c, hc5, hc0, hc1⟩
  refine ⟨fun heq => hab (g.injective heq), g.map_rel_iff.mpr hva, g.map_rel_iff.mpr hvb,
    g.toCopy.comp c, ?_, ?_, ?_⟩ <;> simp [hc5, hc0, hc1]

private lemma unique_copy_on_base_wedge {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw : ∀ i j, c i ≠ w j)
    (hw_adj : ∀ i, G.Adj (c i) (w i))
    (hw_int : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3)
    (hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j)
    (hnw14 : ¬ G.Adj (w 1) (w 4))
    (hnw25 : ¬ G.Adj (w 2) (w 5))
    (c' : (cycleGraph 6).Copy G)
    (h5 : c' 5 = c 5) (h0 : c' 0 = c 0) (h1 : c' 1 = c 1) :
    c' = c := by
  have hc'_step : ∀ k : Fin 6, G.Adj (c' k) (c' (k + 1)) :=
    fun k => c'.toHom.map_rel' (fin6_cycle_step k)
  have hc_step : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_cycle_step k)
  have hc'2_cases : c' 2 = c 2 ∨ c' 2 = w 1 := by
    have hadj12 : G.Adj (c 1) (c' 2) := by rw [← h1]; exact hc'_step 1
    rcases hex_neighbor_cases hdeg c w hcw hw_adj 1 hadj12 with h | h | h
    · exact Or.inl h
    · exfalso
      have : (1 : Fin 6) + 5 = 0 := by decide
      rw [this, ← h0] at h
      exact absurd (c'.injective h) (by decide)
    · exact Or.inr h
  have hc'4_cases : c' 4 = c 4 ∨ c' 4 = w 5 := by
    have hadj54 : G.Adj (c 5) (c' 4) := by rw [← h5]; exact (hc'_step 4).symm
    rcases hex_neighbor_cases hdeg c w hcw hw_adj 5 hadj54 with h | h | h
    · exfalso
      have : (5 : Fin 6) + 1 = 0 := by decide
      rw [this, ← h0] at h
      exact absurd (c'.injective h) (by decide)
    · exact Or.inl h
    · exact Or.inr h
  have hadj23 : G.Adj (c' 3) (c' 2) := (hc'_step 2).symm
  have hadj34 : G.Adj (c' 3) (c' 4) := hc'_step 3
  rcases hc'2_cases with h2 | h2 <;> rcases hc'4_cases with h4 | h4
  · rw [h2] at hadj23; rw [h4] at hadj34
    have h3 : c' 3 = c 3 := unique_common_neighbor hc4
      (fun heq => absurd (c.injective heq) (by decide))
      hadj23 hadj34 (hc_step 2).symm (hc_step 3)
    ext i; fin_cases i <;> assumption
  · exfalso
    rw [h2] at hadj23; rw [h4] at hadj34
    rcases hex_neighbor_cases hdeg c w hcw hw_adj 2 hadj23.symm with hc3 | hc3 | hc3
    · rw [hc3] at hadj34
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 3 hadj34 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj34
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 1 hadj34 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj34; exact hnw25 hadj34
  · exfalso
    rw [h2] at hadj23; rw [h4] at hadj34
    rcases hex_neighbor_cases hdeg c w hcw hw_adj 4 hadj34.symm with hc3 | hc3 | hc3
    · rw [hc3] at hadj23
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 5 hadj23 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj23
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 3 hadj23 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj23; exact hnw14 hadj23.symm
  · exfalso
    rw [h2] at hadj23; rw [h4] at hadj34
    by_cases h_in_c : ∃ i : Fin 6, c' 3 = c i
    · rcases h_in_c with ⟨i, hi⟩
      rw [hi] at hadj23 hadj34
      have hi1 : w 1 = w i := by
        rcases hex_neighbor_cases hdeg c w hcw hw_adj i hadj23 with h | h | h
        · exact absurd h.symm (hcw _ _)
        · exact absurd h.symm (hcw _ _)
        · exact h
      have hi5 : w 5 = w i := by
        rcases hex_neighbor_cases hdeg c w hcw hw_adj i hadj34 with h | h | h
        · exact absurd h.symm (hcw _ _)
        · exact absurd h.symm (hcw _ _)
        · exact h
      exact absurd (w.injective (hi1.trans hi5.symm)) (by decide)
    · by_cases h_in_w : ∃ j : Fin 6, c' 3 = w j
      · rcases h_in_w with ⟨j, hj⟩
        rw [hj] at hadj23 hadj34
        exact absurd ((hw_int j 1 hadj23).trans (hw_int j 5 hadj34).symm) (by decide)
      · push Not at h_in_c h_in_w
        exact absurd (hw_ext (c' 3) h_in_c h_in_w 1 5 hadj23 hadj34) (by decide)

private lemma no_antipodal_spoke_chord {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c0 : (cycleGraph 6).Copy G) (w0 : Fin 6 ↪ V)
    (hcw0 : ∀ i j, c0 i ≠ w0 j)
    (hw0_adj : ∀ i, G.Adj (c0 i) (w0 i))
    (hw0_int : ∀ i j : Fin 6, G.Adj (w0 i) (w0 j) → j = i + 3)
    (hw0_one : ∀ i j : Fin 6, G.Adj (w0 i) (w0 (i + 3)) → G.Adj (w0 j) (w0 (j + 3)) →
      j = i ∨ j = i + 3)
    (hw0_ext : ∀ u : V, (∀ i, u ≠ c0 i) → (∀ i, u ≠ w0 i) →
      ∀ i j : Fin 6, G.Adj u (w0 i) → G.Adj u (w0 j) → i = j)
    (i0 : Fin 6) :
    ¬ G.Adj (w0 i0) (w0 (i0 + 3)) := by
  intro hadj_i0
  let c : (cycleGraph 6).Copy G := shiftHexCopy c0 i0
  let w : Fin 6 ↪ V := ⟨fun k => w0 (k + i0), fun a b hab => add_right_cancel (w0.injective hab)⟩
  have hw_apply : ∀ k : Fin 6, w k = w0 (k + i0) := fun _ => rfl
  have hc_apply : ∀ k : Fin 6, c k = c0 (k + i0) := fun _ => rfl
  have hcw : ∀ i j, c i ≠ w j := fun i j => hcw0 (i + i0) (j + i0)
  have hw_adj : ∀ i, G.Adj (c i) (w i) := fun i => hw0_adj (i + i0)
  have hw_int : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j h
    exact add_right_cancel ((hw0_int (i + i0) (j + i0) h).trans (fin6_shift_comm3 i i0))
  have hw_one : ∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) →
      j = i ∨ j = i + 3 := by
    intro i j hi hj
    have hi' : G.Adj (w0 (i + i0)) (w0 (i + i0 + 3)) := by
      rwa [hw_apply, hw_apply, fin6_shift_comm3' i i0] at hi
    have hj' : G.Adj (w0 (j + i0)) (w0 (j + i0 + 3)) := by
      rwa [hw_apply, hw_apply, fin6_shift_comm3' j i0] at hj
    rcases hw0_one (i + i0) (j + i0) hi' hj' with h | h
    · exact Or.inl (add_right_cancel h)
    · exact Or.inr (add_right_cancel (h.trans (fin6_shift_comm3 i i0)))
  have hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j := by
    intro u huc huw i j hi hj
    have huc0 : ∀ k, u ≠ c0 k := fun k => by
      have h1 := huc (k - i0)
      rwa [hc_apply, fin6_sub_add_cancel k i0] at h1
    have huw0 : ∀ k, u ≠ w0 k := fun k => by
      have h1 := huw (k - i0)
      rwa [hw_apply, fin6_sub_add_cancel k i0] at h1
    exact add_right_cancel (hw0_ext u huc0 huw0 (i + i0) (j + i0) hi hj)
  have hadj03 : G.Adj (w 0) (w 3) := by
    rw [hw_apply, hw_apply, fin6_zero_add i0, fin6_three_add i0]
    exact hadj_i0
  have hnw14 : ¬ G.Adj (w 1) (w 4) := by
    intro h14
    rcases hw_one 0 1 hadj03 h14 with h | h <;> exact absurd h (by decide)
  have hnw25 : ¬ G.Adj (w 2) (w 5) := by
    intro h25
    rcases hw_one 0 2 hadj03 h25 with h | h <;> exact absurd h (by decide)
  have hc_step : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_cycle_step k)
  let c2 : (cycleGraph 6).Copy G := mkHexCopy hcol (c 0) (c 1) (c 2) (c 3) (w 3) (w 0)
    (hc_step 0) (hc_step 1) (hc_step 2) (hw_adj 3) hadj03.symm (hw_adj 0).symm
    (fun h => absurd (c.injective h) (by decide)) (hcw 0 3) (hcw 2 3)
    (fun h => absurd (c.injective h) (by decide)) (hcw 1 0) (hcw 3 0)
  let c3 : (cycleGraph 6).Copy G := mkHexCopy hcol (c 0) (c 5) (c 4) (c 3) (w 3) (w 0)
    (hc_step 5).symm (hc_step 4).symm (hc_step 3).symm (hw_adj 3) hadj03.symm (hw_adj 0).symm
    (fun h => absurd (c.injective h) (by decide)) (hcw 0 3) (hcw 4 3)
    (fun h => absurd (c.injective h) (by decide)) (hcw 5 0) (hcw 3 0)
  have h_uniq_c2 : ∀ c' : (cycleGraph 6).Copy G,
      c' 5 = w 0 → c' 0 = c 0 → c' 1 = c 1 → c' 2 = c 2 := by
    intro c' h5 h0 h1
    have hc'_step : ∀ k : Fin 6, G.Adj (c' k) (c' (k + 1)) :=
      fun k => c'.toHom.map_rel' (fin6_cycle_step k)
    by_contra hc'2_ne
    have hc'2_eq : c' 2 = w 1 := by
      have hadj12 : G.Adj (c 1) (c' 2) := by rw [← h1]; exact hc'_step 1
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 1 hadj12 with h | h | h
      · exact absurd h hc'2_ne
      · exfalso
        have : (1 : Fin 6) + 5 = 0 := by decide
        rw [this, ← h0] at h
        exact absurd (c'.injective h) (by decide)
      · exact h
    have hadj_w0_4 : G.Adj (w 0) (c' 4) := by rw [← h5]; exact (hc'_step 4).symm
    have hc'4_ne_c0 : c' 4 ≠ c 0 := by
      rw [← h0]; exact fun h => absurd (c'.injective h) (by decide)
    by_cases hc'4_w3 : c' 4 = w 3
    · have hadj31 : G.Adj (c' 3) (w 1) := by rw [← hc'2_eq]; exact (hc'_step 2).symm
      have hadj33 : G.Adj (c' 3) (w 3) := by rw [← hc'4_w3]; exact hc'_step 3
      by_cases h_in_c : ∃ k : Fin 6, c' 3 = c k
      · rcases h_in_c with ⟨k, hk⟩
        rw [hk] at hadj31 hadj33
        have hk1 : w 1 = w k := by
          rcases hex_neighbor_cases hdeg c w hcw hw_adj k hadj31 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact h
        have hk3 : w 3 = w k := by
          rcases hex_neighbor_cases hdeg c w hcw hw_adj k hadj33 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact h
        exact absurd (w.injective (hk1.trans hk3.symm)) (by decide)
      · by_cases h_in_w : ∃ k : Fin 6, c' 3 = w k
        · rcases h_in_w with ⟨k, hk⟩
          rw [hk] at hadj31 hadj33
          exact absurd ((hw_int k 1 hadj31).trans (hw_int k 3 hadj33).symm) (by decide)
        · push Not at h_in_c h_in_w
          exact absurd (hw_ext (c' 3) h_in_c h_in_w 1 3 hadj31 hadj33) (by decide)
    · have hc'4_not_c : ∀ k : Fin 6, c' 4 ≠ c k := by
        intro k hk
        rw [hk] at hadj_w0_4
        rcases hex_neighbor_cases hdeg c w hcw hw_adj k hadj_w0_4.symm with h | h | h
        · exact hcw _ _ h.symm
        · exact hcw _ _ h.symm
        · have hk0 : k = 0 := w.injective h.symm
          subst hk0; exact hc'4_ne_c0 hk
      have hc'4_not_w : ∀ k : Fin 6, c' 4 ≠ w k := by
        intro k hk
        rw [hk] at hadj_w0_4
        have hk3 : k = 3 := hw_int 0 k hadj_w0_4
        subst hk3; exact hc'4_w3 hk
      have hadj31 : G.Adj (c' 3) (w 1) := by rw [← hc'2_eq]; exact (hc'_step 2).symm
      have hadj34 : G.Adj (c' 3) (c' 4) := hc'_step 3
      have hc'3_not_c : ∀ k : Fin 6, c' 3 ≠ c k := by
        intro k hk
        rw [hk] at hadj31 hadj34
        have hk1 : k = 1 := by
          rcases hex_neighbor_cases hdeg c w hcw hw_adj k hadj31 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact (w.injective h).symm
        subst hk1
        rcases hex_neighbor_cases hdeg c w hcw hw_adj 1 hadj34 with h | h | h
        · exact hc'4_not_c 2 h
        · exact hc'4_not_c 0 h
        · exact hc'4_not_w 1 h
      have hc'3_not_w : ∀ k : Fin 6, c' 3 ≠ w k := by
        intro k hk
        rw [hk] at hadj31
        have hk4 : k = 4 := fin6_eq_four_of_add3_eq1 k (hw_int k 1 hadj31)
        subst hk4
        exact hnw14 hadj31.symm
      apply hc8
      exact copy_eight_bipartite hcol
        hadj_w0_4 hadj34.symm hadj31 (hw_adj 1).symm (hc_step 1) (hc_step 2) (hw_adj 3) hadj03.symm
        (fun h => hc'3_not_w 0 h.symm)
        (hcw 1 0).symm
        (hcw 3 0).symm
        (fun h => hc'3_not_c 1 h)
        (fun h => hc'3_not_c 3 h)
        (fun h => absurd (c.injective h) (by decide))
        (fun h => hc'4_not_w 1 h)
        (fun h => hc'4_not_c 2 h)
        (fun h => hc'4_not_w 3 h)
        (hcw 2 1).symm
        (fun h => absurd (w.injective h) (by decide))
        (hcw 2 3)
  have hwedge_all_c0 : ∀ a b : V, G.Adj (c 0) a → G.Adj (c 0) b → a ≠ b →
      HexWedge G a (c 0) b := by
    intro a b ha hb hab
    have h01 : HexWedge G (c 5) (c 0) (c 1) :=
      ⟨fun h => absurd (c.injective h) (by decide), (hc_step 5).symm, hc_step 0, c, rfl, rfl, rfl⟩
    have h02 : HexWedge G (w 0) (c 0) (c 1) :=
      ⟨(hcw 1 0).symm, hw_adj 0, hc_step 0, c2, rfl, rfl, rfl⟩
    have h03 : HexWedge G (w 0) (c 0) (c 5) :=
      ⟨(hcw 5 0).symm, hw_adj 0, (hc_step 5).symm, c3, rfl, rfl, rfl⟩
    rcases hex_neighbor_cases hdeg c w hcw hw_adj 0 ha with rfl | rfl | rfl <;>
      rcases hex_neighbor_cases hdeg c w hcw hw_adj 0 hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact hexWedge_symm h01
    · exact hexWedge_symm h02
    · exact h01
    · exact absurd rfl hab
    · exact hexWedge_symm h03
    · exact h02
    · exact h03
    · exact absurd rfl hab
  obtain ⟨g, hg⟩ := hvt (c 0) (c 1)
  have hwedge_c1 : HexWedge G (c 0) (c 1) (w 1) := by
    have hpre_a : G.Adj (c 0) (g.symm (c 0)) := by
      have : G.Adj (g (c 0)) (c 0) := by rw [hg]; exact (hc_step 0).symm
      exact (g.map_rel_iff).mp (by simpa using this)
    have hpre_b : G.Adj (c 0) (g.symm (w 1)) := by
      have : G.Adj (g (c 0)) (w 1) := by rw [hg]; exact hw_adj 1
      exact (g.map_rel_iff).mp (by simpa using this)
    have hpre_ne : g.symm (c 0) ≠ g.symm (w 1) :=
      fun h => hcw 0 1 (g.symm.injective h)
    have hm := hexWedge_map g (hwedge_all_c0 _ _ hpre_a hpre_b hpre_ne)
    simpa [hg] using hm
  rcases hwedge_c1 with ⟨_, _, _, cstar, hcs5, hcs0, hcs1⟩
  let cshift : (cycleGraph 6).Copy G := shiftHexCopy cstar 5
  have hsh0 : cshift 0 = c 0 := by change cstar ((0 : Fin 6) + 5) = c 0; exact hcs5
  have hsh1 : cshift 1 = c 1 := by change cstar ((1 : Fin 6) + 5) = c 1; exact hcs0
  have hsh2 : cshift 2 = w 1 := by change cstar ((2 : Fin 6) + 5) = w 1; exact hcs1
  have hadj_sh5 : G.Adj (c 0) (cshift 5) := by
    rw [← hsh0]; exact (cshift.toHom.map_rel' (fin6_cycle_step 5)).symm
  rcases hex_neighbor_cases hdeg c w hcw hw_adj 0 hadj_sh5 with h5 | h5 | h5
  · have h01_idx : (0 : Fin 6) + 1 = 1 := by decide
    rw [h01_idx, ← hsh1] at h5
    exact absurd (cshift.injective h5) (by decide)
  · have h05_idx : (0 : Fin 6) + 5 = 5 := by decide
    rw [h05_idx] at h5
    have heq := unique_copy_on_base_wedge hdeg hc4 c w hcw hw_adj hw_int hw_ext
      hnw14 hnw25 cshift h5 hsh0 hsh1
    have : cshift 2 = c 2 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) heq) 2
    exact hcw 2 1 (this.symm.trans hsh2)
  · exact hcw 2 1 ((h_uniq_c2 cshift h5 hsh0 hsh1).symm.trans hsh2)

private lemma unique_copy_of_wedge {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (c c' : (cycleGraph 6).Copy G)
    (h5 : c' 5 = c 5) (h0 : c' 0 = c 0) (h1 : c' 1 = c 1) :
    c' = c := by
  obtain ⟨w, hcw, hw_adj, hw_int, hw_one, hw_ext⟩ := hcollar c
  have hno := no_antipodal_spoke_chord hdeg hvt hcol hc4 hc8 c w
    hcw hw_adj hw_int hw_one hw_ext
  exact unique_copy_on_base_wedge hdeg hc4 c w hcw hw_adj hw_int hw_ext (hno 1) (hno 2) c' h5 h0 h1

private def AllWedgesHex {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a b : V, G.Adj v a → G.Adj v b → a ≠ b → HexWedge G a v b

private def UniqueWedgeHex {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∀ a1 b1 a2 b2 : V, HexWedge G a1 v b1 → HexWedge G a2 v b2 →
    ({a1, b1} : Finset V) = {a2, b2}

private lemma allWedgesHex_vt {V : Type} {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) {v0 : V} (hv0 : AllWedgesHex G v0) :
    ∀ v : V, AllWedgesHex G v := by
  intro v a b hva hvb hab
  obtain ⟨g, hgv⟩ := hvt v0 v
  have ha' : G.Adj v0 (g.symm a) := by
    apply (g.map_rel_iff).mp; simpa [hgv] using hva
  have hb' : G.Adj v0 (g.symm b) := by
    apply (g.map_rel_iff).mp; simpa [hgv] using hvb
  have hne' : g.symm a ≠ g.symm b := fun h => hab (g.symm.injective h)
  simpa [hgv] using hexWedge_map g (hv0 _ _ ha' hb' hne')

private lemma uniqueWedgeHex_vt {V : Type} {G : SimpleGraph V}
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y) {v0 : V} (hv0 : UniqueWedgeHex G v0) :
    ∀ v : V, UniqueWedgeHex G v := by
  intro v a1 b1 a2 b2 hw1 hw2
  obtain ⟨g, hgv⟩ := hvt v v0
  have hm1 : HexWedge G (g a1) v0 (g b1) := by simpa [hgv] using hexWedge_map g hw1
  have hm2 : HexWedge G (g a2) v0 (g b2) := by simpa [hgv] using hexWedge_map g hw2
  have heq := hv0 _ _ _ _ hm1 hm2
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  have hz : g z ∈ ({g a1, g b1} : Finset V) ↔ g z ∈ ({g a2, g b2} : Finset V) := by rw [heq]
  simpa only [Finset.mem_insert, Finset.mem_singleton, g.injective.eq_iff] using hz

end CollarAndWedges

/- ## Section 2: Case `h = 3` (`AllWedgesHex`) — 17-Vertex 4-Hexagon Patch Yields `C_{16}` -/

section HoneycombPatchH3

private def mkPatchMap {V : Type}
    (n0 c1 g1 l1 k1 h1 b1 a1 n1 c2 b2 a2 n2 c0 b0 a0 v0 : V) (x : Fin 17) : V :=
  match x.val with
  | 0 => n0 | 1 => c1 | 2 => g1 | 3 => l1 | 4 => k1 | 5 => h1 | 6 => b1 | 7 => a1
  | 8 => n1 | 9 => c2 | 10 => b2 | 11 => a2 | 12 => n2 | 13 => c0 | 14 => b0 | 15 => a0
  | _ => v0

private lemma c16_of_allWedgesHex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc6 : cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (hall : ∀ v : V, AllWedgesHex G v) :
    cycleGraph 16 ⊑ G := by
  have huniq : ∀ c c' : (cycleGraph 6).Copy G,
      c' 5 = c 5 → c' 0 = c 0 → c' 1 = c 1 → c' = c :=
    unique_copy_of_wedge hdeg hvt hcol hc4 hc8 hcollar
  obtain ⟨c_init⟩ := hc6
  let v0 : V := c_init 0
  obtain ⟨n0, n1, n2, hn01, hn02, hn12, hadj0, hadj1, hadj2, _⟩ := deg3_three_neighbors hdeg v0
  obtain ⟨H01, h01_5, h01_0, h01_1⟩ := (hall v0 n0 n1 hadj0 hadj1 hn01).2.2.2
  obtain ⟨H12, h12_5, h12_0, h12_1⟩ := (hall v0 n1 n2 hadj1 hadj2 hn12).2.2.2
  obtain ⟨H20, h20_5, h20_0, h20_1⟩ := (hall v0 n2 n0 hadj2 hadj0 hn02.symm).2.2.2
  have hadj_c1_n0 : G.Adj (H01 4) (H01 5) := H01.toHom.map_rel' (fin6_cycle_step 4)
  have hadj_c1_b1 : G.Adj (H01 4) (H01 3) := (H01.toHom.map_rel' (fin6_cycle_step 3)).symm
  have hne_n0_b1 : H01 5 ≠ H01 3 := fun h => absurd (H01.injective h) (by decide)
  obtain ⟨g1, hadj_c1_g1, hg1_ne_n0, hg1_ne_b1⟩ :=
    deg3_third_neighbor hdeg hadj_c1_n0 hadj_c1_b1 hne_n0_b1
  obtain ⟨Hext, hext_5, hext_0, hext_1⟩ :=
    (hall (H01 4) g1 (H01 3) hadj_c1_g1 hadj_c1_b1 hg1_ne_b1).2.2.2
  let φ : Fin 17 → V := mkPatchMap
    n0 (H01 4) g1 (Hext 4) (Hext 3) (Hext 2) (H01 3) (H01 2)
    n1 (H12 4) (H12 3) (H12 2) n2 (H20 4) (H20 3) (H20 2) v0
  have hH01_e : ∀ k : Fin 6, G.Adj (H01 k) (H01 (k + 1)) :=
    fun k => H01.toHom.map_rel' (fin6_cycle_step k)
  have hH12_e : ∀ k : Fin 6, G.Adj (H12 k) (H12 (k + 1)) :=
    fun k => H12.toHom.map_rel' (fin6_cycle_step k)
  have hH20_e : ∀ k : Fin 6, G.Adj (H20 k) (H20 (k + 1)) :=
    fun k => H20.toHom.map_rel' (fin6_cycle_step k)
  have hHext_e : ∀ k : Fin 6, G.Adj (Hext k) (Hext (k + 1)) :=
    fun k => Hext.toHom.map_rel' (fin6_cycle_step k)
  -- Check the 20 undirected edges of patchEdges:
  have hpatch_edge_dir : ∀ x y : Fin 17, (x, y) ∈ patchEdges → G.Adj (φ x) (φ y) := by
    intro x y hmem
    simp only [patchEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · change G.Adj n0 (H01 4); rw [← h01_5]; exact (hH01_e 4).symm
    · change G.Adj n0 (H20 2); rw [← h20_1]; exact hH20_e 1
    · exact hadj0.symm
    · exact hadj_c1_g1
    · exact (hH01_e 3).symm
    · change G.Adj g1 (Hext 4); rw [← hext_5]; exact (hHext_e 4).symm
    · exact (hHext_e 3).symm
    · exact (hHext_e 2).symm
    · change G.Adj (Hext 2) (H01 3); rw [← hext_1]; exact (hHext_e 1).symm
    · exact (hH01_e 2).symm
    · change G.Adj (H01 2) n1; rw [← h01_1]; exact (hH01_e 1).symm
    · change G.Adj n1 (H12 4); rw [← h12_5]; exact (hH12_e 4).symm
    · exact hadj1.symm
    · exact (hH12_e 3).symm
    · exact (hH12_e 2).symm
    · change G.Adj (H12 2) n2; rw [← h12_1]; exact (hH12_e 1).symm
    · change G.Adj n2 (H20 4); rw [← h20_5]; exact (hH20_e 4).symm
    · exact hadj2.symm
    · exact (hH20_e 3).symm
    · exact (hH20_e 2).symm
  have hpatch_hom : ∀ x y : Fin 17, patchAdj x y = true → G.Adj (φ x) (φ y) := by
    intro x y hxy
    rcases patchAdj_mem_edges x y hxy with h | h
    · exact hpatch_edge_dir x y h
    · exact (hpatch_edge_dir y x h).symm
  have hcol_phi : ∀ x : Fin 17,
      col (φ x) = if patchCol x then col v0 else !(col v0) := by
    have hstep : ∀ {a b : Fin 17}, patchAdj a b = true →
        col (φ a) = (if patchCol a then col v0 else !(col v0)) →
        col (φ b) = (if patchCol b then col v0 else !(col v0)) := by
      intro a b hab ha
      have hne_ab := patchAdj_bipartite a b hab
      have hadj_ab := hpatch_hom a b hab
      rw [col_eq_not_of_adj hcol hadj_ab.symm, ha]
      cases hpa : patchCol a <;> cases hpb : patchCol b <;> simp_all
    have h16 : col (φ 16) = (if patchCol 16 then col v0 else !(col v0)) := by
      change col v0 = _; simp [patchCol]
    have h0 := hstep (by decide : patchAdj 16 0 = true) h16
    have h1 := hstep (by decide : patchAdj 0 1 = true) h0
    have h2 := hstep (by decide : patchAdj 1 2 = true) h1
    have h3 := hstep (by decide : patchAdj 2 3 = true) h2
    have h4 := hstep (by decide : patchAdj 3 4 = true) h3
    have h5 := hstep (by decide : patchAdj 4 5 = true) h4
    have h6 := hstep (by decide : patchAdj 5 6 = true) h5
    have h7 := hstep (by decide : patchAdj 6 7 = true) h6
    have h8 := hstep (by decide : patchAdj 16 8 = true) h16
    have h9 := hstep (by decide : patchAdj 8 9 = true) h8
    have h10 := hstep (by decide : patchAdj 9 10 = true) h9
    have h11 := hstep (by decide : patchAdj 10 11 = true) h10
    have h12 := hstep (by decide : patchAdj 16 12 = true) h16
    have h13 := hstep (by decide : patchAdj 12 13 = true) h12
    have h14 := hstep (by decide : patchAdj 13 14 = true) h13
    have h15 := hstep (by decide : patchAdj 14 15 = true) h14
    intro x; fin_cases x <;> assumption
  have hcol_ne : ∀ a b : Fin 17, patchCol a ≠ patchCol b → φ a ≠ φ b := by
    intro a b hne heq
    have hca := hcol_phi a
    have hcb := hcol_phi b
    rw [heq] at hca
    have heq_if := hca.symm.trans hcb
    cases hpa : patchCol a <;> cases hpb : patchCol b <;> simp_all
  -- Cross-hexagon distinctness at the 4 degree-3 boundary junctions (0, 8, 12, 6):
  have hne_1_15 : φ 1 ≠ φ 15 := by
    intro heq
    change H01 4 = H20 2 at heq
    let cA := revHexCopy (shiftHexCopy H01 5)
    let cB := shiftHexCopy H20 1
    have hsame : cA = cB := huniq cB cA
      (by change H01 (-(5 : Fin 6) + 5) = H20 ((5 : Fin 6) + 1); exact h01_0.trans h20_0.symm)
      (by change H01 (-(0 : Fin 6) + 5) = H20 ((0 : Fin 6) + 1); exact h01_5.trans h20_1.symm)
      (by change H01 (-(1 : Fin 6) + 5) = H20 ((1 : Fin 6) + 1); exact heq)
    have h4 : cA 4 = cB 4 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 4
    change H01 (-(4 : Fin 6) + 5) = H20 ((4 : Fin 6) + 1) at h4
    exact hn12 ((h01_1.symm.trans h4).trans h20_5)
  have hne_7_9 : φ 7 ≠ φ 9 := by
    intro heq
    change H01 2 = H12 4 at heq
    let cA := shiftHexCopy H01 1
    let cB := revHexCopy (shiftHexCopy H12 5)
    have hsame : cA = cB := huniq cB cA
      (by change H01 ((5 : Fin 6) + 1) = H12 (-(5 : Fin 6) + 5); exact h01_0.trans h12_0.symm)
      (by change H01 ((0 : Fin 6) + 1) = H12 (-(0 : Fin 6) + 5); exact h01_1.trans h12_5.symm)
      (by change H01 ((1 : Fin 6) + 1) = H12 (-(1 : Fin 6) + 5); exact heq)
    have h4 : cA 4 = cB 4 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 4
    change H01 ((4 : Fin 6) + 1) = H12 (-(4 : Fin 6) + 5) at h4
    exact hn02 ((h01_5.symm.trans h4).trans h12_1)
  have hne_11_13 : φ 11 ≠ φ 13 := by
    intro heq
    change H12 2 = H20 4 at heq
    let cA := shiftHexCopy H12 1
    let cB := revHexCopy (shiftHexCopy H20 5)
    have hsame : cA = cB := huniq cB cA
      (by change H12 ((5 : Fin 6) + 1) = H20 (-(5 : Fin 6) + 5); exact h12_0.trans h20_0.symm)
      (by change H12 ((0 : Fin 6) + 1) = H20 (-(0 : Fin 6) + 5); exact h12_1.trans h20_5.symm)
      (by change H12 ((1 : Fin 6) + 1) = H20 (-(1 : Fin 6) + 5); exact heq)
    have h4 : cA 4 = cB 4 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 4
    change H12 ((4 : Fin 6) + 1) = H20 (-(4 : Fin 6) + 5) at h4
    exact hn01.symm ((h12_5.symm.trans h4).trans h20_1)
  have hne_5_7 : φ 5 ≠ φ 7 := by
    intro heq
    change Hext 2 = H01 2 at heq
    let cA := shiftHexCopy Hext 1
    let cB := revHexCopy (shiftHexCopy H01 3)
    have hsame : cA = cB := huniq cB cA
      (by change Hext ((5 : Fin 6) + 1) = H01 (-(5 : Fin 6) + 3); exact hext_0)
      (by change Hext ((0 : Fin 6) + 1) = H01 (-(0 : Fin 6) + 3); exact hext_1)
      (by change Hext ((1 : Fin 6) + 1) = H01 (-(1 : Fin 6) + 3); exact heq)
    have h4 : cA 4 = cB 4 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 4
    change Hext ((4 : Fin 6) + 1) = H01 (-(4 : Fin 6) + 3) at h4
    exact hg1_ne_n0 (hext_5.symm.trans h4)
  -- Check the 29 distance-2 pairs in patchDist2Pairs:
  have hdist2_pair : ∀ a b : Fin 17, (a, b) ∈ patchDist2Pairs → φ a ≠ φ b := by
    intro a b hmem
    simp only [patchDist2Pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · intro h; change n0 = g1 at h; rw [← h01_5] at h; exact hg1_ne_n0 h.symm
    · intro h; change n0 = H01 3 at h; rw [← h01_5] at h; exact absurd (H01.injective h) (by decide)
    · exact hn01
    · exact hn02
    · intro h; change n0 = H20 3 at h; rw [← h20_1] at h; exact absurd (H20.injective h) (by decide)
    · intro h; change H01 4 = Hext 4 at h; rw [← hext_0] at h; exact absurd (Hext.injective h) (by decide)
    · intro h; change H01 4 = Hext 2 at h; rw [← hext_0] at h; exact absurd (Hext.injective h) (by decide)
    · intro h; exact absurd (H01.injective h) (by decide)
    · exact hne_1_15
    · intro h; change H01 4 = v0 at h; rw [← h01_0] at h; exact absurd (H01.injective h) (by decide)
    · intro h; change g1 = Hext 3 at h; rw [← hext_5] at h; exact absurd (Hext.injective h) (by decide)
    · exact hg1_ne_b1
    · intro h; exact absurd (Hext.injective h) (by decide)
    · intro h; change Hext 3 = H01 3 at h; rw [← hext_1] at h; exact absurd (Hext.injective h) (by decide)
    · exact hne_5_7
    · intro h; change H01 3 = n1 at h; rw [← h01_1] at h; exact absurd (H01.injective h) (by decide)
    · exact hne_7_9
    · intro h; change H01 2 = v0 at h; rw [← h01_0] at h; exact absurd (H01.injective h) (by decide)
    · intro h; change n1 = H12 3 at h; rw [← h12_5] at h; exact absurd (H12.injective h) (by decide)
    · exact hn12
    · intro h; exact absurd (H12.injective h) (by decide)
    · intro h; change H12 4 = v0 at h; rw [← h12_0] at h; exact absurd (H12.injective h) (by decide)
    · intro h; change H12 3 = n2 at h; rw [← h12_1] at h; exact absurd (H12.injective h) (by decide)
    · exact hne_11_13
    · intro h; change H12 2 = v0 at h; rw [← h12_0] at h; exact absurd (H12.injective h) (by decide)
    · intro h; change n2 = H20 3 at h; rw [← h20_5] at h; exact absurd (H20.injective h) (by decide)
    · intro h; exact absurd (H20.injective h) (by decide)
    · intro h; change H20 4 = v0 at h; rw [← h20_0] at h; exact absurd (H20.injective h) (by decide)
    · intro h; change H20 2 = v0 at h; rw [← h20_0] at h; exact absurd (H20.injective h) (by decide)
  have hdist2_ne : ∀ m a b : Fin 17,
      patchAdj m a = true → patchAdj m b = true → a ≠ b → φ a ≠ φ b := by
    intro m a b hma hmb hab
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact hdist2_pair a b (patchDist2_mem_pairs m a b hma hmb hlt)
    · exact absurd rfl hab
    · exact (hdist2_pair b a (patchDist2_mem_pairs m b a hmb hma hgt)).symm
  have hdist4_ne : ∀ a b x m y : Fin 17,
      patchAdj a x = true → patchAdj x m = true →
      patchAdj m y = true → patchAdj y b = true →
      a ≠ m → x ≠ y → φ a ≠ φ b := by
    intro a b x m y hax hxm hmy hyb ham hxy heq
    apply hc4
    have hba : G.Adj (φ y) (φ a) := by rw [heq]; exact hpatch_hom y b hyb
    exact OMA.R_Erdos64_erdos_64_R4.square_of_four
      (hpatch_hom a x hax) (hpatch_hom x m hxm) (hpatch_hom m y hmy) hba
      (hdist2_ne x a m (patchAdj_symm a x hax) hxm ham)
      (hdist2_ne m x y (patchAdj_symm x m hxm) hmy hxy)
  have h_lt6_ne : ∀ a b : Fin 17, a ≠ b →
      (min a b, max a b) ∉ dist6Table → φ a ≠ φ b := by
    intro a b hab hnot6
    by_cases hcol_ab : patchCol a = patchCol b
    · wlog hlt : a < b generalizing a b
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
        have hnot6' : (min b a, max b a) ∉ dist6Table := by rwa [min_comm, max_comm]
        exact (this b a hab.symm hnot6' hcol_ab.symm hba).symm
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hnot6
      have hv := patch_same_col_valid a b hlt hcol_ab hnot6
      dsimp only [validWitness] at hv
      cases hw : patchWitness a b with
      | inl m =>
        rw [hw] at hv
        simp only [Bool.and_eq_true] at hv
        exact hdist2_ne m a b hv.1 hv.2 (ne_of_lt hlt)
      | inr xmy =>
        rcases xmy with ⟨x, m, y⟩
        rw [hw] at hv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
        exact hdist4_ne a b x m y hv.1.1.1.1.1 hv.1.1.1.1.2 hv.1.1.1.2 hv.1.1.2 hv.1.2 hv.2
    · exact hcol_ne a b hcol_ab
  have hdist6_exclude : ∀ (p0 p1 p2 p3 p4 p5 p6 : Fin 17) (C : (cycleGraph 6).Copy G),
      validDist6Path p0 p1 p2 p3 p4 p5 p6 = true →
      C 5 = φ p0 → C 0 = φ p1 → C 1 = φ p2 →
      (C 2 ≠ φ p3 ∨ C 3 ≠ φ p4) →
      φ p0 ≠ φ p6 := by
    intro p0 p1 p2 p3 p4 p5 p6 C hval hC5 hC0 hC1 hCdiff heq
    dsimp only [validDist6Path] at hval
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨⟨⟨⟨⟨e01, e12⟩, e23⟩, e34⟩, e45⟩, e56⟩,
      ⟨hp13, hp15, hp35, hp02, hp04, hp24⟩⟩,
      nd13, nd15, nd35, nd02, nd04, nd24⟩
    have e50 : G.Adj (φ p5) (φ p0) := by rw [heq]; exact hpatch_hom p5 p6 e56
    let C' := mkHexCopy hcol (φ p1) (φ p2) (φ p3) (φ p4) (φ p5) (φ p0)
      (hpatch_hom p1 p2 e12) (hpatch_hom p2 p3 e23) (hpatch_hom p3 p4 e34)
      (hpatch_hom p4 p5 e45) e50 (hpatch_hom p0 p1 e01)
      (h_lt6_ne p1 p3 hp13 nd13) (h_lt6_ne p1 p5 hp15 nd15) (h_lt6_ne p3 p5 hp35 nd35)
      (h_lt6_ne p2 p4 hp24 nd24) (h_lt6_ne p2 p0 hp02.symm (by rwa [min_comm, max_comm]))
      (h_lt6_ne p4 p0 hp04.symm (by rwa [min_comm, max_comm]))
    have hsame : C' = C := huniq C C'
      (by change φ p0 = C 5; exact hC5.symm)
      (by change φ p1 = C 0; exact hC0.symm)
      (by change φ p2 = C 1; exact hC1.symm)
    rcases hCdiff with hne2 | hne3
    · have h2 : C' 2 = C 2 :=
        congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 2
      exact hne2 h2.symm
    · have h3 : C' 3 = C 3 :=
        congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hsame) 3
      exact hne3 h3.symm
  let Ch_9_8_16 := shiftHexCopy H12 5
  let Ch_11_12_16 := revHexCopy (shiftHexCopy H12 1)
  let Ch_10_9_8 := shiftHexCopy H12 4
  let Ch_13_14_15 := revHexCopy (shiftHexCopy H20 3)
  let Ch_12_16_0 := H20
  let Ch_14_15_0 := revHexCopy (shiftHexCopy H20 2)
  have hd6_2_10 : φ 2 ≠ φ 10 := (hdist6_exclude 10 9 8 16 0 1 2 Ch_10_9_8 (by decide)
    rfl rfl h12_5
    (Or.inr (by change H12 1 ≠ φ 0; rw [h12_1]; exact h_lt6_ne 12 0 (by decide) (by decide)))).symm
  have hd6_3_9 : φ 3 ≠ φ 9 := (hdist6_exclude 9 8 16 0 1 2 3 Ch_9_8_16 (by decide)
    rfl h12_5 h12_0
    (Or.inl (by change H12 1 ≠ φ 0; rw [h12_1]; exact h_lt6_ne 12 0 (by decide) (by decide)))).symm
  have hd6_3_11 : φ 3 ≠ φ 11 := (hdist6_exclude 11 12 16 0 1 2 3 Ch_11_12_16 (by decide)
    rfl h12_1 h12_0
    (Or.inl (by change H12 5 ≠ φ 0; rw [h12_5]; exact h_lt6_ne 8 0 (by decide) (by decide)))).symm
  have hd6_3_13 : φ 3 ≠ φ 13 := (hdist6_exclude 13 14 15 0 1 2 3 Ch_13_14_15 (by decide)
    rfl rfl rfl
    (Or.inr (by change H20 0 ≠ φ 1; rw [h20_0]; exact h_lt6_ne 16 1 (by decide) (by decide)))).symm
  have hd6_4_10 : φ 4 ≠ φ 10 := (hdist6_exclude 10 9 8 7 6 5 4 Ch_10_9_8 (by decide)
    rfl rfl h12_5
    (Or.inl (by change H12 0 ≠ φ 7; rw [h12_0]; exact h_lt6_ne 16 7 (by decide) (by decide)))).symm
  have hd6_4_12 : φ 4 ≠ φ 12 := (hdist6_exclude 12 16 0 1 2 3 4 Ch_12_16_0 (by decide)
    h20_5 h20_0 h20_1
    (Or.inl (by change H20 2 ≠ φ 1; exact h_lt6_ne 15 1 (by decide) (by decide)))).symm
  have hd6_4_14 : φ 4 ≠ φ 14 := (hdist6_exclude 14 15 0 1 2 3 4 Ch_14_15_0 (by decide)
    rfl rfl h20_1
    (Or.inl (by change H20 0 ≠ φ 1; rw [h20_0]; exact h_lt6_ne 16 1 (by decide) (by decide)))).symm
  have hd6_5_11 : φ 5 ≠ φ 11 := (hdist6_exclude 11 12 16 0 1 6 5 Ch_11_12_16 (by decide)
    rfl h12_1 h12_0
    (Or.inl (by change H12 5 ≠ φ 0; rw [h12_5]; exact h_lt6_ne 8 0 (by decide) (by decide)))).symm
  have hd6_5_13 : φ 5 ≠ φ 13 := (hdist6_exclude 13 14 15 0 1 6 5 Ch_13_14_15 (by decide)
    rfl rfl rfl
    (Or.inr (by change H20 0 ≠ φ 1; rw [h20_0]; exact h_lt6_ne 16 1 (by decide) (by decide)))).symm
  have hphi_inj : Function.Injective φ := by
    intro a b heq
    by_contra hab
    change a ≠ b at hab
    by_cases hmem : (min a b, max a b) ∈ dist6Table
    · wlog hlt : a < b generalizing a b
      · have hba : b < a := lt_of_le_of_ne (not_lt.mp hlt) hab.symm
        exact this heq.symm hab.symm (by rwa [min_comm, max_comm]) hba
      rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)] at hmem
      simp only [dist6Table, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hd6_2_10 heq
      · exact hd6_3_9 heq
      · exact hd6_3_11 heq
      · exact hd6_3_13 heq
      · exact hd6_4_10 heq
      · exact hd6_4_12 heq
      · exact hd6_4_14 heq
      · exact hd6_5_11 heq
      · exact hd6_5_13 heq
    · exact h_lt6_ne a b hab hmem heq
  let idx16 : List (Fin 17) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let L16 : List V := idx16.map φ
  have hnd : L16.Nodup := List.Nodup.map hphi_inj (by decide)
  have hchain : L16.IsChain G.Adj := by
    simp only [L16, idx16, List.map, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨hpatch_hom 0 1 (by decide), hpatch_hom 1 2 (by decide), hpatch_hom 2 3 (by decide),
      hpatch_hom 3 4 (by decide), hpatch_hom 4 5 (by decide), hpatch_hom 5 6 (by decide),
      hpatch_hom 6 7 (by decide), hpatch_hom 7 8 (by decide), hpatch_hom 8 9 (by decide),
      hpatch_hom 9 10 (by decide), hpatch_hom 10 11 (by decide), hpatch_hom 11 12 (by decide),
      hpatch_hom 12 13 (by decide), hpatch_hom 13 14 (by decide), hpatch_hom 14 15 (by decide)⟩
  have hclose : ∀ h : L16 ≠ [], G.Adj (L16.getLast h) (L16.head h) := by
    intro _
    exact hpatch_hom 15 0 (by decide)
  have hlen : L16.length = 16 := rfl
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G L16 (by omega) hnd hchain hclose
  rwa [hlen] at hring

end HoneycombPatchH3

/- ## Shared Arithmetic & Segmented-List Cycle Builders -/

section SharedBuilders

/-- For any even `m ≥ 8` and `M ≥ 2m - 4`, there exists `k ≥ 3` with `m ≤ 2^k ≤ M` and `Even (2^k - m)`. -/
private lemma exists_pow2_in_even_interval {m M : ℕ}
    (heven : Even m) (hm8 : 8 ≤ m) (hM : 2 * m - 4 ≤ M) :
    ∃ k : ℕ, 3 ≤ k ∧ m ≤ 2 ^ k ∧ 2 ^ k ≤ M ∧ Even (2 ^ k - m) := by
  let k : ℕ := Nat.clog 2 m
  have hle : m ≤ 2 ^ k := Nat.le_pow_clog (by decide) m
  have hk3 : 3 ≤ k := by
    by_contra hlt
    have hk2 : k ≤ 2 := by omega
    have hpow : 2 ^ k ≤ 4 := by
      interval_cases k <;> decide
    omega
  have hlt_prev : 2 ^ (k - 1) < m :=
    (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega)
  have hev_prev : Even (2 ^ (k - 1)) := by
    obtain ⟨t, ht⟩ : ∃ t, k - 1 = t + 1 := ⟨k - 2, by omega⟩
    rw [ht, pow_succ']
    exact even_two_mul _
  rcases heven with ⟨m2, rfl⟩
  rcases hev_prev with ⟨p2, hp2⟩
  rw [hp2] at hlt_prev
  have hp_le : p2 + p2 + 2 ≤ m2 + m2 := by omega
  have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
  have h2k_le : 2 ^ k ≤ M := by
    rw [hpow_eq, hp2]
    omega
  refine ⟨k, hk3, hle, h2k_le, ⟨2 * p2 - m2, ?_⟩⟩
  rw [hpow_eq, hp2]
  omega

private lemma isChain_map_rel {α β : Type*} {R1 : α → α → Prop} {R2 : β → β → Prop}
    (f : α → β) (hf : ∀ ⦃x y⦄, R1 x y → R2 (f x) (f y)) :
    ∀ {l : List α}, l.IsChain R1 → (l.map f).IsChain R2
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | a :: b :: tl, h => by
    simp only [List.map, List.isChain_cons_cons] at h ⊢
    exact ⟨hf h.1, isChain_map_rel f hf h.2⟩

private lemma list_eq_six_of_length {α : Type*} {l : List α} (hl : l.length = 6) :
    ∃ v0 v1 v2 v3 v4 v5 : α, l = [v0, v1, v2, v3, v4, v5] := by
  rcases l with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    simp_all

private lemma length_flatMap_finRange {α : Type*} (r : ℕ) (seg : Fin r → List α) :
    ((List.finRange r).flatMap seg).length = ∑ k : Fin r, (seg k).length := by
  rw [List.length_flatMap, Fin.sum_univ_def]

/-- Concatenating `r ≥ 1` non-empty pairwise-disjoint `IsChain G.Adj` segments with boundary
adjacencies produces `cycleGraph L.length ⊑ G` of length `∑ k : Fin r, (seg k).length`. -/
private lemma cycle_of_segmented_ring {V : Type} (G : SimpleGraph V)
    {r : ℕ} (hr : 1 ≤ r) (seg : Fin r → List V)
    (hne : ∀ k : Fin r, seg k ≠ [])
    (hnd_seg : ∀ k : Fin r, (seg k).Nodup)
    (hch_seg : ∀ k : Fin r, (seg k).IsChain G.Adj)
    (hdisj : ∀ k1 k2 : Fin r, k1 ≠ k2 → ∀ x ∈ seg k1, ∀ y ∈ seg k2, x ≠ y)
    (hlink : ∀ (i : ℕ) (hi : i + 1 < r),
      G.Adj ((seg ⟨i, by omega⟩).getLast (hne ⟨i, by omega⟩))
        ((seg ⟨i + 1, hi⟩).head (hne ⟨i + 1, hi⟩)))
    (hclose_seg : G.Adj ((seg ⟨r - 1, by omega⟩).getLast (hne ⟨r - 1, by omega⟩))
      ((seg ⟨0, hr⟩).head (hne ⟨0, hr⟩)))
    (hlarge : 3 ≤ ((List.finRange r).flatMap seg).length) :
    cycleGraph ((List.finRange r).flatMap seg).length ⊑ G := by
  let L : List V := (List.finRange r).flatMap seg
  have hnd : L.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun k _ => hnd_seg k, ?_⟩
    exact (List.nodup_finRange r).imp (fun {k1 k2} hne_k =>
      List.disjoint_left.mpr (fun x hx1 hx2 => hdisj k1 k2 hne_k x hx1 x hx2 rfl))
  have hchain_append : ∀ {l1 l2 : List V} (h1 : l1 ≠ []) (h2 : l2 ≠ []),
      l1.IsChain G.Adj → l2.IsChain G.Adj →
      G.Adj (l1.getLast h1) (l2.head h2) → (l1 ++ l2).IsChain G.Adj := by
    intro l1 l2 h1 h2 hc1 hc2 hadj
    rw [List.isChain_append]
    refine ⟨hc1, hc2, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast h1] at hx
    rw [List.head?_eq_some_head h2] at hy
    cases hx; cases hy
    exact hadj
  have hpref : ∀ (n : ℕ) (hn1 : 1 ≤ n) (hnr : n ≤ r),
      ∃ (P : List V) (hP : P ≠ []),
        P = ((List.finRange r).take n).flatMap seg ∧
        P.IsChain G.Adj ∧
        P.head hP = (seg ⟨0, hr⟩).head (hne _) ∧
        P.getLast hP = (seg ⟨n - 1, by omega⟩).getLast (hne _) := by
    intro n
    induction n with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmr
      by_cases hm0 : m = 0
      · subst hm0
        have htake1 : (List.finRange r).take 1 = [⟨0, hr⟩] := by
          cases r with
          | zero => omega
          | succ r' => simp [List.finRange_succ]
        refine ⟨seg ⟨0, hr⟩, hne _, ?_, hch_seg _, rfl, rfl⟩
        simp [htake1]
      · obtain ⟨Pm, hPm, hPm_eq, hPm_ch, hPm_hd, hPm_lt⟩ := ih (by omega) (by omega)
        have hget : (List.finRange r)[m]? = some ⟨m, hmr⟩ := by
          have hlen_fr : m < (List.finRange r).length := by simp; omega
          rw [List.getElem?_eq_getElem hlen_fr]
          simp
        have htake_succ : (List.finRange r).take (m + 1) =
            (List.finRange r).take m ++ [⟨m, hmr⟩] := by
          rw [List.take_add_one, hget]
          rfl
        let Pnext := Pm ++ seg ⟨m, hmr⟩
        have hPn_ne : Pnext ≠ [] := List.append_ne_nil_of_left_ne_nil hPm _
        have hadj_m : G.Adj (Pm.getLast hPm) ((seg ⟨m, hmr⟩).head (hne _)) := by
          rw [hPm_lt]
          have hm_idx : (⟨m - 1 + 1, by omega⟩ : Fin r) = ⟨m, hmr⟩ := by ext; dsimp; omega
          have hl := hlink (m - 1) (by omega)
          simpa [hm_idx] using hl
        refine ⟨Pnext, hPn_ne, ?_,
          hchain_append hPm (hne _) hPm_ch (hch_seg _) hadj_m,
          ?_, ?_⟩
        · simp [Pnext, htake_succ, hPm_eq]
        · rw [List.head_append_of_ne_nil hPm, hPm_hd]
        · rw [List.getLast_append_of_ne_nil _ (hne _)]
          rfl
  obtain ⟨P, hP_ne, hP_eq, hP_ch, hP_hd, hP_lt⟩ := hpref r hr (le_refl r)
  have htake_all : (List.finRange r).take r = List.finRange r :=
    List.take_of_length_le (by simp)
  rw [htake_all] at hP_eq
  subst hP_eq
  refine OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G _ hlarge hnd hP_ch ?_
  intro _
  rw [hP_lt, hP_hd]
  exact hclose_seg

end SharedBuilders

/- ## Section 3: Case `h = 1` (`UniqueWedgeHex`) — Disjoint Hexagon Factor & Alternating Return -/

section DisjointHexFactorH1

private def copyFinset {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) : Finset V :=
  Finset.univ.image c

private lemma mem_copyFinset_iff {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (v : V) :
    v ∈ copyFinset c ↔ ∃ i : Fin 6, c i = v := by
  simp [copyFinset]

private lemma copyFinset_shift {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    copyFinset (shiftHexCopy c k) = copyFinset c := by
  ext v
  simp only [mem_copyFinset_iff, shiftHexCopy_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - k, by rw [fin6_sub_add_cancel]⟩

private lemma copyFinset_rev {V : Type} [DecidableEq V] {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) :
    copyFinset (revHexCopy c) = copyFinset c := by
  ext v
  simp only [mem_copyFinset_iff, revHexCopy_apply]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨-i, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨-j, by simp⟩

/-- Under `∀ v, UniqueWedgeHex G v`, any two `6`-cycle copies sharing a vertex have the exact same
vertex set! -/
private lemma same_copyFinset_of_shared_vertex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (huniq_w : ∀ v : V, UniqueWedgeHex G v)
    (c c' : (cycleGraph 6).Copy G) (i j : Fin 6) (hij : c i = c' j) :
    copyFinset c = copyFinset c' := by
  let cA := shiftHexCopy c i
  let cB := shiftHexCopy c' j
  have hcA0 : cA 0 = c i := by simp [cA]
  have hcB0 : cB 0 = c i := by simp [cB, hij]
  have hwA : HexWedge G (cA 5) (c i) (cA 1) :=
    ⟨fun h => absurd (cA.injective h) (by decide),
     by rw [← hcA0]; exact (cA.toHom.map_rel' (fin6_cycle_step 5)).symm,
     by rw [← hcA0]; exact cA.toHom.map_rel' (fin6_cycle_step 0),
     cA, rfl, hcA0, rfl⟩
  have hwB : HexWedge G (cB 5) (c i) (cB 1) :=
    ⟨fun h => absurd (cB.injective h) (by decide),
     by rw [← hcB0]; exact (cB.toHom.map_rel' (fin6_cycle_step 5)).symm,
     by rw [← hcB0]; exact cB.toHom.map_rel' (fin6_cycle_step 0),
     cB, rfl, hcB0, rfl⟩
  have hpair := huniq_w (c i) (cA 5) (cA 1) (cB 5) (cB 1) hwA hwB
  have hmem5 : cB 5 ∈ ({cA 5, cA 1} : Finset V) := by rw [hpair]; simp
  have hmem1 : cB 1 ∈ ({cA 5, cA 1} : Finset V) := by rw [hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem5 hmem1
  have hneB : cB 5 ≠ cB 1 := fun h => absurd (cB.injective h) (by decide)
  rcases hmem5 with h55 | h51 <;> rcases hmem1 with h15 | h11
  · exact absurd (h55.trans h15.symm) hneB
  · have heq : cB = cA := unique_copy_of_wedge hdeg hvt hcol hc4 hc8 hcollar cA cB
      h55 (hcB0.trans hcA0.symm) h11
    calc copyFinset c = copyFinset cA := (copyFinset_shift c i).symm
      _ = copyFinset cB := by rw [heq]
      _ = copyFinset c' := copyFinset_shift c' j
  · have heq : revHexCopy cB = cA := unique_copy_of_wedge hdeg hvt hcol hc4 hc8 hcollar cA (revHexCopy cB)
      (by change cB (-(5 : Fin 6)) = cA 5; exact h15)
      (by change cB (-(0 : Fin 6)) = cA 0; exact hcB0.trans hcA0.symm)
      (by change cB (-(1 : Fin 6)) = cA 1; exact h51)
    calc copyFinset c = copyFinset cA := (copyFinset_shift c i).symm
      _ = copyFinset (revHexCopy cB) := by rw [heq]
      _ = copyFinset cB := copyFinset_rev cB
      _ = copyFinset c' := copyFinset_shift c' j
  · exact absurd (h51.trans h11.symm) hneB

/-- **Theorem 3.1 (`h = 1` Case)**: Under `∀ v, UniqueWedgeHex G v`, `G` contains a `2^k`-cycle for
some `k ≥ 3`. -/
private lemma pow2_of_uniqueWedgeHex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hodd : ∀ m : ℕ, 1 ≤ m → ¬ cycleGraph (2 * m + 1) ⊑ G)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc6 : cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcov6 : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (huniq_w : ∀ v : V, UniqueWedgeHex G v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  -- 1. Partition V into disjoint 6-rings:
  let baseCopy : V → (cycleGraph 6).Copy G := fun v => Classical.choose (hcov6 v)
  have hbase0 : ∀ v : V, baseCopy v 0 = v := fun v => Classical.choose_spec (hcov6 v)
  let hexSet : V → Finset V := fun v => copyFinset (baseCopy v)
  have hmem_self : ∀ v : V, v ∈ hexSet v := fun v => (mem_copyFinset_iff _ v).mpr ⟨0, hbase0 v⟩
  have hhex_eq_of_copy : ∀ (c : (cycleGraph 6).Copy G) (i : Fin 6),
      hexSet (c i) = copyFinset c := by
    intro c i
    exact same_copyFinset_of_shared_vertex hdeg hvt hcol hc4 hc8 hcollar huniq_w
      (baseCopy (c i)) c 0 i (hbase0 (c i))
  have hhex_eq_of_mem : ∀ {u v : V}, u ∈ hexSet v → hexSet u = hexSet v := by
    intro u v huv
    rcases (mem_copyFinset_iff _ u).mp huv with ⟨i, rfl⟩
    exact hhex_eq_of_copy (baseCopy v) i
  let Rings : Finset (Finset V) := Finset.univ.image hexSet
  let Ring := { R : Finset V // R ∈ Rings }
  let ringOf : V → Ring := fun v => ⟨hexSet v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩
  have hring_disj : ∀ {R1 R2 : Ring}, R1 ≠ R2 → ∀ x ∈ R1.1, ∀ y ∈ R2.1, x ≠ y := by
    intro R1 R2 hne x hx y hy hxy
    subst hxy
    rcases Finset.mem_image.mp R1.2 with ⟨v1, _, hv1⟩
    rcases Finset.mem_image.mp R2.2 with ⟨v2, _, hv2⟩
    rw [← hv1] at hx; rw [← hv2] at hy
    have h1 := hhex_eq_of_mem hx
    have h2 := hhex_eq_of_mem hy
    apply hne
    ext1
    rw [← hv1, ← h1, h2, hv2]
  -- Canonical copy on each Ring:
  have hring_rep : ∀ R : Ring, ∃ c : (cycleGraph 6).Copy G, copyFinset c = R.1 := by
    intro R
    rcases Finset.mem_image.mp R.2 with ⟨v, _, hv⟩
    exact ⟨baseCopy v, hv⟩
  let ringCopy : Ring → (cycleGraph 6).Copy G := fun R => Classical.choose (hring_rep R)
  have hringCopy_set : ∀ R : Ring, copyFinset (ringCopy R) = R.1 :=
    fun R => Classical.choose_spec (hring_rep R)
  have hringOf_copy : ∀ (R : Ring) (p : Fin 6), ringOf (ringCopy R p) = R := by
    intro R p
    ext1
    change hexSet (ringCopy R p) = R.1
    rw [hhex_eq_of_copy (ringCopy R) p, hringCopy_set R]
  have hport_exists : ∀ v : V, ∃ p : Fin 6, ringCopy (ringOf v) p = v := by
    intro v
    have hv : v ∈ copyFinset (ringCopy (ringOf v)) := by
      rw [hringCopy_set]; exact hmem_self v
    exact (mem_copyFinset_iff _ v).mp hv
  let portOf : V → Fin 6 := fun v => Classical.choose (hport_exists v)
  have hportOf_spec : ∀ v : V, ringCopy (ringOf v) (portOf v) = v :=
    fun v => Classical.choose_spec (hport_exists v)
  have hportOf_copy : ∀ (R : Ring) (p : Fin 6), portOf (ringCopy R p) = p := by
    intro R p
    have h := hportOf_spec (ringCopy R p)
    rw [hringOf_copy R p] at h
    exact (ringCopy R).injective h
  -- 2. Matching involution μ : V → V (unique cross-ring neighbor):
  have hmu_exists : ∀ u : V, ∃! z : V, G.Adj u z ∧ ringOf z ≠ ringOf u := by
    intro u
    let R := ringOf u
    let p := portOf u
    have hu_eq : ringCopy R p = u := hportOf_spec u
    obtain ⟨w, hcw, hw_adj, _, _, _⟩ := hcollar (ringCopy R)
    have hwnotR : ringOf (w p) ≠ R := by
      intro heq
      have hw_mem : w p ∈ copyFinset (ringCopy R) := by
        rw [hringCopy_set R, ← heq]; exact hmem_self (w p)
      rcases (mem_copyFinset_iff _ _).mp hw_mem with ⟨i, hi⟩
      exact hcw i p hi
    refine ⟨w p, ⟨by rw [← hu_eq]; exact hw_adj p, hwnotR⟩, ?_⟩
    intro z ⟨huz, hzR⟩
    rw [← hu_eq] at huz
    rcases hex_neighbor_cases hdeg (ringCopy R) w hcw hw_adj p huz with rfl | rfl | rfl
    · exact absurd (hringOf_copy R (p + 1)) hzR
    · exact absurd (hringOf_copy R (p + 5)) hzR
    · rfl
  let μ : V → V := fun u => Classical.choose (hmu_exists u).exists
  have hmu_adj : ∀ u : V, G.Adj u (μ u) :=
    fun u => (Classical.choose_spec (hmu_exists u).exists).1
  have hmu_ring_ne : ∀ u : V, ringOf (μ u) ≠ ringOf u :=
    fun u => (Classical.choose_spec (hmu_exists u).exists).2
  have hmu_uniq : ∀ {u z : V}, G.Adj u z → ringOf z ≠ ringOf u → z = μ u := by
    intro u z hadj hne
    exact (hmu_exists u).unique ⟨hadj, hne⟩ ⟨hmu_adj u, hmu_ring_ne u⟩
  have hmu_invol : ∀ u : V, μ (μ u) = u := by
    intro u
    exact (hmu_uniq (hmu_adj u).symm (hmu_ring_ne u).symm).symm
  -- 3. No parallel matching edges between any two rings!
  have hno_parallel : ∀ {u1 u2 : V},
      ringOf u1 = ringOf u2 → ringOf (μ u1) = ringOf (μ u2) → u1 = u2 := by
    intro u1 u2 hR1 hR2
    by_contra hne_u
    let R1 := ringOf u1
    let R2 := ringOf (μ u1)
    have hR12_ne : R1 ≠ R2 := (hmu_ring_ne u1).symm
    let p1 := portOf u1
    let p2 := portOf u2
    have hu1 : ringCopy R1 p1 = u1 := hportOf_spec u1
    have hu2 : ringCopy R1 p2 = u2 := by
      have h := hportOf_spec u2
      rwa [← hR1] at h
    have hp12 : p1 ≠ p2 := fun hp => hne_u (by rw [← hu1, ← hu2, hp])
    let q1 := portOf (μ u1)
    let q2 := portOf (μ u2)
    have hmu1 : ringCopy R2 q1 = μ u1 := hportOf_spec (μ u1)
    have hmu2 : ringCopy R2 q2 = μ u2 := by
      have h := hportOf_spec (μ u2)
      rwa [← hR2] at h
    have hq12 : q2 ≠ q1 := by
      intro hq
      apply hne_u
      have hm : μ u2 = μ u1 := by rw [← hmu1, ← hmu2, hq]
      calc u1 = μ (μ u1) := (hmu_invol u1).symm
        _ = μ (μ u2) := by rw [hm]
        _ = u2 := hmu_invol u2
    -- Build the 2-segment cycle Lpar = segA ++ segB:
    let segA : List V := (fin6Arc false p1 p2).map (ringCopy R1)
    let segB : List V := (fin6Arc false q2 q1).map (ringCopy R2)
    have hsegA_ne : segA ≠ [] := by simp [segA, fin6Arc_nonempty]
    have hsegB_ne : segB ≠ [] := by simp [segB, fin6Arc_nonempty]
    have hsegA_nd : segA.Nodup :=
      List.Nodup.map (ringCopy R1).injective (fin6Arc_nodup false p1 p2 hp12)
    have hsegB_nd : segB.Nodup :=
      List.Nodup.map (ringCopy R2).injective (fin6Arc_nodup false q2 q1 hq12)
    have hsegA_ch : segA.IsChain G.Adj :=
      isChain_map_rel (ringCopy R1) (fun _ _ h => (ringCopy R1).toHom.map_rel' h)
        (fin6Arc_isChain false p1 p2 hp12)
    have hsegB_ch : segB.IsChain G.Adj :=
      isChain_map_rel (ringCopy R2) (fun _ _ h => (ringCopy R2).toHom.map_rel' h)
        (fin6Arc_isChain false q2 q1 hq12)
    have hsegAB_disj : ∀ x ∈ segA, ∀ y ∈ segB, x ≠ y := by
      intro x hx y hy
      simp only [segA, segB, List.mem_map] at hx hy
      rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
      exact hring_disj hR12_ne
        _ (by rw [← hringCopy_set R1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
        _ (by rw [← hringCopy_set R2]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hsegA_hd : segA.head hsegA_ne = u1 := by
      simp only [segA, List.head_map, fin6Arc_head false p1 p2, hu1]
    have hsegA_lt : segA.getLast hsegA_ne = u2 := by
      simp only [segA, List.getLast_map, fin6Arc_getLast false p1 p2 _ hp12, hu2]
    have hsegB_hd : segB.head hsegB_ne = μ u2 := by
      simp only [segB, List.head_map, fin6Arc_head false q2 q1, hmu2]
    have hsegB_lt : segB.getLast hsegB_ne = μ u1 := by
      simp only [segB, List.getLast_map, fin6Arc_getLast false q2 q1 _ hq12, hmu1]
    let Lpar : List V := segA ++ segB
    have hnd_par : Lpar.Nodup :=
      List.nodup_append.mpr ⟨hsegA_nd, hsegB_nd, fun x hx y hy hxy => hsegAB_disj x hx y hy hxy⟩
    have hch_par : Lpar.IsChain G.Adj := by
      rw [List.isChain_append]
      refine ⟨hsegA_ch, hsegB_ch, fun x hx y hy => ?_⟩
      rw [List.getLast?_eq_some_getLast hsegA_ne] at hx
      rw [List.head?_eq_some_head hsegB_ne] at hy
      cases hx; cases hy
      rw [hsegA_lt, hsegB_hd]
      exact hmu_adj u2
    have hclose_par : ∀ h : Lpar ≠ [], G.Adj (Lpar.getLast h) (Lpar.head h) := by
      intro _
      rw [List.getLast_append_of_ne_nil _ hsegB_ne, List.head_append_of_ne_nil hsegA_ne,
          hsegB_lt, hsegA_hd]
      exact (hmu_adj u1).symm
    have hlen_par : Lpar.length = fin6ShortDist p1 p2 + fin6ShortDist q2 q1 + 2 := by
      simp only [Lpar, segA, segB, List.length_append, List.length_map,
        fin6Arc_length_short p1 p2 hp12, fin6Arc_length_short q2 q1 hq12]
      omega
    have hd1 := fin6ShortDist_bounds p1 p2 hp12
    have hd2 := fin6ShortDist_bounds q2 q1 hq12
    have hcyc_par : cycleGraph Lpar.length ⊑ G :=
      OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G Lpar (by omega) hnd_par hch_par hclose_par
    have hcases_len : Lpar.length = 4 ∨ Lpar.length = 5 ∨ Lpar.length = 6 ∨
        Lpar.length = 7 ∨ Lpar.length = 8 := by omega
    rcases hcases_len with hl | hl | hl | hl | hl
    · rw [hl] at hcyc_par; exact hc4 hcyc_par
    · rw [hl] at hcyc_par; exact hodd 2 (by decide) hcyc_par
    · obtain ⟨v0, v1, v2, v3, v4, v5, hL_list⟩ := list_eq_six_of_length hl
      have hv0_eq : v0 = u1 := by
        have hhd : Lpar.head (by rw [hL_list]; simp) = v0 := by simp [hL_list]
        have hhd2 : Lpar.head (by rw [hL_list]; simp) = segA.head hsegA_ne :=
          List.head_append_of_ne_nil hsegA_ne
        exact hhd.symm.trans (hhd2.trans hsegA_hd)
      have hv5_eq : v5 = μ u1 := by
        have hlt : Lpar.getLast (by rw [hL_list]; simp) = v5 := by simp [hL_list]
        have hlt2 : Lpar.getLast (by rw [hL_list]; simp) = segB.getLast hsegB_ne :=
          List.getLast_append_of_ne_nil _ hsegB_ne
        exact hlt.symm.trans (hlt2.trans hsegB_lt)
      rw [hL_list] at hnd_par hch_par
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch_par
      rcases hch_par with ⟨e01, e12, e23, e34, e45⟩
      have e50 : G.Adj v5 v0 := by rw [hv5_eq, hv0_eq]; exact (hmu_adj u1).symm
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hnd_par
      rcases hnd_par with ⟨⟨_, h02, _, h04, _⟩, ⟨_, h13, _, h15⟩, ⟨_, h24, _⟩, ⟨_, h35⟩, _⟩
      let Cmix := mkHexCopy hcol v0 v1 v2 v3 v4 v5 e01 e12 e23 e34 e45 e50
        h02 h04 h24 h13 h15 h35
      have hw_mix : HexWedge G (μ u1) u1 v1 :=
        ⟨by rw [← hv5_eq]; exact Ne.symm h15,
         hmu_adj u1,
         by rw [← hv0_eq]; exact e01,
         Cmix, hv5_eq, hv0_eq, rfl⟩
      let Cring := shiftHexCopy (ringCopy R1) p1
      have hw_ring : HexWedge G (ringCopy R1 (p1 + 5)) u1 (ringCopy R1 (p1 + 1)) :=
        ⟨fun h => fin6_step_ne_prev p1 ((ringCopy R1).injective h).symm,
         by rw [← hu1]; exact (ringCopy R1).toHom.map_rel' (fin6_cycle_prev p1),
         by rw [← hu1]; exact (ringCopy R1).toHom.map_rel' (fin6_cycle_step p1),
         Cring, by simp [Cring, add_comm], by simp [Cring, hu1], by simp [Cring, add_comm]⟩
      have hpair := huniq_w u1 (μ u1) v1 (ringCopy R1 (p1 + 5)) (ringCopy R1 (p1 + 1)) hw_mix hw_ring
      have hmem_mu : μ u1 ∈ ({ringCopy R1 (p1 + 5), ringCopy R1 (p1 + 1)} : Finset V) := by
        rw [← hpair]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_mu
      rcases hmem_mu with hm | hm
      · exact hmu_ring_ne u1 (by rw [hm, hringOf_copy R1 (p1 + 5)])
      · exact hmu_ring_ne u1 (by rw [hm, hringOf_copy R1 (p1 + 1)])
    · rw [hl] at hcyc_par; exact hodd 3 (by decide) hcyc_par
    · rw [hl] at hcyc_par; exact hc8 hcyc_par
  -- 4. Deterministic alternating (+1, +2) port walk:
  obtain ⟨c_init_h1⟩ := hc6
  let u_init : V := c_init_h1 0
  let R_init : Ring := ringOf u_init
  let walkStep : ℕ → Ring × Fin 6 × Fin 6 → Ring × Fin 6 × Fin 6 := fun n st =>
    let u := ringCopy st.1 st.2.2
    let v := μ u
    let R' := ringOf v
    let q_in := portOf v
    let q_out := q_in + (if n % 2 = 0 then (1 : Fin 6) else (2 : Fin 6))
    (R', q_in, q_out)
  let walk : ℕ → Ring × Fin 6 × Fin 6 := fun n =>
    Nat.rec (R_init, (0 : Fin 6), (1 : Fin 6)) walkStep n
  let Rseq : ℕ → Ring := fun n => (walk n).1
  let inSeq : ℕ → Fin 6 := fun n => (walk n).2.1
  let outSeq : ℕ → Fin 6 := fun n => (walk n).2.2
  have hin_ne_out : ∀ n : ℕ, inSeq n ≠ outSeq n := by
    intro n
    cases n with
    | zero => change (0 : Fin 6) ≠ 1; decide
    | succ m =>
      change portOf _ ≠ portOf _ + (if m % 2 = 0 then 1 else 2)
      split_ifs
      · exact fin6_ne_add1 _
      · exact fin6_ne_add2 _
  have hstep_match : ∀ n : ℕ,
      μ (ringCopy (Rseq n) (outSeq n)) = ringCopy (Rseq (n + 1)) (inSeq (n + 1)) := by
    intro n
    exact (hportOf_spec (μ (ringCopy (Rseq n) (outSeq n)))).symm
  have hRseq_ne1 : ∀ n : ℕ, Rseq (n + 1) ≠ Rseq n := by
    intro n
    change ringOf (μ (ringCopy (Rseq n) (outSeq n))) ≠ Rseq n
    have := hmu_ring_ne (ringCopy (Rseq n) (outSeq n))
    rwa [hringOf_copy] at this
  have hRseq_ne2 : ∀ n : ℕ, Rseq (n + 2) ≠ Rseq n := by
    intro n heq
    let u_in := ringCopy (Rseq (n + 1)) (inSeq (n + 1))
    let u_out := ringCopy (Rseq (n + 1)) (outSeq (n + 1))
    have hmu_in : μ u_in = ringCopy (Rseq n) (outSeq n) := by
      dsimp only [u_in]
      rw [← hstep_match n, hmu_invol]
    have hR_same : ringOf u_in = ringOf u_out := by
      rw [hringOf_copy, hringOf_copy]
    have hRmu_same : ringOf (μ u_in) = ringOf (μ u_out) := by
      rw [hmu_in, hringOf_copy]
      change Rseq n = Rseq (n + 2)
      exact heq.symm
    have hu_eq : u_in = u_out := hno_parallel hR_same hRmu_same
    exact hin_ne_out (n + 1) ((ringCopy (Rseq (n + 1))).injective hu_eq)
  -- 5. First repeat of Rseq by Fintype pigeonhole:
  have hex_rep : ∃ t : ℕ, ∃ s : ℕ, s < t ∧ Rseq s = Rseq t := by
    obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite Rseq
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · exact ⟨b, a, hlt, heq⟩
    · exact absurd rfl hab
    · exact ⟨a, b, hgt, heq.symm⟩
  let t : ℕ := Nat.find hex_rep
  obtain ⟨s, hst, hRst⟩ := Nat.find_spec hex_rep
  change s < t at hst
  change Rseq s = Rseq t at hRst
  have ht_min : ∀ a b : ℕ, a < b → b < t → Rseq a ≠ Rseq b := by
    intro a b hab hbt heq
    exact Nat.find_min hex_rep hbt ⟨a, hab, heq⟩
  have hr_ge3 : 3 ≤ t - s := by
    by_contra hlt
    have hcases : t = s + 1 ∨ t = s + 2 := by omega
    rcases hcases with hts | hts
    · rw [hts] at hRst; exact hRseq_ne1 s hRst.symm
    · rw [hts] at hRst; exact hRseq_ne2 s hRst.symm
  let r : ℕ := t - s
  have hr1 : 1 ≤ r := by omega
  -- Closing port distinctness on Rseq s = Rseq t:
  have hclose_ports_ne : inSeq t ≠ outSeq s := by
    intro hp_eq
    let v_t := ringCopy (Rseq t) (inSeq t)
    let u_s := ringCopy (Rseq s) (outSeq s)
    have hv_eq_u : v_t = u_s := by
      dsimp only [v_t, u_s]; rw [← hRst, hp_eq]
    have hmu_vt : μ v_t = ringCopy (Rseq (t - 1)) (outSeq (t - 1)) := by
      have htm1 : t - 1 + 1 = t := by omega
      dsimp only [v_t]
      conv_lhs => rw [← htm1, ← hstep_match (t - 1), hmu_invol]
    have hmu_us : μ u_s = ringCopy (Rseq (s + 1)) (inSeq (s + 1)) := hstep_match s
    have hR_eq : Rseq (t - 1) = Rseq (s + 1) := by
      calc Rseq (t - 1) = ringOf (ringCopy (Rseq (t - 1)) (outSeq (t - 1))) := (hringOf_copy _ _).symm
        _ = ringOf (μ v_t) := by rw [← hmu_vt]
        _ = ringOf (μ u_s) := by rw [hv_eq_u]
        _ = ringOf (ringCopy (Rseq (s + 1)) (inSeq (s + 1))) := by rw [hmu_us]
        _ = Rseq (s + 1) := hringOf_copy _ _
    exact ht_min (s + 1) (t - 1) (by omega) (by omega) hR_eq.symm
  -- 6. Parametrized family of simple cycles across the r disjoint rings:
  let cycRing : Fin r → Ring := fun k => Rseq (s + k.val)
  let cycIn : Fin r → Fin 6 := fun k => if k.val = 0 then inSeq t else inSeq (s + k.val)
  let cycOut : Fin r → Fin 6 := fun k => outSeq (s + k.val)
  have hcyc_ports_ne : ∀ k : Fin r, cycIn k ≠ cycOut k := by
    intro k
    dsimp only [cycIn, cycOut]
    split_ifs with hk0
    · rw [hk0, Nat.add_zero]; exact hclose_ports_ne
    · exact hin_ne_out (s + k.val)
  have hcycRing_inj : Function.Injective cycRing := by
    intro k1 k2 heq
    by_contra hne
    rcases lt_trichotomy k1.val k2.val with hlt | hval | hgt
    · exact ht_min (s + k1.val) (s + k2.val) (by omega) (by omega) heq
    · exact hne (Fin.ext hval)
    · exact ht_min (s + k2.val) (s + k1.val) (by omega) (by omega) heq.symm
  -- For ANY choice `useLong : Fin r → Bool`, build the lifted cycle in G!
  have hlift_cycle : ∀ useLong : Fin r → Bool,
      let len := ∑ k : Fin r,
        (if useLong k then 7 - fin6ShortDist (cycIn k) (cycOut k)
         else fin6ShortDist (cycIn k) (cycOut k) + 1)
      cycleGraph len ⊑ G := by
    intro useLong
    let seg : Fin r → List V := fun k =>
      (fin6Arc (useLong k) (cycIn k) (cycOut k)).map (ringCopy (cycRing k))
    have hne_s : ∀ k : Fin r, seg k ≠ [] := fun k => by
      simp [seg, fin6Arc_nonempty]
    have hnd_s : ∀ k : Fin r, (seg k).Nodup := fun k =>
      List.Nodup.map (ringCopy (cycRing k)).injective
        (fin6Arc_nodup (useLong k) _ _ (hcyc_ports_ne k))
    have hch_s : ∀ k : Fin r, (seg k).IsChain G.Adj := fun k =>
      isChain_map_rel (ringCopy (cycRing k))
        (fun _ _ h => (ringCopy (cycRing k)).toHom.map_rel' h)
        (fin6Arc_isChain (useLong k) _ _ (hcyc_ports_ne k))
    have hdisj_s : ∀ k1 k2 : Fin r, k1 ≠ k2 → ∀ x ∈ seg k1, ∀ y ∈ seg k2, x ≠ y := by
      intro k1 k2 hne_k x hx y hy
      simp only [seg, List.mem_map] at hx hy
      rcases hx with ⟨i, _, rfl⟩; rcases hy with ⟨j, _, rfl⟩
      exact hring_disj (fun hR => hne_k (hcycRing_inj hR))
        _ (by rw [← hringCopy_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i))
        _ (by rw [← hringCopy_set]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hseg_hd : ∀ (k : Fin r) (hk : seg k ≠ []),
        (seg k).head hk = ringCopy (cycRing k) (cycIn k) := by
      intro k _
      simp only [seg, List.head_map, fin6Arc_head]
    have hseg_lt : ∀ (k : Fin r) (hk : seg k ≠ []),
        (seg k).getLast hk = ringCopy (cycRing k) (cycOut k) := by
      intro k _
      simp only [seg, List.getLast_map, fin6Arc_getLast _ _ _ _ (hcyc_ports_ne k)]
    have hlink_s : ∀ (i : ℕ) (hi : i + 1 < r),
        G.Adj ((seg ⟨i, by omega⟩).getLast (hne_s ⟨i, by omega⟩))
          ((seg ⟨i + 1, hi⟩).head (hne_s ⟨i + 1, hi⟩)) := by
      intro i hi
      rw [hseg_lt ⟨i, by omega⟩ _, hseg_hd ⟨i + 1, hi⟩ _]
      have hin_next : cycIn ⟨i + 1, hi⟩ = inSeq (s + i + 1) := by
        simp [cycIn, Nat.add_assoc]
      have hring_next : cycRing ⟨i + 1, hi⟩ = Rseq (s + i + 1) := by
        simp [cycRing, Nat.add_assoc]
      rw [hin_next, hring_next]
      change G.Adj (ringCopy (Rseq (s + i)) (outSeq (s + i)))
        (ringCopy (Rseq (s + i + 1)) (inSeq (s + i + 1)))
      rw [← hstep_match (s + i)]
      exact hmu_adj _
    have hclose_s : G.Adj ((seg ⟨r - 1, by omega⟩).getLast (hne_s ⟨r - 1, by omega⟩))
        ((seg ⟨0, hr1⟩).head (hne_s ⟨0, hr1⟩)) := by
      rw [hseg_lt ⟨r - 1, by omega⟩ _, hseg_hd ⟨0, hr1⟩ _]
      have hin0 : cycIn ⟨0, hr1⟩ = inSeq t := by simp [cycIn]
      have hring0 : cycRing ⟨0, hr1⟩ = Rseq t := by
        change Rseq (s + 0) = Rseq t
        rw [Nat.add_zero]
        exact hRst
      have hlast_idx : s + (r - 1) = t - 1 := by omega
      have htm1 : t - 1 + 1 = t := by omega
      rw [hin0, hring0]
      change G.Adj (ringCopy (Rseq (s + (r - 1))) (outSeq (s + (r - 1))))
        (ringCopy (Rseq t) (inSeq t))
      rw [hlast_idx]
      conv_rhs => rw [← htm1]
      rw [← hstep_match (t - 1)]
      exact hmu_adj _
    have hseg_len : ∀ k : Fin r, (seg k).length =
        if useLong k then 7 - fin6ShortDist (cycIn k) (cycOut k)
        else fin6ShortDist (cycIn k) (cycOut k) + 1 := by
      intro k
      simp only [seg, List.length_map]
      cases hlk : useLong k
      · simp [fin6Arc_length_short _ _ (hcyc_ports_ne k)]
      · simp [fin6Arc_length_long _ _ (hcyc_ports_ne k)]
    have htot_len : ((List.finRange r).flatMap seg).length =
        ∑ k : Fin r, (if useLong k then 7 - fin6ShortDist (cycIn k) (cycOut k)
          else fin6ShortDist (cycIn k) (cycOut k) + 1) := by
      rw [length_flatMap_finRange]
      exact Finset.sum_congr rfl (fun k _ => hseg_len k)
    have hseg_ge2 : ∀ k : Fin r, 2 ≤ (seg k).length := by
      intro k
      rw [hseg_len k]
      have hd := fin6ShortDist_bounds _ _ (hcyc_ports_ne k)
      split_ifs <;> omega
    have hlarge_tot : 3 ≤ ((List.finRange r).flatMap seg).length := by
      rw [length_flatMap_finRange]
      have hsum_ge : ∑ _k : Fin r, 2 ≤ ∑ k : Fin r, (seg k).length :=
        Finset.sum_le_sum (fun k _ => hseg_ge2 k)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ge
      omega
    have hcyc := cycle_of_segmented_ring G hr1 seg hne_s hnd_s hch_s hdisj_s hlink_s hclose_s hlarge_tot
    rwa [htot_len] at hcyc
  -- 7. Arithmetic of d_k := fin6ShortDist (cycIn k) (cycOut k):
  let d : Fin r → ℕ := fun k => fin6ShortDist (cycIn k) (cycOut k)
  have hd_Step : ∀ (i : ℕ) (hi : i + 1 < r),
      d ⟨i + 1, hi⟩ = if (s + i) % 2 = 0 then 1 else 2 := by
    intro i hi
    have hin_eq : cycIn ⟨i + 1, hi⟩ = inSeq (s + i + 1) := by
      simp [cycIn, Nat.add_assoc]
    have hout_eq : cycOut ⟨i + 1, hi⟩ =
        inSeq (s + i + 1) + (if (s + i) % 2 = 0 then 1 else 2) := by
      simp [cycOut, Nat.add_assoc]; rfl
    dsimp only [d]
    rw [hin_eq, hout_eq]
    split_ifs
    · exact fin6ShortDist_add1 _
    · exact fin6ShortDist_add2 _
  let S1 : Finset (Fin r) := Finset.univ.filter (fun k => d k = 1)
  let S2 : Finset (Fin r) := Finset.univ.filter (fun k => d k = 2)
  let S3 : Finset (Fin r) := Finset.univ.filter (fun k => d k = 3)
  let a : ℕ := S1.card
  let b : ℕ := S2.card
  let c_cnt : ℕ := S3.card
  -- d 1 and d 2 have opposite parities of s + 0 and s + 1, so S1 and S2 are both nonempty!
  have hd1_val := hd_Step 0 (by omega)
  have hd2_val := hd_Step 1 (by omega)
  have ha_ge1 : 1 ≤ a := by
    apply Finset.card_pos.mpr
    by_cases hs0 : s % 2 = 0
    · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs0] using hd1_val⟩⟩
    · have hs1 : (s + 1) % 2 = 0 := by omega
      exact ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs1] using hd2_val⟩⟩
  have hb_ge1 : 1 ≤ b := by
    apply Finset.card_pos.mpr
    by_cases hs0 : s % 2 = 0
    · have hs1 : (s + 1) % 2 ≠ 0 := by omega
      exact ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs1] using hd2_val⟩⟩
    · exact ⟨⟨1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hs0] using hd1_val⟩⟩
  -- Every k > 0 has d k ≠ 3, so S3 ⊆ {⟨0, hr1⟩} and c_cnt ≤ 1:
  have hS3_sub : S3 ⊆ {⟨0, hr1⟩} := by
    intro k hk
    have hdk : d k = 3 := (Finset.mem_filter.mp hk).2
    by_cases hk0 : k.val = 0
    · simp [Fin.ext_iff, hk0]
    · exfalso
      have hi : k.val - 1 + 1 < r := by omega
      have hk_eq : k = ⟨k.val - 1 + 1, hi⟩ := by ext; dsimp; omega
      rw [hk_eq, hd_Step (k.val - 1) hi] at hdk
      split_ifs at hdk <;> omega
  have hc_le1 : c_cnt ≤ 1 := by
    calc c_cnt ≤ ({⟨0, hr1⟩} : Finset (Fin r)).card := Finset.card_le_card hS3_sub
      _ = 1 := Finset.card_singleton _
  -- Exact parity balance on {0, ..., n - 1}:
  have halt_exact : ∀ n : ℕ,
      let cnt1 := ((Finset.range n).filter (fun i => (s + i) % 2 = 0)).card
      let cnt2 := ((Finset.range n).filter (fun i => (s + i) % 2 ≠ 0)).card
      if n % 2 = 0 then cnt1 = cnt2
      else if s % 2 = 0 then cnt1 = cnt2 + 1 else cnt2 = cnt1 + 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      dsimp only at ih ⊢
      rw [Finset.range_add_one, Finset.filter_insert, Finset.filter_insert]
      by_cases hn : n % 2 = 0 <;> by_cases hs : s % 2 = 0
      · have hsn : (s + n) % 2 = 0 := by omega
        have hn1 : (n + 1) % 2 ≠ 0 := by omega
        rw [if_pos hn] at ih
        rw [if_pos hsn, if_neg (not_not.mpr hsn), if_neg hn1, if_pos hs,
            Finset.card_insert_of_notMem (by simp)]
        omega
      · have hsn : (s + n) % 2 ≠ 0 := by omega
        have hn1 : (n + 1) % 2 ≠ 0 := by omega
        rw [if_pos hn] at ih
        rw [if_neg hsn, if_pos hsn, if_neg hn1, if_neg hs,
            Finset.card_insert_of_notMem (by simp)]
        omega
      · have hsn : (s + n) % 2 ≠ 0 := by omega
        have hn1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hn, if_pos hs] at ih
        rw [if_neg hsn, if_pos hsn, if_pos hn1,
            Finset.card_insert_of_notMem (by simp)]
        omega
      · have hsn : (s + n) % 2 = 0 := by omega
        have hn1 : (n + 1) % 2 = 0 := by omega
        rw [if_neg hn, if_neg hs] at ih
        rw [if_pos hsn, if_neg (not_not.mpr hsn), if_pos hn1,
            Finset.card_insert_of_notMem (by simp)]
        omega
  -- Relate S1 \ {0} and S2 \ {0} to cnt1 and cnt2 for n = r - 1:
  let A : ℕ := ((Finset.range (r - 1)).filter (fun i => (s + i) % 2 = 0)).card
  let B : ℕ := ((Finset.range (r - 1)).filter (fun i => (s + i) % 2 ≠ 0)).card
  have hAB_diff : B ≤ A + 1 := by
    have h := halt_exact (r - 1)
    dsimp only at h
    change (if (r - 1) % 2 = 0 then A = B else if s % 2 = 0 then A = B + 1 else B = A + 1) at h
    split_ifs at h <;> omega
  have hS1_erase : (S1.erase ⟨0, hr1⟩).card = A := by
    apply Finset.card_bij (fun k _ => k.val - 1)
    · intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hk0, hkS1⟩
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      have hi : k.val - 1 + 1 < r := by omega
      have hk_eq : k = ⟨k.val - 1 + 1, hi⟩ := by ext; dsimp; omega
      have hdk : d k = 1 := (Finset.mem_filter.mp hkS1).2
      rw [hk_eq, hd_Step (k.val - 1) hi] at hdk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs at hdk with hs_ev
      · exact hs_ev
      · omega
    · intro k1 hk1 k2 hk2 heq
      have h1 : 0 < k1.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk1).1 (Fin.ext h))
      have h2 : 0 < k2.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk2).1 (Fin.ext h))
      ext; omega
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, his⟩
      have hi_lt : i + 1 < r := by rw [Finset.mem_range] at hir; omega
      refine ⟨⟨i + 1, hi_lt⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], ?_⟩, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hd_Step i hi_lt, if_pos his]
  have hS2_erase : (S2.erase ⟨0, hr1⟩).card = B := by
    apply Finset.card_bij (fun k _ => k.val - 1)
    · intro k hk
      rcases Finset.mem_erase.mp hk with ⟨hk0, hkS2⟩
      have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (fun h => hk0 (Fin.ext h))
      have hi : k.val - 1 + 1 < r := by omega
      have hk_eq : k = ⟨k.val - 1 + 1, hi⟩ := by ext; dsimp; omega
      have hdk : d k = 2 := (Finset.mem_filter.mp hkS2).2
      rw [hk_eq, hd_Step (k.val - 1) hi] at hdk
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      split_ifs at hdk with hs_ev
      · omega
      · exact hs_ev
    · intro k1 hk1 k2 hk2 heq
      have h1 : 0 < k1.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk1).1 (Fin.ext h))
      have h2 : 0 < k2.val := Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hk2).1 (Fin.ext h))
      ext; omega
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, his⟩
      have hi_lt : i + 1 < r := by rw [Finset.mem_range] at hir; omega
      refine ⟨⟨i + 1, hi_lt⟩, Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], ?_⟩, by simp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hd_Step i hi_lt, if_neg his]
  -- Partition Finset.univ into S1, S2, S3:
  have hdisj12 : Disjoint S1 S2 := Finset.disjoint_left.mpr (fun k h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega)
  have hdisj13 : Disjoint S1 S3 := Finset.disjoint_left.mpr (fun k h1 h3 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega)
  have hdisj23 : Disjoint S2 S3 := Finset.disjoint_left.mpr (fun k h2 h3 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega)
  have hunion123 : S1 ∪ S2 ∪ S3 = Finset.univ := by
    ext k
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, S1, S2, S3]
    exact or_assoc.mpr (fin6ShortDist_bounds _ _ (hcyc_ports_ne k))
  -- Express m = ∑ k, (d k + 1) = 2*a + 3*b + 4*c_cnt:
  let m : ℕ := ∑ k : Fin r, (d k + 1)
  have hm_eq : m = 2 * a + 3 * b + 4 * c_cnt := by
    calc m = ∑ k ∈ (Finset.univ : Finset (Fin r)), (d k + 1) := rfl
      _ = ∑ k ∈ (S1 ∪ S2) ∪ S3, (d k + 1) := by rw [hunion123]
      _ = ∑ k ∈ S1 ∪ S2, (d k + 1) + ∑ k ∈ S3, (d k + 1) :=
          Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)
      _ = ∑ k ∈ S1, (d k + 1) + ∑ k ∈ S2, (d k + 1) + ∑ k ∈ S3, (d k + 1) := by
          rw [Finset.sum_union hdisj12]
      _ = ∑ _k ∈ S1, 2 + ∑ _k ∈ S2, 3 + ∑ _k ∈ S3, 4 := by
          congr 1; congr 1
          · exact Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
          · exact Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
          · exact Finset.sum_congr rfl (fun k hk => by rw [(Finset.mem_filter.mp hk).2])
      _ = 2 * a + 3 * b + 4 * c_cnt := by
          simp [a, b, c_cnt, Finset.sum_const, smul_eq_mul, mul_comm]
  -- All-short cycle has length m, so m ≥ 8 and Even m:
  have hcyc_min : cycleGraph m ⊑ G := by
    simpa [d, m] using hlift_cycle (fun _ => false)
  have hm_ge7 : 7 ≤ m := by
    have hr_card : a + b + c_cnt = r := by
      calc a + b + c_cnt = (S1 ∪ S2).card + S3.card := by
            rw [Finset.card_union_of_disjoint hdisj12]
        _ = (S1 ∪ S2 ∪ S3).card :=
            (Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)).symm
        _ = (Finset.univ : Finset (Fin r)).card := by rw [hunion123]
        _ = r := by simp
    omega
  have hm_even : Even m := by
    by_contra hnot_ev
    rw [Nat.not_even_iff_odd] at hnot_ev
    rcases hnot_ev with ⟨m2, hm2⟩
    rw [hm2] at hcyc_min
    exact hodd m2 (by omega) hcyc_min
  have hm_ge8 : 8 ≤ m := by
    rcases hm_even with ⟨m2, hm2⟩
    omega
  -- Check 2*m - 4 ≤ m + 4*a + 2*b via d ⟨0, hr1⟩ ∈ {1, 2, 3}:
  have hM_bound : 2 * m - 4 ≤ m + 4 * a + 2 * b := by
    rcases fin6ShortDist_bounds _ _ (hcyc_ports_ne ⟨0, hr1⟩) with hd0 | hd0 | hd0
    · have h0_S1 : ⟨0, hr1⟩ ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩
      have h0_notS2 : ⟨0, hr1⟩ ∉ S2 := Finset.disjoint_left.mp hdisj12 h0_S1
      have h0_notS3 : ⟨0, hr1⟩ ∉ S3 := Finset.disjoint_left.mp hdisj13 h0_S1
      have ha_A : a = A + 1 := by
        have := Finset.card_erase_add_one h0_S1; omega
      have hb_B : b = B := by
        rw [← hS2_erase, Finset.erase_eq_of_notMem h0_notS2]
      have hc0 : c_cnt = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun k hk => by
          have hk0 := Finset.mem_singleton.mp (hS3_sub hk)
          subst hk0; exact h0_notS3 hk))
      omega
    · have h0_S2 : ⟨0, hr1⟩ ∈ S2 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩
      have h0_notS1 : ⟨0, hr1⟩ ∉ S1 := Finset.disjoint_right.mp hdisj12 h0_S2
      have h0_notS3 : ⟨0, hr1⟩ ∉ S3 := Finset.disjoint_left.mp hdisj23 h0_S2
      have ha_A : a = A := by
        rw [← hS1_erase, Finset.erase_eq_of_notMem h0_notS1]
      have hb_B : b = B + 1 := by
        have := Finset.card_erase_add_one h0_S2; omega
      have hc0 : c_cnt = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
        (fun k hk => by
          have hk0 := Finset.mem_singleton.mp (hS3_sub hk)
          subst hk0; exact h0_notS3 hk))
      omega
    · have h0_S3 : ⟨0, hr1⟩ ∈ S3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd0⟩
      have h0_notS1 : ⟨0, hr1⟩ ∉ S1 := Finset.disjoint_right.mp hdisj13 h0_S3
      have h0_notS2 : ⟨0, hr1⟩ ∉ S2 := Finset.disjoint_right.mp hdisj23 h0_S3
      have ha_A : a = A := by
        rw [← hS1_erase, Finset.erase_eq_of_notMem h0_notS1]
      have hb_B : b = B := by
        rw [← hS2_erase, Finset.erase_eq_of_notMem h0_notS2]
      omega
  -- Pick 2^k ∈ [m, m + 4a + 2b] and choose subsets T1 ⊆ S1 (size i) and T2 ⊆ S2 (size j):
  obtain ⟨k, hk3, hm_le_2k, h2k_le_M, hev_diff⟩ :=
    exists_pow2_in_even_interval hm_even hm_ge8 hM_bound
  rcases hev_diff with ⟨s_half, hs_half⟩
  have hb_even_ge2 : 2 ≤ b := by
    rcases hm_even with ⟨m2, hm2⟩
    omega
  let i_pick : ℕ := min a (s_half / 2)
  let j_pick : ℕ := s_half - 2 * i_pick
  have hi_le_a : i_pick ≤ a := Nat.min_le_left a (s_half / 2)
  have hj_le_b : j_pick ≤ b := by
    dsimp only [i_pick, j_pick]
    by_cases hlt : s_half / 2 ≤ a
    · rw [Nat.min_eq_right hlt]; omega
    · rw [Nat.min_eq_left (by omega)]; omega
  have hij_sum : m + 4 * i_pick + 2 * j_pick = 2 ^ k := by
    dsimp only [i_pick, j_pick]
    by_cases hlt : s_half / 2 ≤ a
    · rw [Nat.min_eq_right hlt]; omega
    · rw [Nat.min_eq_left (by omega)]; omega
  obtain ⟨T1, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq hi_le_a
  obtain ⟨T2, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hj_le_b
  have hdisj_T12 : Disjoint T1 T2 := Disjoint.mono hT1_sub hT2_sub hdisj12
  let useLong : Fin r → Bool := fun x => decide (x ∈ T1 ∪ T2)
  have hcyc_target := hlift_cycle useLong
  -- Compute ∑ x : Fin r, (if useLong x then 7 - d x else d x + 1) = m + 4 * i_pick + 2 * j_pick:
  have hsum_target :
      (∑ x : Fin r,
        (if useLong x then 7 - fin6ShortDist (cycIn x) (cycOut x)
         else fin6ShortDist (cycIn x) (cycOut x) + 1)) = 2 ^ k := by
    have hterm : ∀ x : Fin r,
        (if useLong x then 7 - d x else d x + 1) =
        (d x + 1) + (if x ∈ T1 then 4 else 0) + (if x ∈ T2 then 2 else 0) := by
      intro x
      by_cases hx1 : x ∈ T1
      · have hx2 : x ∉ T2 := Finset.disjoint_left.mp hdisj_T12 hx1
        have hdx : d x = 1 := (Finset.mem_filter.mp (hT1_sub hx1)).2
        have hlong : useLong x = true := by simp [useLong, hx1]
        simp [hlong, hx1, hx2, hdx]
      · by_cases hx2 : x ∈ T2
        · have hdx : d x = 2 := (Finset.mem_filter.mp (hT2_sub hx2)).2
          have hlong : useLong x = true := by simp [useLong, hx2]
          simp [hlong, hx1, hx2, hdx]
        · have hlong : useLong x = false := by simp [useLong, hx1, hx2]
          simp [hlong, hx1, hx2]
    change (∑ x : Fin r, (if useLong x then 7 - d x else d x + 1)) = 2 ^ k
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hsum_T1 : (∑ x : Fin r, if x ∈ T1 then 4 else 0) = 4 * i_pick := by
      have hf1 : Finset.univ.filter (fun x : Fin r => x ∈ T1) = T1 := by ext x; simp
      rw [← Finset.sum_filter, hf1, Finset.sum_const, smul_eq_mul, hT1_card, mul_comm]
    have hsum_T2 : (∑ x : Fin r, if x ∈ T2 then 2 else 0) = 2 * j_pick := by
      have hf2 : Finset.univ.filter (fun x : Fin r => x ∈ T2) = T2 := by ext x; simp
      rw [← Finset.sum_filter, hf2, Finset.sum_const, smul_eq_mul, hT2_card, mul_comm]
    change m + _ + _ = 2 ^ k
    rw [hsum_T1, hsum_T2, hij_sum]
  rw [hsum_target] at hcyc_target
  exact ⟨k, by omega, hcyc_target⟩

end DisjointHexFactorH1

/- ## Section 4: Case `h = 2` (`MixedWedgesHex`) — Canonical `M/R` Factor, `q ≥ 4`, and Fan `D_r` -/

section MixedRingFactorH2

private lemma zmod_nat_ne_zero {N k : ℕ} [NeZero N] (hk0 : 0 < k) (hkN : k < N) :
    (k : ZMod N) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkN, ZMod.val_zero] at hv
  omega

/-- Canonical `M`-edge predicate: an edge of `G` that extends to two distinct `6`-cycles at `u`. -/
private def IsMEdge {V : Type} (G : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ∃ a b : V, a ≠ b ∧ HexWedge G a u v ∧ HexWedge G b u v

private lemma isMEdge_symm {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    {u v : V} (hm : IsMEdge G u v) : IsMEdge G v u := by
  rcases hm with ⟨huv, a, b, hab, ⟨_, _, _, c1, hc1_5, hc1_0, hc1_1⟩,
    ⟨_, _, _, c2, hc2_5, hc2_0, hc2_1⟩⟩
  let s1 := shiftHexCopy c1 1
  let s2 := shiftHexCopy c2 1
  have hw1 : HexWedge G u v (c1 2) :=
    ⟨by intro h; rw [← hc1_0] at h; exact absurd (c1.injective h) (by decide),
     huv.symm,
     by rw [← hc1_1]; exact c1.toHom.map_rel' (fin6_cycle_step 1),
     s1, hc1_0, hc1_1, rfl⟩
  have hw2 : HexWedge G u v (c2 2) :=
    ⟨by intro h; rw [← hc2_0] at h; exact absurd (c2.injective h) (by decide),
     huv.symm,
     by rw [← hc2_1]; exact c2.toHom.map_rel' (fin6_cycle_step 1),
     s2, hc2_0, hc2_1, rfl⟩
  have hne2 : c1 2 ≠ c2 2 := by
    intro heq2
    have hs_eq : s2 = s1 := unique_copy_of_wedge hdeg hvt hcol hc4 hc8 hcollar s1 s2
      (hc2_0.trans hc1_0.symm) (hc2_1.trans hc1_1.symm) heq2.symm
    have h4 : s2 4 = s1 4 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hs_eq) 4
    change c2 5 = c1 5 at h4
    exact hab (hc1_5.symm.trans (h4.symm.trans hc2_5))
  exact ⟨huv.symm, c1 2, c2 2, hne2, hexWedge_symm hw1, hexWedge_symm hw2⟩

private lemma isMEdge_map {V : Type} {G : SimpleGraph V} (g : G ≃g G) {u v : V}
    (hm : IsMEdge G u v) : IsMEdge G (g u) (g v) := by
  rcases hm with ⟨huv, a, b, hab, hwa, hwb⟩
  exact ⟨g.map_rel_iff.mpr huv, g a, g b, fun h => hab (g.injective h),
    hexWedge_map g hwa, hexWedge_map g hwb⟩

/-- Local structure at every vertex `u` in the `h = 2` regime: `u` has a unique `M`-neighbor `m`
and two distinct non-`M` neighbors `r1 ≠ r2`, with `HexWedge G r1 u m`, `HexWedge G r2 u m`,
and `¬ HexWedge G r1 u r2`. -/
private lemma local_mixed_neighbors {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hmix : ∀ v : V, ¬ AllWedgesHex G v ∧ ¬ UniqueWedgeHex G v)
    (u : V) :
    ∃ m r1 r2 : V,
      m ≠ r1 ∧ m ≠ r2 ∧ r1 ≠ r2 ∧
      G.neighborFinset u = {m, r1, r2} ∧
      IsMEdge G u m ∧ ¬ IsMEdge G u r1 ∧ ¬ IsMEdge G u r2 ∧
      HexWedge G r1 u m ∧ HexWedge G r2 u m ∧ ¬ HexWedge G r1 u r2 := by
  obtain ⟨n0, n1, n2, h01, h02, h12, hadj0, hadj1, hadj2, hnb⟩ := deg3_three_neighbors hdeg u
  have hmem3 : ∀ {z : V}, G.Adj u z → z = n0 ∨ z = n1 ∨ z = n2 :=
    fun hz => deg3_mem_three hdeg hadj0 hadj1 hadj2 h01 h02 h12 hz
  -- Helper: given a permutation (x, y, z) of (n0, n1, n2) where HexWedge G y u x and HexWedge G z u x:
  have hfinish : ∀ (x y z : V),
      x ≠ y → x ≠ z → y ≠ z →
      G.Adj u x → G.Adj u y → G.Adj u z →
      G.neighborFinset u = {x, y, z} →
      HexWedge G y u x → HexWedge G z u x →
      ∃ m r1 r2 : V,
        m ≠ r1 ∧ m ≠ r2 ∧ r1 ≠ r2 ∧
        G.neighborFinset u = {m, r1, r2} ∧
        IsMEdge G u m ∧ ¬ IsMEdge G u r1 ∧ ¬ IsMEdge G u r2 ∧
        HexWedge G r1 u m ∧ HexWedge G r2 u m ∧ ¬ HexWedge G r1 u r2 := by
    intro x y z hxy hxz hyz hux huy huz hset hwyx hwzx
    have hnot_yz : ¬ HexWedge G y u z := by
      intro hwyz
      apply (hmix u).1
      intro a b hua hub hab
      have ha : a = x ∨ a = y ∨ a = z := deg3_mem_three hdeg hux huy huz hxy hxz hyz hua
      have hb : b = x ∨ b = y ∨ b = z := deg3_mem_three hdeg hux huy huz hxy hxz hyz hub
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact hexWedge_symm hwyx
      · exact hexWedge_symm hwzx
      · exact hwyx
      · exact absurd rfl hab
      · exact hwyz
      · exact hwzx
      · exact hexWedge_symm hwyz
      · exact absurd rfl hab
    have hM_x : IsMEdge G u x := ⟨hux, y, z, hyz, hwyx, hwzx⟩
    have hnM_y : ¬ IsMEdge G u y := by
      rintro ⟨_, a, b, hab, hwa, hwb⟩
      have ha := deg3_mem_three hdeg hux huy huz hxy hxz hyz hwa.2.1
      have hb := deg3_mem_three hdeg hux huy huz hxy hxz hyz hwb.2.1
      have ha_ne_y : a ≠ y := hwa.1
      have hb_ne_y : b ≠ y := hwb.1
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl ha_ne_y
        | exact absurd rfl hb_ne_y
        | exact hnot_yz (hexWedge_symm hwb)
        | exact hnot_yz (hexWedge_symm hwa)
    have hnM_z : ¬ IsMEdge G u z := by
      rintro ⟨_, a, b, hab, hwa, hwb⟩
      have ha := deg3_mem_three hdeg hux huy huz hxy hxz hyz hwa.2.1
      have hb := deg3_mem_three hdeg hux huy huz hxy hxz hyz hwb.2.1
      have ha_ne_z : a ≠ z := hwa.1
      have hb_ne_z : b ≠ z := hwb.1
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      all_goals first
        | exact absurd rfl hab
        | exact absurd rfl ha_ne_z
        | exact absurd rfl hb_ne_z
        | exact hnot_yz hwb
        | exact hnot_yz hwa
    exact ⟨x, y, z, hxy, hxz, hyz, hset, hM_x, hnM_y, hnM_z, hwyx, hwzx, hnot_yz⟩
  -- Unpack ¬ UniqueWedgeHex G u: at least two of the 3 pairs {n0,n1}, {n0,n2}, {n1,n2} satisfy HexWedge!
  have hnot_u := (hmix u).2
  dsimp only [UniqueWedgeHex] at hnot_u
  push Not at hnot_u
  rcases hnot_u with ⟨a1, b1, a2, b2, hw1, hw2, hpair_ne⟩
  -- Classify every HexWedge pair at u among {n0, n1}, {n0, n2}, {n1, n2}:
  have hw_pair : ∀ {a b : V}, HexWedge G a u b →
      (HexWedge G n0 u n1 ∧ ({a, b} : Finset V) = {n0, n1}) ∨
      (HexWedge G n0 u n2 ∧ ({a, b} : Finset V) = {n0, n2}) ∨
      (HexWedge G n1 u n2 ∧ ({a, b} : Finset V) = {n1, n2}) := by
    intro a b hw
    have hab : a ≠ b := hw.1
    rcases hmem3 hw.2.1 with rfl | rfl | rfl <;> rcases hmem3 hw.2.2.1 with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl ⟨hw, rfl⟩
    · exact Or.inr (Or.inl ⟨hw, rfl⟩)
    · exact Or.inl ⟨hexWedge_symm hw, by ext x; simp [or_comm]⟩
    · exact absurd rfl hab
    · exact Or.inr (Or.inr ⟨hw, rfl⟩)
    · exact Or.inr (Or.inl ⟨hexWedge_symm hw, by ext x; simp [or_comm]⟩)
    · exact Or.inr (Or.inr ⟨hexWedge_symm hw, by ext x; simp [or_comm]⟩)
    · exact absurd rfl hab
  have hnb102 : G.neighborFinset u = {n1, n0, n2} := by
    rw [hnb]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnb201 : G.neighborFinset u = {n2, n0, n1} := by
    rw [hnb]; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  rcases hw_pair hw1 with ⟨hw01, hp1⟩ | ⟨hw02, hp1⟩ | ⟨hw12, hp1⟩ <;>
    rcases hw_pair hw2 with ⟨hw01', hp2⟩ | ⟨hw02', hp2⟩ | ⟨hw12', hp2⟩
  · exact absurd (hp1.trans hp2.symm) hpair_ne
  · exact hfinish n0 n1 n2 h01 h02 h12 hadj0 hadj1 hadj2 hnb
      (hexWedge_symm hw01) (hexWedge_symm hw02')
  · exact hfinish n1 n0 n2 h01.symm h12 h02 hadj1 hadj0 hadj2 hnb102
      hw01 (hexWedge_symm hw12')
  · exact hfinish n0 n1 n2 h01 h02 h12 hadj0 hadj1 hadj2 hnb
      (hexWedge_symm hw01') (hexWedge_symm hw02)
  · exact absurd (hp1.trans hp2.symm) hpair_ne
  · exact hfinish n2 n0 n1 h02.symm h12.symm h01 hadj2 hadj0 hadj1 hnb201
      hw02 hw12'
  · exact hfinish n1 n0 n2 h01.symm h12 h02 hadj1 hadj0 hadj2 hnb102
      hw01' (hexWedge_symm hw12)
  · exact hfinish n2 n0 n1 h02.symm h12.symm h01 hadj2 hadj0 hadj1 hnb201
      hw02' hw12
  · exact absurd (hp1.trans hp2.symm) hpair_ne

/-- Pure function-iteration cycle builder for any finite 2-regular graph `R`:
every vertex `v0` lies on a simple induced `R`-cycle `emb : ZMod L ↪ V` (`L ≥ 3`) whose
`R`-neighbors of `emb x` in all of `V` are precisely `emb (x + 1)` and `emb (x - 1)`. -/
private lemma rCycle_of_two_reg {V : Type} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj]
    (h2reg : ∀ x : V, ∃ r1 r2 : V, r1 ≠ r2 ∧ R.neighborFinset x = {r1, r2})
    (v0 : V) :
    ∃ (L : ℕ) (hL : 3 ≤ L),
      letI : NeZero L := ⟨by omega⟩
      ∃ emb : ZMod L ↪ V,
        emb 0 = v0 ∧
        ∀ (x : ZMod L) (z : V), R.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1) := by
  have huniq_next : ∀ u v : V, R.Adj u v → ∃ z : V, R.Adj v z ∧ z ≠ u ∧
      ∀ w : V, R.Adj v w → w = u ∨ w = z := by
    intro u v huv
    obtain ⟨r1, r2, hr12, hnb⟩ := h2reg v
    have hmem : ∀ {w : V}, R.Adj v w → w = r1 ∨ w = r2 := by
      intro w hvw
      have hw : w ∈ ({r1, r2} : Finset V) := hnb ▸ (R.mem_neighborFinset v w).mpr hvw
      simpa [Finset.mem_insert, Finset.mem_singleton] using hw
    have hr1_adj : R.Adj v r1 :=
      (R.mem_neighborFinset v r1).mp (hnb ▸ by simp)
    have hr2_adj : R.Adj v r2 :=
      (R.mem_neighborFinset v r2).mp (hnb ▸ by simp)
    rcases hmem huv.symm with rfl | rfl
    · exact ⟨r2, hr2_adj, hr12.symm, fun w hw => hmem hw⟩
    · exact ⟨r1, hr1_adj, hr12, fun w hw => (hmem hw).symm⟩
  let DirEdge := { p : V × V // R.Adj p.1 p.2 }
  let nextV (p : DirEdge) : V := (huniq_next p.1.1 p.1.2 p.2).choose
  have hnext_adj : ∀ p : DirEdge, R.Adj p.1.2 (nextV p) :=
    fun p => (huniq_next p.1.1 p.1.2 p.2).choose_spec.1
  have hnext_ne : ∀ p : DirEdge, nextV p ≠ p.1.1 :=
    fun p => (huniq_next p.1.1 p.1.2 p.2).choose_spec.2.1
  have hnext_all : ∀ (p : DirEdge) (w : V), R.Adj p.1.2 w → w = p.1.1 ∨ w = nextV p :=
    fun p w hw => (huniq_next p.1.1 p.1.2 p.2).choose_spec.2.2 w hw
  let stepE (p : DirEdge) : DirEdge := ⟨(p.1.2, nextV p), hnext_adj p⟩
  let revE (p : DirEdge) : DirEdge := ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hrev_rev : ∀ p : DirEdge, revE (revE p) = p := by
    intro p; ext <;> rfl
  have hstep_rev_step : ∀ p : DirEdge, stepE (revE (stepE p)) = revE p := by
    intro p
    apply Subtype.ext; apply Prod.ext
    · rfl
    · have hadj_p1 : R.Adj (revE (stepE p)).1.2 p.1.1 := p.2.symm
      rcases hnext_all (revE (stepE p)) p.1.1 hadj_p1 with heq | heq
      · exact absurd heq.symm (hnext_ne p)
      · exact heq.symm
  let invStep (q : DirEdge) : DirEdge := revE (stepE (revE q))
  have hleft_inv : Function.LeftInverse invStep stepE := by
    intro p
    dsimp only [invStep]
    rw [hstep_rev_step p, hrev_rev p]
  have hstep_inj : Function.Injective stepE := hleft_inv.injective
  have hiter_rev : ∀ (n : ℕ) (p : DirEdge), stepE^[n] (revE (stepE^[n] p)) = revE p := by
    intro n
    induction n with
    | zero => intro p; rfl
    | succ n ih =>
      intro p
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', hstep_rev_step, ih]
  -- Pick initial directed edge p0 = (v0, v1):
  obtain ⟨r1_0, _, _, hnb0⟩ := h2reg v0
  have hv0_adj : R.Adj v0 r1_0 :=
    (R.mem_neighborFinset v0 r1_0).mp (hnb0 ▸ by simp)
  let p0 : DirEdge := ⟨(v0, r1_0), hv0_adj⟩
  have hex_per : ∃ L : ℕ, 1 ≤ L ∧ stepE^[L] p0 = p0 := by
    let N := Fintype.card DirEdge
    have hlt_card : Fintype.card DirEdge < Fintype.card (Fin (N + 1)) := by
      simp [N]
    obtain ⟨a, b, hab, heq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun n : Fin (N + 1) => stepE^[n.1] p0) hlt_card
    have hab_val : a.1 ≠ b.1 := fun h => hab (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hab_val with hlt | hgt
    · refine ⟨b.1 - a.1, by omega, ?_⟩
      have hsplit : stepE^[b.1] p0 = stepE^[a.1] (stepE^[b.1 - a.1] p0) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
      exact hstep_inj.iterate a.1 (heq.trans hsplit).symm
    · refine ⟨a.1 - b.1, by omega, ?_⟩
      have hsplit : stepE^[a.1] p0 = stepE^[b.1] (stepE^[a.1 - b.1] p0) := by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega)]
      exact hstep_inj.iterate b.1 (heq.symm.trans hsplit).symm
  let L := Nat.find hex_per
  have hL_spec := Nat.find_spec hex_per
  have hL1 : 1 ≤ L := hL_spec.1
  have hL_per : stepE^[L] p0 = p0 := hL_spec.2
  have hL_min : ∀ d : ℕ, 1 ≤ d → d < L → stepE^[d] p0 ≠ p0 := by
    intro d hd1 hdL hd_eq
    exact Nat.find_min hex_per hdL ⟨hd1, hd_eq⟩
  have hL_ne1 : L ≠ 1 := by
    intro h1
    have hp := hL_per
    rw [h1, Function.iterate_one] at hp
    have hfst : (stepE p0).1.1 = p0.1.1 := congrArg (fun x : DirEdge => x.1.1) hp
    exact R.ne_of_adj p0.2 hfst.symm
  have hL_ne2 : L ≠ 2 := by
    intro h2
    have hp := hL_per
    rw [h2] at hp
    have hfst : (stepE (stepE p0)).1.1 = p0.1.1 := congrArg (fun x : DirEdge => x.1.1) hp
    exact hnext_ne p0 hfst
  have hL3 : 3 ≤ L := by omega
  -- Prove stepE^[m] q ≠ revE q for all m : ℕ and q : DirEdge:
  have hno_rev : ∀ (m : ℕ) (q : DirEdge), stepE^[m] q ≠ revE q := by
    intro m q hm
    rcases Nat.even_or_odd' m with ⟨t, rfl | rfl⟩
    · have h1 : stepE^[t] (revE (stepE^[t] q)) = stepE^[t] (stepE^[t] q) := by
        rw [hiter_rev t q, ← hm, ← Function.iterate_add_apply, Nat.two_mul]
      have h2 : revE (stepE^[t] q) = stepE^[t] q := hstep_inj.iterate t h1
      have hfst : (revE (stepE^[t] q)).1.1 = (stepE^[t] q).1.1 :=
        congrArg (fun x : DirEdge => x.1.1) h2
      exact R.ne_of_adj (stepE^[t] q).2 hfst.symm
    · have h1 : stepE^[t] (revE (stepE^[t] q)) = stepE^[t] (stepE (stepE^[t] q)) := by
        rw [hiter_rev t q, ← hm]
        have hadd : 2 * t + 1 = t + (t + 1) := by omega
        rw [hadd, Function.iterate_add_apply, Function.iterate_succ_apply']
      have h2 : revE (stepE^[t] q) = stepE (stepE^[t] q) := hstep_inj.iterate t h1
      have hsnd : (revE (stepE^[t] q)).1.2 = (stepE (stepE^[t] q)).1.2 :=
        congrArg (fun x : DirEdge => x.1.2) h2
      exact hnext_ne (stepE^[t] q) hsnd.symm
  -- First-coordinate injectivity on 0 .. L - 1:
  have hfst_inj : ∀ j k : ℕ, j < k → k < L →
      (stepE^[j] p0).1.1 ≠ (stepE^[k] p0).1.1 := by
    intro j k hjk hkL heq
    let d := k - j
    let q := stepE^[j] p0
    have hd1 : 1 ≤ d := by omega
    have hdL : d < L := by omega
    have hkd : stepE^[k] p0 = stepE^[d] q := by
      have hk_eq : k = d + j := by omega
      rw [hk_eq, Function.iterate_add_apply]
    have hq_fst : (stepE^[d] q).1.1 = q.1.1 := by rw [← hkd]; exact heq.symm
    have hd_ne1 : d ≠ 1 := by
      intro hd_one
      rw [hd_one, Function.iterate_one] at hq_fst
      exact R.ne_of_adj q.2 hq_fst.symm
    have hadj_dq : R.Adj (revE q).1.2 (stepE^[d] q).1.2 := by
      change R.Adj q.1.1 (stepE^[d] q).1.2
      rw [← hq_fst]
      exact (stepE^[d] q).2
    rcases hnext_all (revE q) (stepE^[d] q).1.2 hadj_dq with hsnd | hsnd
    · have hdq_eq : stepE^[d] q = q := by
        apply Subtype.ext; apply Prod.ext
        · exact hq_fst
        · exact hsnd
      have hcomm : stepE^[j] (stepE^[d] p0) = stepE^[j] p0 := by
        rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
        exact hdq_eq
      exact hL_min d hd1 hdL (hstep_inj.iterate j hcomm)
    · have hdq_eq : stepE^[d] q = stepE (revE q) := by
        apply Subtype.ext; apply Prod.ext
        · exact hq_fst
        · exact hsnd
      have hd_pred : d = (d - 1) + 1 := by omega
      rw [hd_pred, Function.iterate_succ_apply'] at hdq_eq
      exact hno_rev (d - 1) q (hstep_inj hdq_eq)
  -- Periodicity mod L:
  have hmod_L : ∀ n : ℕ, stepE^[n] p0 = stepE^[n % L] p0 := by
    have hmul_L : ∀ q : ℕ, stepE^[L * q] p0 = p0 := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, ih, hL_per]
    intro n
    conv_lhs => rw [← Nat.div_add_mod n L]
    rw [Nat.add_comm, Function.iterate_add_apply, hmul_L]
  refine ⟨L, hL3, ?_⟩
  have : NeZero L := ⟨by omega⟩
  let emb : ZMod L ↪ V :=
    ⟨fun x => (stepE^[x.val] p0).1.1, by
      intro x y hxy
      rcases lt_trichotomy x.val y.val with hlt | heq_v | hgt
      · exact absurd hxy (hfst_inj x.val y.val hlt (ZMod.val_lt y))
      · exact ZMod.val_injective L heq_v
      · exact absurd hxy.symm (hfst_inj y.val x.val hgt (ZMod.val_lt x))⟩
  have hemb_step : ∀ x : ZMod L, emb (x + 1) = (stepE^[x.val] p0).1.2 := by
    intro x
    change (stepE^[(x + 1).val] p0).1.1 = (stepE^[x.val] p0).1.2
    have hval : (x + 1).val = (x.val + 1) % L := by
      have hx1 : x + 1 = ((x.val + 1 : ℕ) : ZMod L) := by simp
      rw [hx1, ZMod.val_natCast]
    rw [hval, ← hmod_L (x.val + 1), Function.iterate_succ_apply']
  have hemb_adj_succ : ∀ x : ZMod L, R.Adj (emb x) (emb (x + 1)) := by
    intro x
    rw [hemb_step x]
    exact (stepE^[x.val] p0).2
  have hemb_adj_pred : ∀ x : ZMod L, R.Adj (emb x) (emb (x - 1)) := by
    intro x
    have h := (hemb_adj_succ (x - 1)).symm
    simpa [sub_add_cancel] using h
  refine ⟨emb, ?_, ?_⟩
  · change (stepE^[(0 : ZMod L).val] p0).1.1 = v0
    rw [ZMod.val_zero]
    rfl
  · intro x z
    constructor
    · intro hxz
      obtain ⟨r1, r2, _, hnb⟩ := h2reg (emb x)
      have hsucc_ne_pred : emb (x + 1) ≠ emb (x - 1) := by
        intro heq
        have hx_eq := emb.injective heq
        have h2_zero : (2 : ZMod L) = 0 := by
          calc (2 : ZMod L) = (x + 1) - (x - 1) := by ring
            _ = 0 := sub_eq_zero.mpr hx_eq
        exact zmod_nat_ne_zero (by omega) hL3 h2_zero
      have hmem : ∀ {w : V}, R.Adj (emb x) w → w = r1 ∨ w = r2 := by
        intro w huw
        have hw : w ∈ ({r1, r2} : Finset V) := hnb ▸ (R.mem_neighborFinset (emb x) w).mpr huw
        simpa [Finset.mem_insert, Finset.mem_singleton] using hw
      rcases hmem (hemb_adj_succ x) with h1 | h1 <;>
        rcases hmem (hemb_adj_pred x) with h2 | h2 <;>
        rcases hmem hxz with h3 | h3
      · exact absurd (h1.trans h2.symm) hsucc_ne_pred
      · exact absurd (h1.trans h2.symm) hsucc_ne_pred
      · left; exact h3.trans h1.symm
      · right; exact h3.trans h2.symm
      · right; exact h3.trans h2.symm
      · left; exact h3.trans h1.symm
      · exact absurd (h1.trans h2.symm) hsucc_ne_pred
      · exact absurd (h1.trans h2.symm) hsucc_ne_pred
    · rintro (rfl | rfl)
      · exact hemb_adj_succ x
      · exact hemb_adj_pred x

/-- Comparison of any two `R`-cycle parametrizations `emb1 : ZMod L1 ↪ V` and `emb2 : ZMod L2 ↪ V`
that share at least one vertex `emb1 x0 = emb2 y0`: they have the exact same vertex Finset,
the same length `L1 = L2`, and when `L1 = L2 = L`, `emb1 x = emb2 (s * (x - x0) + y0)` for some
`s ∈ {1, -1}`. -/
private lemma two_reg_cycle_overlap {V : Type} [Fintype V] [DecidableEq V] {R : SimpleGraph V}
    {L1 L2 : ℕ} (hL1 : 3 ≤ L1) (_ : 3 ≤ L2) [NeZero L1] [NeZero L2]
    (emb1 : ZMod L1 ↪ V) (emb2 : ZMod L2 ↪ V)
    (hadj1 : ∀ (x : ZMod L1) (z : V), R.Adj (emb1 x) z ↔ z = emb1 (x + 1) ∨ z = emb1 (x - 1))
    (hadj2 : ∀ (y : ZMod L2) (z : V), R.Adj (emb2 y) z ↔ z = emb2 (y + 1) ∨ z = emb2 (y - 1))
    {x0 : ZMod L1} {y0 : ZMod L2} (h0 : emb1 x0 = emb2 y0) :
    Finset.univ.map emb1 = Finset.univ.map emb2 ∧ L1 = L2 := by
  have h1_adj : R.Adj (emb2 y0) (emb1 (x0 + 1)) := by
    rw [← h0]; exact (hadj1 x0 _).mpr (Or.inl rfl)
  have hpair_step : ∀ (s : ZMod L2), (s = 1 ∨ s = -1) →
      emb1 (x0 + 1) = emb2 (y0 + s) →
      ∀ n : ℕ, emb1 (x0 + (n : ZMod L1)) = emb2 (y0 + s * (n : ZMod L2)) ∧
        emb1 (x0 + ((n + 1 : ℕ) : ZMod L1)) = emb2 (y0 + s * ((n + 1 : ℕ) : ZMod L2)) := by
    intro s hs h1 n
    induction n with
    | zero =>
      refine ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hadj_next : R.Adj (emb2 (y0 + s * ((n + 1 : ℕ) : ZMod L2)))
          (emb1 (x0 + ((n + 2 : ℕ) : ZMod L1))) := by
        rw [← ih.2]
        have hstep1 : x0 + ((n + 2 : ℕ) : ZMod L1) = x0 + ((n + 1 : ℕ) : ZMod L1) + 1 := by
          push_cast; ring
        rw [hstep1]
        exact (hadj1 _ _).mpr (Or.inl rfl)
      have hne_prev : emb1 (x0 + ((n + 2 : ℕ) : ZMod L1)) ≠
          emb2 (y0 + s * (n : ZMod L2)) := by
        rw [← ih.1]
        intro heq
        have hx_eq := emb1.injective heq
        have h2 : (2 : ZMod L1) = 0 := by
          calc (2 : ZMod L1) = (x0 + ((n + 2 : ℕ) : ZMod L1)) - (x0 + (n : ZMod L1)) := by
                push_cast; ring
            _ = 0 := sub_eq_zero.mpr hx_eq
        exact zmod_nat_ne_zero (by omega) hL1 h2
      rcases hs with rfl | rfl
      · rcases (hadj2 _ _).mp hadj_next with hp | hm
        · convert hp using 2; push_cast; ring
        · exfalso; apply hne_prev; convert hm using 2; push_cast; ring
      · rcases (hadj2 _ _).mp hadj_next with hp | hm
        · exfalso; apply hne_prev; convert hp using 2; push_cast; ring
        · convert hm using 2; push_cast; ring
  have hstep_choice : ∃ s : ZMod L2, (s = 1 ∨ s = -1) ∧
      ∀ n : ℕ, emb1 (x0 + (n : ZMod L1)) = emb2 (y0 + s * (n : ZMod L2)) := by
    rcases (hadj2 y0 (emb1 (x0 + 1))).mp h1_adj with hplus | hminus
    · exact ⟨1, Or.inl rfl, fun n => (hpair_step 1 (Or.inl rfl) (by simpa using hplus) n).1⟩
    · refine ⟨-1, Or.inr rfl, fun n => (hpair_step (-1) (Or.inr rfl) ?_ n).1⟩
      convert hminus using 2; ring
  rcases hstep_choice with ⟨s, hs, hwalk⟩
  have hsub12 : Finset.univ.map emb1 ⊆ Finset.univ.map emb2 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨x, _, rfl⟩
    let d : ZMod L1 := x - x0
    have hx_eq : x = x0 + (d.val : ZMod L1) := by
      rw [ZMod.natCast_zmod_val]; ring
    rw [hx_eq, hwalk d.val]
    exact Finset.mem_map_of_mem emb2 (Finset.mem_univ _)
  have hsub21 : Finset.univ.map emb2 ⊆ Finset.univ.map emb1 := by
    intro v hv
    rcases Finset.mem_map.mp hv with ⟨y, _, rfl⟩
    let d : ZMod L2 := s * (y - y0)
    have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
    have hy_eq : y = y0 + s * (d.val : ZMod L2) := by
      rw [ZMod.natCast_zmod_val]
      calc y = y0 + (s * s) * (y - y0) := by rw [hs2]; ring
        _ = y0 + s * d := by ring
    rw [hy_eq, ← hwalk d.val]
    exact Finset.mem_map_of_mem emb1 (Finset.mem_univ _)
  have hset_eq : Finset.univ.map emb1 = Finset.univ.map emb2 :=
    Finset.Subset.antisymm hsub12 hsub21
  have hcard_eq : L1 = L2 := by
    have hc := congrArg Finset.card hset_eq
    simpa [Finset.card_map, ZMod.card] using hc
  exact ⟨hset_eq, hcard_eq⟩

private lemma two_reg_cycle_affine {V : Type} [Fintype V] {R : SimpleGraph V}
    {L : ℕ} (hL : 3 ≤ L) [NeZero L]
    (emb1 emb2 : ZMod L ↪ V)
    (hadj1 : ∀ (x : ZMod L) (z : V), R.Adj (emb1 x) z ↔ z = emb1 (x + 1) ∨ z = emb1 (x - 1))
    (hadj2 : ∀ (y : ZMod L) (z : V), R.Adj (emb2 y) z ↔ z = emb2 (y + 1) ∨ z = emb2 (y - 1))
    {x0 y0 : ZMod L} (h0 : emb1 x0 = emb2 y0) :
    ∃ s : ZMod L, (s = 1 ∨ s = -1) ∧ ∀ x : ZMod L, emb1 x = emb2 (y0 + s * (x - x0)) := by
  have h1_adj : R.Adj (emb2 y0) (emb1 (x0 + 1)) := by
    rw [← h0]; exact (hadj1 x0 _).mpr (Or.inl rfl)
  have hpair_step : ∀ (s : ZMod L), (s = 1 ∨ s = -1) →
      emb1 (x0 + 1) = emb2 (y0 + s) →
      ∀ n : ℕ, emb1 (x0 + (n : ZMod L)) = emb2 (y0 + s * (n : ZMod L)) ∧
        emb1 (x0 + ((n + 1 : ℕ) : ZMod L)) = emb2 (y0 + s * ((n + 1 : ℕ) : ZMod L)) := by
    intro s hs h1 n
    induction n with
    | zero => refine ⟨by simpa using h0, by simpa using h1⟩
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have hadj_next : R.Adj (emb2 (y0 + s * ((n + 1 : ℕ) : ZMod L)))
          (emb1 (x0 + ((n + 2 : ℕ) : ZMod L))) := by
        rw [← ih.2]
        have hstep1 : x0 + ((n + 2 : ℕ) : ZMod L) = x0 + ((n + 1 : ℕ) : ZMod L) + 1 := by
          push_cast; ring
        rw [hstep1]
        exact (hadj1 _ _).mpr (Or.inl rfl)
      have hne_prev : emb1 (x0 + ((n + 2 : ℕ) : ZMod L)) ≠
          emb2 (y0 + s * (n : ZMod L)) := by
        rw [← ih.1]
        intro heq
        have hx_eq := emb1.injective heq
        have h2 : (2 : ZMod L) = 0 := by
          calc (2 : ZMod L) = (x0 + ((n + 2 : ℕ) : ZMod L)) - (x0 + (n : ZMod L)) := by
                push_cast; ring
            _ = 0 := sub_eq_zero.mpr hx_eq
        exact zmod_nat_ne_zero (by omega) hL h2
      rcases hs with rfl | rfl
      · rcases (hadj2 _ _).mp hadj_next with hp | hm
        · convert hp using 2; push_cast; ring
        · exfalso; apply hne_prev; convert hm using 2; push_cast; ring
      · rcases (hadj2 _ _).mp hadj_next with hp | hm
        · exfalso; apply hne_prev; convert hp using 2; push_cast; ring
        · convert hm using 2; push_cast; ring
  rcases (hadj2 y0 (emb1 (x0 + 1))).mp h1_adj with hplus | hminus
  · refine ⟨1, Or.inl rfl, fun x => ?_⟩
    let d : ZMod L := x - x0
    have hd := (hpair_step 1 (Or.inl rfl) (by simpa using hplus) d.val).1
    rw [ZMod.natCast_zmod_val] at hd
    have hx_eq : x0 + d = x := by dsimp [d]; ring
    rw [hx_eq] at hd
    exact hd
  · refine ⟨-1, Or.inr rfl, fun x => ?_⟩
    let d : ZMod L := x - x0
    have h1_neg : emb1 (x0 + 1) = emb2 (y0 + -1) := by convert hminus using 2; ring
    have hd := (hpair_step (-1) (Or.inr rfl) h1_neg d.val).1
    rw [ZMod.natCast_zmod_val] at hd
    have hx_eq : x0 + d = x := by dsimp [d]; ring
    rw [hx_eq] at hd
    exact hd

private lemma cycle_of_fin_func {V : Type} [DecidableEq V] {G : SimpleGraph V}
    {N : ℕ} (hN : 3 ≤ N) (f : Fin N → V)
    (hinj : Function.Injective f)
    (hstep : ∀ (i : ℕ) (hi : i + 1 < N), G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩))
    (hclose : G.Adj (f ⟨N - 1, by omega⟩) (f ⟨0, by omega⟩)) :
    cycleGraph N ⊑ G := by
  have hlen : ((List.finRange N).flatMap (fun k => [f k])).length = N := by
    have hfm : ∀ l : List (Fin N), (l.flatMap (fun k => [f k])).length = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih => simp [ih]
    rw [hfm, List.length_finRange]
  rw [← hlen]
  refine cycle_of_segmented_ring G (by omega) (fun k => [f k])
    (fun _ => List.cons_ne_nil _ _)
    (fun _ => List.nodup_singleton _)
    (fun _ => List.isChain_singleton _)
    ?_ ?_ ?_ (by rw [hlen]; exact hN)
  · intro k1 k2 hne x hx y hy hxy
    rw [List.mem_singleton.mp hx, List.mem_singleton.mp hy] at hxy
    exact hne (hinj hxy)
  · intro i hi
    exact hstep i hi
  · exact hclose

/-- Excluding `Rings.card ≤ 3`: using step-2 translation `τ` on `B0` and swap `σ` (`B0 ↔ B1`),
the commutator `γ = τ^(-e2) ∘ (σ ∘ τ ∘ σ⁻¹)` fixes `B2` pointwise and forces `d1 = ±2`,
creating a forbidden `6`-cycle with two `Rgraph`-edges at `emb0 1`. -/
private lemma four_le_rings_of_step2 {V : Type} [Fintype V] {G : SimpleGraph V}
    {L : ℕ} (hL3 : 3 ≤ L) [NeZero L]
    (hz_ne2 : (2 : ZMod L) ≠ 0) (hz_ne4 : (4 : ZMod L) ≠ 0)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (μ : V → V) (Rgraph : SimpleGraph V)
    (hmu_adj : ∀ u : V, G.Adj u (μ u))
    (hmu_inv : ∀ u : V, μ (μ u) = u)
    (hmu_inj : Function.Injective μ)
    (hmu_map : ∀ (g : G ≃g G) (u : V), g (μ u) = μ (g u))
    (hR_le : ∀ {u v : V}, Rgraph.Adj u v → G.Adj u v)
    (hR_map : ∀ (g : G ≃g G) {u v : V}, Rgraph.Adj (g u) (g v) ↔ Rgraph.Adj u v)
    (hno_RR_hex : ∀ {u a b : V}, Rgraph.Adj u a → Rgraph.Adj u b → a ≠ b →
      ¬ HexWedge G a u b)
    (embOf : V → ZMod L ↪ V) (ringSet : V → Finset V)
    (hembOf0 : ∀ v : V, embOf v 0 = v)
    (hadj_embOf : ∀ (v : V) (x : ZMod L) (z : V),
      Rgraph.Adj (embOf v x) z ↔ z = embOf v (x + 1) ∨ z = embOf v (x - 1))
    (hmem_ring_self : ∀ v : V, v ∈ ringSet v)
    (hring_eq_of_emb : ∀ (emb : ZMod L ↪ V),
      (∀ (x : ZMod L) (z : V), Rgraph.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1)) →
      ∀ (x : ZMod L), ringSet (emb x) = Finset.univ.map emb)
    (hring_eq_of_R : ∀ {u v : V}, Rgraph.Adj u v → ringSet u = ringSet v)
    (hring_map : ∀ (g : G ≃g G) (u : V),
      ringSet (g u) = (ringSet u).map g.toEquiv.toEmbedding)
    (exists_step2_aut : ∀ (emb : ZMod L ↪ V),
      (∀ (x : ZMod L) (z : V), Rgraph.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1)) →
      ∃ τ : G ≃g G, ∀ x : ZMod L, τ (emb x) = emb (x + 2))
    (hthree_rings_of_R : ∀ {u v : V}, Rgraph.Adj u v →
      ringSet u ≠ ringSet (μ u) ∧ ringSet u ≠ ringSet (μ v) ∧ ringSet (μ u) ≠ ringSet (μ v))
    (v_base : V) :
    4 ≤ (Finset.univ.image ringSet).card := by
  let Rings : Finset (Finset V) := Finset.univ.image ringSet
  have hmem_Rings : ∀ u : V, ringSet u ∈ Rings :=
    fun u => Finset.mem_image_of_mem ringSet (Finset.mem_univ u)
  by_contra hlt4
  push Not at hlt4
  let emb0 : ZMod L ↪ V := embOf v_base
  have hadj0 : ∀ (x : ZMod L) (z : V),
      Rgraph.Adj (emb0 x) z ↔ z = emb0 (x + 1) ∨ z = emb0 (x - 1) := hadj_embOf v_base
  let B0 : Finset V := ringSet (emb0 0)
  have hB0_map : B0 = Finset.univ.map emb0 := hring_eq_of_emb emb0 hadj0 0
  let v1_base : V := μ (emb0 0)
  let emb1 : ZMod L ↪ V := embOf v1_base
  have hadj1 : ∀ (y : ZMod L) (z : V),
      Rgraph.Adj (emb1 y) z ↔ z = emb1 (y + 1) ∨ z = emb1 (y - 1) := hadj_embOf v1_base
  have hemb1_0 : emb1 0 = μ (emb0 0) := hembOf0 v1_base
  let B1 : Finset V := ringSet v1_base
  have hB1_map : B1 = Finset.univ.map emb1 := by
    have h := hring_eq_of_emb emb1 hadj1 0
    rwa [hembOf0 v1_base] at h
  let v2_base : V := μ (emb0 1)
  let emb2 : ZMod L ↪ V := embOf v2_base
  have hadj2 : ∀ (z : ZMod L) (w : V),
      Rgraph.Adj (emb2 z) w ↔ w = emb2 (z + 1) ∨ w = emb2 (z - 1) := hadj_embOf v2_base
  have hemb2_0 : emb2 0 = μ (emb0 1) := hembOf0 v2_base
  let B2 : Finset V := ringSet v2_base
  have hB2_map : B2 = Finset.univ.map emb2 := by
    have h := hring_eq_of_emb emb2 hadj2 0
    rwa [hembOf0 v2_base] at h
  have hR0_01 : Rgraph.Adj (emb0 0) (emb0 1) := by
    simpa using (hadj0 0 _).mpr (Or.inl rfl)
  obtain ⟨hB01, hB02, hB12⟩ := hthree_rings_of_R hR0_01
  have hsub3 : ({B0, B1, B2} : Finset (Finset V)) ⊆ Rings := by
    intro X hX
    simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact hmem_Rings _
  have h0_notin : B0 ∉ ({B1, B2} : Finset (Finset V)) := by
    dsimp only [B0, B1, B2, v1_base, v2_base]
    simp [Finset.mem_insert, Finset.mem_singleton, hB01, hB02]
  have h1_notin : B1 ∉ ({B2} : Finset (Finset V)) := by
    dsimp only [B1, B2, v1_base, v2_base]
    simp [Finset.mem_singleton, hB12]
  have hcard3 : ({B0, B1, B2} : Finset (Finset V)).card = 3 := by
    rw [Finset.card_insert_of_notMem h0_notin,
        Finset.card_insert_of_notMem h1_notin,
        Finset.card_singleton]
  change Rings.card < 4 at hlt4
  have hRings_eq : Rings = {B0, B1, B2} :=
    (Finset.eq_of_subset_of_card_le hsub3 (by omega)).symm
  have hring_tri : ∀ u : V, ringSet u = B0 ∨ ringSet u = B1 ∨ ringSet u = B2 := by
    intro u
    have hm := hmem_Rings u
    rw [hRings_eq] at hm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm
  have hR0_12 : Rgraph.Adj (emb0 1) (emb0 2) := by
    simpa [one_add_one_eq_two] using (hadj0 1 _).mpr (Or.inl rfl)
  have hB_emb0_1 : ringSet (emb0 1) = B0 := (hring_eq_of_R hR0_01).symm
  obtain ⟨_, hne_0_m2, hne_m1_m2⟩ := hthree_rings_of_R hR0_12
  rw [hB_emb0_1] at hne_0_m2
  have hmu_emb0_2 : ringSet (μ (emb0 2)) = B1 := by
    rcases hring_tri (μ (emb0 2)) with h | h | h
    · exact absurd h.symm hne_0_m2
    · exact h
    · exact absurd h.symm hne_m1_m2
  have hR1_01 : Rgraph.Adj (emb1 0) (emb1 1) := by
    simpa using (hadj1 0 _).mpr (Or.inl rfl)
  have hB_emb1_0 : ringSet (emb1 0) = B1 := by rw [hemb1_0]
  have hmu_emb1_0 : μ (emb1 0) = emb0 0 := by rw [hemb1_0, hmu_inv]
  obtain ⟨_, hne1_b, hne1_c⟩ := hthree_rings_of_R hR1_01
  rw [hB_emb1_0] at hne1_b
  rw [hmu_emb1_0] at hne1_c
  have hmu_emb1_1 : ringSet (μ (emb1 1)) = B2 := by
    rcases hring_tri (μ (emb1 1)) with h | h | h
    · exact absurd h.symm hne1_c
    · exact absurd h.symm hne1_b
    · exact h
  obtain ⟨τ, hτ0⟩ := exists_step2_aut emb0 hadj0
  have hmap_R : ∀ (g : G ≃g G) (emb : ZMod L ↪ V),
      (∀ (x : ZMod L) (z : V), Rgraph.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1)) →
      ∀ (x : ZMod L) (z : V),
        Rgraph.Adj ((emb.trans g.toEquiv.toEmbedding) x) z ↔
          z = (emb.trans g.toEquiv.toEmbedding) (x + 1) ∨
          z = (emb.trans g.toEquiv.toEmbedding) (x - 1) := by
    intro g emb hadj_e x z
    change Rgraph.Adj (g (emb x)) z ↔ z = g (emb (x + 1)) ∨ z = g (emb (x - 1))
    have hz : z = g (g.symm z) := by simp
    conv_lhs => rw [hz, hR_map g, hadj_e x (g.symm z)]
    constructor
    · rintro (h | h)
      · left; rw [hz, h]
      · right; rw [hz, h]
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  have hτ_emb1_0_mem : τ (emb1 0) ∈ Finset.univ.map emb1 := by
    have heq : τ (emb1 0) = μ (emb0 2) := by
      rw [hemb1_0, hmu_map τ, hτ0 0, zero_add]
    rw [heq, ← hB1_map, ← hmu_emb0_2]
    exact hmem_ring_self _
  rcases Finset.mem_map.mp hτ_emb1_0_mem with ⟨d1, _, hd1_eq⟩
  obtain ⟨s1, hs1, hτ1_raw⟩ := two_reg_cycle_affine hL3
    (emb1.trans τ.toEquiv.toEmbedding) emb1 (hmap_R τ emb1 hadj1) hadj1
    (x0 := 0) (y0 := d1) hd1_eq.symm
  have hs1_pos : s1 = 1 := by
    rcases hs1 with rfl | rfl
    · rfl
    · exfalso
      have hτ1_neg : ∀ y : ZMod L, τ (emb1 y) = emb1 (d1 - y) := by
        intro y
        have h : τ (emb1 y) = emb1 (d1 + -1 * (y - 0)) := hτ1_raw y
        rw [h]; congr 1; ring
      have hfix : τ (τ (emb1 0)) = μ (emb0 0) := by
        rw [hτ1_neg 0, sub_zero, hτ1_neg d1, sub_self, hemb1_0]
      have hmov : τ (τ (emb1 0)) = μ (emb0 4) := by
        rw [hemb1_0, hmu_map, hmu_map, hτ0 0, zero_add, hτ0 2]
        congr 2; norm_num
      have heq04 : emb0 4 = emb0 0 := hmu_inj (hmov.symm.trans hfix)
      exact hz_ne4 (emb0.injective heq04)
  have hτ1 : ∀ y : ZMod L, τ (emb1 y) = emb1 (y + d1) := by
    intro y
    have h : τ (emb1 y) = emb1 (d1 + s1 * (y - 0)) := hτ1_raw y
    rw [hs1_pos] at h
    rw [h]; congr 1; ring
  have hτ1_inv : ∀ y : ZMod L, τ.symm (emb1 y) = emb1 (y - d1) := by
    intro y; apply τ.injective; rw [τ.apply_symm_apply, hτ1]; congr 1; ring
  have hτ_emb2_0_mem : τ (emb2 0) ∈ Finset.univ.map emb2 := by
    have hR0_23 : Rgraph.Adj (emb0 2) (emb0 3) := by
      have h := (hadj0 2 _).mpr (Or.inl rfl)
      convert h using 2; norm_num
    have hB_emb0_2 : ringSet (emb0 2) = B0 :=
      (hring_eq_of_R hR0_12).symm.trans hB_emb0_1
    obtain ⟨_, hne03_b, hne03_c⟩ := hthree_rings_of_R hR0_23
    rw [hB_emb0_2] at hne03_b
    rw [hmu_emb0_2] at hne03_c
    have hmu_emb0_3 : ringSet (μ (emb0 3)) = B2 := by
      rcases hring_tri (μ (emb0 3)) with h | h | h
      · exact absurd h.symm hne03_b
      · exact absurd h.symm hne03_c
      · exact h
    have heq : τ (emb2 0) = μ (emb0 3) := by
      rw [hemb2_0, hmu_map τ, hτ0 1]
      congr 2; norm_num
    rw [heq, ← hB2_map, ← hmu_emb0_3]
    exact hmem_ring_self _
  rcases Finset.mem_map.mp hτ_emb2_0_mem with ⟨d2, _, hd2_eq⟩
  obtain ⟨s2, hs2, hτ2_raw⟩ := two_reg_cycle_affine hL3
    (emb2.trans τ.toEquiv.toEmbedding) emb2 (hmap_R τ emb2 hadj2) hadj2
    (x0 := 0) (y0 := d2) hd2_eq.symm
  have hs2_pos : s2 = 1 := by
    rcases hs2 with rfl | rfl
    · rfl
    · exfalso
      have hτ2_neg : ∀ z : ZMod L, τ (emb2 z) = emb2 (d2 - z) := by
        intro z
        have h : τ (emb2 z) = emb2 (d2 + -1 * (z - 0)) := hτ2_raw z
        rw [h]; congr 1; ring
      have hfix : τ (τ (emb2 0)) = μ (emb0 1) := by
        rw [hτ2_neg 0, sub_zero, hτ2_neg d2, sub_self, hemb2_0]
      have hmov : τ (τ (emb2 0)) = μ (emb0 5) := by
        rw [hemb2_0, hmu_map, hmu_map, hτ0 1, hτ0 (1 + 2)]
        congr 2; norm_num
      have heq15 : emb0 5 = emb0 1 := hmu_inj (hmov.symm.trans hfix)
      have h4 : (4 : ZMod L) = 0 := by
        have hi := emb0.injective heq15
        calc (4 : ZMod L) = 5 - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr hi
      exact hz_ne4 h4
  have hτ2 : ∀ z : ZMod L, τ (emb2 z) = emb2 (z + d2) := by
    intro z
    have h : τ (emb2 z) = emb2 (d2 + s2 * (z - 0)) := hτ2_raw z
    rw [hs2_pos] at h
    rw [h]; congr 1; ring
  have hτ2_inv : ∀ z : ZMod L, τ.symm (emb2 z) = emb2 (z - d2) := by
    intro z; apply τ.injective; rw [τ.apply_symm_apply, hτ2]; congr 1; ring
  obtain ⟨σ, hσ00⟩ := hvt (emb0 0) (emb1 0)
  have hσ10 : σ (emb1 0) = emb0 0 := by
    calc σ (emb1 0) = σ (μ (emb0 0)) := by rw [hemb1_0]
      _ = μ (σ (emb0 0)) := hmu_map σ (emb0 0)
      _ = μ (emb1 0) := by rw [hσ00]
      _ = emb0 0 := hmu_emb1_0
  obtain ⟨e0, he0, hσ0_raw⟩ := two_reg_cycle_affine hL3
    (emb0.trans σ.toEquiv.toEmbedding) emb1 (hmap_R σ emb0 hadj0) hadj1
    (x0 := 0) (y0 := 0) hσ00
  have he0_sq : e0 * e0 = 1 := by rcases he0 with rfl | rfl <;> ring
  have hσ0 : ∀ x : ZMod L, σ (emb0 x) = emb1 (e0 * x) := by
    intro x
    have h : σ (emb0 x) = emb1 (0 + e0 * (x - 0)) := hσ0_raw x
    rw [h]; congr 1; ring
  have hσ0_inv : ∀ y : ZMod L, σ.symm (emb1 y) = emb0 (e0 * y) := by
    intro y; apply σ.injective; rw [σ.apply_symm_apply, hσ0]
    congr 1; rw [← mul_assoc, he0_sq, one_mul]
  have hσ_B0 : B0.map σ.toEquiv.toEmbedding = B1 := by
    have h := hring_map σ (emb0 0)
    rw [hσ00, hB_emb1_0] at h
    exact h.symm
  have hσ_B1 : B1.map σ.toEquiv.toEmbedding = B0 := by
    have h := hring_map σ (emb1 0)
    rw [hσ10, hB_emb1_0] at h
    exact h.symm
  have hσ_B2_ring : ringSet (σ (emb2 0)) = B2 := by
    have hmap2 : ringSet (σ (emb2 0)) = B2.map σ.toEquiv.toEmbedding := by
      rw [hemb2_0]
      exact hring_map σ v2_base
    rcases hring_tri (σ (emb2 0)) with h | h | h
    · exfalso
      rw [hmap2, ← hσ_B1] at h
      exact hB12.symm (Finset.map_injective σ.toEquiv.toEmbedding h)
    · exfalso
      rw [hmap2, ← hσ_B0] at h
      exact hB02.symm (Finset.map_injective σ.toEquiv.toEmbedding h)
    · exact h
  have hσ_emb2_0_mem : σ (emb2 0) ∈ Finset.univ.map emb2 := by
    rw [← hB2_map, ← hσ_B2_ring]
    exact hmem_ring_self _
  rcases Finset.mem_map.mp hσ_emb2_0_mem with ⟨c2, _, hc2_eq⟩
  obtain ⟨e2, he2, hσ2_raw⟩ := two_reg_cycle_affine hL3
    (emb2.trans σ.toEquiv.toEmbedding) emb2 (hmap_R σ emb2 hadj2) hadj2
    (x0 := 0) (y0 := c2) hc2_eq.symm
  have he2_sq : e2 * e2 = 1 := by rcases he2 with rfl | rfl <;> ring
  have hσ2 : ∀ z : ZMod L, σ (emb2 z) = emb2 (c2 + e2 * z) := by
    intro z
    have h : σ (emb2 z) = emb2 (c2 + e2 * (z - 0)) := hσ2_raw z
    rw [h]; congr 1; ring
  have hσ2_inv : ∀ z : ZMod L, σ.symm (emb2 z) = emb2 (e2 * (z - c2)) := by
    intro z; apply σ.injective; rw [σ.apply_symm_apply, hσ2]
    congr 1
    exact (calc c2 + e2 * (e2 * (z - c2))
        = c2 + (e2 * e2) * (z - c2) := by ring
      _ = z := by rw [he2_sq]; ring).symm
  let β : G ≃g G := (σ.symm.trans τ).trans σ
  have hβ1 : ∀ y : ZMod L, β (emb1 y) = emb1 (y + 2 * e0) := by
    intro y
    change σ (τ (σ.symm (emb1 y))) = emb1 (y + 2 * e0)
    rw [hσ0_inv y, hτ0 (e0 * y), hσ0 (e0 * y + 2)]
    congr 1
    calc e0 * (e0 * y + 2) = (e0 * e0) * y + 2 * e0 := by ring
      _ = y + 2 * e0 := by rw [he0_sq]; ring
  have hβ2 : ∀ z : ZMod L, β (emb2 z) = emb2 (z + e2 * d2) := by
    intro z
    change σ (τ (σ.symm (emb2 z))) = emb2 (z + e2 * d2)
    rw [hσ2_inv z, hτ2 (e2 * (z - c2)), hσ2 (e2 * (z - c2) + d2)]
    congr 1
    calc c2 + e2 * (e2 * (z - c2) + d2) = c2 + (e2 * e2) * (z - c2) + e2 * d2 := by ring
      _ = z + e2 * d2 := by rw [he2_sq]; ring
  have hmu11_mem : μ (emb1 1) ∈ Finset.univ.map emb2 := by
    rw [← hB2_map, ← hmu_emb1_1]
    exact hmem_ring_self _
  rcases Finset.mem_map.mp hmu11_mem with ⟨z1, _, hz1_eq⟩
  have hd1_two : d1 = 2 ∨ d1 = -2 := by
    rcases he2 with rfl | rfl
    · let γ : G ≃g G := τ.symm.trans β
      have hγ2 : γ (emb2 z1) = emb2 z1 := by
        change β (τ.symm (emb2 z1)) = emb2 z1
        rw [hτ2_inv z1, hβ2 (z1 - d2)]
        congr 1; ring
      have hγ1 : γ (emb1 1) = emb1 1 := by
        calc γ (emb1 1) = γ (μ (μ (emb1 1))) := by rw [hmu_inv]
          _ = μ (γ (μ (emb1 1))) := hmu_map γ (μ (emb1 1))
          _ = μ (γ (emb2 z1)) := by rw [← hz1_eq]
          _ = μ (emb2 z1) := by rw [hγ2]
          _ = emb1 1 := by rw [hz1_eq, hmu_inv]
      have hγ1_eval : γ (emb1 1) = emb1 (1 - d1 + 2 * e0) := by
        change β (τ.symm (emb1 1)) = _
        rw [hτ1_inv 1, hβ1 (1 - d1)]
      have heq_d1 : d1 = 2 * e0 := by
        have hi := emb1.injective (hγ1_eval.symm.trans hγ1)
        linear_combination -hi
      rcases he0 with rfl | rfl
      · left; rw [heq_d1]; ring
      · right; rw [heq_d1]; ring
    · let γ : G ≃g G := τ.trans β
      have hγ2 : γ (emb2 z1) = emb2 z1 := by
        change β (τ (emb2 z1)) = emb2 z1
        rw [hτ2 z1, hβ2 (z1 + d2)]
        congr 1; ring
      have hγ1 : γ (emb1 1) = emb1 1 := by
        calc γ (emb1 1) = γ (μ (μ (emb1 1))) := by rw [hmu_inv]
          _ = μ (γ (μ (emb1 1))) := hmu_map γ (μ (emb1 1))
          _ = μ (γ (emb2 z1)) := by rw [← hz1_eq]
          _ = μ (emb2 z1) := by rw [hγ2]
          _ = emb1 1 := by rw [hz1_eq, hmu_inv]
      have hγ1_eval : γ (emb1 1) = emb1 (1 + d1 + 2 * e0) := by
        change β (τ (emb1 1)) = _
        rw [hτ1 1, hβ1 (1 + d1)]
      have heq_d1 : d1 = -2 * e0 := by
        have hi := emb1.injective (hγ1_eval.symm.trans hγ1)
        linear_combination hi
      rcases he0 with rfl | rfl
      · right; rw [heq_d1]; ring
      · left; rw [heq_d1]; ring
  have hmu02 : μ (emb0 2) = emb1 d1 := by
    calc μ (emb0 2) = μ (τ (emb0 0)) := by rw [hτ0 0, zero_add]
      _ = τ (μ (emb0 0)) := (hmu_map τ _).symm
      _ = τ (emb1 0) := by rw [← hemb1_0]
      _ = emb1 d1 := by rw [hτ1 0, zero_add]
  have hdisj01 : ∀ x y : ZMod L, emb0 x ≠ emb1 y := by
    intro x y hxy
    apply hB01
    calc B0 = Finset.univ.map emb0 := hB0_map
      _ = ringSet (emb0 x) := (hring_eq_of_emb emb0 hadj0 x).symm
      _ = ringSet (emb1 y) := by rw [hxy]
      _ = Finset.univ.map emb1 := hring_eq_of_emb emb1 hadj1 y
      _ = B1 := hB1_map.symm
  rcases hd1_two with rfl | rfl
  · have he1_21 : Rgraph.Adj (emb1 2) (emb1 1) := by
      have h := (hadj1 2 _).mpr (Or.inr rfl)
      convert h using 2; norm_num
    have he1_10 : Rgraph.Adj (emb1 1) (emb1 0) := by
      simpa using (hadj1 1 _).mpr (Or.inr rfl)
    let c_forb := mkHexCopy hcol
      (emb0 1) (emb0 2) (emb1 2) (emb1 1) (emb1 0) (emb0 0)
      (hR_le hR0_12)
      (by rw [← hmu02]; exact hmu_adj _)
      (hR_le he1_21)
      (hR_le he1_10)
      (by rw [hemb1_0]; exact (hmu_adj _).symm)
      (hR_le hR0_01)
      (hdisj01 1 2) (hdisj01 1 0)
      (fun h => hz_ne2 (emb1.injective h))
      (hdisj01 2 1)
      (fun h => hz_ne2 (emb0.injective h))
      (fun h => (hdisj01 0 1 h.symm))
    have hw_forb : HexWedge G (emb0 0) (emb0 1) (emb0 2) :=
      ⟨fun h => hz_ne2 (emb0.injective h).symm,
       (hR_le hR0_01).symm, hR_le hR0_12, c_forb, rfl, rfl, rfl⟩
    exact hno_RR_hex hR0_01.symm hR0_12 (fun h => hz_ne2 (emb0.injective h).symm) hw_forb
  · have he1_m21 : Rgraph.Adj (emb1 (-2)) (emb1 (-1)) := by
      have h := (hadj1 (-2) _).mpr (Or.inl rfl)
      convert h using 2; ring
    have he1_m10 : Rgraph.Adj (emb1 (-1)) (emb1 0) := by
      have h := (hadj1 (-1) _).mpr (Or.inl rfl)
      convert h using 2; ring
    let c_forb := mkHexCopy hcol
      (emb0 1) (emb0 2) (emb1 (-2)) (emb1 (-1)) (emb1 0) (emb0 0)
      (hR_le hR0_12)
      (by rw [← hmu02]; exact hmu_adj _)
      (hR_le he1_m21)
      (hR_le he1_m10)
      (by rw [hemb1_0]; exact (hmu_adj _).symm)
      (hR_le hR0_01)
      (hdisj01 1 (-2)) (hdisj01 1 0)
      (fun h => hz_ne2 (by have hi := emb1.injective h; linear_combination -hi))
      (hdisj01 2 (-1))
      (fun h => hz_ne2 (emb0.injective h))
      (fun h => (hdisj01 0 (-1) h.symm))
    have hw_forb : HexWedge G (emb0 0) (emb0 1) (emb0 2) :=
      ⟨fun h => hz_ne2 (emb0.injective h).symm,
       (hR_le hR0_01).symm, hR_le hR0_12, c_forb, rfl, rfl, rfl⟩
    exact hno_RR_hex hR0_01.symm hR0_12 (fun h => hz_ne2 (emb0.injective h).symm) hw_forb

/-- Explicit fan cycle of length `L + 2 * r + 2` for every `1 ≤ r ≤ L - 1` once opposite rings
across every `Rgraph`-degree-2 vertex are distinct. -/
private lemma fan_cycle_of_opp_distinct {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    {L : ℕ} (hL10 : 10 ≤ L) [NeZero L]
    (hz_ne2 : (2 : ZMod L) ≠ 0)
    (μ : V → V) (Rgraph : SimpleGraph V) (ringSet : V → Finset V)
    (hmu_adj : ∀ u : V, G.Adj u (μ u))
    (hmu_inv : ∀ u : V, μ (μ u) = u)
    (hmu_inj : Function.Injective μ)
    (hR_le : ∀ {u v : V}, Rgraph.Adj u v → G.Adj u v)
    (hMR_hex : ∀ {u r : V}, Rgraph.Adj u r → HexWedge G (μ u) u r)
    (hex_MR_structure : ∀ (c : (cycleGraph 6).Copy G),
      c 5 = μ (c 0) → Rgraph.Adj (c 0) (c 1) →
      c 2 = μ (c 1) ∧ Rgraph.Adj (c 2) (c 3) ∧ c 4 = μ (c 3) ∧ Rgraph.Adj (c 4) (c 5))
    (hring_eq_of_R : ∀ {u v : V}, Rgraph.Adj u v → ringSet u = ringSet v)
    (hno_self_ring : ∀ u : V, ringSet (μ u) ≠ ringSet u)
    (hopp_rings_distinct : ∀ {u a b : V},
      Rgraph.Adj u a → Rgraph.Adj u b → a ≠ b → ringSet (μ a) ≠ ringSet (μ b))
    (emb0 : ZMod L ↪ V)
    (hadj0 : ∀ (x : ZMod L) (z : V),
      Rgraph.Adj (emb0 x) z ↔ z = emb0 (x + 1) ∨ z = emb0 (x - 1))
    (hring_emb0 : ∀ x : ZMod L, ringSet (emb0 x) = Finset.univ.map emb0)
    {r : ℕ} (hr1 : 1 ≤ r) (hrL : r ≤ L - 1) :
    cycleGraph (L + 2 * r + 2) ⊑ G := by
  let B0 : Finset V := Finset.univ.map emb0
  let vk (k : ℕ) : V := emb0 (k : ZMod L)
  let uk (k : ℕ) : V := μ (vk k)
  have hvk_inj_lt : ∀ {a b : ℕ}, a < L → b < L → vk a = vk b → a = b := by
    intro a b ha hb hab
    have hv := congrArg ZMod.val (emb0.injective hab)
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  have hvk_R_succ : ∀ k : ℕ, Rgraph.Adj (vk k) (vk (k + 1)) := by
    intro k
    dsimp only [vk]
    have hs : ((k + 1 : ℕ) : ZMod L) = (k : ZMod L) + 1 := by push_cast; ring
    rw [hs]
    exact (hadj0 (k : ZMod L) _).mpr (Or.inl rfl)
  let Fi (i : ℕ) : (cycleGraph 6).Copy G :=
    (hMR_hex (hvk_R_succ i)).2.2.2.choose
  have hFi_spec : ∀ i : ℕ,
      Fi i 5 = uk i ∧ Fi i 0 = vk i ∧ Fi i 1 = vk (i + 1) :=
    fun i => (hMR_hex (hvk_R_succ i)).2.2.2.choose_spec
  let xi (i : ℕ) : V := Fi i 3
  let yi (i : ℕ) : V := Fi i 4
  have hFi_MR : ∀ i : ℕ,
      Fi i 2 = uk (i + 1) ∧ Rgraph.Adj (uk (i + 1)) (xi i) ∧
      yi i = μ (xi i) ∧ Rgraph.Adj (yi i) (uk i) := by
    intro i
    rcases hFi_spec i with ⟨h5, h0, h1⟩
    obtain ⟨h2, hR23, h4, hR45⟩ := hex_MR_structure (Fi i)
      (by rw [h5, h0]) (by rw [h0, h1]; exact hvk_R_succ i)
    rw [h1] at h2
    rw [h2] at hR23
    rw [h5] at hR45
    exact ⟨h2, hR23, h4, hR45⟩
  have hxi_mu : ∀ i : ℕ, xi i = μ (yi i) := by
    intro i; rw [(hFi_MR i).2.2.1, hmu_inv]
  have hring_vk : ∀ k : ℕ, ringSet (vk k) = B0 := fun k => hring_emb0 (k : ZMod L)
  have hring_uk_ne : ∀ k : ℕ, ringSet (uk k) ≠ B0 := by
    intro k; rw [← hring_vk k]; exact hno_self_ring (vk k)
  have hring_yi_ne : ∀ i : ℕ, ringSet (yi i) ≠ B0 := by
    intro i; rw [hring_eq_of_R (hFi_MR i).2.2.2]; exact hring_uk_ne i
  have hring_xi_ne : ∀ i : ℕ, ringSet (xi i) ≠ B0 := by
    intro i; rw [← hring_eq_of_R (hFi_MR i).2.1]; exact hring_uk_ne (i + 1)
  have hring_mu_uk : ∀ k : ℕ, ringSet (μ (uk k)) = B0 := by
    intro k; dsimp only [uk]; rw [hmu_inv]; exact hring_vk k
  have hring_mu_yi_ne : ∀ i : ℕ, ringSet (μ (yi i)) ≠ B0 := by
    intro i; rw [← hxi_mu i]; exact hring_xi_ne i
  have hring_mu_xi_ne : ∀ i : ℕ, ringSet (μ (xi i)) ≠ B0 := by
    intro i; rw [← (hFi_MR i).2.2.1]; exact hring_yi_ne i
  have hyx_disj : ∀ {i j : ℕ}, i < j → j < L - 1 →
      yi i ≠ yi j ∧ xi i ≠ xi j ∧ yi i ≠ xi j ∧ xi i ≠ yi j := by
    intro i j hij hjL
    have hyi_ne_yj : yi i ≠ yi j := by
      intro heq
      have hR_i : Rgraph.Adj (yi i) (uk i) := (hFi_MR i).2.2.2
      have hR_j : Rgraph.Adj (yi i) (uk j) := by rw [heq]; exact (hFi_MR j).2.2.2
      have huk_ne : uk i ≠ uk j := fun h => by
        have hv := hvk_inj_lt (by omega) (by omega) (hmu_inj h)
        omega
      have hopp := hopp_rings_distinct hR_i hR_j huk_ne
      rw [hring_mu_uk i, hring_mu_uk j] at hopp
      exact hopp rfl
    have hxi_ne_xj : xi i ≠ xi j := fun heq =>
      hyi_ne_yj (by rw [(hFi_MR i).2.2.1, (hFi_MR j).2.2.1, heq])
    have hyi_ne_xj : yi i ≠ xi j := by
      intro heq
      have hR_i : Rgraph.Adj (yi i) (uk i) := (hFi_MR i).2.2.2
      have hR_j : Rgraph.Adj (yi i) (uk (j + 1)) := by rw [heq]; exact (hFi_MR j).2.1.symm
      have huk_ne : uk i ≠ uk (j + 1) := fun h => by
        have hv := hvk_inj_lt (by omega) (by omega) (hmu_inj h)
        omega
      have hopp := hopp_rings_distinct hR_i hR_j huk_ne
      rw [hring_mu_uk i, hring_mu_uk (j + 1)] at hopp
      exact hopp rfl
    have hxi_ne_yj : xi i ≠ yi j := by
      intro heq
      by_cases hconsec : j = i + 1
      · subst hconsec
        let cA := shiftHexCopy (Fi i) 2
        let cB := revHexCopy (shiftHexCopy (Fi (i + 1)) 5)
        rcases hFi_spec i with ⟨_, h0_i, h1_i⟩
        rcases hFi_spec (i + 1) with ⟨h5_ip1, h0_ip1, h1_ip1⟩
        have hcB5 : cB 5 = Fi (i + 1) 0 := by
          have hidx : (-(5 : Fin 6)) + 5 = 0 := by decide
          simp [cB, hidx]
        have hcA5 : cA 5 = Fi i 1 := by
          have hidx : (5 : Fin 6) + 2 = 1 := by decide
          simp [cA, hidx]
        have hcB0 : cB 0 = Fi (i + 1) 5 := by
          simp [cB]
        have hcA0 : cA 0 = Fi i 2 := by
          have hidx : (0 : Fin 6) + 2 = 2 := by decide
          simp [cA, hidx]
        have hcB1 : cB 1 = yi (i + 1) := by
          have hidx : (-(1 : Fin 6)) + 5 = 4 := by decide
          simp [cB, yi, hidx]
        have hcA1 : cA 1 = xi i := by
          have hidx : (1 : Fin 6) + 2 = 3 := by decide
          simp [cA, xi, hidx]
        have hc_eq : cB = cA := unique_copy_of_wedge hdeg hvt hcol hc4 hc8 hcollar cA cB
          (by rw [hcB5, hcA5, h0_ip1, h1_i])
          (by rw [hcB0, hcA0, h5_ip1, (hFi_MR i).1])
          (by rw [hcB1, hcA1, heq])
        have h4_eq : cB 4 = cA 4 :=
          congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) hc_eq) 4
        have hcB4 : cB 4 = Fi (i + 1) 1 := by
          have hidx : (-(4 : Fin 6)) + 5 = 1 := by decide
          simp [cB, hidx]
        have hcA4 : cA 4 = Fi i 0 := by
          have hidx : (4 : Fin 6) + 2 = 0 := by decide
          simp [cA, hidx]
        rw [hcB4, hcA4, h1_ip1, h0_i] at h4_eq
        have h2_zero : (2 : ZMod L) = 0 := by
          have hi := emb0.injective h4_eq
          calc (2 : ZMod L) = ((i + 1 + 1 : ℕ) : ZMod L) - (i : ZMod L) := by push_cast; ring
            _ = 0 := sub_eq_zero.mpr hi
        exact hz_ne2 h2_zero
      · have hR_i : Rgraph.Adj (xi i) (uk (i + 1)) := (hFi_MR i).2.1.symm
        have hR_j : Rgraph.Adj (xi i) (uk j) := by rw [heq]; exact (hFi_MR j).2.2.2
        have huk_ne : uk (i + 1) ≠ uk j := fun h => by
          have hv := hvk_inj_lt (by omega) (by omega) (hmu_inj h)
          omega
        have hopp := hopp_rings_distinct hR_i hR_j huk_ne
        rw [hring_mu_uk (i + 1), hring_mu_uk j] at hopp
        exact hopp rfl
    exact ⟨hyi_ne_yj, hxi_ne_xj, hyi_ne_xj, hxi_ne_yj⟩
  let N := L + 2 * r + 2
  let fanF (p : Fin N) : V :=
    if p.1 < 3 * r then
      if p.1 % 3 = 0 then uk (p.1 / 3)
      else if p.1 % 3 = 1 then yi (p.1 / 3)
      else xi (p.1 / 3)
    else if p.1 = 3 * r then uk r
    else if p.1 < L + 2 * r + 1 then vk (p.1 - 2 * r - 1)
    else vk 0
  have hfan_u_lt : ∀ (p : ℕ) (hp : p < N), p < 3 * r → p % 3 = 0 →
      fanF ⟨p, hp⟩ = uk (p / 3) := by
    intro p hp h1 hm0; dsimp only [fanF]; rw [if_pos h1, if_pos hm0]
  have hfan_y : ∀ (p : ℕ) (hp : p < N), p < 3 * r → p % 3 ≠ 0 → p % 3 = 1 →
      fanF ⟨p, hp⟩ = yi (p / 3) := by
    intro p hp h1 hm0 hm1; dsimp only [fanF]; rw [if_pos h1, if_neg hm0, if_pos hm1]
  have hfan_x : ∀ (p : ℕ) (hp : p < N), p < 3 * r → p % 3 ≠ 0 → p % 3 ≠ 1 →
      fanF ⟨p, hp⟩ = xi (p / 3) := by
    intro p hp h1 hm0 hm1; dsimp only [fanF]; rw [if_pos h1, if_neg hm0, if_neg hm1]
  have hfan_ur : ∀ (p : ℕ) (hp : p < N), ¬ (p < 3 * r) → p = 3 * r →
      fanF ⟨p, hp⟩ = uk r := by
    intro p hp h1 h2; dsimp only [fanF]; rw [if_neg h1, if_pos h2]
  have hfan_vmid : ∀ (p : ℕ) (hp : p < N), ¬ (p < 3 * r) → p ≠ 3 * r → p < L + 2 * r + 1 →
      fanF ⟨p, hp⟩ = vk (p - 2 * r - 1) := by
    intro p hp h1 h2 h3; dsimp only [fanF]; rw [if_neg h1, if_neg h2, if_pos h3]
  have hfan_vlast : ∀ (p : ℕ) (hp : p < N), ¬ (p < 3 * r) → p ≠ 3 * r → ¬ (p < L + 2 * r + 1) →
      fanF ⟨p, hp⟩ = vk 0 := by
    intro p hp h1 h2 h3; dsimp only [fanF]; rw [if_neg h1, if_neg h2, if_neg h3]
  have hfan_inj : Function.Injective fanF := by
    have hclass : ∀ p : Fin N,
        (∃ t < L, fanF p = vk t ∧ (3 * r + 1 ≤ p.1) ∧
          ((p.1 < L + 2 * r + 1 ∧ t = p.1 - 2 * r - 1 ∧ r ≤ t) ∨
           (p.1 = L + 2 * r + 1 ∧ t = 0))) ∨
        (∃ k ≤ r, fanF p = uk k ∧ p.1 = 3 * k) ∨
        (∃ i < r, (fanF p = yi i ∧ p.1 = 3 * i + 1) ∨
                  (fanF p = xi i ∧ p.1 = 3 * i + 2)) := by
      rintro ⟨p, hpN⟩
      dsimp only []
      by_cases h1 : p < 3 * r
      · have hdiv : p / 3 < r := by omega
        by_cases hm0 : p % 3 = 0
        · right; left
          exact ⟨p / 3, by omega, hfan_u_lt p hpN h1 hm0, by omega⟩
        · by_cases hm1 : p % 3 = 1
          · right; right
            exact ⟨p / 3, hdiv, Or.inl ⟨hfan_y p hpN h1 hm0 hm1, by omega⟩⟩
          · right; right
            exact ⟨p / 3, hdiv, Or.inr ⟨hfan_x p hpN h1 hm0 hm1, by omega⟩⟩
      · by_cases h2 : p = 3 * r
        · right; left
          exact ⟨r, le_refl r, hfan_ur p hpN h1 h2, by omega⟩
        · by_cases h3 : p < L + 2 * r + 1
          · left
            exact ⟨p - 2 * r - 1, by omega, hfan_vmid p hpN h1 h2 h3, by omega,
              Or.inl ⟨h3, rfl, by omega⟩⟩
          · left
            exact ⟨0, by omega, hfan_vlast p hpN h1 h2 h3, by omega,
              Or.inr ⟨by omega, rfl⟩⟩
    intro p q hpq
    apply Fin.ext
    rcases hclass p with ⟨tp, htpL, hfp, _, htp_c⟩ | ⟨kp, hkp, hfp, hpp⟩ | ⟨ip, hip, hfp_c⟩ <;>
      rcases hclass q with ⟨tq, htqL, hfq, _, htq_c⟩ | ⟨kq, hkq, hfq, hpq_idx⟩ | ⟨iq, hiq, hfq_c⟩
    · rw [hfp, hfq] at hpq
      have ht_eq : tp = tq := hvk_inj_lt htpL htqL hpq
      rcases htp_c with ⟨_, rfl, hr_tp⟩ | ⟨hpp_last, rfl⟩ <;>
        rcases htq_c with ⟨_, h_tq, hr_tq⟩ | ⟨hpq_last, h_tq⟩ <;> omega
    · exfalso; rw [hfp, hfq] at hpq
      exact hring_uk_ne kq (by rw [← hpq, hring_vk tp])
    · exfalso
      rcases hfq_c with ⟨hfq, _⟩ | ⟨hfq, _⟩ <;> rw [hfp, hfq] at hpq
      · exact hring_yi_ne iq (by rw [← hpq, hring_vk tp])
      · exact hring_xi_ne iq (by rw [← hpq, hring_vk tp])
    · exfalso; rw [hfp, hfq] at hpq
      exact hring_uk_ne kp (by rw [hpq, hring_vk tq])
    · rw [hfp, hfq] at hpq
      have hk_eq : kp = kq := hvk_inj_lt (by omega) (by omega) (hmu_inj hpq)
      omega
    · exfalso
      rcases hfq_c with ⟨hfq, _⟩ | ⟨hfq, _⟩ <;> rw [hfp, hfq] at hpq
      · exact hring_mu_yi_ne iq (by rw [← hpq, hring_mu_uk kp])
      · exact hring_mu_xi_ne iq (by rw [← hpq, hring_mu_uk kp])
    · exfalso
      rcases hfp_c with ⟨hfp, _⟩ | ⟨hfp, _⟩ <;> rw [hfp, hfq] at hpq
      · exact hring_yi_ne ip (by rw [hpq, hring_vk tq])
      · exact hring_xi_ne ip (by rw [hpq, hring_vk tq])
    · exfalso
      rcases hfp_c with ⟨hfp, _⟩ | ⟨hfp, _⟩ <;> rw [hfp, hfq] at hpq
      · exact hring_mu_yi_ne ip (by rw [hpq, hring_mu_uk kq])
      · exact hring_mu_xi_ne ip (by rw [hpq, hring_mu_uk kq])
    · rcases lt_trichotomy ip iq with hlt_i | rfl | hgt_i
      · exfalso
        obtain ⟨hyy, hxx, hyx, hxy⟩ := hyx_disj hlt_i (by omega)
        rcases hfp_c with ⟨hfp, _⟩ | ⟨hfp, _⟩ <;> rcases hfq_c with ⟨hfq, _⟩ | ⟨hfq, _⟩ <;>
          rw [hfp, hfq] at hpq
        · exact hyy hpq
        · exact hyx hpq
        · exact hxy hpq
        · exact hxx hpq
      · rcases hfp_c with ⟨hfp, hpp⟩ | ⟨hfp, hpp⟩ <;>
          rcases hfq_c with ⟨hfq, hpq_i⟩ | ⟨hfq, hpq_i⟩
        · omega
        · exfalso; rw [hfp, hfq, hxi_mu ip] at hpq
          exact G.ne_of_adj (hmu_adj (yi ip)) hpq
        · exfalso; rw [hfp, hfq, hxi_mu ip] at hpq
          exact G.ne_of_adj (hmu_adj (yi ip)) hpq.symm
        · omega
      · exfalso
        obtain ⟨hyy, hxx, hyx, hxy⟩ := hyx_disj hgt_i (by omega)
        rcases hfp_c with ⟨hfp, _⟩ | ⟨hfp, _⟩ <;> rcases hfq_c with ⟨hfq, _⟩ | ⟨hfq, _⟩ <;>
          rw [hfp, hfq] at hpq
        · exact hyy hpq.symm
        · exact hxy hpq.symm
        · exact hyx hpq.symm
        · exact hxx hpq.symm
  refine cycle_of_fin_func (by omega) fanF hfan_inj ?_ ?_
  · intro p hp
    have hpN : p < N := by omega
    by_cases h1 : p < 3 * r
    · let i := p / 3
      by_cases hm0 : p % 3 = 0
      · rw [hfan_u_lt p hpN h1 hm0,
            hfan_y (p + 1) hp (by omega) (by omega) (by omega)]
        have hdiv : (p + 1) / 3 = i := by omega
        rw [hdiv]
        exact (hR_le (hFi_MR i).2.2.2).symm
      · by_cases hm1 : p % 3 = 1
        · rw [hfan_y p hpN h1 hm0 hm1,
              hfan_x (p + 1) hp (by omega) (by omega) (by omega)]
          have hdiv : (p + 1) / 3 = i := by omega
          rw [hdiv, hxi_mu i]
          exact hmu_adj (yi i)
        · rw [hfan_x p hpN h1 hm0 hm1]
          by_cases hp1_lt : p + 1 < 3 * r
          · rw [hfan_u_lt (p + 1) hp hp1_lt (by omega)]
            have hdiv : (p + 1) / 3 = i + 1 := by omega
            rw [hdiv]
            exact (hR_le (hFi_MR i).2.1).symm
          · rw [hfan_ur (p + 1) hp hp1_lt (by omega)]
            have hi_r : r = i + 1 := by omega
            rw [hi_r]
            exact (hR_le (hFi_MR i).2.1).symm
    · by_cases h2 : p = 3 * r
      · rw [hfan_ur p hpN h1 h2,
            hfan_vmid (p + 1) hp (by omega) (by omega) (by omega)]
        have hsub : p + 1 - 2 * r - 1 = r := by omega
        rw [hsub]
        exact (hmu_adj (vk r)).symm
      · rw [hfan_vmid p hpN h1 h2 (by omega)]
        by_cases hp1_lt : p + 1 < L + 2 * r + 1
        · rw [hfan_vmid (p + 1) hp (by omega) (by omega) hp1_lt]
          have hsub : p + 1 - 2 * r - 1 = (p - 2 * r - 1) + 1 := by omega
          rw [hsub]
          exact hR_le (hvk_R_succ _)
        · rw [hfan_vlast (p + 1) hp (by omega) (by omega) hp1_lt]
          have hp_end : p - 2 * r - 1 = L - 1 := by omega
          rw [hp_end]
          have hvL : vk ((L - 1) + 1) = vk 0 := by
            dsimp only [vk]
            have h1' : (L - 1) + 1 = L := by omega
            rw [h1', ZMod.natCast_self, Nat.cast_zero]
          rw [← hvL]
          exact hR_le (hvk_R_succ (L - 1))
  · rw [hfan_vlast (N - 1) (by dsimp [N]; omega) (by dsimp [N]; omega)
          (by dsimp [N]; omega) (by dsimp [N]; omega),
        hfan_u_lt 0 (by dsimp [N]; omega) (by omega) (by omega)]
    exact hmu_adj (vk 0)

/-- **Theorem 4.1 (`h = 2` Case)**: Under `∀ v, ¬ AllWedgesHex G v ∧ ¬ UniqueWedgeHex G v`,
`G` contains a `2^k`-cycle for some `k ≥ 2`. -/
private lemma pow2_of_mixedWedgesHex {V : Type} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    {col : V → Bool} (hcol : ∀ ⦃a b : V⦄, G.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc6 : cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → i = j))
    (hmix : ∀ v : V, ¬ AllWedgesHex G v ∧ ¬ UniqueWedgeHex G v) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  classical
  -- 1. Extract canonical matching μ and 2-regular subgraph Rgraph:
  have hloc := fun u => local_mixed_neighbors hdeg hmix u
  let μ : V → V := fun u => (hloc u).choose
  let r1Of : V → V := fun u => (hloc u).choose_spec.choose
  let r2Of : V → V := fun u => (hloc u).choose_spec.choose_spec.choose
  have hloc_spec : ∀ u : V,
      μ u ≠ r1Of u ∧ μ u ≠ r2Of u ∧ r1Of u ≠ r2Of u ∧
      G.neighborFinset u = {μ u, r1Of u, r2Of u} ∧
      IsMEdge G u (μ u) ∧ ¬ IsMEdge G u (r1Of u) ∧ ¬ IsMEdge G u (r2Of u) ∧
      HexWedge G (r1Of u) u (μ u) ∧ HexWedge G (r2Of u) u (μ u) ∧
      ¬ HexWedge G (r1Of u) u (r2Of u) :=
    fun u => (hloc u).choose_spec.choose_spec.choose_spec
  have hM_iff : ∀ u z : V, IsMEdge G u z ↔ z = μ u := by
    intro u z
    rcases hloc_spec u with ⟨_, _, _, hnb, hMu, hn1, hn2, _, _, _⟩
    constructor
    · intro hMz
      have hz_mem : z ∈ ({μ u, r1Of u, r2Of u} : Finset V) :=
        hnb ▸ (G.mem_neighborFinset u z).mpr hMz.1
      rcases Finset.mem_insert.mp hz_mem with rfl | hz2
      · rfl
      · rcases Finset.mem_insert.mp hz2 with rfl | hz3
        · exact absurd hMz hn1
        · rw [Finset.mem_singleton.mp hz3] at hMz
          exact absurd hMz hn2
    · rintro rfl; exact hMu
  have hmu_adj : ∀ u : V, G.Adj u (μ u) := fun u => (hloc_spec u).2.2.2.2.1.1
  have hmu_inv : ∀ u : V, μ (μ u) = u := by
    intro u
    exact ((hM_iff (μ u) u).mp
      (isMEdge_symm hdeg hvt hcol hc4 hc8 hcollar (hloc_spec u).2.2.2.2.1)).symm
  have hmu_inj : Function.Injective μ := Function.LeftInverse.injective hmu_inv
  have hmu_map : ∀ (g : G ≃g G) (u : V), g (μ u) = μ (g u) := by
    intro g u
    exact (hM_iff (g u) (g (μ u))).mp (isMEdge_map g (hloc_spec u).2.2.2.2.1)
  let Rgraph : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ IsMEdge G u v
      symm := ⟨fun _ _ h =>
        ⟨h.1.symm, fun hm => h.2 (isMEdge_symm hdeg hvt hcol hc4 hc8 hcollar hm)⟩⟩
      loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  have hR_le : ∀ {u v : V}, Rgraph.Adj u v → G.Adj u v := fun h => h.1
  have hR_ne_mu : ∀ {u v : V}, Rgraph.Adj u v → v ≠ μ u := by
    intro u v h heq
    exact h.2 ((hM_iff u v).mpr heq)
  have hG_split : ∀ {u v : V}, G.Adj u v → v = μ u ∨ Rgraph.Adj u v := by
    intro u v huv
    by_cases hm : IsMEdge G u v
    · exact Or.inl ((hM_iff u v).mp hm)
    · exact Or.inr ⟨huv, hm⟩
  have hR_map : ∀ (g : G ≃g G) {u v : V}, Rgraph.Adj (g u) (g v) ↔ Rgraph.Adj u v := by
    intro g u v
    refine ⟨fun h => ⟨(g.map_rel_iff).mp h.1, fun hm => h.2 (isMEdge_map g hm)⟩,
      fun h => ⟨(g.map_rel_iff).mpr h.1, fun hm => h.2 ?_⟩⟩
    simpa using isMEdge_map g.symm hm
  have hR_2reg : ∀ u : V, ∃ r1 r2 : V, r1 ≠ r2 ∧ Rgraph.neighborFinset u = {r1, r2} := by
    intro u
    rcases hloc_spec u with ⟨hm1, hm2, hr12, hnb, hMu, hn1, hn2, _, _, _⟩
    refine ⟨r1Of u, r2Of u, hr12, ?_⟩
    ext z
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨huz, hnMz⟩
      have hz : z ∈ ({μ u, r1Of u, r2Of u} : Finset V) :=
        hnb ▸ (G.mem_neighborFinset u z).mpr huz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · exact absurd hMu hnMz
      · simpa [Finset.mem_insert, Finset.mem_singleton] using hz2
    · rintro (rfl | rfl)
      · exact ⟨(G.mem_neighborFinset u _).mp (hnb ▸ by simp), hn1⟩
      · exact ⟨(G.mem_neighborFinset u _).mp (hnb ▸ by simp), hn2⟩
  have hno_RR_hex : ∀ {u a b : V}, Rgraph.Adj u a → Rgraph.Adj u b → a ≠ b →
      ¬ HexWedge G a u b := by
    intro u a b ha hb hab hw
    rcases hloc_spec u with ⟨_, _, _, hnb, hMu, _, _, _, _, hnot12⟩
    have hmemR : ∀ {z : V}, Rgraph.Adj u z → z = r1Of u ∨ z = r2Of u := by
      intro z hz
      have hzm : z ∈ ({μ u, r1Of u, r2Of u} : Finset V) :=
        hnb ▸ (G.mem_neighborFinset u z).mpr hz.1
      rcases Finset.mem_insert.mp hzm with rfl | hz2
      · exact absurd hMu hz.2
      · simpa [Finset.mem_insert, Finset.mem_singleton] using hz2
    rcases hmemR ha with rfl | rfl <;> rcases hmemR hb with rfl | rfl
    · exact hab rfl
    · exact hnot12 hw
    · exact hnot12 (hexWedge_symm hw)
    · exact hab rfl
  have hMR_hex : ∀ {u r : V}, Rgraph.Adj u r → HexWedge G (μ u) u r := by
    intro u r hr
    rcases hloc_spec u with ⟨_, _, _, hnb, hMu, _, _, hw1, hw2, _⟩
    have hzm : r ∈ ({μ u, r1Of u, r2Of u} : Finset V) :=
      hnb ▸ (G.mem_neighborFinset u r).mpr hr.1
    rcases Finset.mem_insert.mp hzm with rfl | hz2
    · exact absurd hMu hr.2
    · rcases Finset.mem_insert.mp hz2 with rfl | hz3
      · exact hexWedge_symm hw1
      · rw [Finset.mem_singleton.mp hz3]
        exact hexWedge_symm hw2
  -- 2. Every 6-cycle on (μ u, u, r) alternates M - R - M - R - M - R:
  have hex_MR_structure : ∀ (c : (cycleGraph 6).Copy G),
      c 5 = μ (c 0) → Rgraph.Adj (c 0) (c 1) →
      c 2 = μ (c 1) ∧ Rgraph.Adj (c 2) (c 3) ∧ c 4 = μ (c 3) ∧ Rgraph.Adj (c 4) (c 5) := by
    intro c hc5 hc01
    have hc12 : G.Adj (c 1) (c 2) := c.toHom.map_rel' (fin6_cycle_step 1)
    have hc23 : G.Adj (c 2) (c 3) := c.toHom.map_rel' (fin6_cycle_step 2)
    have hc34 : G.Adj (c 3) (c 4) := c.toHom.map_rel' (fin6_cycle_step 3)
    have hc45 : G.Adj (c 4) (c 5) := c.toHom.map_rel' (fin6_cycle_step 4)
    have h2 : c 2 = μ (c 1) := by
      rcases hG_split hc12 with heq | hR12
      · exact heq
      · exfalso
        have hw : HexWedge G (c 0) (c 1) (c 2) :=
          ⟨fun h => absurd (c.injective h) (by decide), hc01.1.symm, hc12,
           shiftHexCopy c 1, rfl, rfl, rfl⟩
        exact hno_RR_hex hc01.symm hR12 (fun h => absurd (c.injective h) (by decide)) hw
    have hR23 : Rgraph.Adj (c 2) (c 3) := by
      rcases hG_split hc23 with heq | hR
      · exfalso
        rw [h2, hmu_inv] at heq
        exact absurd (c.injective heq) (by decide)
      · exact hR
    have h4 : c 4 = μ (c 3) := by
      rcases hG_split hc34 with heq | hR34
      · exact heq
      · exfalso
        have hw : HexWedge G (c 2) (c 3) (c 4) :=
          ⟨fun h => absurd (c.injective h) (by decide), hc23.symm, hc34,
           shiftHexCopy c 3, rfl, rfl, rfl⟩
        exact hno_RR_hex hR23.symm hR34 (fun h => absurd (c.injective h) (by decide)) hw
    have hR45 : Rgraph.Adj (c 4) (c 5) := by
      rcases hG_split hc45 with heq | hR
      · exfalso
        rw [h4, hmu_inv] at heq
        exact absurd (c.injective heq) (by decide)
      · exact hR
    exact ⟨h2, hR23, h4, hR45⟩
  -- 3. Parametrize R-cycles uniformly with common length L via vertex-transitivity:
  obtain ⟨c_init⟩ := hc6
  let v_base : V := c_init 0
  obtain ⟨L, hL3, hRcyc_base⟩ := rCycle_of_two_reg Rgraph hR_2reg v_base
  have : NeZero L := ⟨by omega⟩
  rcases hRcyc_base with ⟨emb_base, hemb_base0, hadj_base⟩
  let gTo : ∀ v : V, G ≃g G := fun v => (hvt v_base v).choose
  have hgTo : ∀ v : V, gTo v v_base = v := fun v => (hvt v_base v).choose_spec
  let embOf (v : V) : ZMod L ↪ V := emb_base.trans (gTo v).toEquiv.toEmbedding
  have hembOf0 : ∀ v : V, embOf v 0 = v := by
    intro v
    change gTo v (emb_base 0) = v
    rw [hemb_base0, hgTo v]
  have hadj_embOf : ∀ (v : V) (x : ZMod L) (z : V),
      Rgraph.Adj (embOf v x) z ↔ z = embOf v (x + 1) ∨ z = embOf v (x - 1) := by
    intro v x z
    change Rgraph.Adj (gTo v (emb_base x)) z ↔
      z = gTo v (emb_base (x + 1)) ∨ z = gTo v (emb_base (x - 1))
    have hz : z = gTo v ((gTo v).symm z) := by simp
    conv_lhs => rw [hz, hR_map (gTo v), hadj_base x ((gTo v).symm z)]
    constructor
    · rintro (h | h)
      · left; rw [hz, h]
      · right; rw [hz, h]
    · rintro (rfl | rfl)
      · left; simp
      · right; simp
  let ringSet (v : V) : Finset V := Finset.univ.map (embOf v)
  have hmem_ring_self : ∀ v : V, v ∈ ringSet v := by
    intro v
    have h0 : embOf v 0 ∈ ringSet v := Finset.mem_map_of_mem (embOf v) (Finset.mem_univ 0)
    rwa [hembOf0 v] at h0
  have hring_eq_of_emb : ∀ (emb : ZMod L ↪ V),
      (∀ (x : ZMod L) (z : V), Rgraph.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1)) →
      ∀ (x : ZMod L), ringSet (emb x) = Finset.univ.map emb := by
    intro emb hadj x
    exact (two_reg_cycle_overlap hL3 hL3 (embOf (emb x)) emb
      (hadj_embOf (emb x)) hadj (hembOf0 (emb x))).1
  have hring_eq_of_mem : ∀ {u v : V}, u ∈ ringSet v → ringSet u = ringSet v := by
    intro u v hu
    rcases Finset.mem_map.mp hu with ⟨x, _, rfl⟩
    exact hring_eq_of_emb (embOf v) (hadj_embOf v) x
  have hring_eq_of_R : ∀ {u v : V}, Rgraph.Adj u v → ringSet u = ringSet v := by
    intro u v huv
    apply (hring_eq_of_mem _).symm
    rcases (hadj_embOf u 0 v).mp (by simpa [hembOf0 u] using huv) with rfl | rfl
    · exact Finset.mem_map_of_mem (embOf u) (Finset.mem_univ _)
    · exact Finset.mem_map_of_mem (embOf u) (Finset.mem_univ _)
  have hring_map : ∀ (g : G ≃g G) (u : V),
      ringSet (g u) = (ringSet u).map g.toEquiv.toEmbedding := by
    intro g u
    let emb_gu : ZMod L ↪ V := (embOf u).trans g.toEquiv.toEmbedding
    have hadj_gu : ∀ (x : ZMod L) (z : V),
        Rgraph.Adj (emb_gu x) z ↔ z = emb_gu (x + 1) ∨ z = emb_gu (x - 1) := by
      intro x z
      change Rgraph.Adj (g (embOf u x)) z ↔
        z = g (embOf u (x + 1)) ∨ z = g (embOf u (x - 1))
      have hz : z = g (g.symm z) := by simp
      conv_lhs => rw [hz, hR_map g, hadj_embOf u x (g.symm z)]
      constructor
      · rintro (h | h)
        · left; rw [hz, h]
        · right; rw [hz, h]
      · rintro (rfl | rfl)
        · left; simp
        · right; simp
    have h0_gu : emb_gu 0 = g u := by change g (embOf u 0) = g u; rw [hembOf0 u]
    rw [← h0_gu, hring_eq_of_emb emb_gu hadj_gu 0]
    exact (Finset.map_map _ _ _).symm
  -- 4. Parity of L (Even L), copy of cycleGraph L in G, and reduction to 10 ≤ L:
  have hcol_walk : ∀ n : ℕ,
      col (emb_base (n : ZMod L)) = if n % 2 = 0 then col v_base else !(col v_base) := by
    intro n
    induction n with
    | zero => simp [hemb_base0]
    | succ n ih =>
      have hadj_n : G.Adj (emb_base (n : ZMod L)) (emb_base ((n + 1 : ℕ) : ZMod L)) := by
        have hstep : ((n + 1 : ℕ) : ZMod L) = (n : ZMod L) + 1 := by push_cast; ring
        rw [hstep]
        exact hR_le ((hadj_base (n : ZMod L) _).mpr (Or.inl rfl))
      have hc_flip := col_eq_not_of_adj hcol hadj_n.symm
      rw [hc_flip, ih]
      by_cases hn : n % 2 = 0
      · have hn1 : (n + 1) % 2 ≠ 0 := by omega
        simp [hn, hn1]
      · have hn1 : (n + 1) % 2 = 0 := by omega
        simp [hn, hn1]
  have hEvenL : Even L := by
    have hL_col := hcol_walk L
    rw [ZMod.natCast_self, hemb_base0] at hL_col
    by_cases hmod : L % 2 = 0
    · exact Nat.even_iff.mpr hmod
    · simp [hmod] at hL_col
  have hL4 : 4 ≤ L := by
    rcases hEvenL with ⟨m, hm⟩
    omega
  have hcycL : cycleGraph L ⊑ G := by
    refine cycle_of_fin_func hL3 (fun k : Fin L => emb_base (k.1 : ZMod L)) ?_ ?_ ?_
    · intro a b hab
      apply Fin.ext
      have hv := congrArg ZMod.val (emb_base.injective hab)
      simpa [ZMod.val_natCast, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] using hv
    · intro i hi
      have hstep : ((i + 1 : ℕ) : ZMod L) = (i : ZMod L) + 1 := by push_cast; ring
      rw [hstep]
      exact hR_le ((hadj_base (i : ZMod L) _).mpr (Or.inl rfl))
    · have hlast : ((L - 1 : ℕ) : ZMod L) + 1 = (0 : ZMod L) := by
        have h1 : (L - 1 : ℕ) + 1 = L := by omega
        calc ((L - 1 : ℕ) : ZMod L) + 1 = (((L - 1) + 1 : ℕ) : ZMod L) := by push_cast; ring
          _ = (L : ZMod L) := by rw [h1]
          _ = 0 := ZMod.natCast_self L
      have hadj_c := hR_le ((hadj_base ((L - 1 : ℕ) : ZMod L) _).mpr (Or.inl rfl))
      simpa [hlast] using hadj_c
  -- Early exit if L is already a power of 2:
  by_cases hpowL : ∃ k : ℕ, 2 ≤ k ∧ L = 2 ^ k
  · rcases hpowL with ⟨k, hk2, rfl⟩
    exact ⟨k, hk2, hcycL⟩
  have hL_ne4 : L ≠ 4 := fun h => hc4 (h ▸ hcycL)
  have hL_ne8 : L ≠ 8 := fun h => hc8 (h ▸ hcycL)
  have hL_ne6 : L ≠ 6 := by
    intro h6
    subst h6
    have he01 : Rgraph.Adj (emb_base 0) (emb_base 1) := (hadj_base 0 _).mpr (Or.inl rfl)
    have he12 : Rgraph.Adj (emb_base 1) (emb_base 2) := (hadj_base 1 _).mpr (Or.inl rfl)
    have he23 : Rgraph.Adj (emb_base 2) (emb_base 3) := (hadj_base 2 _).mpr (Or.inl rfl)
    have he34 : Rgraph.Adj (emb_base 3) (emb_base 4) := (hadj_base 3 _).mpr (Or.inl rfl)
    have he45 : Rgraph.Adj (emb_base 4) (emb_base 5) := (hadj_base 4 _).mpr (Or.inl rfl)
    have he50 : Rgraph.Adj (emb_base 5) (emb_base 0) := by
      have h51 : (5 : ZMod 6) + 1 = 0 := by decide
      rw [← h51]
      exact (hadj_base 5 _).mpr (Or.inl rfl)
    let cR := mkHexCopy hcol
      (emb_base 0) (emb_base 1) (emb_base 2) (emb_base 3) (emb_base 4) (emb_base 5)
      (hR_le he01) (hR_le he12) (hR_le he23) (hR_le he34) (hR_le he45) (hR_le he50)
      (fun h => absurd (emb_base.injective h) (by decide))
      (fun h => absurd (emb_base.injective h) (by decide))
      (fun h => absurd (emb_base.injective h) (by decide))
      (fun h => absurd (emb_base.injective h) (by decide))
      (fun h => absurd (emb_base.injective h) (by decide))
      (fun h => absurd (emb_base.injective h) (by decide))
    have hwR : HexWedge G (emb_base 5) (emb_base 0) (emb_base 1) :=
      ⟨fun h => absurd (emb_base.injective h) (by decide),
       (hR_le he50).symm, hR_le he01, cR, rfl, rfl, rfl⟩
    exact hno_RR_hex he50.symm he01 (fun h => absurd (emb_base.injective h) (by decide)) hwR
  have hL10 : 10 ≤ L := by
    rcases hEvenL with ⟨m, hm⟩
    omega
  have hz_ne1 : (1 : ZMod L) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := L) (k := 1) (by omega) (by omega)
  have hz_ne2 : (2 : ZMod L) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := L) (k := 2) (by omega) (by omega)
  have hz_ne4 : (4 : ZMod L) ≠ 0 := by
    simpa using zmod_nat_ne_zero (N := L) (k := 4) (by omega) (by omega)
  -- 5. Step-2 translation automorphism on any R-ring:
  have exists_step2_aut : ∀ (emb : ZMod L ↪ V),
      (∀ (x : ZMod L) (z : V), Rgraph.Adj (emb x) z ↔ z = emb (x + 1) ∨ z = emb (x - 1)) →
      ∃ τ : G ≃g G, ∀ x : ZMod L, τ (emb x) = emb (x + 2) := by
    intro emb hadj_e
    have hmap_adj : ∀ (g : G ≃g G) (x : ZMod L) (z : V),
        Rgraph.Adj ((emb.trans g.toEquiv.toEmbedding) x) z ↔
          z = (emb.trans g.toEquiv.toEmbedding) (x + 1) ∨
          z = (emb.trans g.toEquiv.toEmbedding) (x - 1) := by
      intro g x z
      change Rgraph.Adj (g (emb x)) z ↔ z = g (emb (x + 1)) ∨ z = g (emb (x - 1))
      have hz : z = g (g.symm z) := by simp
      conv_lhs => rw [hz, hR_map g, hadj_e x (g.symm z)]
      constructor
      · rintro (h | h)
        · left; rw [hz, h]
        · right; rw [hz, h]
      · rintro (rfl | rfl)
        · left; simp
        · right; simp
    obtain ⟨g1, hg1⟩ := hvt (emb 0) (emb 1)
    obtain ⟨gm1, hgm1⟩ := hvt (emb 0) (emb (-1))
    obtain ⟨s1, hs1, hwalk1⟩ := two_reg_cycle_affine hL3
      (emb.trans g1.toEquiv.toEmbedding) emb (hmap_adj g1) hadj_e (x0 := 0) (y0 := 1) hg1
    obtain ⟨sm1, hsm1, hwalkm1⟩ := two_reg_cycle_affine hL3
      (emb.trans gm1.toEquiv.toEmbedding) emb (hmap_adj gm1) hadj_e (x0 := 0) (y0 := -1) hgm1
    rcases hs1 with rfl | rfl
    · refine ⟨g1.trans g1, fun x => ?_⟩
      have h_one : ∀ y : ZMod L, g1 (emb y) = emb (y + 1) := by
        intro y
        have h : g1 (emb y) = emb (1 + 1 * (y - 0)) := hwalk1 y
        rw [h]; congr 1; ring
      change g1 (g1 (emb x)) = emb (x + 2)
      rw [h_one x, h_one (x + 1)]
      congr 1; ring
    · rcases hsm1 with rfl | rfl
      · refine ⟨gm1.symm.trans gm1.symm, fun x => ?_⟩
        have h_inv : ∀ y : ZMod L, gm1.symm (emb y) = emb (y + 1) := by
          intro y
          apply gm1.injective
          rw [gm1.apply_symm_apply]
          have h := hwalkm1 (y + 1)
          change gm1 (emb (y + 1)) = _ at h
          rw [h]; congr 1; ring
        change gm1.symm (gm1.symm (emb x)) = emb (x + 2)
        rw [h_inv x, h_inv (x + 1)]
        congr 1; ring
      · refine ⟨gm1.trans g1, fun x => ?_⟩
        have h1 : g1 (emb (-1 + -1 * (x - 0))) = emb (1 + -1 * ((-1 + -1 * (x - 0)) - 0)) :=
          hwalk1 _
        have hm1 : gm1 (emb x) = emb (-1 + -1 * (x - 0)) := hwalkm1 x
        change g1 (gm1 (emb x)) = emb (x + 2)
        rw [hm1, h1]
        congr 1; ring
  -- 6. Exclude self-ring M-edges: ∀ u, ringSet (μ u) ≠ ringSet u:
  have hno_self_ring : ∀ u : V, ringSet (μ u) ≠ ringSet u := by
    intro u0 hself0
    -- By vertex-transitivity, ringSet (μ v_base) = ringSet v_base:
    obtain ⟨g0, hg0⟩ := hvt u0 v_base
    have hself_base : ringSet (μ v_base) = ringSet v_base := by
      calc ringSet (μ v_base) = ringSet (μ (g0 u0)) := by rw [hg0]
        _ = ringSet (g0 (μ u0)) := by rw [hmu_map g0 u0]
        _ = (ringSet (μ u0)).map g0.toEquiv.toEmbedding := hring_map g0 (μ u0)
        _ = (ringSet u0).map g0.toEquiv.toEmbedding := by rw [hself0]
        _ = ringSet (g0 u0) := (hring_map g0 u0).symm
        _ = ringSet v_base := by rw [hg0]
    have hmem_mu0 : μ (emb_base 0) ∈ Finset.univ.map emb_base := by
      have hm := hmem_ring_self (μ v_base)
      rw [hself_base, ← hemb_base0, hring_eq_of_emb emb_base hadj_base 0] at hm
      exact hm
    rcases Finset.mem_map.mp hmem_mu0 with ⟨y0, _, hy0_eq⟩
    obtain ⟨τ, hτ⟩ := exists_step2_aut emb_base hadj_base
    have hmu2 : μ (emb_base 2) = emb_base (y0 + 2) := by
      calc μ (emb_base 2) = μ (τ (emb_base 0)) := by rw [hτ 0, zero_add]
        _ = τ (μ (emb_base 0)) := (hmu_map τ (emb_base 0)).symm
        _ = τ (emb_base y0) := by rw [← hy0_eq]
        _ = emb_base (y0 + 2) := hτ y0
    have hy0_ne1 : y0 ≠ 1 := by
      intro h1; subst h1
      exact hR_ne_mu (by simpa using (hadj_base 0 _).mpr (Or.inl rfl)) hy0_eq
    have hy0_nem1 : y0 ≠ -1 := by
      intro hm1; subst hm1
      exact hR_ne_mu (by simpa using (hadj_base 0 _).mpr (Or.inr rfl)) hy0_eq
    have he12 : Rgraph.Adj (emb_base 1) (emb_base 2) :=
      by simpa [one_add_one_eq_two] using (hadj_base 1 _).mpr (Or.inl rfl)
    have he01 : Rgraph.Adj (emb_base 0) (emb_base 1) :=
      by simpa using (hadj_base 0 _).mpr (Or.inl rfl)
    have hey_step1 : Rgraph.Adj (emb_base (y0 + 2)) (emb_base (y0 + 1)) := by
      have h := (hadj_base (y0 + 2) _).mpr (Or.inr rfl)
      convert h using 2; ring
    have hey_step0 : Rgraph.Adj (emb_base (y0 + 1)) (emb_base y0) := by
      have h := (hadj_base (y0 + 1) _).mpr (Or.inr rfl)
      convert h using 2; ring
    let c_bad := mkHexCopy hcol
      (emb_base 1) (emb_base 2) (emb_base (y0 + 2)) (emb_base (y0 + 1)) (emb_base y0) (emb_base 0)
      (hR_le he12)
      (by rw [← hmu2]; exact hmu_adj _)
      (hR_le hey_step1)
      (hR_le hey_step0)
      (by rw [hy0_eq]; exact (hmu_adj _).symm)
      (hR_le he01)
      (fun h => hy0_nem1 (by have hi := emb_base.injective h; linear_combination -hi))
      (fun h => hy0_ne1 (emb_base.injective h).symm)
      (fun h => hz_ne2 (by have hi := emb_base.injective h; linear_combination hi))
      (fun h => hy0_ne1 (by have hi := emb_base.injective h; linear_combination -hi))
      (fun h => hz_ne2 (emb_base.injective h))
      (fun h => hy0_nem1 (by have hi := emb_base.injective h; linear_combination hi))
    have hw_bad : HexWedge G (emb_base 0) (emb_base 1) (emb_base 2) :=
      ⟨fun h => hz_ne2 (emb_base.injective h).symm,
       (hR_le he01).symm, hR_le he12, c_bad, rfl, rfl, rfl⟩
    exact hno_RR_hex he01.symm he12 (fun h => hz_ne2 (emb_base.injective h).symm) hw_bad
  -- Consequence: disjoint rings have disjoint elements:
  have hdisj_of_ring_ne : ∀ {u v z : V},
      ringSet u ≠ ringSet v → z ∈ ringSet u → z ∈ ringSet v → False := by
    intro u v z hne hzu hzv
    exact hne ((hring_eq_of_mem hzu).symm.trans (hring_eq_of_mem hzv))
  -- Along any R-edge u ~ v, ringSet u, ringSet (μ u), ringSet (μ v) are 3 pairwise distinct rings:
  have hthree_rings_of_R : ∀ {u v : V}, Rgraph.Adj u v →
      ringSet u ≠ ringSet (μ u) ∧ ringSet u ≠ ringSet (μ v) ∧ ringSet (μ u) ≠ ringSet (μ v) := by
    intro u v huv
    have hru_rv : ringSet u = ringSet v := hring_eq_of_R huv
    refine ⟨(hno_self_ring u).symm, ?_, ?_⟩
    · rw [hru_rv]; exact (hno_self_ring v).symm
    · obtain ⟨_, _, _, c, hc5, hc0, hc1⟩ := hMR_hex huv
      have hc_alt := hex_MR_structure c (by rw [hc5, hc0]) (by rw [hc0, hc1]; exact huv)
      rcases hc_alt with ⟨hc2, hR23, hc4, hR45⟩
      have hr_c2 : ringSet (c 2) = ringSet (μ v) := by rw [hc2, hc1]
      have hr_c3 : ringSet (c 3) = ringSet (μ v) := (hring_eq_of_R hR23).symm.trans hr_c2
      have hr_c4 : ringSet (c 4) = ringSet (μ u) := by
        rw [← hc5]; exact hring_eq_of_R hR45
      rw [hc4] at hr_c4
      intro heq_uv
      apply hno_self_ring (c 3)
      rw [hr_c4, hr_c3, heq_uv]
  -- 7. Exclude Rings.card ≤ 3 (so 4 ≤ Rings.card):
  let Rings : Finset (Finset V) := Finset.univ.image ringSet
  have hfour_le_Rings : 4 ≤ Rings.card :=
    four_le_rings_of_step2 hL3 hz_ne2 hz_ne4 hvt hcol μ Rgraph
      hmu_adj hmu_inv hmu_inj hmu_map hR_le hR_map hno_RR_hex
      embOf ringSet hembOf0 hadj_embOf hmem_ring_self hring_eq_of_emb
      hring_eq_of_R hring_map exists_step2_aut hthree_rings_of_R v_base
  -- 8. Lemma 9 (Opposite Rings Distinct): for every u and its two R-neighbors a ≠ b,
  -- ringSet (μ a) ≠ ringSet (μ b):
  have hopp_rings_distinct : ∀ {u a b : V},
      Rgraph.Adj u a → Rgraph.Adj u b → a ≠ b → ringSet (μ a) ≠ ringSet (μ b) := by
    intro u0 a0 b0 ha0 hb0 hab0 heq0
    -- By vertex-transitivity, at EVERY vertex u, both R-neighbors have the same ringSet (μ ·):
    have hsame_all : ∀ (u a b : V),
        Rgraph.Adj u a → Rgraph.Adj u b → ringSet (μ a) = ringSet (μ b) := by
      intro u a b ha hb
      by_cases hab : a = b
      · rw [hab]
      obtain ⟨g, hgu⟩ := hvt u u0
      have hga : Rgraph.Adj u0 (g a) := by rw [← hgu]; exact (hR_map g).mpr ha
      have hgb : Rgraph.Adj u0 (g b) := by rw [← hgu]; exact (hR_map g).mpr hb
      have hgab : g a ≠ g b := fun h => hab (g.injective h)
      -- At u0, Rgraph has degree 2, so {g a, g b} = {a0, b0}:
      obtain ⟨r1, r2, hr12, hnb0⟩ := hR_2reg u0
      have hm_0 : ∀ {z : V}, Rgraph.Adj u0 z → z = a0 ∨ z = b0 := by
        intro z hz
        have hmem_z : ∀ {w : V}, Rgraph.Adj u0 w → w = r1 ∨ w = r2 := by
          intro w hw
          have hwm : w ∈ ({r1, r2} : Finset V) := hnb0 ▸ (Rgraph.mem_neighborFinset u0 w).mpr hw
          simpa [Finset.mem_insert, Finset.mem_singleton] using hwm
        rcases hmem_z ha0 with rfl | rfl <;> rcases hmem_z hb0 with rfl | rfl <;>
          rcases hmem_z hz with rfl | rfl <;> tauto
      have heq_g : ringSet (μ (g a)) = ringSet (μ (g b)) := by
        rcases hm_0 hga with h1 | h1 <;> rcases hm_0 hgb with h2 | h2
        · rw [h1, h2]
        · rw [h1, h2, heq0]
        · rw [h1, h2, heq0]
        · rw [h1, h2]
      have hmap_eq : (ringSet (μ a)).map g.toEquiv.toEmbedding =
          (ringSet (μ b)).map g.toEquiv.toEmbedding := by
        rw [← hring_map g (μ a), ← hring_map g (μ b), hmu_map g a, hmu_map g b, heq_g]
      exact Finset.map_injective g.toEquiv.toEmbedding hmap_eq
    let tripleOf (u : V) : Finset (Finset V) :=
      {ringSet u, ringSet (μ u), ringSet (μ (r1Of u))}
    have hr1_R : ∀ u : V, Rgraph.Adj u (r1Of u) := by
      intro u
      rcases hloc_spec u with ⟨_, _, _, hnb, _, hn1, _, _, _, _⟩
      exact ⟨(G.mem_neighborFinset u _).mp (hnb ▸ by simp), hn1⟩
    have htriple_of_R : ∀ {u r : V}, Rgraph.Adj u r →
        tripleOf u = {ringSet u, ringSet (μ u), ringSet (μ r)} := by
      intro u r hur
      dsimp only [tripleOf]
      rw [hsame_all u (r1Of u) r (hr1_R u) hur]
    have htriple_adj : ∀ {u w : V}, G.Adj u w → tripleOf u = tripleOf w := by
      intro u w huw
      rcases hG_split huw with rfl | hR_uw
      · -- w = μ u: use hexagon on (μ u, u, r1Of u)
        obtain ⟨_, _, _, c, hc5, hc0, hc1⟩ := hMR_hex (hr1_R u)
        obtain ⟨hc2, hR23, hc4, hR45⟩ :=
          hex_MR_structure c (by rw [hc5, hc0]) (by rw [hc0, hc1]; exact hr1_R u)
        -- c 4 is an R-neighbor of c 5 = μ u, and μ (c 4) = c 3 has ringSet = ringSet (c 2) = ringSet (μ (r1Of u))!
        have hR_mu_c4 : Rgraph.Adj (μ u) (c 4) := by rw [← hc5]; exact hR45.symm
        have hmu_c4 : ringSet (μ (c 4)) = ringSet (μ (r1Of u)) := by
          rw [hc4, hmu_inv, ← hring_eq_of_R hR23, hc2, hc1]
        rw [htriple_of_R hR_mu_c4, hmu_c4, hmu_inv]
        dsimp only [tripleOf]
        ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      · -- Rgraph.Adj u w:
        rw [htriple_of_R hR_uw, htriple_of_R hR_uw.symm, hring_eq_of_R hR_uw]
        ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    have hwalk_const : ∀ (x y : V), G.Walk x y → tripleOf x = tripleOf y := by
      intro x y p
      induction p with
      | nil => rfl
      | cons hadj _ ih => exact (htriple_adj hadj).trans ih
    have htriple_const : ∀ v : V, tripleOf v = tripleOf u0 := by
      intro v
      obtain ⟨p⟩ := hconn.preconnected v u0
      exact hwalk_const v u0 p
    have hRings_sub : Rings ⊆ tripleOf u0 := by
      intro X hX
      rcases Finset.mem_image.mp hX with ⟨v, _, rfl⟩
      rw [← htriple_const v]
      dsimp only [tripleOf]
      simp
    have hcard_le3 : (tripleOf u0).card ≤ 3 := by
      dsimp only [tripleOf]
      exact le_trans (Finset.card_insert_le _ _)
        (Nat.add_le_add_right (le_trans (Finset.card_insert_le _ _) (by simp)) 1)
    have hcard_Rings_le3 : Rings.card ≤ 3 :=
      le_trans (Finset.card_le_card hRings_sub) hcard_le3
    omega
  -- 9. Hit a power of 2 in {L + 4, L + 6, ..., 3 * L} via Lemma 10 (fan_cycle_of_opp_distinct):
  have hEven_m : Even (L + 4) := by
    rcases hEvenL with ⟨m, rfl⟩
    exact ⟨m + 2, by omega⟩
  obtain ⟨k, hk3, hm_le, hle_M, hEven_diff⟩ :=
    exists_pow2_in_even_interval hEven_m (by omega) (M := 3 * L) (by omega)
  rcases hEven_diff with ⟨d, hd_eq⟩
  let r := d + 1
  have hr1 : 1 ≤ r := by omega
  have hlen_eq : L + 2 * r + 2 = 2 ^ k := by omega
  have hrL : r ≤ L - 1 := by omega
  have hfan : cycleGraph (L + 2 * r + 2) ⊑ G :=
    fan_cycle_of_opp_distinct hdeg hvt hcol hc4 hc8 hcollar hL10 hz_ne2
      μ Rgraph ringSet hmu_adj hmu_inv hmu_inj hR_le hMR_hex hex_MR_structure
      hring_eq_of_R hno_self_ring hopp_rings_distinct
      (embOf v_base) (hadj_embOf v_base) (hring_eq_of_emb (embOf v_base) (hadj_embOf v_base))
      hr1 hrL
  exact ⟨k, by omega, hlen_eq ▸ hfan⟩

end MixedRingFactorH2

end Erdos64R4H1Proof

/-- **Main Theorem**: Complete unconditional resolution of `Erdos64.erdos_64.R4.H2.R1.H1.R1.H1`. -/
theorem OMA.solution : OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1.H1 := by
  intro V G _ _ hconn _ hdeg hvt hbip hodd hc4 hc6 hc8 hcov6 hcollar _ _ _ _ _
  obtain ⟨c0⟩ := hbip
  have hcol : ∀ ⦃a b : V⦄, G.Adj a b → decide (c0 a = 1) ≠ decide (c0 b = 1) :=
    fun _ _ hab => Erdos64R4H1Proof.fin2_bool_ne _ _ (c0.valid hab)
  have ⟨c_init⟩ := hc6
  let v0 : V := c_init 0
  by_cases h3 : Erdos64R4H1Proof.AllWedgesHex G v0
  · exact ⟨4, by decide, Erdos64R4H1Proof.c16_of_allWedgesHex
      hdeg hvt hcol hc4 hc6 hc8 hcollar
      (Erdos64R4H1Proof.allWedgesHex_vt hvt h3)⟩
  · by_cases h1 : Erdos64R4H1Proof.UniqueWedgeHex G v0
    · exact Erdos64R4H1Proof.pow2_of_uniqueWedgeHex
        hdeg hvt hcol hodd hc4 hc6 hc8 hcov6 hcollar
        (Erdos64R4H1Proof.uniqueWedgeHex_vt hvt h1)
    · refine Erdos64R4H1Proof.pow2_of_mixedWedgesHex
        hconn hdeg hvt hcol hc4 hc6 hc8 hcollar ?_
      intro v
      exact ⟨fun hv3 => h3 (Erdos64R4H1Proof.allWedgesHex_vt hvt hv3 v0),
             fun hv1 => h1 (Erdos64R4H1Proof.uniqueWedgeHex_vt hvt hv1 v0)⟩



