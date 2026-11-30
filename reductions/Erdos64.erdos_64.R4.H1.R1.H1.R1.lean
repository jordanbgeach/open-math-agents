import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Krausz Triangle Decomposition, Unconditional Line-Graph Elimination, and Robertson Cage Bounds

This reduction advances `Erdos64.erdos_64.R4.H1.R1.H1`, the connected `4`-regular `C_4`-free
contraction branch of Erdős Problem #64 (`|W| ≥ 13`), by proving four genuinely new
structural theorems in Lean 4 and splitting the remaining obligation into two clean,
strictly stronger regimes (`H1` and `H2`):

1. **Unconditional `C_8` Reduction & Krausz Triangle Decomposition**:
   First, if `cycleGraph 8 ⊑ H`, `k = 3` (`2 ^ 3 = 8`) resolves the conjecture immediately;
   thus `¬ cycleGraph 8 ⊑ H` holds henceforth. In any `4`-regular `C_4`-free graph `H`, every
   edge lies in at most one triangle, and at every vertex `v` the induced neighborhood
   `H[N(v)]` has maximum degree at most `1`. Consequently, the non-triangle incident edge
   count at every vertex `v` belongs to `{0, 2, 4}`, and second-neighborhood expansion gives
   `13 + nonTriDeg(v) ≤ |W|` (`15 ≤ |W|` at any vertex with `nonTriDeg ≥ 2`, and `17 ≤ |W|`
   at any triangle-free vertex).

2. **Unconditional Elimination of Krausz `4`-Regular Line Graphs (`∀ v, nonTriDeg(v) = 0`)**:
   Whenever every edge of `H` lies in a triangle, every edge belongs to a unique `3`-clique
   and every vertex belongs to exactly two `3`-cliques. The intersection graph on the Finset
   `Tset` of `3`-cliques is triangle-free and `C_4`-free (girth `m ≥ 5`). Taking a
   minimum-length cycle of `m ≥ 5` triangles (`m := Nat.find ...`) guarantees zero chords,
   so non-consecutive triangles are vertex-disjoint. Selecting `k := Nat.log 2 (2*m - 1)`
   (`k ≥ 3`, `m ≤ 2^k ≤ 2*m - 1`) and detouring through the private third vertex on the first
   `2^k - m` triangles produces an embedded `2^k`-cycle in `H` unconditionally.

3. **Robertson `(4, 5)`-Cage Lower Bound `19 ≤ |W|` (`|W| ≠ 17, 18`)**:
   In the triangle-free `{C_3, C_4, C_8}`-free `4`-regular branch (`H2`), `2`-ball expansion
   gives `17 ≤ |W|`. At `|W| = 17`, the four `3`-vertex branches of `N_2(r₀)` induce three
   derangements in `Equiv.Perm (Fin 3)` avoiding common-image `C_4`s and `3`-partite triangles,
   which is impossible by finite verification on `Equiv.Perm (Fin 3)`. At `|W| = 18`, the
   unique distance-`3` vertex `w` hits one vertex in each branch of `N_2(r₀)`, leaving an
   `8`-vertex subset `S ⊆ N_2(r₀)` on which `H[S]` is `2`-regular and `{C_3, C_4}`-free,
   forcing `H[S] ≅ C_8` and contradicting `¬ cycleGraph 8 ⊑ H`. Thus `19 ≤ |W|`.

4. **High-Girth `4`-Regular Non-Backtracking Moore Bounds**:
   When `H` is `{C_3, C_4, C_5, C_6}`-free (girth `≥ 7`), non-backtracking walks of length
   `≤ 3` inject into `W`, proving `1 + 4 + 12 + 36 = 53 ≤ |W|`. When `¬ cycleGraph 7 ⊑ H`
   also holds (girth `≥ 9`), non-backtracking walks of length `≤ 4` inject into `W`, proving
   `1 + 4 + 12 + 36 + 108 = 161 ≤ |W|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Subproblem H1 (Mixed triangle / non-triangle `4`-regular `{C_4, C_8}`-free branch):
contains both triangles and non-triangle edges, with unique triangle completion per edge,
even non-triangle degree `{0, 2, 4}` at every vertex, and `15 ≤ |W|` (`17 ≤ |W|` if any
vertex has no incident triangle). -/
def H1 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    (∀ v, H.degree v = 4) →
    ¬ cycleGraph 4 ⊑ H →
    ¬ cycleGraph 8 ⊑ H →
    (∃ a b c, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a) →
    (∀ u v, H.Adj u v → ∀ a b, H.Adj u a → H.Adj v a → H.Adj u b → H.Adj v b → a = b) →
    (∃ u v, H.Adj u v ∧ ∀ w, ¬ (H.Adj u w ∧ H.Adj v w)) →
    (∀ v, ((H.neighborFinset v).filter (fun u => ∀ w, ¬ (H.Adj v w ∧ H.Adj u w))).card ∈
      ({0, 2, 4} : Set ℕ)) →
    15 ≤ Fintype.card W →
    ((∃ v, ∀ a b, H.Adj v a → H.Adj v b → ¬ H.Adj a b) → 17 ≤ Fintype.card W) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/-- Subproblem H2 (Triangle-free `4`-regular `{C_3, C_4, C_8}`-free branch, girth `≥ 5`):
satisfies Robertson's `(4, 5)`-cage bound `19 ≤ |W|`, girth-`7` Moore bound `53 ≤ |W|`,
and girth-`9` Moore bound `161 ≤ |W|`. -/
def H2 : Prop :=
  ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
    H.Connected →
    (∀ v, H.degree v = 4) →
    (∀ a b c, H.Adj a b → H.Adj b c → ¬ H.Adj c a) →
    ¬ cycleGraph 4 ⊑ H →
    ¬ cycleGraph 8 ⊑ H →
    19 ≤ Fintype.card W →
    (¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 6 ⊑ H → 53 ≤ Fintype.card W) →
    (¬ cycleGraph 5 ⊑ H → ¬ cycleGraph 6 ⊑ H → ¬ cycleGraph 7 ⊑ H → 161 ≤ Fintype.card W) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

/- ### Section 1: Krausz Triangle Decomposition and 2-Ball Expansion Bounds -/

section KrauszTriangleStructure

private lemma unique_common_nbr {W : Type*} {H : SimpleGraph W}
    (hc4 : ¬ cycleGraph 4 ⊑ H) {x y a b : W} (hxy : x ≠ y)
    (hax : H.Adj a x) (hay : H.Adj a y) (hbx : H.Adj b x) (hby : H.Adj b y) : a = b := by
  by_contra hab
  exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hax hbx.symm hby hay.symm hab hxy)

private lemma edge_unique_tri {W : Type*} {H : SimpleGraph W}
    (hc4 : ¬ cycleGraph 4 ⊑ H) {u v : W} (huv : H.Adj u v)
    {a b : W} (hua : H.Adj u a) (hva : H.Adj v a) (hub : H.Adj u b) (hvb : H.Adj v b) :
    a = b :=
  unique_common_nbr hc4 huv.ne hua.symm hva.symm hub.symm hvb.symm

private lemma card4_tuple {W : Type*} {S : Finset W} (hS : S.card = 4) :
    ∃ u0 u1 u2 u3 : W,
      ([u0, u1, u2, u3] : List W).Nodup ∧ S = {u0, u1, u2, u3} := by
  obtain ⟨u0, S1, hu0, rfl, hS1⟩ := Finset.card_eq_succ.mp hS
  obtain ⟨u1, S2, hu1, rfl, hS2⟩ := Finset.card_eq_succ.mp hS1
  obtain ⟨u2, S3, hu2, rfl, hS3⟩ := Finset.card_eq_succ.mp hS2
  obtain ⟨u3, rfl⟩ := Finset.card_eq_one.mp hS3
  refine ⟨u0, u1, u2, u3, ?_, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu0 hu1 hu2
  simp [hu0, hu1, hu2]

private lemma card3_tuple {W : Type*} {S : Finset W} (hS : S.card = 3) :
    ∃ u0 u1 u2 : W,
      ([u0, u1, u2] : List W).Nodup ∧ S = {u0, u1, u2} := by
  obtain ⟨u0, S1, hu0, rfl, hS1⟩ := Finset.card_eq_succ.mp hS
  obtain ⟨u1, S2, hu1, rfl, hS2⟩ := Finset.card_eq_succ.mp hS1
  obtain ⟨u2, rfl⟩ := Finset.card_eq_one.mp hS2
  refine ⟨u0, u1, u2, ?_, rfl⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu0 hu1
  simp [hu0, hu1]

/-- In a `4`-regular `C_4`-free graph `H`, at every vertex `v`, the count of non-triangle
neighbors belongs to `{0, 2, 4}`, and `13 + nonTriDeg(v) ≤ Fintype.card W`. -/
private lemma non_tri_deg_and_ball_bound {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x = 4)
    (hc4 : ¬ cycleGraph 4 ⊑ H)
    (v : W) :
    let nonTri := (H.neighborFinset v).filter (fun u => ∀ w, ¬ (H.Adj v w ∧ H.Adj u w))
    nonTri.card ∈ ({0, 2, 4} : Set ℕ) ∧ 13 + nonTri.card ≤ Fintype.card W := by
  intro nonTri
  let N1 : Finset W := H.neighborFinset v
  have hN1_card : N1.card = 4 := by
    dsimp only [N1]
    rw [card_neighborFinset_eq_degree, hdeg v]
  have hv_not_N1 : v ∉ N1 := by simp [N1]
  let intN : W → Finset W := fun u => N1.filter (fun w => H.Adj u w)
  have hint_le1 : ∀ u ∈ N1, (intN u).card ≤ 1 := by
    intro u hu
    rw [Finset.card_le_one]
    intro a ha b hb
    rcases Finset.mem_filter.mp ha with ⟨haN, hua⟩
    rcases Finset.mem_filter.mp hb with ⟨hbN, hub⟩
    exact edge_unique_tri hc4 ((H.mem_neighborFinset v u).mp hu).symm
      hua ((H.mem_neighborFinset v a).mp haN) hub ((H.mem_neighborFinset v b).mp hbN)
  -- u ∈ nonTri ↔ u ∈ N1 ∧ intN u = ∅
  have hnonTri_iff : ∀ u ∈ N1, u ∈ nonTri ↔ (intN u).card = 0 := by
    intro u hu
    simp only [nonTri, N1, intN, Finset.mem_filter, H.mem_neighborFinset, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    refine ⟨fun h w hvw => fun huw => h.2 w ⟨hvw, huw⟩,
      fun h => ⟨(H.mem_neighborFinset v u).mp hu, fun w ⟨hvw, huw⟩ => h hvw huw⟩⟩
  have hnonTri_sub : nonTri ⊆ N1 := Finset.filter_subset _ _
  have hint_sum_eq : ∑ u ∈ N1, (intN u).card = 4 - nonTri.card := by
    have hsplit : ∑ u ∈ N1, (intN u).card =
        (∑ u ∈ N1 \ nonTri, (intN u).card) + (∑ u ∈ nonTri, (intN u).card) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hnonTri_sub]
    have h0 : ∑ u ∈ nonTri, (intN u).card = 0 :=
      Finset.sum_eq_zero (fun u hu => (hnonTri_iff u (hnonTri_sub hu)).mp hu)
    have h1 : ∑ u ∈ N1 \ nonTri, (intN u).card = (N1 \ nonTri).card := by
      calc ∑ u ∈ N1 \ nonTri, (intN u).card = ∑ _u ∈ N1 \ nonTri, 1 := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rcases Finset.mem_sdiff.mp hu with ⟨huN, hunot⟩
            have hle := hint_le1 u huN
            have hne0 : (intN u).card ≠ 0 := fun h => hunot ((hnonTri_iff u huN).mpr h)
            omega
        _ = (N1 \ nonTri).card := by simp
    have hcs : (N1 \ nonTri).card = 4 - nonTri.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hnonTri_sub, hN1_card]
    omega
  -- Prove Even (∑ u ∈ N1, (intN u).card) by unpacking N1 = {u0, u1, u2, u3}
  have hint_even : Even (∑ u ∈ N1, (intN u).card) := by
    obtain ⟨u0, u1, u2, u3, hnd, hN1_eq⟩ := card4_tuple hN1_card
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
    have hpair_sum : ∑ u ∈ N1, (intN u).card =
        ∑ u ∈ N1, ∑ w ∈ N1, (if H.Adj u w then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [intN]
      rw [Finset.card_filter]
    have expand4 : ∀ f : W → ℕ,
        ∑ x ∈ ({u0, u1, u2, u3} : Finset W), f x = f u0 + f u1 + f u2 + f u3 := by
      intro f
      rw [Finset.sum_insert (by simp [h01, h02, h03]),
        Finset.sum_insert (by simp [h12, h13]),
        Finset.sum_insert (by simp [h23]),
        Finset.sum_singleton]
      ring
    rw [hpair_sum, hN1_eq, expand4]
    simp only [expand4]
    have d0 : (if H.Adj u0 u0 then 1 else 0) = 0 := if_neg (H.loopless.irrefl u0)
    have d1 : (if H.Adj u1 u1 then 1 else 0) = 0 := if_neg (H.loopless.irrefl u1)
    have d2 : (if H.Adj u2 u2 then 1 else 0) = 0 := if_neg (H.loopless.irrefl u2)
    have d3 : (if H.Adj u3 u3 then 1 else 0) = 0 := if_neg (H.loopless.irrefl u3)
    have s01 : (if H.Adj u0 u1 then 1 else 0) = (if H.Adj u1 u0 then 1 else 0) := by
      by_cases h : H.Adj u0 u1 <;> simp [h, H.adj_comm]
    have s02 : (if H.Adj u0 u2 then 1 else 0) = (if H.Adj u2 u0 then 1 else 0) := by
      by_cases h : H.Adj u0 u2 <;> simp [h, H.adj_comm]
    have s03 : (if H.Adj u0 u3 then 1 else 0) = (if H.Adj u3 u0 then 1 else 0) := by
      by_cases h : H.Adj u0 u3 <;> simp [h, H.adj_comm]
    have s12 : (if H.Adj u1 u2 then 1 else 0) = (if H.Adj u2 u1 then 1 else 0) := by
      by_cases h : H.Adj u1 u2 <;> simp [h, H.adj_comm]
    have s13 : (if H.Adj u1 u3 then 1 else 0) = (if H.Adj u3 u1 then 1 else 0) := by
      by_cases h : H.Adj u1 u3 <;> simp [h, H.adj_comm]
    have s23 : (if H.Adj u2 u3 then 1 else 0) = (if H.Adj u3 u2 then 1 else 0) := by
      by_cases h : H.Adj u2 u3 <;> simp [h, H.adj_comm]
    refine ⟨(if H.Adj u0 u1 then 1 else 0) + (if H.Adj u0 u2 then 1 else 0) +
      (if H.Adj u0 u3 then 1 else 0) + (if H.Adj u1 u2 then 1 else 0) +
      (if H.Adj u1 u3 then 1 else 0) + (if H.Adj u2 u3 then 1 else 0), ?_⟩
    omega
  have hnonTri_le4 : nonTri.card ≤ 4 := by
    rw [← hN1_card]; exact Finset.card_le_card hnonTri_sub
  have hmem_024 : nonTri.card ∈ ({0, 2, 4} : Set ℕ) := by
    rw [hint_sum_eq] at hint_even
    rcases hint_even with ⟨m, hm⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  -- Second-neighborhood expansion into N2 := univ \ insert v N1
  let B1 : Finset W := insert v N1
  have hB1_card : B1.card = 5 := by
    dsimp only [B1]
    rw [Finset.card_insert_of_notMem hv_not_N1, hN1_card]
  let N2 : Finset W := Finset.univ \ B1
  have hB1_sub : B1 ⊆ Finset.univ := Finset.subset_univ _
  have hW_card_eq : Fintype.card W = 5 + N2.card := by
    have hc : N2.card = Fintype.card W - B1.card := by
      dsimp only [N2]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hB1_sub, Finset.card_univ]
    have hle : B1.card ≤ Fintype.card W := by
      rw [← Finset.card_univ]; exact Finset.card_le_card hB1_sub
    rw [hB1_card] at hc hle
    omega
  -- Each u ∈ N1 has 3 - (intN u).card neighbors in N2
  have hu_N2_deg : ∀ u ∈ N1, (N2.filter (fun z => H.Adj u z)).card = 3 - (intN u).card := by
    intro u hu
    have hpart : H.neighborFinset u =
        insert v ((intN u) ∪ (N2.filter (fun z => H.Adj u z))) := by
      ext z
      simp only [H.mem_neighborFinset, Finset.mem_insert, Finset.mem_union, intN, N2, B1,
        Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, not_or]
      constructor
      · intro huz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hzN1 : z ∈ N1
          · exact Or.inr (Or.inl ⟨hzN1, huz⟩)
          · exact Or.inr (Or.inr ⟨⟨hzv, hzN1⟩, huz⟩)
      · rintro (hzv | ⟨_, huz⟩ | ⟨_, huz⟩)
        · rw [hzv]; exact ((H.mem_neighborFinset v u).mp hu).symm
        · exact huz
        · exact huz
    have hv_not_rest : v ∉ (intN u) ∪ (N2.filter (fun z => H.Adj u z)) := by
      rw [Finset.mem_union, not_or]
      exact ⟨fun h => hv_not_N1 (Finset.mem_filter.mp h).1,
        fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2
          (Finset.mem_insert_self v N1)⟩
    have hdisj_int_N2 : Disjoint (intN u) (N2.filter (fun z => H.Adj u z)) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have h1 : z ∈ N1 := (Finset.mem_filter.mp hz1).1
      have h2 : z ∉ B1 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hz2).1).2
      exact h2 (Finset.mem_insert_of_mem h1)
    have hc := congrArg Finset.card hpart
    rw [card_neighborFinset_eq_degree, hdeg u, Finset.card_insert_of_notMem hv_not_rest,
      Finset.card_union_of_disjoint hdisj_int_N2] at hc
    have hle := hint_le1 u hu
    omega
  -- Each z ∈ N2 has at most 1 neighbor in N1 (by ¬ C4 between v and z)
  have hz_N1_le1 : ∀ z ∈ N2, (N1.filter (fun u => H.Adj u z)).card ≤ 1 := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨_, hznotB1⟩
    simp only [B1, Finset.mem_insert, not_or] at hznotB1
    rcases hznotB1 with ⟨hzv, _⟩
    rw [Finset.card_le_one]
    intro a ha b hb
    rcases Finset.mem_filter.mp ha with ⟨haN, haz⟩
    rcases Finset.mem_filter.mp hb with ⟨hbN, hbz⟩
    exact unique_common_nbr hc4 (fun h => hzv h.symm)
      ((H.mem_neighborFinset v a).mp haN).symm haz
      ((H.mem_neighborFinset v b).mp hbN).symm hbz
  have hdouble : ∑ u ∈ N1, (N2.filter (fun z => H.Adj u z)).card =
      ∑ z ∈ N2, (N1.filter (fun u => H.Adj u z)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hsum_lhs : ∑ u ∈ N1, (N2.filter (fun z => H.Adj u z)).card = 8 + nonTri.card := by
    rw [Finset.sum_congr rfl hu_N2_deg]
    have hadd : (∑ u ∈ N1, (3 - (intN u).card)) + (∑ u ∈ N1, (intN u).card) =
        ∑ u ∈ N1, 3 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have := hint_le1 u hu; omega
    have h3sum : ∑ _u ∈ N1, 3 = 12 := by rw [Finset.sum_const, hN1_card, smul_eq_mul]
    rw [hint_sum_eq, h3sum] at hadd
    omega
  have hsum_rhs : ∑ z ∈ N2, (N1.filter (fun u => H.Adj u z)).card ≤ N2.card := by
    calc ∑ z ∈ N2, (N1.filter (fun u => H.Adj u z)).card ≤ ∑ _z ∈ N2, 1 :=
          Finset.sum_le_sum hz_N1_le1
      _ = N2.card := by simp
  exact ⟨hmem_024, by omega⟩

end KrauszTriangleStructure

/- ### Section 2: Unconditional Elimination of Krausz 4-Regular Line Graphs -/

section KrauszLineGraphElimination

/-- If `H` is a `4`-regular `C_4`-free graph on `|W| ≥ 13` vertices in which every edge lies in a
triangle, then `H` contains a `2^k`-cycle for some `k ≥ 3`. -/
private lemma krausz_line_graph_pow2_cycle {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj]
    (hdeg : ∀ x, H.degree x = 4)
    (hc4 : ¬ cycleGraph 4 ⊑ H)
    (h13 : 13 ≤ Fintype.card W)
    (hall_tri : ∀ u v, H.Adj u v → ∃ w, H.Adj u w ∧ H.Adj v w) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H := by
  let Tset : Finset (Finset W) :=
    ((Finset.univ : Finset W).powersetCard 3).filter
      (fun Δ => ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → H.Adj x y)
  have hT_card3 : ∀ {Δ : Finset W}, Δ ∈ Tset → Δ.card = 3 := fun h =>
    (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
  have hT_adj : ∀ {Δ : Finset W}, Δ ∈ Tset → ∀ {x y : W}, x ∈ Δ → y ∈ Δ → x ≠ y → H.Adj x y :=
    fun h _ _ hx hy hxy => (Finset.mem_filter.mp h).2 _ hx _ hy hxy
  have hmk_tri : ∀ {u v w : W}, H.Adj u v → H.Adj u w → H.Adj v w →
      ({u, v, w} : Finset W) ∈ Tset := by
    intro u v w huv huw hvw
    have huv_ne := huv.ne
    have huw_ne := huw.ne
    have hvw_ne := hvw.ne
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
        Finset.card_insert_of_notMem (by simp [hvw_ne]), Finset.card_singleton]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;> rw [hx, hy] at hxy ⊢
      · exact absurd rfl hxy
      · exact huv
      · exact huw
      · exact huv.symm
      · exact absurd rfl hxy
      · exact hvw
      · exact huw.symm
      · exact hvw.symm
      · exact absurd rfl hxy
  -- Every edge lies in at most 1 triangle in Tset
  have hedge_uniq_T : ∀ {u v : W}, H.Adj u v → ∀ {Δ₁ Δ₂ : Finset W},
      Δ₁ ∈ Tset → Δ₂ ∈ Tset → u ∈ Δ₁ → v ∈ Δ₁ → u ∈ Δ₂ → v ∈ Δ₂ → Δ₁ = Δ₂ := by
    intro u v huv Δ₁ Δ₂ h1 h2 hu1 hv1 hu2 hv2
    have huv_ne := huv.ne
    have hc1 : ((Δ₁.erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne, hu1⟩),
        Finset.card_erase_of_mem hv1, hT_card3 h1]
    have hc2 : ((Δ₂.erase v).erase u).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv_ne, hu2⟩),
        Finset.card_erase_of_mem hv2, hT_card3 h2]
    obtain ⟨w₁, hw₁_eq⟩ := Finset.card_eq_one.mp hc1
    obtain ⟨w₂, hw₂_eq⟩ := Finset.card_eq_one.mp hc2
    have hw₁_mem : w₁ ∈ (Δ₁.erase v).erase u := by rw [hw₁_eq]; simp
    have hw₂_mem : w₂ ∈ (Δ₂.erase v).erase u := by rw [hw₂_eq]; simp
    rcases Finset.mem_erase.mp hw₁_mem with ⟨hw₁u, hw₁_ev⟩
    rcases Finset.mem_erase.mp hw₁_ev with ⟨hw₁v, hw₁Δ⟩
    rcases Finset.mem_erase.mp hw₂_mem with ⟨hw₂u, hw₂_ev⟩
    rcases Finset.mem_erase.mp hw₂_ev with ⟨hw₂v, hw₂Δ⟩
    have hw_eq : w₁ = w₂ := edge_unique_tri hc4 huv
      (hT_adj h1 hu1 hw₁Δ hw₁u.symm) (hT_adj h1 hv1 hw₁Δ hw₁v.symm)
      (hT_adj h2 hu2 hw₂Δ hw₂u.symm) (hT_adj h2 hv2 hw₂Δ hw₂v.symm)
    have hΔ₁_eq : Δ₁ = {u, v, w₁} := by
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [hu1]
      · by_cases hzv : z = v
        · subst hzv; simp [hv1]
        · have : z ∈ Δ₁ ↔ z ∈ (Δ₁.erase v).erase u := by simp [hzu, hzv]
          rw [this, hw₁_eq]
          simp [hzu, hzv]
    have hΔ₂_eq : Δ₂ = {u, v, w₂} := by
      ext z
      by_cases hzu : z = u
      · subst hzu; simp [hu2]
      · by_cases hzv : z = v
        · subst hzv; simp [hv2]
        · have : z ∈ Δ₂ ↔ z ∈ (Δ₂.erase v).erase u := by simp [hzu, hzv]
          rw [this, hw₂_eq]
          simp [hzu, hzv]
    rw [hΔ₁_eq, hΔ₂_eq, hw_eq]
  -- Distinct triangles intersect in at most 1 vertex
  have htri_inter_le1 : ∀ {Δ₁ Δ₂ : Finset W}, Δ₁ ∈ Tset → Δ₂ ∈ Tset → Δ₁ ≠ Δ₂ →
      (Δ₁ ∩ Δ₂).card ≤ 1 := by
    intro Δ₁ Δ₂ h1 h2 hne
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (Δ₁ ∩ Δ₂).card)
    rcases Finset.mem_inter.mp hu with ⟨hu1, hu2⟩
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    exact hne (hedge_uniq_T (hT_adj h1 hu1 hv1 huv_ne) h1 h2 hu1 hv1 hu2 hv2)
  -- Every vertex v ∈ W belongs to exactly 2 triangles in Tset
  have hvert_two : ∀ v : W, (Tset.filter (fun Δ => v ∈ Δ)).card = 2 := by
    intro v
    have hN_card : (H.neighborFinset v).card = 4 := by
      rw [card_neighborFinset_eq_degree, hdeg v]
    obtain ⟨a, haN⟩ : (H.neighborFinset v).Nonempty := Finset.card_pos.mp (by omega)
    have hva : H.Adj v a := (H.mem_neighborFinset v a).mp haN
    obtain ⟨b, hvb, hab⟩ := hall_tri v a hva
    have hbN : b ∈ H.neighborFinset v := (H.mem_neighborFinset v b).mpr hvb
    have hab_ne : a ≠ b := hab.ne
    let rem : Finset W := (H.neighborFinset v \ {a, b})
    have hsub_ab : ({a, b} : Finset W) ⊆ H.neighborFinset v := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hrem_card : rem.card = 2 := by
      dsimp only [rem]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_ab, hN_card,
        Finset.card_insert_of_notMem (by simp [hab_ne]), Finset.card_singleton]
    obtain ⟨c, hc_rem⟩ : rem.Nonempty := Finset.card_pos.mp (by omega)
    rcases Finset.mem_sdiff.mp hc_rem with ⟨hcN, hc_not_ab⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_not_ab
    rcases hc_not_ab with ⟨hca, hcb⟩
    have hvc : H.Adj v c := (H.mem_neighborFinset v c).mp hcN
    obtain ⟨d, hvd, hcd⟩ := hall_tri v c hvc
    have hdN : d ∈ H.neighborFinset v := (H.mem_neighborFinset v d).mpr hvd
    have hda : d ≠ a := by
      intro h; rw [h] at hcd
      exact hcb (edge_unique_tri hc4 hva hvc hcd.symm hvb hab)
    have hdb : d ≠ b := by
      intro h; rw [h] at hcd
      exact hca (edge_unique_tri hc4 hvb hvc hcd.symm hva hab.symm)
    have hcd_ne : c ≠ d := hcd.ne
    -- H.neighborFinset v = {a, b, c, d}
    have hN_eq : H.neighborFinset v = {a, b, c, d} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      · have hac : a ≠ c := fun h => hca h.symm
        have hbc : b ≠ c := fun h => hcb h.symm
        rw [hN_card, Finset.card_insert_of_notMem (by simp [hab_ne, hac, hda.symm]),
          Finset.card_insert_of_notMem (by simp [hbc, hdb.symm]),
          Finset.card_insert_of_notMem (by simp [hcd_ne]), Finset.card_singleton]
    let Δ₁ : Finset W := {v, a, b}
    let Δ₂ : Finset W := {v, c, d}
    have hΔ₁_T : Δ₁ ∈ Tset := hmk_tri hva hvb hab
    have hΔ₂_T : Δ₂ ∈ Tset := hmk_tri hvc hvd hcd
    have hΔ_ne : Δ₁ ≠ Δ₂ := by
      intro heq
      have ha2 : a ∈ Δ₂ := heq ▸ (by simp [Δ₁])
      simp only [Δ₂, Finset.mem_insert, Finset.mem_singleton] at ha2
      rcases ha2 with rfl | rfl | rfl
      · exact hva.ne rfl
      · exact hca rfl
      · exact hda rfl
    have hfilt_eq : Tset.filter (fun Δ => v ∈ Δ) = {Δ₁, Δ₂} := by
      ext Δ
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hΔT, hvΔ⟩
        have hc2 : (Δ.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem hvΔ, hT_card3 hΔT]
        obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (Δ.erase v).card)
        rcases Finset.mem_erase.mp hx with ⟨hxv, hxΔ⟩
        rcases Finset.mem_erase.mp hy with ⟨hyv, hyΔ⟩
        have hvx : H.Adj v x := hT_adj hΔT hvΔ hxΔ hxv.symm
        have hxN : x ∈ H.neighborFinset v := (H.mem_neighborFinset v x).mpr hvx
        rw [hN_eq] at hxN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxN
        rcases hxN with rfl | rfl | rfl | rfl
        · exact Or.inl (hedge_uniq_T hva hΔT hΔ₁_T hvΔ hxΔ (by simp [Δ₁]) (by simp [Δ₁]))
        · exact Or.inl (hedge_uniq_T hvb hΔT hΔ₁_T hvΔ hxΔ (by simp [Δ₁]) (by simp [Δ₁]))
        · exact Or.inr (hedge_uniq_T hvc hΔT hΔ₂_T hvΔ hxΔ (by simp [Δ₂]) (by simp [Δ₂]))
        · exact Or.inr (hedge_uniq_T hvd hΔT hΔ₂_T hvΔ hxΔ (by simp [Δ₂]) (by simp [Δ₂]))
      · rintro (rfl | rfl)
        · exact ⟨hΔ₁_T, by simp [Δ₁]⟩
        · exact ⟨hΔ₂_T, by simp [Δ₂]⟩
    rw [hfilt_eq, Finset.card_insert_of_notMem (by simp [hΔ_ne]), Finset.card_singleton]
  -- Non-backtracking triangle step: from any Δ ∈ Tset and any prev, there is Δ' ∈ Tset
  -- sharing a vertex with Δ such that Δ' ≠ Δ and Δ' ≠ prev
  let Tadj : Finset W → Finset W → Prop := fun Δ₁ Δ₂ =>
    Δ₁ ∈ Tset ∧ Δ₂ ∈ Tset ∧ Δ₁ ≠ Δ₂ ∧ (Δ₁ ∩ Δ₂).Nonempty
  have htadj_symm : ∀ {Δ₁ Δ₂}, Tadj Δ₁ Δ₂ → Tadj Δ₂ Δ₁ := by
    rintro Δ₁ Δ₂ ⟨h1, h2, hne, x, hx⟩
    exact ⟨h2, h1, hne.symm, x, by rwa [Finset.inter_comm]⟩
  have hexists_next : ∀ Δ ∈ Tset, ∀ prev : Finset W,
      ∃ Δ' : Finset W, Tadj Δ Δ' ∧ Δ' ≠ prev := by
    intro Δ hΔ prev
    obtain ⟨x, y, z, hnd_xyz, hΔ_eq⟩ := card3_tuple (hT_card3 hΔ)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd_xyz
    rcases hnd_xyz with ⟨⟨hxy, _⟩, _⟩
    have hxΔ : x ∈ Δ := by rw [hΔ_eq]; simp
    have hyΔ : y ∈ Δ := by rw [hΔ_eq]; simp
    have hx_er : ((Tset.filter (fun T => x ∈ T)).erase Δ).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hΔ, hxΔ⟩), hvert_two x]
    have hy_er : ((Tset.filter (fun T => y ∈ T)).erase Δ).card = 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hΔ, hyΔ⟩), hvert_two y]
    obtain ⟨Tx, hTx_eq⟩ := Finset.card_eq_one.mp hx_er
    obtain ⟨Ty, hTy_eq⟩ := Finset.card_eq_one.mp hy_er
    have hTx_mem : Tx ∈ (Tset.filter (fun T => x ∈ T)).erase Δ := by rw [hTx_eq]; simp
    have hTy_mem : Ty ∈ (Tset.filter (fun T => y ∈ T)).erase Δ := by rw [hTy_eq]; simp
    rcases Finset.mem_erase.mp hTx_mem with ⟨hTx_neΔ, hTx_f⟩
    rcases Finset.mem_filter.mp hTx_f with ⟨hTxT, hxTx⟩
    rcases Finset.mem_erase.mp hTy_mem with ⟨hTy_neΔ, hTy_f⟩
    rcases Finset.mem_filter.mp hTy_f with ⟨hTyT, hyTy⟩
    have hTx_ne_Ty : Tx ≠ Ty := by
      intro heq
      have hsub : ({x, y} : Finset W) ⊆ Δ ∩ Tx := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hxΔ, hxTx⟩
        · exact Finset.mem_inter.mpr ⟨hyΔ, heq ▸ hyTy⟩
      have hc2 : ({x, y} : Finset W).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [hxy]), Finset.card_singleton]
      have hle1 := htri_inter_le1 hΔ hTxT hTx_neΔ.symm
      have := Finset.card_le_card hsub
      omega
    by_cases hTx_prev : Tx = prev
    · exact ⟨Ty, ⟨hΔ, hTyT, hTy_neΔ.symm, y, Finset.mem_inter.mpr ⟨hyΔ, hyTy⟩⟩,
        fun h => hTx_ne_Ty (hTx_prev.trans h.symm)⟩
    · exact ⟨Tx, ⟨hΔ, hTxT, hTx_neΔ.symm, x, Finset.mem_inter.mpr ⟨hxΔ, hxTx⟩⟩, hTx_prev⟩
  -- Tset is nonempty (since W is nonempty and 4-regular)
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w₀⟩ := hW_ne
  obtain ⟨u₀, hu₀⟩ : (H.neighborFinset w₀).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree, hdeg w₀]; omega)
  have hw₀u₀ : H.Adj w₀ u₀ := (H.mem_neighborFinset w₀ u₀).mp hu₀
  obtain ⟨z₀, hw₀z₀, hu₀z₀⟩ := hall_tri w₀ u₀ hw₀u₀
  let Δ_init : Finset W := {w₀, u₀, z₀}
  have hΔ_init : Δ_init ∈ Tset := hmk_tri hw₀u₀ hw₀z₀ hu₀z₀
  -- Helper: if 3 distinct triangles contain v, contradiction
  have hno_three_tri : ∀ {v : W} {A B C : Finset W},
      A ∈ Tset → B ∈ Tset → C ∈ Tset → v ∈ A → v ∈ B → v ∈ C →
      A ≠ B → B ≠ C → A ≠ C → False := by
    intro v A B C hA hB hC hvA hvB hvC hAB hBC hAC
    have hsub : ({A, B, C} : Finset (Finset W)) ⊆ Tset.filter (fun Δ => v ∈ Δ) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
    have hc3 : ({A, B, C} : Finset (Finset W)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
        Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
    have hle := Finset.card_le_card hsub
    rw [hc3, hvert_two v] at hle
    omega
  -- No 3-cycle in Tadj
  have htadj_no_c3 : ∀ {A B C : Finset W}, Tadj A B → Tadj B C → Tadj C A → False := by
    rintro A B C ⟨hAT, hBT, hAB, v12, hv12⟩ ⟨_, hCT, hBC, v23, hv23⟩ ⟨_, _, hCA, v31, hv31⟩
    rcases Finset.mem_inter.mp hv12 with ⟨hv12A, hv12B⟩
    rcases Finset.mem_inter.mp hv23 with ⟨hv23B, hv23C⟩
    rcases Finset.mem_inter.mp hv31 with ⟨hv31C, hv31A⟩
    have h12_23 : v12 ≠ v23 := fun h =>
      hno_three_tri hAT hBT hCT hv12A hv12B (h ▸ hv23C) hAB hBC hCA.symm
    have h23_31 : v23 ≠ v31 := fun h =>
      hno_three_tri hBT hCT hAT hv23B hv23C (h ▸ hv31A) hBC hCA hAB.symm
    have h31_12 : v31 ≠ v12 := fun h =>
      hno_three_tri hCT hAT hBT hv31C hv31A (h ▸ hv12B) hCA hAB hBC.symm
    have e1 : H.Adj v12 v31 := hT_adj hAT hv12A hv31A h31_12.symm
    have e2 : H.Adj v12 v23 := hT_adj hBT hv12B hv23B h12_23
    have e3 : H.Adj v23 v31 := hT_adj hCT hv23C hv31C h23_31
    let Δ₀ : Finset W := {v12, v23, v31}
    have hΔ₀ : Δ₀ ∈ Tset := hmk_tri e2 e1 e3
    have hΔ₀_eq_A : Δ₀ = A :=
      hedge_uniq_T e1 hΔ₀ hAT (by simp [Δ₀]) (by simp [Δ₀]) hv12A hv31A
    have hv23A : v23 ∈ A := hΔ₀_eq_A ▸ (by simp [Δ₀])
    exact hno_three_tri hAT hBT hCT hv23A hv23B hv23C hAB hBC hCA.symm
  -- No 4-cycle of 4 distinct triangles in Tadj
  have htadj_no_c4 : ∀ {A B C D : Finset W},
      ([A, B, C, D] : List (Finset W)).Nodup →
      Tadj A B → Tadj B C → Tadj C D → Tadj D A → False := by
    rintro A B C D hnd ⟨hAT, hBT, _, v01, hv01⟩ ⟨_, hCT, _, v12, hv12⟩
      ⟨_, hDT, _, v23, hv23⟩ ⟨_, _, _, v30, hv30⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnd
    rcases hnd with ⟨⟨hAB, hAC, hAD⟩, ⟨hBC, hBD⟩, hCD, _⟩
    have hAB' : A ≠ B := hAB
    have hAC' : A ≠ C := hAC
    have hAD' : A ≠ D := hAD
    have hBC' : B ≠ C := hBC
    have hBD' : B ≠ D := hBD
    have hCD' : C ≠ D := hCD
    rcases Finset.mem_inter.mp hv01 with ⟨hv01A, hv01B⟩
    rcases Finset.mem_inter.mp hv12 with ⟨hv12B, hv12C⟩
    rcases Finset.mem_inter.mp hv23 with ⟨hv23C, hv23D⟩
    rcases Finset.mem_inter.mp hv30 with ⟨hv30D, hv30A⟩
    have hn1 : v01 ≠ v12 := fun h =>
      hno_three_tri hAT hBT hCT hv01A hv01B (h ▸ hv12C) hAB' hBC' hAC'
    have hn2 : v12 ≠ v23 := fun h =>
      hno_three_tri hBT hCT hDT hv12B hv12C (h ▸ hv23D) hBC' hCD' hBD'
    have hn3 : v23 ≠ v30 := fun h =>
      hno_three_tri hCT hDT hAT hv23C hv23D (h ▸ hv30A) hCD' hAD'.symm hAC'.symm
    have hn4 : v30 ≠ v01 := fun h =>
      hno_three_tri hDT hAT hBT hv30D hv30A (h ▸ hv01B) hAD'.symm hAB' hBD'.symm
    have hopp1 : v01 ≠ v23 := fun h =>
      hno_three_tri hAT hBT hCT hv01A hv01B (h ▸ hv23C) hAB' hBC' hAC'
    have hopp2 : v12 ≠ v30 := fun h =>
      hno_three_tri hBT hCT hDT hv12B hv12C (h ▸ hv30D) hBC' hCD' hBD'
    exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four
      (hT_adj hBT hv01B hv12B hn1)
      (hT_adj hCT hv12C hv23C hn2)
      (hT_adj hDT hv23D hv30D hn3)
      (hT_adj hAT hv30A hv01A hn4) hopp1 hopp2)
  -- Build greedy NBT sequence of triangles to prove existence of a Tadj-cycle
  let stepPair : (Finset W × Finset W) → (Finset W × Finset W) := fun p =>
    if hp : p.2 ∈ Tset then
      (p.2, Classical.choose (hexists_next p.2 hp p.1))
    else p
  obtain ⟨Δ₁_init, hinit_tadj, _⟩ := hexists_next Δ_init hΔ_init Δ_init
  let seqP : ℕ → Finset W × Finset W := fun n => stepPair^[n] (Δ_init, Δ₁_init)
  have hseqP_inv : ∀ n : ℕ, (seqP n).1 ∈ Tset ∧ (seqP n).2 ∈ Tset ∧
      Tadj (seqP n).1 (seqP n).2 := by
    intro n
    induction n with
    | zero => exact ⟨hΔ_init, hinit_tadj.2.1, hinit_tadj⟩
    | succ n ih =>
      have hsucc : seqP (n + 1) = stepPair (seqP n) := Function.iterate_succ_apply' stepPair n _
      rw [hsucc]
      dsimp only [stepPair]
      rw [dif_pos ih.2.1]
      have hspec := Classical.choose_spec (hexists_next (seqP n).2 ih.2.1 (seqP n).1)
      exact ⟨ih.2.1, hspec.1.2.1, hspec.1⟩
  let seqT : ℕ → Finset W := fun n => (seqP n).1
  have hseqT_mem : ∀ n : ℕ, seqT n ∈ Tset := fun n => (hseqP_inv n).1
  have hseqT_step : ∀ n : ℕ, seqT (n + 1) = (seqP n).2 := by
    intro n
    dsimp only [seqT]
    have hsucc : seqP (n + 1) = stepPair (seqP n) := Function.iterate_succ_apply' stepPair n _
    rw [hsucc]
    dsimp only [stepPair]
    rw [dif_pos (hseqP_inv n).2.1]
  have hseqT_adj : ∀ n : ℕ, Tadj (seqT n) (seqT (n + 1)) := by
    intro n; rw [hseqT_step n]; exact (hseqP_inv n).2.2
  have hseqT_nbt : ∀ n : ℕ, seqT n ≠ seqT (n + 2) := by
    intro n
    rw [hseqT_step (n + 1)]
    have hsucc : seqP (n + 1) = stepPair (seqP n) := Function.iterate_succ_apply' stepPair n _
    rw [hsucc]
    dsimp only [stepPair]
    rw [dif_pos (hseqP_inv n).2.1]
    exact (Classical.choose_spec (hexists_next (seqP n).2 (hseqP_inv n).2.1 (seqP n).1)).2.symm
  -- Pigeonhole on Fin (Tset.card + 1) → Tset gives a repeated triangle seqT i = seqT j
  have hpig : ∃ a b : Fin (Tset.card + 1), a ≠ b ∧ seqT a.val = seqT b.val := by
    have hlt : Fintype.card ↥Tset < Fintype.card (Fin (Tset.card + 1)) := by
      rw [Fintype.card_coe, Fintype.card_fin]; omega
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (Tset.card + 1) => (⟨seqT i.val, hseqT_mem i.val⟩ : ↥Tset)) hlt
    exact ⟨a, b, hab, congrArg Subtype.val heq⟩
  have hex_rep : ∃ j : ℕ, ∃ i : ℕ, i < j ∧ seqT i = seqT j := by
    obtain ⟨a, b, hab, heq⟩ := hpig
    rcases lt_trichotomy a.val b.val with hlt | hval | hgt
    · exact ⟨b.val, a.val, hlt, heq⟩
    · exact absurd (Fin.ext hval) hab
    · exact ⟨a.val, b.val, hgt, heq.symm⟩
  set j₀ : ℕ := Nat.find hex_rep
  obtain ⟨i₀, hi₀_lt, hseq_eq⟩ := Nat.find_spec hex_rep
  change i₀ < j₀ at hi₀_lt
  change seqT i₀ = seqT j₀ at hseq_eq
  have hj₀_min : ∀ x y : ℕ, x < y → y < j₀ → seqT x ≠ seqT y :=
    fun x y hxy hyj heq => Nat.find_min hex_rep hyj ⟨x, hxy, heq⟩
  -- Hence a simple Tadj-cycle exists
  have hex_Tcyc : ∃ m : ℕ, 3 ≤ m ∧ ∃ C : Fin m → Finset W,
      Function.Injective C ∧ (∀ i : Fin m, C i ∈ Tset) ∧
      (∀ i : Fin m, Tadj (C i) (C ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) := by
    set m₀ : ℕ := j₀ - i₀
    have hm₀_ne1 : m₀ ≠ 1 := by
      intro h1
      have hj1 : j₀ = i₀ + 1 := by omega
      exact (hseqT_adj i₀).2.2.1 (hj1 ▸ hseq_eq)
    have hm₀_ne2 : m₀ ≠ 2 := by
      intro h2
      have hj2 : j₀ = i₀ + 2 := by omega
      exact hseqT_nbt i₀ (hj2 ▸ hseq_eq)
    have hm₀_ge3 : 3 ≤ m₀ := by omega
    refine ⟨m₀, hm₀_ge3, fun s => seqT (i₀ + s.val), ?_, fun s => hseqT_mem _, ?_⟩
    · intro s₁ s₂ heq
      have hs1 := s₁.isLt; have hs2 := s₂.isLt
      rcases lt_trichotomy s₁.val s₂.val with hlt | hval | hgt
      · exact absurd heq (hj₀_min (i₀ + s₁.val) (i₀ + s₂.val) (by omega) (by omega))
      · exact Fin.ext hval
      · exact absurd heq.symm (hj₀_min (i₀ + s₂.val) (i₀ + s₁.val) (by omega) (by omega))
    · intro s
      have hs_lt := s.isLt
      by_cases hs : s.val + 1 < m₀
      · dsimp only
        rw [Nat.mod_eq_of_lt hs, show i₀ + (s.val + 1) = (i₀ + s.val) + 1 by omega]
        exact hseqT_adj (i₀ + s.val)
      · have hs_eq : s.val + 1 = m₀ := by omega
        dsimp only
        rw [hs_eq, Nat.mod_self, show i₀ + 0 = i₀ by omega, hseq_eq,
          show i₀ + s.val = j₀ - 1 by omega]
        have := hseqT_adj (j₀ - 1)
        rwa [show j₀ - 1 + 1 = j₀ by omega] at this
  -- Pick the MINIMUM-LENGTH Tadj-cycle m := Nat.find hex_Tcyc
  let m : ℕ := Nat.find hex_Tcyc
  have hm_spec : 3 ≤ m ∧ ∃ C : Fin m → Finset W,
      Function.Injective C ∧ (∀ i : Fin m, C i ∈ Tset) ∧
      (∀ i : Fin m, Tadj (C i) (C ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)) :=
    Nat.find_spec hex_Tcyc
  obtain ⟨hm_ge3, C, hC_inj, hC_T, hC_adj⟩ := hm_spec
  have hm_ne3 : m ≠ 3 := by
    intro hm3
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    have a0 : Tadj (C i0) (C i1) := by
      convert hC_adj i0 using 2; ext; dsimp [i0, i1]; rw [hm3]
    have a1 : Tadj (C i1) (C i2) := by
      convert hC_adj i1 using 2; ext; dsimp [i1, i2]; rw [hm3]
    have a2 : Tadj (C i2) (C i0) := by
      convert hC_adj i2 using 2; ext; dsimp [i2, i0]; rw [hm3]
    exact htadj_no_c3 a0 a1 a2
  have hm_ne4 : m ≠ 4 := by
    intro hm4
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    let i3 : Fin m := ⟨3, by omega⟩
    have hnd4 : ([C i0, C i1, C i2, C i3] : List (Finset W)).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true]
      refine ⟨⟨fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i0, i1] at this; omega,
          fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i0, i2] at this; omega,
          fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i0, i3] at this; omega⟩,
        ⟨fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i1, i2] at this; omega,
          fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i1, i3] at this; omega⟩,
        fun h => by have := congrArg Fin.val (hC_inj h); dsimp [i2, i3] at this; omega⟩
    have a0 : Tadj (C i0) (C i1) := by
      convert hC_adj i0 using 2; ext; dsimp [i0, i1]; rw [hm4]
    have a1 : Tadj (C i1) (C i2) := by
      convert hC_adj i1 using 2; ext; dsimp [i1, i2]; rw [hm4]
    have a2 : Tadj (C i2) (C i3) := by
      convert hC_adj i2 using 2; ext; dsimp [i2, i3]; rw [hm4]
    have a3 : Tadj (C i3) (C i0) := by
      convert hC_adj i3 using 2; ext; dsimp [i3, i0]; rw [hm4]
    exact htadj_no_c4 hnd4 a0 a1 a2 a3
  have hm_ge5 : 5 ≤ m := by omega
  -- Minimality of m guarantees C is CHORDLESS: non-consecutive C i and C j are disjoint!
  have hC_disj : ∀ (i j : Fin m), i.val < j.val → j.val ≠ i.val + 1 →
      ¬ (i.val = 0 ∧ j.val = m - 1) → C i ∩ C j = ∅ := by
    intro i j hij hnot_succ hnot_wrap
    by_contra hne_emp
    have hnonemp : (C i ∩ C j).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne_emp
    have hCi_ne_Cj : C i ≠ C j := fun h => by have := hC_inj h; omega
    have htadj_ij : Tadj (C j) (C i) :=
      htadj_symm ⟨hC_T i, hC_T j, hCi_ne_Cj, hnonemp⟩
    set m' : ℕ := j.val - i.val + 1
    have hm'_ge3 : 3 ≤ m' := by omega
    have hm'_lt : m' < m := by omega
    refine Nat.find_min hex_Tcyc hm'_lt ⟨hm'_ge3,
      fun s : Fin m' => C ⟨i.val + s.val, by omega⟩, ?_, fun s => hC_T _, ?_⟩
    · intro s₁ s₂ heq
      have := congrArg Fin.val (hC_inj heq)
      dsimp only at this
      exact Fin.ext (by omega)
    · intro s
      have hs_lt := s.isLt
      by_cases hs : s.val + 1 < m'
      · dsimp only
        have hstep := hC_adj ⟨i.val + s.val, by omega⟩
        convert hstep using 2
        ext; dsimp
        rw [Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (by omega : i.val + s.val + 1 < m)]
        omega
      · have hs_eq : s.val + 1 = m' := by omega
        dsimp only
        convert htadj_ij using 2
        · ext; dsimp; omega
        · ext; dsimp; rw [hs_eq, Nat.mod_self]; omega
  -- Symmetric chordlessness helper: if C a ∩ C b is nonempty, then a = b, b = a+1, or a = b+1 mod m
  have hC_inter_adj : ∀ (a b : Fin m), (C a ∩ C b).Nonempty →
      a = b ∨ b.val = (a.val + 1) % m ∨ a.val = (b.val + 1) % m := by
    intro a b hne
    rcases lt_trichotomy a.val b.val with hlt | heq | hgt
    · by_cases h1 : b.val = a.val + 1
      · exact Or.inr (Or.inl (by rw [← h1, Nat.mod_eq_of_lt b.isLt]))
      · by_cases hw : a.val = 0 ∧ b.val = m - 1
        · exact Or.inr (Or.inr (by rw [hw.1, hw.2, show m - 1 + 1 = m by omega, Nat.mod_self]))
        · exfalso
          rw [hC_disj a b hlt h1 hw] at hne
          exact Finset.not_nonempty_empty hne
    · exact Or.inl (Fin.ext heq)
    · rw [Finset.inter_comm] at hne
      by_cases h1 : a.val = b.val + 1
      · exact Or.inr (Or.inr (by rw [← h1, Nat.mod_eq_of_lt a.isLt]))
      · by_cases hw : b.val = 0 ∧ a.val = m - 1
        · exact Or.inr (Or.inl (by rw [hw.1, hw.2, show m - 1 + 1 = m by omega, Nat.mod_self]))
        · exfalso
          rw [hC_disj b a hgt h1 hw] at hne
          exact Finset.not_nonempty_empty hne
  -- Define shared vertex vtx i ∈ C i ∩ C ((i + 1) % m) and private 3rd vertex utx i ∈ C i
  let nextIdx : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  let prevIdx : Fin m → Fin m := fun i => ⟨(i.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
  have hnext_prev : ∀ i : Fin m, nextIdx (prevIdx i) = i := by
    intro i
    ext; dsimp only [nextIdx, prevIdx]
    by_cases hi0 : i.val = 0
    · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        show m - 1 + 1 = m by omega, Nat.mod_self]
    · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : i.val - 1 < m),
        show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt]
  have hprev_next : ∀ i : Fin m, prevIdx (nextIdx i) = i := by
    intro i
    ext; dsimp only [nextIdx, prevIdx]
    by_cases hil : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hil, show i.val + 1 + m - 1 = i.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · have hi_eq : i.val = m - 1 := by omega
      rw [hi_eq, show m - 1 + 1 = m by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : m - 1 < m)]
  have hv_ex : ∀ i : Fin m, (C i ∩ C (nextIdx i)).Nonempty := fun i => (hC_adj i).2.2.2
  let vtx : Fin m → W := fun i => Classical.choose (hv_ex i)
  have hvtx_mem : ∀ i : Fin m, vtx i ∈ C i ∧ vtx i ∈ C (nextIdx i) :=
    fun i => Finset.mem_inter.mp (Classical.choose_spec (hv_ex i))
  have hvtx_uniq : ∀ (i : Fin m) {x : W}, x ∈ C i → x ∈ C (nextIdx i) → x = vtx i := by
    intro i x h1 h2
    have hle1 : (C i ∩ C (nextIdx i)).card ≤ 1 :=
      htri_inter_le1 (hC_T i) (hC_T (nextIdx i)) (hC_adj i).2.2.1
    exact Finset.card_le_one.mp hle1 x (Finset.mem_inter.mpr ⟨h1, h2⟩)
      (vtx i) (Classical.choose_spec (hv_ex i))
  -- For each i : Fin m, vtx (prevIdx i) ∈ C i and vtx i ∈ C i, and they are distinct
  have hv_prev_in : ∀ i : Fin m, vtx (prevIdx i) ∈ C i := by
    intro i
    have h := (hvtx_mem (prevIdx i)).2
    rwa [hnext_prev i] at h
  have hv_prev_ne_cur : ∀ i : Fin m, vtx (prevIdx i) ≠ vtx i := by
    intro i heq
    have hA : prevIdx i ≠ i := by
      intro h; have hv := congrArg Fin.val h; dsimp [prevIdx] at hv
      by_cases hi0 : i.val = 0
      · rw [hi0] at hv; simp [Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hv; omega
      · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hB : i ≠ nextIdx i := by
      intro h; have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
      by_cases hil : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hil] at hv; omega
      · have : i.val = m - 1 := by omega
        rw [this, show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega
    have hC_p_n : prevIdx i ≠ nextIdx i := by
      intro h; have hv := congrArg Fin.val h; dsimp [prevIdx, nextIdx] at hv
      by_cases hi0 : i.val = 0
      · rw [hi0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
          Nat.mod_eq_of_lt (by omega : 1 < m)] at hv; omega
      · by_cases hil : i.val + 1 < m
        · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hil] at hv; omega
        · have hi_eq : i.val = m - 1 := by omega
          rw [hi_eq, show m - 1 + m - 1 = (m - 2) + m by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega), show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega
    exact hno_three_tri (hC_T (prevIdx i)) (hC_T i) (hC_T (nextIdx i))
      (heq ▸ (hvtx_mem (prevIdx i)).1) (hvtx_mem i).1 (hvtx_mem i).2
      (fun h => hA (hC_inj h)) (fun h => hB (hC_inj h)) (fun h => hC_p_n (hC_inj h))
  -- Define private third vertex utx i ∈ (C i \ {vtx i, vtx (prevIdx i)})
  have hu_ex : ∀ i : Fin m, (((C i).erase (vtx i)).erase (vtx (prevIdx i))).Nonempty := by
    intro i
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem
        (Finset.mem_erase.mpr ⟨hv_prev_ne_cur i, hv_prev_in i⟩),
      Finset.card_erase_of_mem (hvtx_mem i).1, hT_card3 (hC_T i)]
    omega
  let utx : Fin m → W := fun i => Classical.choose (hu_ex i)
  have hutx_spec : ∀ i : Fin m,
      utx i ∈ C i ∧ utx i ≠ vtx i ∧ utx i ≠ vtx (prevIdx i) := by
    intro i
    have hm_u := Classical.choose_spec (hu_ex i)
    rcases Finset.mem_erase.mp hm_u with ⟨hne_prev, hm_u2⟩
    rcases Finset.mem_erase.mp hm_u2 with ⟨hne_cur, hin_Ci⟩
    exact ⟨hin_Ci, hne_cur, hne_prev⟩
  -- Pairwise distinctness of all 2m vertices {vtx i, utx i}
  have hnext_ne_self : ∀ i : Fin m, nextIdx i ≠ i := by
    intro i h
    have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
    by_cases hil : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hil] at hv; omega
    · have : i.val = m - 1 := by omega
      rw [this, show m - 1 + 1 = m by omega, Nat.mod_self] at hv; omega
  have hnext2_ne_self : ∀ i : Fin m, nextIdx (nextIdx i) ≠ i := by
    intro i h
    have hv := congrArg Fin.val h; dsimp [nextIdx] at hv
    by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv
      by_cases h2 : i.val + 1 + 1 < m
      · rw [Nat.mod_eq_of_lt h2] at hv; omega
      · have hi_eq : i.val = m - 2 := by omega
        rw [hi_eq, show m - 2 + 1 + 1 = m by omega, Nat.mod_self] at hv; omega
    · have hi_eq : i.val = m - 1 := by omega
      rw [hi_eq, show m - 1 + 1 = m by omega, Nat.mod_self, Nat.zero_add,
        Nat.mod_eq_of_lt (by omega : 1 < m)] at hv; omega
  have hvtx_inj : Function.Injective vtx := by
    intro i j heq
    by_contra hij
    -- vtx i ∈ C i, C (nextIdx i), C j, C (nextIdx j)
    by_cases hji1 : j = nextIdx i
    · subst hji1
      exact hno_three_tri (hC_T i) (hC_T (nextIdx i)) (hC_T (nextIdx (nextIdx i)))
        (hvtx_mem i).1 (hvtx_mem i).2 (heq ▸ (hvtx_mem (nextIdx i)).2)
        (fun h => (hnext_ne_self i).symm (hC_inj h))
        (fun h => (hnext_ne_self (nextIdx i)).symm (hC_inj h))
        (fun h => (hnext2_ne_self i).symm (hC_inj h))
    · exact hno_three_tri (hC_T i) (hC_T (nextIdx i)) (hC_T j)
        (hvtx_mem i).1 (hvtx_mem i).2 (heq ▸ (hvtx_mem j).1)
        (fun h => (hnext_ne_self i).symm (hC_inj h))
        (fun h => hji1 (hC_inj h).symm)
        (fun h => hij (hC_inj h))
  have hutx_ne_vtx : ∀ i j : Fin m, utx i ≠ vtx j := by
    intro i j heq
    by_cases hij : i = j
    · subst hij; exact (hutx_spec i).2.1 heq
    · by_cases hij_n : i = nextIdx j
      · have hj_prev : j = prevIdx i := by rw [hij_n, hprev_next]
        subst hj_prev; exact (hutx_spec i).2.2 heq
      · exact hno_three_tri (hC_T j) (hC_T (nextIdx j)) (hC_T i)
          (hvtx_mem j).1 (hvtx_mem j).2 (heq ▸ (hutx_spec i).1)
          (fun h => (hnext_ne_self j).symm (hC_inj h))
          (fun h => hij_n (hC_inj h).symm)
          (fun h => hij (hC_inj h).symm)
  have hutx_inj : Function.Injective utx := by
    intro i j heq
    have hnonemp : (C i ∩ C j).Nonempty :=
      ⟨utx i, Finset.mem_inter.mpr ⟨(hutx_spec i).1, heq ▸ (hutx_spec j).1⟩⟩
    rcases hC_inter_adj i j hnonemp with hij | hj_next | hi_next
    · exact hij
    · have hj_eq : j = nextIdx i := Fin.ext hj_next
      subst hj_eq
      exfalso
      exact (hutx_spec i).2.1
        (hvtx_uniq i (hutx_spec i).1 (heq ▸ (hutx_spec (nextIdx i)).1))
    · have hi_eq : i = nextIdx j := Fin.ext hi_next
      subst hi_eq
      exfalso
      exact (hutx_spec j).2.1
        (hvtx_uniq j (hutx_spec j).1 (heq.symm ▸ (hutx_spec (nextIdx j)).1))
  -- Choose power of 2: k := Nat.log 2 (2 * m - 1), so k ≥ 3 and m ≤ 2^k ≤ 2*m - 1
  set k : ℕ := Nat.log 2 (2 * m - 1)
  have hk_ge3 : 3 ≤ k := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 3 ≤ 2 * m - 1)
  have hpow_ub : 2 ^ k ≤ 2 * m - 1 := Nat.pow_log_le_self 2 (by omega)
  have hpow_lb : m ≤ 2 ^ k := by
    have hlt : 2 * m - 1 < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2 * m - 1)
    rw [Nat.pow_succ] at hlt
    omega
  set N : ℕ := 2 ^ k
  set s : ℕ := N - m
  have hs_lt_m : s < m := by omega
  have hN_eq : N = m + s := by omega
  have h2s_lt_N : 2 * s < N := by omega
  -- Construct simple N-cycle ringFn : Fin N → W
  let ringFn : Fin N → W := fun t =>
    if ht : t.val < 2 * s then
      if t.val % 2 = 0 then
        vtx (prevIdx ⟨t.val / 2, by omega⟩)
      else
        utx ⟨t.val / 2, by omega⟩
    else
      vtx (prevIdx ⟨t.val - s, by omega⟩)
  have hprev_inj : Function.Injective prevIdx := fun a b h => by
    rw [← hnext_prev a, ← hnext_prev b, h]
  have hring_inj : Function.Injective ringFn := by
    intro a b hab
    dsimp only [ringFn] at hab
    by_cases ha : a.val < 2 * s <;> by_cases hb : b.val < 2 * s
    · rw [dif_pos ha, dif_pos hb] at hab
      by_cases pa : a.val % 2 = 0 <;> by_cases pb : b.val % 2 = 0
      · rw [if_pos pa, if_pos pb] at hab
        have hidx := congrArg Fin.val (hprev_inj (hvtx_inj hab))
        dsimp only at hidx
        exact Fin.ext (by omega)
      · rw [if_pos pa, if_neg pb] at hab
        exact absurd hab.symm (hutx_ne_vtx _ _)
      · rw [if_neg pa, if_pos pb] at hab
        exact absurd hab (hutx_ne_vtx _ _)
      · rw [if_neg pa, if_neg pb] at hab
        have hidx := congrArg Fin.val (hutx_inj hab)
        dsimp only at hidx
        exact Fin.ext (by omega)
    · rw [dif_pos ha, dif_neg hb] at hab
      by_cases pa : a.val % 2 = 0
      · rw [if_pos pa] at hab
        have hidx := congrArg Fin.val (hprev_inj (hvtx_inj hab))
        dsimp only at hidx; omega
      · rw [if_neg pa] at hab
        exact absurd hab (hutx_ne_vtx _ _)
    · rw [dif_neg ha, dif_pos hb] at hab
      by_cases pb : b.val % 2 = 0
      · rw [if_pos pb] at hab
        have hidx := congrArg Fin.val (hprev_inj (hvtx_inj hab))
        dsimp only at hidx; omega
      · rw [if_neg pb] at hab
        exact absurd hab.symm (hutx_ne_vtx _ _)
    · rw [dif_neg ha, dif_neg hb] at hab
      have hidx := congrArg Fin.val (hprev_inj (hvtx_inj hab))
      dsimp only at hidx
      exact Fin.ext (by omega)
  -- Helper: prevIdx ⟨r + 1, _⟩ = ⟨r, _⟩ for r + 1 < m
  have hprev_succ : ∀ (r : ℕ) (hr1 : r + 1 < m),
      prevIdx ⟨r + 1, hr1⟩ = ⟨r, by omega⟩ := by
    intro r hr1
    ext; dsimp only [prevIdx]
    rw [show r + 1 + m - 1 = r + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : r < m)]
  -- Consecutive adjacency along ringFn
  have hring_step : ∀ (t : ℕ) (ht1 : t + 1 < N),
      H.Adj (ringFn ⟨t, by omega⟩) (ringFn ⟨t + 1, ht1⟩) := by
    intro t ht1
    by_cases ht2s : t < 2 * s
    · by_cases hteven : t % 2 = 0
      · -- ringFn t = vtx (prevIdx (t/2)), ringFn (t+1) = utx (t/2)
        have ht1_2s : t + 1 < 2 * s := by omega
        have ht1_odd : (t + 1) % 2 ≠ 0 := by omega
        have hdiv : (t + 1) / 2 = t / 2 := by omega
        dsimp only [ringFn]
        rw [dif_pos ht2s, if_pos hteven, dif_pos ht1_2s, if_neg ht1_odd]
        set r : Fin m := ⟨t / 2, by omega⟩
        have heq_u : utx ⟨(t + 1) / 2, by omega⟩ = utx r := by congr 1; ext; exact hdiv
        rw [heq_u]
        exact hT_adj (hC_T r) (hv_prev_in r) (hutx_spec r).1 (hutx_spec r).2.2.symm
      · -- t is odd: r := t / 2 < s, ringFn t = utx r, ringFn (t+1) = vtx r!
        set r : Fin m := ⟨t / 2, by omega⟩
        have hr1_lt : t / 2 + 1 < m := by omega
        have hval_t : ringFn ⟨t, by omega⟩ = utx r := by
          dsimp only [ringFn]
          rw [dif_pos ht2s, if_neg hteven]
        have hval_t1 : ringFn ⟨t + 1, ht1⟩ = vtx r := by
          dsimp only [ringFn]
          by_cases ht1_2s : t + 1 < 2 * s
          · have ht1_even : (t + 1) % 2 = 0 := by omega
            rw [dif_pos ht1_2s, if_pos ht1_even]
            have hdiv : (t + 1) / 2 = t / 2 + 1 := by omega
            have hp : prevIdx ⟨(t + 1) / 2, by omega⟩ = r := by
              rw [show (⟨(t + 1) / 2, by omega⟩ : Fin m) = ⟨t / 2 + 1, hr1_lt⟩ from
                Fin.ext hdiv]
              exact hprev_succ (t / 2) hr1_lt
            rw [hp]
          · rw [dif_neg ht1_2s]
            have hsub : t + 1 - s = t / 2 + 1 := by omega
            have hp : prevIdx ⟨t + 1 - s, by omega⟩ = r := by
              rw [show (⟨t + 1 - s, by omega⟩ : Fin m) = ⟨t / 2 + 1, hr1_lt⟩ from
                Fin.ext hsub]
              exact hprev_succ (t / 2) hr1_lt
            rw [hp]
        rw [hval_t, hval_t1]
        exact hT_adj (hC_T r) (hutx_spec r).1 (hvtx_mem r).1 (hutx_spec r).2.1
    · -- t ≥ 2 * s: r := t - s < m - 1, ringFn t = vtx (prevIdx r), ringFn (t+1) = vtx r
      have ht1_n2s : ¬ t + 1 < 2 * s := by omega
      dsimp only [ringFn]
      rw [dif_neg ht2s, dif_neg ht1_n2s]
      set r_nat : ℕ := t - s
      have hr1_lt : r_nat + 1 < m := by omega
      set r : Fin m := ⟨r_nat, by omega⟩
      have hp : prevIdx ⟨t + 1 - s, by omega⟩ = r := by
        rw [show (⟨t + 1 - s, by omega⟩ : Fin m) = ⟨r_nat + 1, hr1_lt⟩ from
          Fin.ext (by dsimp [r_nat]; omega)]
        exact hprev_succ r_nat hr1_lt
      rw [hp]
      exact hT_adj (hC_T r) (hv_prev_in r) (hvtx_mem r).1 (hv_prev_ne_cur r)
  -- Closing edge: ringFn (N - 1) = vtx (prevIdx (m - 1)) and ringFn 0 = vtx (prevIdx 0) = vtx (m - 1)
  have hring_close : H.Adj (ringFn ⟨N - 1, by omega⟩) (ringFn ⟨0, by omega⟩) := by
    have hlast : ringFn ⟨N - 1, by omega⟩ = vtx (prevIdx ⟨m - 1, by omega⟩) := by
      dsimp only [ringFn]
      rw [dif_neg (by omega : ¬ N - 1 < 2 * s)]
      congr 2; ext; dsimp; omega
    have hfirst : ringFn ⟨0, by omega⟩ = vtx ⟨m - 1, by omega⟩ := by
      have hp0 : prevIdx ⟨0, by omega⟩ = ⟨m - 1, by omega⟩ := by
        ext; dsimp only [prevIdx]
        rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      dsimp only [ringFn]
      by_cases h0 : 0 < 2 * s
      · rw [dif_pos h0, if_pos rfl, ← hp0]
      · rw [dif_neg h0, ← hp0]
        congr 1; ext; simp
    rw [hlast, hfirst]
    set r_last : Fin m := ⟨m - 1, by omega⟩
    exact hT_adj (hC_T r_last) (hv_prev_in r_last) (hvtx_mem r_last).1 (hv_prev_ne_cur r_last)
  -- Assemble List W and apply cycle_of_ring
  let L_ring : List W := (List.finRange N).map ringFn
  have hL_len : L_ring.length = N := by simp [L_ring]
  have hL_nd : L_ring.Nodup := (List.nodup_finRange N).map hring_inj
  have hL_ch : L_ring.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro t ht
    simp only [hL_len] at ht
    simp only [L_ring, List.getElem_map, List.getElem_finRange]
    exact hring_step t ht
  have hN_ge8 : 8 ≤ N := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge3
    dsimp [N]; omega
  have hL_ne : L_ring ≠ [] := by rw [← List.length_pos_iff, hL_len]; omega
  have hL_hd : L_ring.head hL_ne = ringFn ⟨0, by omega⟩ := by
    rw [← List.getElem_zero (by rw [hL_len]; omega)]
    simp [L_ring]
  have hL_lst : L_ring.getLast hL_ne = ringFn ⟨N - 1, by omega⟩ := by
    rw [List.getLast_eq_getElem]
    simp [L_ring, hL_len]
  have hcyc := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H L_ring (by rw [hL_len]; omega)
    hL_nd hL_ch (by intro _; rw [hL_lst, hL_hd]; exact hring_close)
  rw [hL_len] at hcyc
  exact ⟨k, by omega, hcyc⟩

end KrauszLineGraphElimination

/- ### Section 3: Triangle-Free 4-Regular Moore Bounds and Robertson's (4, 5)-Cage Bound (|W| >= 19) -/

section Deg4MooreAndRobertson19

private lemma no_c3_of_no_tri {W : Type*} {H : SimpleGraph W}
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a) :
    ¬ cycleGraph 3 ⊑ H := by
  rintro ⟨c⟩
  exact htri (c 0) (c 1) (c 2)
    (c.toHom.map_adj (show (cycleGraph 3).Adj 0 1 by decide))
    (c.toHom.map_adj (show (cycleGraph 3).Adj 1 2 by decide))
    (c.toHom.map_adj (show (cycleGraph 3).Adj 2 0 by decide))

/-- Every periodic locally non-backtracking walk of period `L ≥ 3` contains a simple cycle
of length `d` with `3 ≤ d ≤ L`. -/
private lemma cycle_of_periodic_nbt {W : Type*} {H : SimpleGraph W}
    {L : ℕ} (hL3 : 3 ≤ L) (w : ℕ → W)
    (hper : ∀ t : ℕ, w (t + L) = w t)
    (hadj : ∀ t : ℕ, H.Adj (w t) (w (t + 1)))
    (hnbt : ∀ t : ℕ, w t ≠ w (t + 2)) :
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ L ∧ cycleGraph d ⊑ H := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, w (i + d) = w i := ⟨L, by omega, 0, hper 0⟩
  let d : ℕ := Nat.find hex
  obtain ⟨hd1, i₀, hi₀⟩ := Nat.find_spec hex
  have hd_le : d ≤ L := Nat.find_min' hex ⟨by omega, 0, hper 0⟩
  have hd_ne1 : d ≠ 1 := fun h => (hadj i₀).ne.symm (h ▸ hi₀)
  have hd_ne2 : d ≠ 2 := fun h => (hnbt i₀).symm (h ▸ hi₀)
  have hd3 : 3 ≤ d := by omega
  let C : List W := (List.range d).map (fun s => w (i₀ + s))
  have hC_len : C.length = d := by simp [C]
  have hC_nd : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    simp only [hC_len] at ha hb
    simp only [C, List.getElem_map, List.getElem_range] at hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exfalso
      exact Nat.find_min hex (by omega : b - a < d)
        ⟨by omega, i₀ + a, by rw [show (i₀ + a) + (b - a) = i₀ + b by omega]; exact hab.symm⟩
    · exact Fin.ext heq
    · exfalso
      exact Nat.find_min hex (by omega : a - b < d)
        ⟨by omega, i₀ + b, by rw [show (i₀ + b) + (a - b) = i₀ + a by omega]; exact hab⟩
  have hC_ch : C.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [hC_len] at hk
    simp only [C, List.getElem_map, List.getElem_range]
    rw [show i₀ + (k + 1) = (i₀ + k) + 1 by omega]
    exact hadj (i₀ + k)
  have hC_ne : C ≠ [] := by rw [← List.length_pos_iff, hC_len]; omega
  have hC_hd : C.head hC_ne = w i₀ := by
    rw [← List.getElem_zero (by rw [hC_len]; omega)]
    simp [C]
  have hC_lst : C.getLast hC_ne = w (i₀ + (d - 1)) := by
    rw [List.getLast_eq_getElem]
    simp [C]
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H C (by rw [hC_len]; exact hd3)
    hC_nd hC_ch (by
      intro _
      rw [hC_lst, hC_hd, ← hi₀, show i₀ + d = (i₀ + (d - 1)) + 1 by omega]
      exact hadj (i₀ + (d - 1)))
  rw [hC_len] at hring
  exact ⟨d, hd3, hd_le, hring⟩

/-- An open non-backtracking walk `F : ℕ → W` on `[0, a]` with a repeated vertex `F k = F a`
(`k < a`) yields a simple cycle of length `d` with `3 ≤ d ≤ a - k`. -/
private lemma cycle_of_open_nbt_loop {W : Type*} {H : SimpleGraph W}
    {a k : ℕ} (hka : k < a) (F : ℕ → W)
    (hadj : ∀ i : ℕ, i < a → H.Adj (F i) (F (i + 1)))
    (hnbt : ∀ i : ℕ, i + 2 ≤ a → F i ≠ F (i + 2))
    (hloop : F k = F a) :
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ a - k ∧ cycleGraph d ⊑ H := by
  have hex_j : ∃ j : ℕ, j ≤ a ∧ ∃ i : ℕ, k ≤ i ∧ i < j ∧ F i = F j :=
    ⟨a, le_rfl, k, le_rfl, hka, hloop⟩
  obtain ⟨hja, i, hik, hij, hfij⟩ := Nat.find_spec hex_j
  set j : ℕ := Nat.find hex_j
  have hj_min : ∀ x y : ℕ, k ≤ x → x < y → y < j → F x ≠ F y := by
    intro x y hkx hxy hyj heq
    exact Nat.find_min hex_j hyj ⟨by omega, x, hkx, hxy, heq⟩
  set d : ℕ := j - i
  have hd_ne1 : d ≠ 1 := by
    intro hd1
    have hj1 : j = i + 1 := by omega
    exact (hadj i (by omega)).ne (hj1 ▸ hfij)
  have hd_ne2 : d ≠ 2 := by
    intro hd2
    have hj2 : j = i + 2 := by omega
    exact hnbt i (by omega) (hj2 ▸ hfij)
  have hd3 : 3 ≤ d := by omega
  let C : List W := (List.range d).map (fun s => F (i + s))
  have hC_len : C.length = d := by simp [C]
  have hC_nd : C.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    simp only [hC_len] at hx hy
    simp only [C, List.getElem_map, List.getElem_range] at hxy
    rcases lt_trichotomy x y with hlt | heq | hgt
    · exact absurd hxy (hj_min (i + x) (i + y) (by omega) (by omega) (by omega))
    · exact Fin.ext heq
    · exact absurd hxy.symm (hj_min (i + y) (i + x) (by omega) (by omega) (by omega))
  have hC_ch : C.IsChain H.Adj := by
    rw [List.isChain_iff_getElem]
    intro s hs
    simp only [hC_len] at hs
    simp only [C, List.getElem_map, List.getElem_range]
    rw [show i + (s + 1) = (i + s) + 1 by omega]
    exact hadj (i + s) (by omega)
  have hC_ne : C ≠ [] := by rw [← List.length_pos_iff, hC_len]; omega
  have hC_hd : C.head hC_ne = F i := by
    rw [← List.getElem_zero (by rw [hC_len]; omega)]
    simp [C]
  have hC_lst : C.getLast hC_ne = F (j - 1) := by
    rw [List.getLast_eq_getElem]
    simp only [C, List.getElem_map, List.getElem_range, hC_len]
    rw [show i + (d - 1) = j - 1 by omega]
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H C (by rw [hC_len]; exact hd3)
    hC_nd hC_ch (by
      intro _
      rw [hC_lst, hC_hd, hfij, show j = (j - 1) + 1 by omega]
      exact hadj (j - 1) (by omega))
  rw [hC_len] at hring
  exact ⟨d, hd3, by omega, hring⟩

/-- Degree-4 Moore ball lower bound: if `H` is `4`-regular and has no `L`-cycle for
`3 ≤ L ≤ 2 * D`, the non-backtracking walks of length `≤ D` from `r₀` map injectively to `W`. -/
private lemma nbt_ball_bound_deg4 {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj]
    (r₀ : W)
    (hdeg : ∀ x, H.degree x = 4)
    (D : ℕ)
    (hno_cyc : ∀ L : ℕ, 3 ≤ L → L ≤ 2 * D → ¬ cycleGraph L ⊑ H) :
    (∑ d ∈ Finset.range (D + 1), if d = 0 then 1 else 4 * 3 ^ (d - 1)) ≤ Fintype.card W := by
  let P : (d : ℕ) → Finset (Fin (d + 1) → W) := fun d =>
    Finset.univ.filter (fun f : Fin (d + 1) → W =>
      f 0 = r₀ ∧
      (∀ i : ℕ, (hi : i + 1 < d + 1) → H.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
      (∀ i : ℕ, (hi : i + 2 < d + 1) → f ⟨i, by omega⟩ ≠ f ⟨i + 2, hi⟩))
  have hP0_card : (P 0).card = 1 := by
    have heq : P 0 = {fun _ => r₀} := by
      ext f
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hf0, _, _⟩
        ext i; fin_cases i; exact hf0
      · rintro rfl
        refine ⟨rfl, ?_, ?_⟩ <;> (intro i hi; omega)
    rw [heq, Finset.card_singleton]
  have hP1_card : (P 1).card = 4 := by
    have hbij : (P 1).card = (H.neighborFinset r₀).card := by
      apply Finset.card_bij (fun (f : Fin 2 → W) _ => f 1)
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hf0, hadj, _⟩
        rw [H.mem_neighborFinset, ← hf0]
        exact hadj 0 (by omega)
      · intro f₁ hf₁ f₂ hf₂ heq
        rcases (Finset.mem_filter.mp hf₁).2 with ⟨hf10, _, _⟩
        rcases (Finset.mem_filter.mp hf₂).2 with ⟨hf20, _, _⟩
        ext i; fin_cases i
        · exact hf10.trans hf20.symm
        · exact heq
      · intro v hv
        rw [H.mem_neighborFinset] at hv
        refine ⟨![r₀, v], ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          subst hi0; exact hv
        · intro i hi; omega
    rw [hbij, card_neighborFinset_eq_degree, hdeg r₀]
  have hP_step : ∀ d : ℕ, (P (d + 2)).card = 3 * (P (d + 1)).card := by
    intro d
    let F : (Fin (d + 2) → W) → Finset W := fun f =>
      (H.neighborFinset (f ⟨d + 1, by omega⟩)).erase (f ⟨d, by omega⟩)
    have hbij : (P (d + 2)).card = ((P (d + 1)).sigma F).card := by
      apply Finset.card_bij
        (fun (g : Fin (d + 3) → W) _ => ⟨fun j => g ⟨j.val, by omega⟩, g ⟨d + 2, by omega⟩⟩)
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hg0, hadj, hnbt⟩
        rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hg0,
            fun i hi => hadj i (by omega), fun i hi => hnbt i (by omega)⟩
        · dsimp only [F]
          rw [Finset.mem_erase, H.mem_neighborFinset]
          exact ⟨(hnbt d (by omega)).symm, hadj (d + 1) (by omega)⟩
      · intro g₁ _ g₂ _ heq
        rcases Sigma.mk.inj_iff.mp heq with ⟨h1, h2h⟩
        have h2 : g₁ ⟨d + 2, by omega⟩ = g₂ ⟨d + 2, by omega⟩ := eq_of_heq h2h
        ext j
        by_cases hj : j.val < d + 2
        · exact congrFun h1 ⟨j.val, hj⟩
        · have hjv := j.isLt
          have hjeq : j = ⟨d + 2, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hjeq]; exact h2
      · rintro ⟨f, w⟩ hfw
        rcases Finset.mem_sigma.mp hfw with ⟨hf, hw⟩
        rcases (Finset.mem_filter.mp hf).2 with ⟨hf0, hadj_f, hnbt_f⟩
        dsimp only [F] at hw
        rcases Finset.mem_erase.mp hw with ⟨hw_ne, hw_adj⟩
        rw [H.mem_neighborFinset] at hw_adj
        let g : Fin (d + 3) → W := fun j =>
          if hj : j.val < d + 2 then f ⟨j.val, hj⟩ else w
        refine ⟨g, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · dsimp only [g]
            rw [dif_pos (by simp only [Fin.val_zero]; omega)]
            exact hf0
          · intro i hi
            by_cases hi2 : i + 1 < d + 2
            · simp only [g, dif_pos (by omega : i < d + 2), dif_pos hi2]
              exact hadj_f i hi2
            · have hi_eq : i = d + 1 := by omega
              subst hi_eq
              simp only [g, dif_pos (by omega : d + 1 < d + 2),
                dif_neg (by omega : ¬ d + 1 + 1 < d + 2)]
              exact hw_adj
          · intro i hi
            by_cases hi2 : i + 2 < d + 2
            · simp only [g, dif_pos (by omega : i < d + 2), dif_pos hi2]
              exact hnbt_f i hi2
            · have hi_eq : i = d := by omega
              simp only [g, hi_eq, dif_pos (by omega : d < d + 2),
                dif_neg (by omega : ¬ d + 2 < d + 2)]
              exact hw_ne.symm
        · refine Sigma.ext ?_ (heq_of_eq ?_)
          · ext j
            dsimp only [g]
            rw [dif_pos j.isLt]
          · dsimp only [g]
            rw [dif_neg (by omega : ¬ d + 2 < d + 2)]
    have hF_card : ∀ f ∈ P (d + 1), (F f).card = 3 := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨_, hadj_f, _⟩
      have hmem : f ⟨d, by omega⟩ ∈ H.neighborFinset (f ⟨d + 1, by omega⟩) := by
        rw [H.mem_neighborFinset]
        exact (hadj_f d (by omega)).symm
      dsimp only [F]
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg]
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hF_card,
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hP_card : ∀ d : ℕ, (P d).card = if d = 0 then 1 else 4 * 3 ^ (d - 1) := by
    intro d
    induction d with
    | zero => exact hP0_card
    | succ d ih =>
      cases d with
      | zero => simpa using hP1_card
      | succ k =>
        rw [hP_step k, ih]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel]
        ring
  let Ball := (Finset.range (D + 1)).sigma P
  have hend_inj : ∀ x ∈ Ball, ∀ y ∈ Ball,
      x.2 ⟨x.1, by omega⟩ = y.2 ⟨y.1, by omega⟩ → x = y := by
    by_contra hnot_inj
    push Not at hnot_inj
    rcases hnot_inj with ⟨x₀, hx₀, y₀, hy₀, heq₀, hne₀⟩
    have hex_S : ∃ S : ℕ, ∃ x ∈ Ball, ∃ y ∈ Ball,
        x.1 + y.1 = S ∧ x ≠ y ∧ x.2 ⟨x.1, by omega⟩ = y.2 ⟨y.1, by omega⟩ :=
      ⟨x₀.1 + y₀.1, x₀, hx₀, y₀, hy₀, rfl, hne₀, heq₀⟩
    obtain ⟨x, hxB, y, hyB, hxy_S, hxy_ne, hxy_end⟩ := Nat.find_spec hex_S
    have hS_min : ∀ u ∈ Ball, ∀ v ∈ Ball, u.1 + v.1 < x.1 + y.1 →
        u.2 ⟨u.1, by omega⟩ = v.2 ⟨v.1, by omega⟩ → u = v := by
      intro u hu v hv hlt hend
      by_contra huv
      rw [hxy_S] at hlt
      exact Nat.find_min hex_S hlt ⟨u, hu, v, hv, rfl, huv, hend⟩
    rcases x with ⟨a, f⟩
    rcases y with ⟨b, g⟩
    have haD : a ≤ D := by
      have h := (Finset.mem_sigma.mp hxB).1
      dsimp only at h
      rw [Finset.mem_range] at h; omega
    have hbD : b ≤ D := by
      have h := (Finset.mem_sigma.mp hyB).1
      dsimp only at h
      rw [Finset.mem_range] at h; omega
    have hfP : f ∈ P a := (Finset.mem_sigma.mp hxB).2
    have hgP : g ∈ P b := (Finset.mem_sigma.mp hyB).2
    rcases (Finset.mem_filter.mp hfP).2 with ⟨hf0, hadj_f, hnbt_f⟩
    rcases (Finset.mem_filter.mp hgP).2 with ⟨hg0, hadj_g, hnbt_g⟩
    dsimp only at hxy_S hxy_end hS_min
    let F : ℕ → W := fun i => if hi : i < a + 1 then f ⟨i, hi⟩ else r₀
    let Gf : ℕ → W := fun i => if hi : i < b + 1 then g ⟨i, hi⟩ else r₀
    have hF_eq : ∀ (i : ℕ) (hi : i < a + 1), F i = f ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hG_eq : ∀ (i : ℕ) (hi : i < b + 1), Gf i = g ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hF0 : F 0 = r₀ := by rw [hF_eq 0 (by omega)]; exact hf0
    have hG0 : Gf 0 = r₀ := by rw [hG_eq 0 (by omega)]; exact hg0
    have hF_adj : ∀ i : ℕ, i < a → H.Adj (F i) (F (i + 1)) := by
      intro i hi
      rw [hF_eq i (by omega), hF_eq (i + 1) (by omega)]
      exact hadj_f i (by omega)
    have hG_adj : ∀ i : ℕ, i < b → H.Adj (Gf i) (Gf (i + 1)) := by
      intro i hi
      rw [hG_eq i (by omega), hG_eq (i + 1) (by omega)]
      exact hadj_g i (by omega)
    have hF_nbt : ∀ i : ℕ, i + 2 ≤ a → F i ≠ F (i + 2) := by
      intro i hi
      rw [hF_eq i (by omega), hF_eq (i + 2) (by omega)]
      exact hnbt_f i (by omega)
    have hG_nbt : ∀ i : ℕ, i + 2 ≤ b → Gf i ≠ Gf (i + 2) := by
      intro i hi
      rw [hG_eq i (by omega), hG_eq (i + 2) (by omega)]
      exact hnbt_g i (by omega)
    have hFG_end : F a = Gf b := by
      rw [hF_eq a (by omega), hG_eq b (by omega)]
      exact hxy_end
    have hFG_ne : ¬ (a = b ∧ ∀ i : ℕ, i ≤ a → F i = Gf i) := by
      rintro ⟨hab_eq, hfg_all⟩
      subst hab_eq
      apply hxy_ne
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext (j : Fin (a + 1))
      have hj_lt : j.val < a + 1 := j.isLt
      have hj_le : j.val ≤ a := by omega
      have h := hfg_all j.val hj_le
      rwa [hF_eq j.val hj_lt, hG_eq j.val hj_lt] at h
    have hFG_min : ∀ a' b' : ℕ, a' ≤ a → b' ≤ b → a' + b' < a + b →
        F a' = Gf b' → a' = b' ∧ ∀ i : ℕ, i ≤ a' → F i = Gf i := by
      intro a' b' ha' hb' hlt hend_ab
      let u : Σ d, Fin (d + 1) → W := ⟨a', fun j => f ⟨j.val, by omega⟩⟩
      let v : Σ d, Fin (d + 1) → W := ⟨b', fun j => g ⟨j.val, by omega⟩⟩
      have huB : u ∈ Ball := Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp [u]; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf0,
            fun i hi => hadj_f i (by dsimp [u] at hi; omega),
            fun i hi => hnbt_f i (by dsimp [u] at hi; omega)⟩⟩
      have hvB : v ∈ Ball := Finset.mem_sigma.mpr
        ⟨Finset.mem_range.mpr (by dsimp [v]; omega),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg0,
            fun i hi => hadj_g i (by dsimp [v] at hi; omega),
            fun i hi => hnbt_g i (by dsimp [v] at hi; omega)⟩⟩
      rw [hF_eq a' (by omega), hG_eq b' (by omega)] at hend_ab
      have huv_eq : u = v := hS_min u huB v hvB hlt hend_ab
      have hab_eq : a' = b' := congrArg Sigma.fst huv_eq
      subst hab_eq
      refine ⟨rfl, fun i hi => ?_⟩
      rcases Sigma.mk.inj_iff.mp huv_eq with ⟨_, hfn_heq⟩
      have hfn : (fun j : Fin (a' + 1) => f ⟨j.val, by omega⟩) =
          (fun j : Fin (a' + 1) => g ⟨j.val, by omega⟩) := eq_of_heq hfn_heq
      have hval := congrFun hfn ⟨i, by omega⟩
      dsimp only at hval
      rw [hF_eq i (by omega), hG_eq i (by omega)]
      exact hval
    let Kset : Finset ℕ := (Finset.range (min a b + 1)).filter
      (fun k => ∀ i : ℕ, i ≤ k → F i = Gf i)
    have h0_mem : 0 ∈ Kset := by
      simp only [Kset, Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, fun i hi => ?_⟩
      have hi0 : i = 0 := by omega
      rw [hi0, hF0, hG0]
    set k : ℕ := Kset.max' ⟨0, h0_mem⟩
    have hk_mem : k ∈ Kset := Finset.max'_mem Kset ⟨0, h0_mem⟩
    have hk_le : k ≤ min a b := by
      have := (Finset.mem_filter.mp hk_mem).1
      rw [Finset.mem_range] at this; omega
    have hk_eq : ∀ i : ℕ, i ≤ k → F i = Gf i := (Finset.mem_filter.mp hk_mem).2
    by_cases hka : k = a
    · have hab_lt : a < b := by
        by_contra hnot
        have hab_eq : a = b := by omega
        exact hFG_ne ⟨hab_eq, fun i hi => hk_eq i (by omega)⟩
      have hg_loop : Gf k = Gf b := by rw [← hk_eq k le_rfl, hka, hFG_end]
      obtain ⟨d, hd3, hdb, hcyc⟩ := cycle_of_open_nbt_loop (hka ▸ hab_lt) Gf hG_adj hG_nbt hg_loop
      exact hno_cyc d hd3 (by omega) hcyc
    · by_cases hkb : k = b
      · have hba_lt : b < a := by omega
        have hf_loop : F k = F a := by rw [hk_eq k le_rfl, hkb, ← hFG_end]
        obtain ⟨d, hd3, hda, hcyc⟩ := cycle_of_open_nbt_loop (hkb ▸ hba_lt) F hF_adj hF_nbt hf_loop
        exact hno_cyc d hd3 (by omega) hcyc
      · have hka_lt : k < a := by omega
        have hkb_lt : k < b := by omega
        have hfk1_ne_gk1 : F (k + 1) ≠ Gf (k + 1) := by
          intro heq1
          have hk1_mem : k + 1 ∈ Kset := by
            rw [Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, fun i hi => ?_⟩
            by_cases hik : i ≤ k
            · exact hk_eq i hik
            · have hi_eq : i = k + 1 := by omega
              rw [hi_eq]; exact heq1
          have hle := Finset.le_max' Kset (k + 1) hk1_mem
          omega
        have hfam1_ne_gbm1 : F (a - 1) ≠ Gf (b - 1) := by
          intro heq_prev
          obtain ⟨hab_prev, hprev_all⟩ := hFG_min (a - 1) (b - 1) (by omega) (by omega)
            (by omega) heq_prev
          have hab_eq : a = b := by omega
          apply hFG_ne
          refine ⟨hab_eq, fun i hi => ?_⟩
          by_cases hia : i ≤ a - 1
          · exact hprev_all i hia
          · have hi_eq : i = a := by omega
            rw [hi_eq, hFG_end, hab_eq]
        set p₁ : ℕ := a - k
        set p₂ : ℕ := b - k
        set L : ℕ := p₁ + p₂
        have hL_ge3 : 3 ≤ L := by
          by_contra hL2
          have ha_k1 : a = k + 1 := by omega
          have hb_k1 : b = k + 1 := by omega
          exact hfk1_ne_gk1 ((congrArg F ha_k1.symm).trans (hFG_end.trans (congrArg Gf hb_k1)))
        let w : ℕ → W := fun t =>
          if t % L < p₁ then F (k + t % L) else Gf (b - (t % L - p₁))
        have hw_per : ∀ t : ℕ, w (t + L) = w t := by
          intro t; dsimp only [w]; rw [Nat.add_mod_right]
        have hw_mod : ∀ t : ℕ, w t = w (t % L) := by
          intro t; dsimp only [w]; rw [Nat.mod_mod]
        have hw_val : ∀ r : ℕ, r < L →
            w r = (if r < p₁ then F (k + r) else Gf (b - (r - p₁))) := by
          intro r hrL; dsimp only [w]; rw [Nat.mod_eq_of_lt hrL]
        have hw_adj : ∀ t : ℕ, H.Adj (w t) (w (t + 1)) := by
          intro t
          have ht1 : w (t + 1) = w ((t % L + 1) % L) := by
            dsimp only [w]
            have hm : (t + 1) % L = (t % L + 1) % L := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L)]
            rw [hm, Nat.mod_mod]
          rw [hw_mod t, ht1]
          set r := t % L
          have hrL : r < L := Nat.mod_lt t (by omega)
          by_cases hr1 : r + 1 < L
          · rw [Nat.mod_eq_of_lt hr1, hw_val r hrL, hw_val (r + 1) hr1]
            by_cases ha1 : r + 1 < p₁
            · rw [if_pos (by omega : r < p₁), if_pos ha1,
                show k + (r + 1) = (k + r) + 1 by omega]
              exact hF_adj (k + r) (by omega)
            · by_cases ha0 : r < p₁
              · rw [if_pos ha0, if_neg ha1,
                  show k + r = a - 1 by omega,
                  show b - (r + 1 - p₁) = b by omega, ← hFG_end,
                  show a = (a - 1) + 1 by omega]
                exact hF_adj (a - 1) (by omega)
              · rw [if_neg ha0, if_neg ha1,
                  show b - (r - p₁) = (b - (r + 1 - p₁)) + 1 by omega]
                exact (hG_adj (b - (r + 1 - p₁)) (by omega)).symm
          · have hmod0 : (r + 1) % L = 0 := by
              rw [show r + 1 = L by omega, Nat.mod_self]
            rw [hmod0, hw_val r hrL, hw_val 0 (by omega),
              if_neg (by omega : ¬ r < p₁), if_pos (by omega : 0 < p₁),
              show k + 0 = k by omega, hk_eq k le_rfl,
              show b - (r - p₁) = k + 1 by omega]
            exact (hG_adj k (by omega)).symm
        have hw_nbt : ∀ t : ℕ, w t ≠ w (t + 2) := by
          intro t
          have ht2 : w (t + 2) = w ((t % L + 2) % L) := by
            dsimp only [w]
            have hm : (t + 2) % L = (t % L + 2) % L := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 2 < L)]
            rw [hm, Nat.mod_mod]
          rw [hw_mod t, ht2]
          set r := t % L
          have hrL : r < L := Nat.mod_lt t (by omega)
          by_cases hr2 : r + 2 < L
          · rw [Nat.mod_eq_of_lt hr2, hw_val r hrL, hw_val (r + 2) hr2]
            by_cases hc1 : r + 2 < p₁
            · rw [if_pos (by omega : r < p₁), if_pos hc1,
                show k + (r + 2) = (k + r) + 2 by omega]
              exact hF_nbt (k + r) (by omega)
            · by_cases hc2 : r + 1 < p₁
              · rw [if_pos (by omega : r < p₁), if_neg hc1,
                  show k + r = a - 2 by omega,
                  show b - (r + 2 - p₁) = b by omega, ← hFG_end,
                  show a = (a - 2) + 2 by omega]
                exact hF_nbt (a - 2) (by omega)
              · by_cases hc3 : r < p₁
                · rw [if_pos hc3, if_neg hc1,
                    show k + r = a - 1 by omega,
                    show b - (r + 2 - p₁) = b - 1 by omega]
                  exact hfam1_ne_gbm1
                · rw [if_neg hc3, if_neg hc1,
                    show b - (r - p₁) = (b - (r + 2 - p₁)) + 2 by omega]
                  exact fun h => hG_nbt (b - (r + 2 - p₁)) (by omega) h.symm
          · by_cases hr1 : r + 1 < L
            · have hmod0 : (r + 2) % L = 0 := by
                rw [show r + 2 = L by omega, Nat.mod_self]
              rw [hmod0, hw_val r hrL, hw_val 0 (by omega),
                if_pos (by omega : 0 < p₁), show k + 0 = k by omega]
              by_cases hp2_1 : p₂ = 1
              · rw [if_pos (by omega : r < p₁),
                  show k + r = a - 1 by omega, hk_eq k le_rfl,
                  show k = b - 1 by omega]
                exact hfam1_ne_gbm1
              · rw [if_neg (by omega : ¬ r < p₁), hk_eq k le_rfl,
                  show b - (r - p₁) = k + 2 by omega]
                exact fun h => hG_nbt k (by omega) h.symm
            · have hmod1 : (r + 2) % L = 1 := by
                rw [show r + 2 = 1 + L by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : 1 < L)]
              rw [hmod1, hw_val r hrL, hw_val 1 (by omega),
                if_neg (by omega : ¬ r < p₁),
                show b - (r - p₁) = k + 1 by omega]
              by_cases hp1_1 : p₁ = 1
              · rw [if_neg (by omega : ¬ 1 < p₁),
                  show b - (1 - p₁) = b by omega, ← hFG_end,
                  show a = k + 1 by omega]
                exact hfk1_ne_gk1.symm
              · rw [if_pos (by omega : 1 < p₁)]
                exact hfk1_ne_gk1.symm
        obtain ⟨d, hd3, hdL, hcyc⟩ := cycle_of_periodic_nbt hL_ge3 w hw_per hw_adj hw_nbt
        exact hno_cyc d hd3 (by omega) hcyc
  have hcard_le : Ball.card ≤ (Finset.univ : Finset W).card :=
    Finset.card_le_card_of_injOn (fun x => x.2 ⟨x.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) hend_inj
  rw [Finset.card_univ] at hcard_le
  have hBall_eq : Ball.card =
      ∑ d ∈ Finset.range (D + 1), (if d = 0 then 1 else 4 * 3 ^ (d - 1)) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun d _ => hP_card d)
  omega

private lemma card3_fin {W : Type*} [DecidableEq W] {S : Finset W} (hcard : S.card = 3) :
    ∃ b : Fin 3 → W, Function.Injective b ∧ S = Finset.univ.image b := by
  obtain ⟨x, y, z, hxy, hxz, hyz, hS⟩ := Finset.card_eq_three.mp hcard
  refine ⟨![x, y, z], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext w
    simp only [hS, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
      or_false]
    tauto

private lemma card4_fin {W : Type*} [DecidableEq W] {S : Finset W} (hcard : S.card = 4) :
    ∃ u : Fin 4 → W, Function.Injective u ∧ S = Finset.univ.image u := by
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, rfl⟩ := card4_tuple hcard
  refine ⟨![a, b, c, d], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · ext w
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and, Fin.exists_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff,
      or_false]
    tauto

/-- No subset `S : Finset W` of size `8` in a `{C_3, C_4, C_8}`-free graph `H` can induce a
`2`-regular subgraph on `S`. -/
private lemma no_two_reg_finset_card_8 {W : Type*} [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj]
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ H)
    (hc8 : ¬ cycleGraph 8 ⊑ H)
    (S : Finset W) (hS_card : S.card = 8)
    (hS_reg : ∀ s ∈ S, (S.filter (H.Adj s)).card = 2) : False := by
  have hc3 : ¬ cycleGraph 3 ⊑ H := no_c3_of_no_tri htri
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s₀, hs₀⟩ := hS_ne
  have hs₀_nbr : (S.filter (H.Adj s₀)).Nonempty :=
    Finset.card_pos.mp (by rw [hS_reg s₀ hs₀]; omega)
  obtain ⟨s₁, hs₁_mem⟩ := hs₀_nbr
  rcases Finset.mem_filter.mp hs₁_mem with ⟨hs₁, hadj01⟩
  have hex_next : ∀ a b : W, a ∈ S → b ∈ S → H.Adj a b →
      ∃ c : W, c ∈ S ∧ H.Adj b c ∧ c ≠ a := by
    intro a b ha hb hab
    have ha_in : a ∈ S.filter (H.Adj b) := Finset.mem_filter.mpr ⟨ha, hab.symm⟩
    have hpos : 0 < ((S.filter (H.Adj b)).erase a).card := by
      rw [Finset.card_erase_of_mem ha_in, hS_reg b hb]; omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
    rcases Finset.mem_erase.mp hc with ⟨hca, hc_f⟩
    rcases Finset.mem_filter.mp hc_f with ⟨hcS, hbc⟩
    exact ⟨c, hcS, hbc, hca⟩
  let stepS : W × W → W × W := fun p =>
    if h : p.1 ∈ S ∧ p.2 ∈ S ∧ H.Adj p.1 p.2 then
      (p.2, Classical.choose (hex_next p.1 p.2 h.1 h.2.1 h.2.2))
    else p
  let seqP : ℕ → W × W := fun n => stepS^[n] (s₀, s₁)
  have hseqP_inv : ∀ n : ℕ, (seqP n).1 ∈ S ∧ (seqP n).2 ∈ S ∧ H.Adj (seqP n).1 (seqP n).2 := by
    intro n
    induction n with
    | zero => exact ⟨hs₀, hs₁, hadj01⟩
    | succ n ih =>
      have hsucc : seqP (n + 1) = stepS (seqP n) := Function.iterate_succ_apply' stepS n _
      rw [hsucc]; dsimp only [stepS]; rw [dif_pos ih]
      have hsp := Classical.choose_spec (hex_next (seqP n).1 (seqP n).2 ih.1 ih.2.1 ih.2.2)
      exact ⟨ih.2.1, hsp.1, hsp.2.1⟩
  let F : ℕ → W := fun n => (seqP n).1
  have hF_mem : ∀ n : ℕ, F n ∈ S := fun n => (hseqP_inv n).1
  have hF_step : ∀ n : ℕ, F (n + 1) = (seqP n).2 := by
    intro n; dsimp only [F]
    have hsucc : seqP (n + 1) = stepS (seqP n) := Function.iterate_succ_apply' stepS n _
    rw [hsucc]; dsimp only [stepS]; rw [dif_pos (hseqP_inv n)]
  have hF_adj : ∀ n : ℕ, H.Adj (F n) (F (n + 1)) := by
    intro n; rw [hF_step n]; exact (hseqP_inv n).2.2
  have hF_nbt : ∀ n : ℕ, F n ≠ F (n + 2) := by
    intro n; rw [hF_step (n + 1)]
    have hsucc : seqP (n + 1) = stepS (seqP n) := Function.iterate_succ_apply' stepS n _
    rw [hsucc]; dsimp only [stepS]; rw [dif_pos (hseqP_inv n)]
    exact (Classical.choose_spec
      (hex_next (seqP n).1 (seqP n).2 (hseqP_inv n).1 (hseqP_inv n).2.1 (hseqP_inv n).2.2)).2.2.symm
  -- Pigeonhole on Fin 9 → ↥S
  have hpig : ∃ a b : Fin 9, a ≠ b ∧ F a.val = F b.val := by
    have hlt : Fintype.card ↥S < Fintype.card (Fin 9) := by
      rw [Fintype.card_coe, hS_card, Fintype.card_fin]; omega
    obtain ⟨a, b, hab, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin 9 => (⟨F r.val, hF_mem r.val⟩ : ↥S)) hlt
    exact ⟨a, b, hab, congrArg Subtype.val heq⟩
  have hex_j : ∃ j : ℕ, j ≤ 8 ∧ ∃ i : ℕ, i < j ∧ F i = F j := by
    obtain ⟨a, b, hab, heq⟩ := hpig
    have ha := a.isLt; have hb := b.isLt
    rcases lt_trichotomy a.val b.val with hlt | hval | hgt
    · exact ⟨b.val, by omega, a.val, hlt, heq⟩
    · exact absurd (Fin.ext hval) hab
    · exact ⟨a.val, by omega, b.val, hgt, heq.symm⟩
  obtain ⟨hj_le8, i₀, hi₀_lt, hf_eq⟩ := Nat.find_spec hex_j
  set j₀ : ℕ := Nat.find hex_j
  have hj_min : ∀ x y : ℕ, x < y → y < j₀ → F x ≠ F y :=
    fun x y hxy hyj heq => Nat.find_min hex_j hyj ⟨by omega, x, hxy, heq⟩
  set d : ℕ := j₀ - i₀
  have hd_ne1 : d ≠ 1 := fun h => (hF_adj i₀).ne (by rw [show i₀ + 1 = j₀ by omega]; exact hf_eq)
  have hd_ne2 : d ≠ 2 := fun h => hF_nbt i₀ (by rw [show i₀ + 2 = j₀ by omega]; exact hf_eq)
  have hd_ge3 : 3 ≤ d := by omega
  have hd_le8 : d ≤ 8 := by omega
  let C_fn : Fin d → W := fun r => F (i₀ + r.val)
  have hC_inj : Function.Injective C_fn := by
    intro r₁ r₂ heq
    have hr1 := r₁.isLt; have hr2 := r₂.isLt
    rcases lt_trichotomy r₁.val r₂.val with hlt | hval | hgt
    · exact absurd heq (hj_min (i₀ + r₁.val) (i₀ + r₂.val) (by omega) (by omega))
    · exact Fin.ext hval
    · exact absurd heq.symm (hj_min (i₀ + r₂.val) (i₀ + r₁.val) (by omega) (by omega))
  have hC_step : ∀ r : Fin d, H.Adj (C_fn r) (C_fn ⟨(r.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    intro r
    have hr := r.isLt
    by_cases hr1 : r.val + 1 < d
    · dsimp only [C_fn]
      rw [Nat.mod_eq_of_lt hr1, show i₀ + (r.val + 1) = (i₀ + r.val) + 1 by omega]
      exact hF_adj (i₀ + r.val)
    · dsimp only [C_fn]
      rw [show r.val + 1 = d by omega, Nat.mod_self, show i₀ + 0 = i₀ by omega, hf_eq,
        show i₀ + r.val = j₀ - 1 by omega]
      have := hF_adj (j₀ - 1)
      rwa [show j₀ - 1 + 1 = j₀ by omega] at this
  -- Build cycleGraph d ⊑ H
  have hcyc_d : cycleGraph d ⊑ H := by
    let Lc : List W := (List.finRange d).map C_fn
    have hL_len : Lc.length = d := by simp [Lc]
    have hL_nd : Lc.Nodup := (List.nodup_finRange d).map hC_inj
    have hL_ch : Lc.IsChain H.Adj := by
      rw [List.isChain_iff_getElem]
      intro s hs
      simp only [hL_len] at hs
      simp only [Lc, List.getElem_map, List.getElem_finRange]
      refine Eq.mp ?_ (hC_step ⟨s, by omega⟩)
      congr 2
      ext; simp [Nat.mod_eq_of_lt hs]
    have hL_ne : Lc ≠ [] := by rw [← List.length_pos_iff, hL_len]; omega
    have hL_hd : Lc.head hL_ne = C_fn ⟨0, by omega⟩ := by
      rw [← List.getElem_zero (by rw [hL_len]; omega)]; simp [Lc]
    have hL_lst : Lc.getLast hL_ne = C_fn ⟨d - 1, by omega⟩ := by
      rw [List.getLast_eq_getElem]; simp [Lc, hL_len]
    have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H Lc (by rw [hL_len]; exact hd_ge3)
      hL_nd hL_ch (by
        intro _
        rw [hL_lst, hL_hd]
        convert hC_step ⟨d - 1, by omega⟩ using 2
        ext; dsimp
        rw [show d - 1 + 1 = d by omega, Nat.mod_self])
    rwa [hL_len] at hring
  have hd_ne3 : d ≠ 3 := fun h => hc3 (h ▸ hcyc_d)
  have hd_ne4 : d ≠ 4 := fun h => hc4 (h ▸ hcyc_d)
  have hd_ne8 : d ≠ 8 := fun h => hc8 (h ▸ hcyc_d)
  have hd_ge5 : 5 ≤ d := by omega
  have hd_le7 : d ≤ 7 := by omega
  -- C_set := Finset.univ.image C_fn ⊆ S has card d, and is closed under S-adjacency
  let C_set : Finset W := Finset.univ.image C_fn
  have hC_sub_S : C_set ⊆ S := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨r, _, rfl⟩
    exact hF_mem (i₀ + r.val)
  have hC_card : C_set.card = d := by
    rw [Finset.card_image_of_injective _ hC_inj, Finset.card_univ, Fintype.card_fin]
  have hC_closed : ∀ y ∈ C_set, ∀ z ∈ S, H.Adj y z → z ∈ C_set := by
    intro y hy z hzS hyz
    rcases Finset.mem_image.mp hy with ⟨r, _, rfl⟩
    have hr := r.isLt
    let r_next : Fin d := ⟨(r.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    let r_prev : Fin d := ⟨(r.val + d - 1) % d, Nat.mod_lt _ (by omega)⟩
    have hnp_ne : r_next ≠ r_prev := by
      intro heq
      have hv := congrArg Fin.val heq
      dsimp [r_next, r_prev] at hv
      by_cases hr0 : r.val = 0
      · rw [hr0, show 0 + 1 = 1 by omega, Nat.mod_eq_of_lt (by omega),
          show 0 + d - 1 = d - 1 by omega, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      · by_cases hr_last : r.val = d - 1
        · rw [hr_last, show d - 1 + 1 = d by omega, Nat.mod_self,
            show d - 1 + d - 1 = (d - 2) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)] at hv
          omega
        · rw [Nat.mod_eq_of_lt (by omega : r.val + 1 < d),
            show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : r.val - 1 < d)] at hv
          omega
    have hadj_prev : H.Adj (C_fn r) (C_fn r_prev) := by
      have hst := hC_step r_prev
      have hprev_succ : (⟨(r_prev.val + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = r := by
        ext; dsimp [r_prev]
        have hd_pos : 1 < d := by omega
        by_cases hr0 : r.val = 0
        · have h1 : (r.val + d - 1) % d = d - 1 := by
            rw [hr0, zero_add]
            exact Nat.mod_eq_of_lt (Nat.sub_lt (by omega) (by decide))
          rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self, hr0]
        · have h2 : (r.val + d - 1) % d = r.val - 1 := by
            rw [show r.val + d - 1 = (r.val - 1) + d by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt (by omega)
          rw [h2, show r.val - 1 + 1 = r.val by omega, Nat.mod_eq_of_lt hr]
      rw [hprev_succ] at hst
      exact hst.symm
    have hpair_sub_C : ({C_fn r_next, C_fn r_prev} : Finset W) ⊆ C_set := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hpair_sub_f : ({C_fn r_next, C_fn r_prev} : Finset W) ⊆ S.filter (H.Adj (C_fn r)) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hC_sub_S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hC_step r⟩
      · exact Finset.mem_filter.mpr ⟨hC_sub_S (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hadj_prev⟩
    have hpair_eq : ({C_fn r_next, C_fn r_prev} : Finset W) = S.filter (H.Adj (C_fn r)) := by
      apply Finset.eq_of_subset_of_card_le hpair_sub_f
      rw [hS_reg (C_fn r) (hC_sub_S (Finset.mem_image_of_mem _ (Finset.mem_univ _))),
        Finset.card_pair (fun h => hnp_ne (hC_inj h))]
    have hz_in : z ∈ S.filter (H.Adj (C_fn r)) := Finset.mem_filter.mpr ⟨hzS, hyz⟩
    rw [← hpair_eq] at hz_in
    exact hpair_sub_C hz_in
  -- Complement R := S \ C_set has 1 ≤ R.card = 8 - d ≤ 3 and every z ∈ R has 2 neighbors in R.erase z
  let R : Finset W := S \ C_set
  have hR_card : R.card = 8 - d := by
    rw [Finset.card_sdiff_of_subset hC_sub_S, hS_card, hC_card]
  have hR_sub : ∀ z ∈ R, S.filter (H.Adj z) ⊆ R.erase z := by
    intro z hzR w hw
    rcases Finset.mem_sdiff.mp hzR with ⟨hzS, hz_notC⟩
    rcases Finset.mem_filter.mp hw with ⟨hwS, hzw⟩
    rw [Finset.mem_erase, Finset.mem_sdiff]
    refine ⟨hzw.ne.symm, hwS, ?_⟩
    intro hwC
    exact hz_notC (hC_closed w hwC z hzS hzw.symm)
  obtain ⟨z₀, hz₀R⟩ := Finset.card_pos.mp (by rw [hR_card]; omega : 0 < R.card)
  have hz₀_le : 2 ≤ (R.erase z₀).card := by
    have := Finset.card_le_card (hR_sub z₀ hz₀R)
    rwa [hS_reg z₀ (Finset.sdiff_subset hz₀R)] at this
  rw [Finset.card_erase_of_mem hz₀R, hR_card] at hz₀_le
  have hd_eq5 : d = 5 := by omega
  have hR3 : R.card = 3 := by omega
  obtain ⟨x₀, x₁, x₂, hx01, hx02, hx12, hR_eq⟩ := Finset.card_eq_three.mp hR3
  have hx0R : x₀ ∈ R := by rw [hR_eq]; simp
  have hx1R : x₁ ∈ R := by rw [hR_eq]; simp
  have hfx0 : S.filter (H.Adj x₀) = R.erase x₀ := by
    apply Finset.eq_of_subset_of_card_le (hR_sub x₀ hx0R)
    rw [Finset.card_erase_of_mem hx0R, hR3, hS_reg x₀ (Finset.sdiff_subset hx0R)]
  have hfx1 : S.filter (H.Adj x₁) = R.erase x₁ := by
    apply Finset.eq_of_subset_of_card_le (hR_sub x₁ hx1R)
    rw [Finset.card_erase_of_mem hx1R, hR3, hS_reg x₁ (Finset.sdiff_subset hx1R)]
  have hadj_x01 : H.Adj x₀ x₁ := by
    have : x₁ ∈ R.erase x₀ := by rw [Finset.mem_erase, hR_eq]; simp [hx01.symm]
    rw [← hfx0, Finset.mem_filter] at this; exact this.2
  have hadj_x02 : H.Adj x₀ x₂ := by
    have : x₂ ∈ R.erase x₀ := by rw [Finset.mem_erase, hR_eq]; simp [hx02.symm]
    rw [← hfx0, Finset.mem_filter] at this; exact this.2
  have hadj_x12 : H.Adj x₁ x₂ := by
    have : x₂ ∈ R.erase x₁ := by rw [Finset.mem_erase, hR_eq]; simp [hx12.symm]
    rw [← hfx1, Finset.mem_filter] at this; exact this.2
  exact htri x₀ x₁ x₂ hadj_x01 hadj_x12 hadj_x02.symm

/-- Robertson's (4, 5)-cage bound and |W| != 18 elimination: any 4-regular `{C_3, C_4, C_8}`-free
graph on a nonempty `W` has `19 ≤ Fintype.card W`. -/
private lemma robertson_ge_19 {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj]
    (r₀ : W)
    (hdeg : ∀ v, H.degree v = 4)
    (htri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ H)
    (hc8 : ¬ cycleGraph 8 ⊑ H) :
    19 ≤ Fintype.card W := by
  have hc3 : ¬ cycleGraph 3 ⊑ H := no_c3_of_no_tri htri
  have adj_of_nbr : ∀ {v z : W}, z ∈ H.neighborFinset v → H.Adj v z := by
    intro v z h; rwa [H.mem_neighborFinset] at h
  have nbr_of_adj : ∀ {v z : W}, H.Adj v z → z ∈ H.neighborFinset v := by
    intro v z h; rwa [H.mem_neighborFinset]
  -- Step 1: Moore bound gives 17 ≤ Fintype.card W
  have hge17 : 17 ≤ Fintype.card W := by
    have h := nbt_ball_bound_deg4 r₀ hdeg 2 (by
      intro L hL3 hL4
      have : L = 3 ∨ L = 4 := by omega
      rcases this with rfl | rfl
      · exact hc3
      · exact hc4)
    have hsum : (∑ d ∈ Finset.range 3, if d = 0 then 1 else 4 * 3 ^ (d - 1)) = 17 := by decide
    rw [show 2 + 1 = 3 from rfl, hsum] at h
    exact h
  -- Common 2-ball structure around r₀: N1 = image u, B i = (N(u i)).erase r₀, N2 = biUnion B
  let N1 : Finset W := H.neighborFinset r₀
  have hN1_card : N1.card = 4 := (H.card_neighborFinset_eq_degree r₀).trans (hdeg r₀)
  obtain ⟨u, hu_inj, hN1_eq⟩ := card4_fin hN1_card
  have hu_adj : ∀ i : Fin 4, H.Adj r₀ (u i) := by
    intro i
    have : u i ∈ N1 := by rw [hN1_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact adj_of_nbr this
  have hN1_indep : ∀ i j : Fin 4, ¬ H.Adj (u i) (u j) :=
    fun i j hij => htri r₀ (u i) (u j) (hu_adj i) hij (hu_adj j).symm
  let B : Fin 4 → Finset W := fun i => (H.neighborFinset (u i)).erase r₀
  have hB_card : ∀ i : Fin 4, (B i).card = 3 := by
    intro i
    dsimp [B]
    rw [Finset.card_erase_of_mem (nbr_of_adj (hu_adj i).symm),
      H.card_neighborFinset_eq_degree (u i), hdeg (u i)]
  have hr₀_not_B : ∀ i : Fin 4, r₀ ∉ B i := fun i => Finset.notMem_erase r₀ _
  have hB_disj_N1 : ∀ i : Fin 4, Disjoint (B i) N1 := by
    intro i
    rw [Finset.disjoint_left]
    intro z hzB hzN1
    have hzu : H.Adj (u i) z := adj_of_nbr (Finset.mem_of_mem_erase hzB)
    have hzr : H.Adj r₀ z := adj_of_nbr hzN1
    exact htri r₀ (u i) z (hu_adj i) hzu hzr.symm
  have hB_indep : ∀ i : Fin 4, ∀ x ∈ B i, ∀ y ∈ B i, ¬ H.Adj x y := by
    intro i x hx y hy hxy
    exact htri (u i) x y
      (adj_of_nbr (Finset.mem_of_mem_erase hx))
      hxy
      (adj_of_nbr (Finset.mem_of_mem_erase hy)).symm
  have hB_disj : ∀ i j : Fin 4, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro z hzBi hzBj
    rcases Finset.mem_erase.mp hzBi with ⟨hzr, hzi⟩
    have hzj := Finset.mem_of_mem_erase hzBj
    exact hzr (unique_common_nbr hc4 (fun h => hij (hu_inj h))
      (adj_of_nbr hzi).symm (adj_of_nbr hzj).symm (hu_adj i) (hu_adj j))
  let N2 : Finset W := Finset.univ.biUnion B
  have hN2_card : N2.card = 12 := by
    dsimp [N2]
    rw [Finset.card_biUnion (fun i _ j _ hij => hB_disj i j hij)]
    simp [hB_card]
  have hr₀_not_N1 : r₀ ∉ N1 := H.notMem_neighborFinset_self r₀
  have hr₀_not_N2 : r₀ ∉ N2 := by
    simp only [N2, Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact hr₀_not_B
  have hN1_disj_N2 : Disjoint N1 N2 := by
    rw [Finset.disjoint_right]
    intro z hzN2
    rcases Finset.mem_biUnion.mp hzN2 with ⟨i, _, hzBi⟩
    exact Finset.disjoint_left.mp (hB_disj_N1 i) hzBi
  let Ball2 : Finset W := insert r₀ (N1 ∪ N2)
  have hBall2_card : Ball2.card = 17 := by
    dsimp [Ball2]
    rw [Finset.card_insert_of_notMem (by simp [hr₀_not_N1, hr₀_not_N2]),
      Finset.card_union_of_disjoint hN1_disj_N2, hN1_card, hN2_card]
  -- Unique neighbor in insert r₀ N1 for every z ∈ N2
  have hN2_in_rN1 : ∀ i : Fin 4, ∀ z ∈ B i,
      (insert r₀ N1).filter (H.Adj z) = {u i} := by
    intro i z hzBi
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | hyN1, hzy⟩
      · exfalso
        exact Finset.disjoint_left.mp (hB_disj_N1 i) hzBi (nbr_of_adj hzy.symm)
      · rw [hN1_eq, Finset.mem_image] at hyN1
        rcases hyN1 with ⟨j, _, rfl⟩
        by_cases hij : i = j
        · rw [hij]
        · exfalso
          have hzBj : z ∈ B j :=
            Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hzBi).1, nbr_of_adj hzy.symm⟩
          exact Finset.disjoint_left.mp (hB_disj i j hij) hzBi hzBj
    · rintro rfl
      refine ⟨Or.inr ?_, (adj_of_nbr (Finset.mem_of_mem_erase hzBi)).symm⟩
      rw [hN1_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- Step 2: Eliminate Fintype.card W = 17 (Robertson's (4, 5)-cage bound)
  have hne17 : Fintype.card W ≠ 17 := by
    intro h17
    have hBall2_univ : Ball2 = Finset.univ :=
      Finset.eq_univ_of_card Ball2 (by rw [hBall2_card, h17])
    have hb_ex : ∀ i : Fin 4, ∃ bi : Fin 3 → W,
        Function.Injective bi ∧ B i = Finset.univ.image bi := fun i => card3_fin (hB_card i)
    let b : Fin 4 → Fin 3 → W := fun i => Classical.choose (hb_ex i)
    have hb_inj : ∀ i : Fin 4, Function.Injective (b i) :=
      fun i => (Classical.choose_spec (hb_ex i)).1
    have hb_eq : ∀ i : Fin 4, B i = Finset.univ.image (b i) :=
      fun i => (Classical.choose_spec (hb_ex i)).2
    have hb_mem : ∀ i : Fin 4, ∀ k : Fin 3, b i k ∈ B i := by
      intro i k; rw [hb_eq i]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    -- At most 1 neighbor in B j for any x ∈ B i (i ≠ j)
    have hB_le1 : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ B i, ((B j).filter (H.Adj x)).card ≤ 1 := by
      intro i j _ x hxBi
      rw [Finset.card_le_one]
      intro y₁ hy₁ y₂ hy₂
      rcases Finset.mem_filter.mp hy₁ with ⟨hy1B, hxy1⟩
      rcases Finset.mem_filter.mp hy₂ with ⟨hy2B, hxy2⟩
      have hx_ne_uj : x ≠ u j := by
        intro h; subst h
        exact Finset.disjoint_left.mp (hB_disj_N1 i) hxBi
          (by rw [hN1_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
      exact unique_common_nbr hc4 hx_ne_uj hxy1.symm
        (adj_of_nbr (Finset.mem_of_mem_erase hy1B)).symm
        hxy2.symm
        (adj_of_nbr (Finset.mem_of_mem_erase hy2B)).symm
    -- Exactly 1 neighbor in B j for every x ∈ B i (i ≠ j)
    have hB_eq1 : ∀ i j : Fin 4, i ≠ j → ∀ x ∈ B i, ((B j).filter (H.Adj x)).card = 1 := by
      intro i j hij x hxBi
      have hpart : H.neighborFinset x =
          ((insert r₀ N1).filter (H.Adj x)) ∪ (N2.filter (H.Adj x)) := by
        ext y
        simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hxy
          have hyB2 : y ∈ Ball2 := hBall2_univ.symm ▸ Finset.mem_univ y
          simp only [Ball2, Finset.mem_insert, Finset.mem_union] at hyB2
          rcases hyB2 with rfl | hyN1 | hyN2
          · exact Or.inl ⟨Finset.mem_insert_self _ _, hxy⟩
          · exact Or.inl ⟨Finset.mem_insert_of_mem hyN1, hxy⟩
          · exact Or.inr ⟨hyN2, hxy⟩
        · rintro (⟨_, hxy⟩ | ⟨_, hxy⟩) <;> exact hxy
      have hdisj_p : Disjoint ((insert r₀ N1).filter (H.Adj x)) (N2.filter (H.Adj x)) := by
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hy1).1 with rfl | hyN1
        · exact hr₀_not_N2 (Finset.mem_filter.mp hy2).1
        · exact Finset.disjoint_left.mp hN1_disj_N2 hyN1 (Finset.mem_filter.mp hy2).1
      have hN2_sum : (N2.filter (H.Adj x)).card =
          ∑ t : Fin 4, ((B t).filter (H.Adj x)).card := by
        have hbi : N2.filter (H.Adj x) = Finset.univ.biUnion (fun t => (B t).filter (H.Adj x)) := by
          ext y
          simp only [N2, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
          tauto
        rw [hbi, Finset.card_biUnion]
        intro t₁ _ t₂ _ ht
        exact (hB_disj t₁ t₂ ht).mono
          (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hBi_0 : ((B i).filter (H.Adj x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hyBi; exact hB_indep i x hxBi y hyBi
      have hdeg_x : (H.neighborFinset x).card = 4 :=
        (H.card_neighborFinset_eq_degree x).trans (hdeg x)
      rw [hpart, Finset.card_union_of_disjoint hdisj_p, hN2_in_rN1 i x hxBi,
        Finset.card_singleton, hN2_sum] at hdeg_x
      have hsum3 : ∑ t ∈ Finset.univ.erase i, ((B t).filter (H.Adj x)).card = 3 := by
        have := Finset.add_sum_erase Finset.univ (fun t => ((B t).filter (H.Adj x)).card)
          (Finset.mem_univ i)
        omega
      have hj_er : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have hle_j := hB_le1 i j hij x hxBi
      have hrest_le : ∑ t ∈ (Finset.univ.erase i).erase j, ((B t).filter (H.Adj x)).card ≤ 2 := by
        have hle_each : ∀ t ∈ (Finset.univ.erase i).erase j,
            ((B t).filter (H.Adj x)).card ≤ 1 := by
          intro t ht
          exact hB_le1 i t (Finset.mem_erase.mp (Finset.mem_of_mem_erase ht)).1.symm x hxBi
        have := Finset.sum_le_sum hle_each
        rw [Finset.sum_const, smul_eq_mul, mul_one,
          Finset.card_erase_of_mem hj_er, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin] at this
        exact this
      have hsplit := Finset.add_sum_erase (Finset.univ.erase i)
        (fun t => ((B t).filter (H.Adj x)).card) hj_er
      omega
    -- Matching indices M i j hij : Fin 3 → Fin 3
    have hex_M : ∀ (i j : Fin 4), i ≠ j → ∀ k : Fin 3, ∃ m : Fin 3, H.Adj (b i k) (b j m) := by
      intro i j hij k
      obtain ⟨y, hy⟩ := Finset.card_pos.mp
        (by rw [hB_eq1 i j hij (b i k) (hb_mem i k)]; omega)
      rcases Finset.mem_filter.mp hy with ⟨hyBj, hadj_y⟩
      rw [hb_eq j, Finset.mem_image] at hyBj
      rcases hyBj with ⟨m, _, rfl⟩
      exact ⟨m, hadj_y⟩
    let M : (i j : Fin 4) → i ≠ j → Fin 3 → Fin 3 :=
      fun i j hij k => Classical.choose (hex_M i j hij k)
    have hM_adj : ∀ (i j : Fin 4) (hij : i ≠ j) (k : Fin 3),
        H.Adj (b i k) (b j (M i j hij k)) :=
      fun i j hij k => Classical.choose_spec (hex_M i j hij k)
    have hM_uniq : ∀ (i j : Fin 4) (hij : i ≠ j) (k m : Fin 3),
        H.Adj (b i k) (b j m) ↔ m = M i j hij k := by
      intro i j hij k m
      constructor
      · intro hadj
        have hm1 : b j m ∈ (B j).filter (H.Adj (b i k)) :=
          Finset.mem_filter.mpr ⟨hb_mem j m, hadj⟩
        have hm2 : b j (M i j hij k) ∈ (B j).filter (H.Adj (b i k)) :=
          Finset.mem_filter.mpr ⟨hb_mem j _, hM_adj i j hij k⟩
        have hle1 : ((B j).filter (H.Adj (b i k))).card ≤ 1 := by
          rw [hB_eq1 i j hij (b i k) (hb_mem i k)]
        exact hb_inj j (Finset.card_le_one.mp hle1 _ hm1 _ hm2)
      · rintro rfl; exact hM_adj i j hij k
    have hM_inv : ∀ (i j : Fin 4) (hij : i ≠ j) (k : Fin 3),
        M j i hij.symm (M i j hij k) = k := by
      intro i j hij k
      exact ((hM_uniq j i hij.symm (M i j hij k) k).mp (hM_adj i j hij k).symm).symm
    -- Re-indexed vertices v1, v2, v3 and permutations q12, q13, q23
    let v1 : Fin 3 → W := fun x => b 1 (M 0 1 (by decide) x)
    let v2 : Fin 3 → W := fun x => b 2 (M 0 2 (by decide) x)
    let v3 : Fin 3 → W := fun x => b 3 (M 0 3 (by decide) x)
    have hv01 : ∀ x : Fin 3, H.Adj (b 0 x) (v1 x) := fun x => hM_adj 0 1 (by decide) x
    have hv02 : ∀ x : Fin 3, H.Adj (b 0 x) (v2 x) := fun x => hM_adj 0 2 (by decide) x
    have hv03 : ∀ x : Fin 3, H.Adj (b 0 x) (v3 x) := fun x => hM_adj 0 3 (by decide) x
    let q12 : Fin 3 → Fin 3 := fun x => M 2 0 (by decide) (M 1 2 (by decide) (M 0 1 (by decide) x))
    let q13 : Fin 3 → Fin 3 := fun x => M 3 0 (by decide) (M 1 3 (by decide) (M 0 1 (by decide) x))
    let q23 : Fin 3 → Fin 3 := fun x => M 3 0 (by decide) (M 2 3 (by decide) (M 0 2 (by decide) x))
    have hq12_adj : ∀ x : Fin 3, H.Adj (v1 x) (v2 (q12 x)) := by
      intro x; dsimp [v1, v2, q12]
      rw [hM_inv 2 0 (by decide)]
      exact hM_adj 1 2 (by decide) _
    have hq13_adj : ∀ x : Fin 3, H.Adj (v1 x) (v3 (q13 x)) := by
      intro x; dsimp [v1, v3, q13]
      rw [hM_inv 3 0 (by decide)]
      exact hM_adj 1 3 (by decide) _
    have hq23_adj : ∀ x : Fin 3, H.Adj (v2 x) (v3 (q23 x)) := by
      intro x; dsimp [v2, v3, q23]
      rw [hM_inv 3 0 (by decide)]
      exact hM_adj 2 3 (by decide) _
    have hq12_inj : ∀ x y : Fin 3, q12 x = q12 y → x = y := by
      intro x y h
      have h1 := congrArg (M 0 2 (by decide)) h
      dsimp [q12] at h1
      rw [hM_inv 2 0 (by decide), hM_inv 2 0 (by decide)] at h1
      have h2 := congrArg (M 2 1 (by decide)) h1
      rw [hM_inv 1 2 (by decide), hM_inv 1 2 (by decide)] at h2
      have h3 := congrArg (M 1 0 (by decide)) h2
      rw [hM_inv 0 1 (by decide), hM_inv 0 1 (by decide)] at h3
      exact h3
    have hq12_fp : ∀ x : Fin 3, q12 x ≠ x := by
      intro x h
      have ha := hq12_adj x; rw [h] at ha
      exact htri (b 0 x) (v1 x) (v2 x) (hv01 x) ha (hv02 x).symm
    have hq13_fp : ∀ x : Fin 3, q13 x ≠ x := by
      intro x h
      have ha := hq13_adj x; rw [h] at ha
      exact htri (b 0 x) (v1 x) (v3 x) (hv01 x) ha (hv03 x).symm
    have hq23_fp : ∀ x : Fin 3, q23 x ≠ x := by
      intro x h
      have ha := hq23_adj x; rw [h] at ha
      exact htri (b 0 x) (v2 x) (v3 x) (hv02 x) ha (hv03 x).symm
    have hB_elem_ne : ∀ (i j : Fin 4), i ≠ j → ∀ x ∈ B i, ∀ y ∈ B j, x ≠ y :=
      fun i j hij x hx y hy h => Finset.disjoint_left.mp (hB_disj i j hij) hx (h ▸ hy)
    have hq12_ne_q13 : ∀ x : Fin 3, q12 x ≠ q13 x := by
      intro x h
      set y := q12 x
      have hv1B : v1 x ∈ B 1 := hb_mem 1 _
      have hv2B : v2 y ∈ B 2 := hb_mem 2 _
      have hv0B : b 0 y ∈ B 0 := hb_mem 0 _
      have hv3B : v3 y ∈ B 3 := hb_mem 3 _
      have hnd : ([v1 x, v2 y, b 0 y, v3 y] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hB_elem_ne 1 2 (by decide) _ hv1B _ hv2B,
            hB_elem_ne 1 0 (by decide) _ hv1B _ hv0B,
            hB_elem_ne 1 3 (by decide) _ hv1B _ hv3B⟩,
          ⟨hB_elem_ne 2 0 (by decide) _ hv2B _ hv0B,
            hB_elem_ne 2 3 (by decide) _ hv2B _ hv3B⟩,
          hB_elem_ne 0 3 (by decide) _ hv0B _ hv3B⟩
      have hch : ([v1 x, v2 y, b 0 y, v3 y] : List W).IsChain H.Adj := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hq12_adj x, (hv02 y).symm, hv03 y⟩
      have ha13 : H.Adj (v3 y) (v1 x) := by
        have := hq13_adj x; rw [← h] at this; exact this.symm
      exact hc4 (OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H [v1 x, v2 y, b 0 y, v3 y]
        (by simp) hnd hch (by intro _; exact ha13))
    have hq23_q12_ne_x : ∀ x : Fin 3, q23 (q12 x) ≠ x := by
      intro x h
      set y := q12 x
      have hv1B : v1 x ∈ B 1 := hb_mem 1 _
      have hv2B : v2 y ∈ B 2 := hb_mem 2 _
      have hv3B : v3 x ∈ B 3 := hb_mem 3 _
      have hv0B : b 0 x ∈ B 0 := hb_mem 0 _
      have hnd : ([v1 x, v2 y, v3 x, b 0 x] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true]
        exact ⟨⟨hB_elem_ne 1 2 (by decide) _ hv1B _ hv2B,
            hB_elem_ne 1 3 (by decide) _ hv1B _ hv3B,
            hB_elem_ne 1 0 (by decide) _ hv1B _ hv0B⟩,
          ⟨hB_elem_ne 2 3 (by decide) _ hv2B _ hv3B,
            hB_elem_ne 2 0 (by decide) _ hv2B _ hv0B⟩,
          hB_elem_ne 3 0 (by decide) _ hv3B _ hv0B⟩
      have ha23 : H.Adj (v2 y) (v3 x) := by
        have := hq23_adj y; rw [h] at this; exact this
      have hch : ([v1 x, v2 y, v3 x, b 0 x] : List W).IsChain H.Adj := by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        exact ⟨hq12_adj x, ha23, (hv03 x).symm⟩
      exact hc4 (OMA.R_Erdos64_erdos_64_R4.cycle_of_ring H [v1 x, v2 y, v3 x, b 0 x]
        (by simp) hnd hch (by intro _; exact hv01 x))
    have hq23_q12_ne_q13 : ∀ x : Fin 3, q23 (q12 x) ≠ q13 x := by
      intro x h
      have ha := hq23_adj (q12 x); rw [h] at ha
      exact htri (v1 x) (v2 (q12 x)) (v3 (q13 x)) (hq12_adj x) ha (hq13_adj x).symm
    have hno_triple : ¬ ∃ f12 f13 f23 : Fin 3 → Fin 3,
        (∀ x y, f12 x = f12 y → x = y) ∧
        (∀ x, f12 x ≠ x) ∧ (∀ x, f13 x ≠ x) ∧ (∀ x, f23 x ≠ x) ∧
        (∀ x, f12 x ≠ f13 x) ∧
        (∀ x, f23 (f12 x) ≠ x) ∧
        (∀ x, f23 (f12 x) ≠ f13 x) := by decide
    exact hno_triple ⟨q12, q13, q23, hq12_inj, hq12_fp, hq13_fp, hq23_fp,
      hq12_ne_q13, hq23_q12_ne_x, hq23_q12_ne_q13⟩
  -- Step 3: Eliminate Fintype.card W = 18 using ¬ cycleGraph 8 ⊑ H
  have hne18 : Fintype.card W ≠ 18 := by
    intro h18
    have hrem_card : (Finset.univ \ Ball2).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ Ball2), Finset.card_univ,
        h18, hBall2_card]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
    have hw_in_sdiff : w ∈ Finset.univ \ Ball2 := by rw [hw_eq]; exact Finset.mem_singleton_self w
    have hw_not_Ball2 : w ∉ Ball2 := (Finset.mem_sdiff.mp hw_in_sdiff).2
    have huniv_eq : ∀ z : W, z = w ∨ z ∈ Ball2 := by
      intro z
      by_cases hz : z ∈ Ball2
      · exact Or.inr hz
      · have : z ∈ Finset.univ \ Ball2 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
        rw [hw_eq, Finset.mem_singleton] at this
        exact Or.inl this
    let X : Finset W := H.neighborFinset w
    have hX_card : X.card = 4 := (H.card_neighborFinset_eq_degree w).trans (hdeg w)
    have hX_sub_N2 : X ⊆ N2 := by
      intro z hzX
      have hzw : H.Adj w z := adj_of_nbr hzX
      rcases huniv_eq z with rfl | hzB2
      · exact absurd hzw (H.loopless.irrefl z)
      · simp only [Ball2, Finset.mem_insert, Finset.mem_union] at hzB2
        rcases hzB2 with rfl | hzN1 | hzN2
        · exfalso
          exact hw_not_Ball2 (Finset.mem_insert_of_mem
            (Finset.mem_union_left _ (nbr_of_adj hzw.symm)))
        · exfalso
          rw [hN1_eq, Finset.mem_image] at hzN1
          rcases hzN1 with ⟨i, _, rfl⟩
          have hw_ne_r0 : w ≠ r₀ := fun h => hw_not_Ball2 (h ▸ Finset.mem_insert_self _ _)
          have hwBi : w ∈ B i :=
            Finset.mem_erase.mpr ⟨hw_ne_r0, nbr_of_adj hzw.symm⟩
          have hwN2 : w ∈ N2 := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hwBi⟩
          exact hw_not_Ball2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ hwN2))
        · exact hzN2
    let S : Finset W := N2 \ X
    have hS_card : S.card = 8 := by
      dsimp [S]; rw [Finset.card_sdiff_of_subset hX_sub_N2, hN2_card, hX_card]
    -- Every z ∈ N2 has ((insert r₀ N1).filter (H.Adj z)).card = 1
    have hN2_rN1_one : ∀ z ∈ N2, ((insert r₀ N1).filter (H.Adj z)).card = 1 := by
      intro z hzN2
      rcases Finset.mem_biUnion.mp hzN2 with ⟨i, _, hzBi⟩
      rw [hN2_in_rN1 i z hzBi, Finset.card_singleton]
    -- Partition of H.neighborFinset z for any z ∈ N2
    have hN2_nbr_card : ∀ z ∈ N2,
        1 + (if H.Adj z w then 1 else 0) + (X.filter (H.Adj z)).card +
          (S.filter (H.Adj z)).card = 4 := by
      intro z hzN2
      have hpart : H.neighborFinset z =
          (((insert r₀ N1).filter (H.Adj z)) ∪ (({w} : Finset W).filter (H.Adj z))) ∪
          ((X.filter (H.Adj z)) ∪ (S.filter (H.Adj z))) := by
        ext y
        simp only [H.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
          Finset.mem_singleton]
        constructor
        · intro hzy
          rcases huniv_eq y with rfl | hyB2
          · exact Or.inl (Or.inr ⟨rfl, hzy⟩)
          · simp only [Ball2, Finset.mem_insert, Finset.mem_union] at hyB2
            rcases hyB2 with rfl | hyN1 | hyN2
            · exact Or.inl (Or.inl ⟨Finset.mem_insert_self _ _, hzy⟩)
            · exact Or.inl (Or.inl ⟨Finset.mem_insert_of_mem hyN1, hzy⟩)
            · by_cases hyX : y ∈ X
              · exact Or.inr (Or.inl ⟨hyX, hzy⟩)
              · exact Or.inr (Or.inr ⟨Finset.mem_sdiff.mpr ⟨hyN2, hyX⟩, hzy⟩)
        · rintro ((⟨_, hzy⟩ | ⟨_, hzy⟩) | (⟨_, hzy⟩ | ⟨_, hzy⟩)) <;> exact hzy
      have hd1 : Disjoint ((insert r₀ N1).filter (H.Adj z)) (({w} : Finset W).filter (H.Adj z)) := by
        rw [Finset.disjoint_right]
        intro y hyw hy1
        have hy_eq : y = w := Finset.mem_singleton.mp (Finset.mem_filter.mp hyw).1
        subst hy_eq
        rcases Finset.mem_insert.mp (Finset.mem_filter.mp hy1).1 with rfl | hwN1
        · exact hw_not_Ball2 (Finset.mem_insert_self _ _)
        · exact hw_not_Ball2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ hwN1))
      have hd2 : Disjoint (X.filter (H.Adj z)) (S.filter (H.Adj z)) := by
        rw [Finset.disjoint_left]
        intro y hyX hyS
        exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyS).1).2 (Finset.mem_filter.mp hyX).1
      have hd12 : Disjoint
          (((insert r₀ N1).filter (H.Adj z)) ∪ (({w} : Finset W).filter (H.Adj z)))
          ((X.filter (H.Adj z)) ∪ (S.filter (H.Adj z))) := by
        rw [Finset.disjoint_left]
        intro y hyL hyR
        have hyN2 : y ∈ N2 := by
          rcases Finset.mem_union.mp hyR with hyX | hyS
          · exact hX_sub_N2 (Finset.mem_filter.mp hyX).1
          · exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hyS).1).1
        rcases Finset.mem_union.mp hyL with hy1 | hyw
        · rcases Finset.mem_insert.mp (Finset.mem_filter.mp hy1).1 with rfl | hyN1
          · exact hr₀_not_N2 hyN2
          · exact Finset.disjoint_left.mp hN1_disj_N2 hyN1 hyN2
        · have hy_eq : y = w := Finset.mem_singleton.mp (Finset.mem_filter.mp hyw).1
          exact hw_not_Ball2 (hy_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ hyN2))
      have hdeg_z : (H.neighborFinset z).card = 4 :=
        (H.card_neighborFinset_eq_degree z).trans (hdeg z)
      have hcw : (({w} : Finset W).filter (H.Adj z)).card = if H.Adj z w then 1 else 0 := by
        by_cases hzw : H.Adj z w
        · rw [if_pos hzw, Finset.filter_true_of_mem (fun y hy => (Finset.mem_singleton.mp hy) ▸ hzw),
            Finset.card_singleton]
        · rw [if_neg hzw, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro y hy; rw [Finset.mem_singleton.mp hy]; exact hzw
      rw [hpart, Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd1,
        Finset.card_union_of_disjoint hd2, hN2_rN1_one z hzN2, hcw] at hdeg_z
      omega
    -- Every x ∈ X has (S.filter (H.Adj x)).card = 2
    have hX_to_S : ∀ x ∈ X, (S.filter (H.Adj x)).card = 2 := by
      intro x hxX
      have hx_adj_w : H.Adj x w := (adj_of_nbr hxX).symm
      have hXX0 : (X.filter (H.Adj x)).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y hyX hxy
        exact htri w x y (adj_of_nbr hxX) hxy (adj_of_nbr hyX).symm
      have h := hN2_nbr_card x (hX_sub_N2 hxX)
      rw [if_pos hx_adj_w, hXX0] at h
      omega
    -- Every s ∈ S has (X.filter (H.Adj s)).card ≤ 1
    have hS_to_X_le : ∀ s ∈ S, (X.filter (H.Adj s)).card ≤ 1 := by
      intro s hsS
      rw [Finset.card_le_one]
      intro x₁ hx₁ x₂ hx₂
      rcases Finset.mem_filter.mp hx₁ with ⟨hx1X, hsx1⟩
      rcases Finset.mem_filter.mp hx₂ with ⟨hx2X, hsx2⟩
      have hs_ne_w : s ≠ w := fun h =>
        hw_not_Ball2 (h ▸ Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_sdiff.mp hsS).1))
      exact unique_common_nbr hc4 hs_ne_w
        hsx1.symm (adj_of_nbr hx1X).symm
        hsx2.symm (adj_of_nbr hx2X).symm
    -- Double-counting edges between X and S
    have hsum_XS : ∑ s ∈ S, (X.filter (H.Adj s)).card = ∑ x ∈ X, (S.filter (H.Adj x)).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun s _ => ?_))
      by_cases h : H.Adj s x
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun hs => h hs.symm)]
    have hsum_8 : ∑ s ∈ S, (X.filter (H.Adj s)).card = 8 := by
      rw [hsum_XS, Finset.sum_congr rfl (fun x hx => hX_to_S x hx),
        Finset.sum_const, smul_eq_mul, hX_card]
    have hS_to_X_eq1 : ∀ s ∈ S, (X.filter (H.Adj s)).card = 1 := by
      have hsum_ones : ∑ _s ∈ S, (1 : ℕ) = 8 := by
        rw [Finset.sum_const, smul_eq_mul, hS_card, mul_one]
      exact (Finset.sum_eq_sum_iff_of_le (fun s hs => hS_to_X_le s hs)).mp
        (hsum_8.trans hsum_ones.symm)
    -- Hence S induces a 2-regular subgraph of size 8
    have hS_reg : ∀ s ∈ S, (S.filter (H.Adj s)).card = 2 := by
      intro s hsS
      have hnot_sw : ¬ H.Adj s w := fun hsw =>
        (Finset.mem_sdiff.mp hsS).2 (nbr_of_adj hsw.symm)
      have h := hN2_nbr_card s (Finset.mem_sdiff.mp hsS).1
      rw [if_neg hnot_sw, hS_to_X_eq1 s hsS] at h
      omega
    exact no_two_reg_finset_card_8 htri hc4 hc8 S hS_card hS_reg
  omega

end Deg4MooreAndRobertson19

open Classical in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H1 := by
  intro hH1 hH2 W H _ _ hconn hdeg4 hc4 hcard13
  by_cases hc8 : cycleGraph 8 ⊑ H
  · exact ⟨3, by decide, hc8⟩
  obtain ⟨r₀⟩ := hconn.nonempty
  by_cases htri : ∃ a b c : W, H.Adj a b ∧ H.Adj b c ∧ H.Adj c a
  · -- Mixed / triangle-containing 4-regular {C_4, C_8}-free branch
    by_cases hnon_edge : ∃ u v : W, H.Adj u v ∧ ∀ w : W, ¬ (H.Adj u w ∧ H.Adj v w)
    · -- Has a non-triangle edge -> apply H1
      have hlocal : ∀ v : W,
          let nonTri := (H.neighborFinset v).filter (fun u => ∀ w, ¬ (H.Adj v w ∧ H.Adj u w))
          (nonTri.card = 0 ∨ nonTri.card = 2 ∨ nonTri.card = 4) ∧
          13 + nonTri.card ≤ Fintype.card W :=
        fun v => non_tri_deg_and_ball_bound hdeg4 hc4 v
      have hnon_edge_copy := hnon_edge
      rcases hnon_edge_copy with ⟨u₀, v₀, huv₀, hno_w⟩
      have hv₀_nbr : v₀ ∈ H.neighborFinset u₀ := by rwa [H.mem_neighborFinset]
      have hv₀_mem : v₀ ∈ (H.neighborFinset u₀).filter (fun u => ∀ w, ¬ (H.Adj u₀ w ∧ H.Adj u w)) :=
        Finset.mem_filter.mpr ⟨hv₀_nbr, hno_w⟩
      have hpos : 1 ≤ ((H.neighborFinset u₀).filter (fun u => ∀ w, ¬ (H.Adj u₀ w ∧ H.Adj u w))).card :=
        Finset.card_pos.mpr ⟨v₀, hv₀_mem⟩
      obtain ⟨hu₀_cases, hu₀_ball⟩ := hlocal u₀
      have hcard15 : 15 ≤ Fintype.card W := by omega
      have hcard17_imp : (∃ v : W, ∀ a b : W, H.Adj v a → H.Adj v b → ¬ H.Adj a b) →
          17 ≤ Fintype.card W := by
        rintro ⟨v, hv_notri⟩
        have hfilt_eq : (H.neighborFinset v).filter (fun u => ∀ w, ¬ (H.Adj v w ∧ H.Adj u w)) =
            H.neighborFinset v := by
          apply Finset.filter_true_of_mem
          intro u hu w ⟨hvw, huw⟩
          have hvu : H.Adj v u := by rwa [H.mem_neighborFinset] at hu
          exact hv_notri w u hvw hvu huw.symm
        have hball_v := (hlocal v).2
        rw [hfilt_eq, H.card_neighborFinset_eq_degree v, hdeg4 v] at hball_v
        omega
      exact hH1 W H hconn hdeg4 hc4 hc8 htri
        (fun u v huv a b hua hva hub hvb =>
          unique_common_nbr hc4 huv.ne hua.symm hva.symm hub.symm hvb.symm)
        hnon_edge
        (fun v => (hlocal v).1)
        hcard15
        hcard17_imp
    · -- Every edge lies in a triangle -> Krausz line-graph theorem solves unconditionally!
      have hall_tri : ∀ u v : W, H.Adj u v → ∃ w : W, H.Adj u w ∧ H.Adj v w := by
        intro u v huv
        by_contra hnot
        exact hnon_edge ⟨u, v, huv, fun w hw => hnot ⟨w, hw⟩⟩
      exact krausz_line_graph_pow2_cycle hdeg4 hc4 hcard13 hall_tri
  · -- Triangle-free 4-regular {C_3, C_4, C_8}-free branch (girth ≥ 5) -> apply H2
    have hno_tri : ∀ a b c : W, H.Adj a b → H.Adj b c → ¬ H.Adj c a :=
      fun a b c hab hbc hca => htri ⟨a, b, c, hab, hbc, hca⟩
    have hc3 : ¬ cycleGraph 3 ⊑ H := no_c3_of_no_tri hno_tri
    have hcard19 : 19 ≤ Fintype.card W := robertson_ge_19 r₀ hdeg4 hno_tri hc4 hc8
    have hgirth7_53 : (¬ cycleGraph 5 ⊑ H) → (¬ cycleGraph 6 ⊑ H) → 53 ≤ Fintype.card W := by
      intro hc5 hc6
      have h := nbt_ball_bound_deg4 r₀ hdeg4 3 (by
        intro L hL3 hL6
        have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · exact hc3
        · exact hc4
        · exact hc5
        · exact hc6)
      have hsum : (∑ d ∈ Finset.range 4, if d = 0 then 1 else 4 * 3 ^ (d - 1)) = 53 := by decide
      rw [show 3 + 1 = 4 from rfl, hsum] at h
      exact h
    have hgirth9_161 : (¬ cycleGraph 5 ⊑ H) → (¬ cycleGraph 6 ⊑ H) → (¬ cycleGraph 7 ⊑ H) →
        161 ≤ Fintype.card W := by
      intro hc5 hc6 hc7
      have h := nbt_ball_bound_deg4 r₀ hdeg4 4 (by
        intro L hL3 hL8
        have : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hc3
        · exact hc4
        · exact hc5
        · exact hc6
        · exact hc7
        · exact hc8)
      have hsum : (∑ d ∈ Finset.range 5, if d = 0 then 1 else 4 * 3 ^ (d - 1)) = 161 := by decide
      rw [show 4 + 1 = 5 from rfl, hsum] at h
      exact h
    exact hH2 W H hconn hdeg4 hno_tri hc4 hc8 hcard19 hgirth7_53 hgirth9_161

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H1_R1
