import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdos64.erdos_64.R4.H1.R1.H3 (Connected Cubic Non-VT Branch)

Sub-goal `OMA.R_Erdos64_erdos_64_R4_H1_R1.H3` asks for a power-of-two cycle `cycleGraph (2 ^ k)`
(`k >= 2`) in every connected cubic (`degree = 3`) non-vertex-transitive `{C_4, C_8}`-free graph
`G` of even order `|V| >= 12` (with `|V| >= 14` whenever triangle-free).

This reduction establishes five structural theorems in Lean 4 and splits the branch into two
disjoint sub-goals (`H1` and `H2`):

1. **Exact Triangle-Contraction Quotient & Interval Cycle-Lifting (`H1`)**:
   Whenever `G` contains at least one triangle, all `3`-cliques of `G` are pairwise vertex-disjoint
   (since `degree = 3` and `G` is `C_4`-free). Contracting every `3`-clique to a single vertex and
   retaining every non-triangle vertex as a singleton yields a smaller connected simple cubic graph
   `Q` on vertex type `W` (`|V| = |W| + 2 * |T|`, `T` nonempty) with unique bridge edges between
   adjacent blocks and distinct attachment vertices at every triangle block. Moreover, every simple
   ring `C` of length `L >= 3` in `Q` meeting `T` in `t = |(C.toFinset ∩ T)|` vertices lifts to a
   simple cycle of `G` of **every** length in the interval `[L + t, L + 2 * t]`. Consequently:
   - No `3`-cycle of `Q` is disjoint from `T`, and `4, 8 ∉ [L + t, L + 2 * t]` for every simple
     ring `C` of `Q` (in particular every `3`-cycle of `Q` has `t = 2` and every `4`-cycle of `Q`
     has `t = 1`);
   - Small quotient orders `|W| ∈ {0, 2, 4, 6}` are completely eliminated (`8 <= |W|`, via `K_4`
     and `2 * |T| = 3` double-counting over `4`-cycles of `K_{3,3}` and the prism `K_3 □ K_2`);
   - Finding any simple ring `C` in `Q` with `2 ^ k ∈ [L + t, L + 2 * t]` (`k >= 2`) solves `G`.
2. **Pentagon 5-Spoke Collar & Single-Spoke-Chord Theorem (`H2`)**:
   In the triangle-free regime (`{C_3, C_4, C_8}`-free), every `5`-cycle copy `c` is chordless and
   has `5` pairwise distinct external spokes `s : Fin 5 ↪ V` disjoint from `c`, with no adjacent
   spoke edges `s i ~ s (i + 1)` and **at most one** step-2 chord `s i ~ s (i + 2)` among all `5`
   spokes (any two distinct step-2 spoke chords, whether sharing a vertex or disjoint, force `C_8`).
3. **Hexagon 6-Spoke Collar & Girth-6 Order Bound `18 <= |V|` (`H2`)**:
   When `G` is `{C_3, C_4, C_5, C_8}`-free (girth `>= 6`), every `6`-cycle copy `c` is chordless
   and admits `6` distinct external spokes `w : Fin 6 ↪ V` with at most one antipodal spoke chord
   `w i ~ w (i + 3)` and external common neighbors restricted to antipodal pairs, forcing
   `|V \ (C ∪ W)| >= 5` and hence (by evenness of `|V|`) `18 <= |V|`.
4. **McGee Girth-7 Bound `24 <= |V|` Without Vertex-Transitivity (`H2`)**:
   When `G` has girth `>= 7` (`{C_3..C_6, C_8}`-free), the non-backtracking Moore ball gives
   `22 <= |V|`, and `|V| = 22` is unconditionally eliminated by showing the `12`-vertex distance-3
   sphere `N_3(r_0)` is `2`-regular, extracting a `2`-edge path `z_0 - z_1 - z_2` in `N_3(r_0)`
   whose grandparents in `N_1(r_0)` must differ (by `{C_4, C_6}`-freeness), closing an `8`-cycle
   through `r_0`; evenness of `|V|` then forces `24 <= |V|`.
5. **Girth-9 Moore Bound `46 <= |V|` (`H2`)**:
   When `G` has girth `>= 9` (`{C_3..C_8}`-free), the radius-4 non-backtracking Moore ball gives
   `1 + 3 + 6 + 12 + 24 = 46 <= |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H3_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Quotient-contracted sub-goal for triangle-containing connected cubic `{C_4, C_8}`-free graphs:
find a simple cycle `C` in the cubic quotient graph `Q` whose lifted length interval
`[L + t, L + 2 * t]` (`t = |C ∩ T|`) contains `2 ^ k` (`k >= 2`). -/
def H1 : Prop :=
  ∀ (W : Type) (Q : SimpleGraph W) [Fintype W] [DecidableEq W] [DecidableRel Q.Adj]
    (T : Finset W),
    Q.Connected →
    (∀ w, Q.degree w = 3) →
    T.Nonempty →
    Even (Fintype.card W) →
    8 ≤ Fintype.card W →
    12 ≤ Fintype.card W + 2 * T.card →
    (∀ a b c, Q.Adj a b → Q.Adj b c → Q.Adj c a → a ∈ T ∨ b ∈ T ∨ c ∈ T) →
    (∀ C : List W, 3 ≤ C.length → C.Nodup → C.IsChain Q.Adj →
      (∀ h : C ≠ [], Q.Adj (C.getLast h) (C.head h)) →
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 4 ∧ 4 ≤ C.length + 2 * (C.toFinset ∩ T).card) ∧
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 8 ∧ 8 ≤ C.length + 2 * (C.toFinset ∩ T).card)) →
    ∃ (C : List W) (k : ℕ), 3 ≤ C.length ∧ 2 ≤ k ∧ C.Nodup ∧ C.IsChain Q.Adj ∧
      (∀ h : C ≠ [], Q.Adj (C.getLast h) (C.head h)) ∧
      C.length + (C.toFinset ∩ T).card ≤ 2 ^ k ∧
      2 ^ k ≤ C.length + 2 * (C.toFinset ∩ T).card

/-- Triangle-free connected cubic non-vertex-transitive `{C_3, C_4, C_8}`-free sub-goal equipped
with pentagon `5`-spoke collar + single-chord bound, hexagon `6`-spoke collar, `18 <= |V|` for
girth `>= 6`, McGee bound `24 <= |V|` for girth `>= 7`, and Moore bound `46 <= |V|` for
girth `>= 9`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ x, G.degree x = 3) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ¬ cycleGraph 4 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    Even (Fintype.card V) →
    14 ≤ Fintype.card V →
    (∀ c : (cycleGraph 5).Copy G, ∃ s : Fin 5 ↪ V,
      (∀ i j, c i ≠ s j) ∧
      (∀ i, G.Adj (c i) (s i)) ∧
      (∀ i : Fin 5, ¬ G.Adj (s i) (s (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (s i) (s (i + 2)) → G.Adj (s j) (s (j + 2)) → i = j)) →
    (¬ cycleGraph 5 ⊑ G → ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) →
        j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (¬ cycleGraph 5 ⊑ G → 18 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G → 24 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G → ¬ cycleGraph 7 ⊑ G → 46 ≤ Fintype.card V) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/- ### Shared Basic Helpers -/

section BasicHelpers

private lemma no_c4 {V : Type*} {G : SimpleGraph V} (hc4 : ¬ cycleGraph 4 ⊑ G)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    a = c ∨ b = d := by
  by_contra h
  push Not at h
  exact hc4 (OMA.R_Erdos64_erdos_64_R4.square_of_four hab hbc hcd hda h.1 h.2)

private lemma unique_common_nbr {V : Type*} {G : SimpleGraph V} (hc4 : ¬ cycleGraph 4 ⊑ G)
    {a b x y : V} (hab : a ≠ b)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hya : G.Adj y a) (hyb : G.Adj y b) :
    x = y := by
  rcases no_c4 hc4 hxa hya.symm hyb hxb.symm with h | h
  · exact h
  · exact absurd h hab

private lemma copy_eight_of_list {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 v6 v7 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4)
    (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (e70 : G.Adj v7 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    cycleGraph 8 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5, v6, v7]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45, e56, e67]) (by simpa using e70)
  simpa using hring

private lemma copy_six_of_list {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 v5 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e50 : G.Adj v5 v0)
    (hnd : ([v0, v1, v2, v3, v4, v5] : List V).Nodup) :
    cycleGraph 6 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4, v5]
    (by simp) hnd (by simp [e01, e12, e23, e34, e45]) (by simpa using e50)
  simpa using hring

private lemma copy_five_of_list {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using hring

private lemma even_card_of_cubic {W : Type*} [Fintype W] (Q : SimpleGraph W)
    [DecidableRel Q.Adj] (hdeg : ∀ w, Q.degree w = 3) : Even (Fintype.card W) := by
  have hsum := Q.sum_degrees_eq_twice_card_edges
  have h3 : ∑ w : W, Q.degree w = 3 * Fintype.card W := by
    calc ∑ w : W, Q.degree w = ∑ _w : W, 3 := Finset.sum_congr rfl (fun w _ => hdeg w)
      _ = 3 * Fintype.card W := by rw [Finset.sum_const, smul_eq_mul, Finset.card_univ]; ring
  rw [h3] at hsum
  exact ⟨Q.edgeFinset.card - Fintype.card W, by omega⟩

private lemma exists_third_nbr {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b) :
    ∃ w : V, G.Adj v w ∧ w ≠ a ∧ w ≠ b := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl <;> assumption
  have hlt : ({a, b} : Finset V).card < (G.neighborFinset v).card := by
    rw [Finset.card_pair hab, card_neighborFinset_eq_degree, hdeg v]
    decide
  rcases Finset.exists_mem_notMem_of_card_lt_card hlt with ⟨w, hw_mem, hw_not⟩
  refine ⟨w, (G.mem_neighborFinset v w).mp hw_mem, ?_, ?_⟩
  · exact fun h => hw_not (by simp [h])
  · exact fun h => hw_not (by simp [h])

end BasicHelpers

/- ### Section 1: Triangle-Contraction Quotient, Interval Cycle-Lifting, and 8 <= |W| -/

section TriangleContractionQuotient

/-- Concatenation of non-empty chains linked head-to-tail forms a chain. -/
private lemma isChain_flatten_of_links {V : Type*} (R : V → V → Prop) :
    ∀ (segs : List (List V)) (hne : ∀ s ∈ segs, s ≠ []),
      (∀ s ∈ segs, s.IsChain R) →
      (∀ i : ℕ, (hi : i + 1 < segs.length) →
        R ((segs[i]'(by omega)).getLast (hne _ (List.getElem_mem _)))
          ((segs[i + 1]'hi).head (hne _ (List.getElem_mem _)))) →
      segs.flatten.IsChain R
  | [], _, _, _ => List.isChain_nil
  | [s], _, hch, _ => by
      simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
      exact hch s (by simp)
  | s₁ :: s₂ :: rest, hne, hch, hlink => by
      simp only [List.flatten_cons]
      have hne_tail : ∀ s ∈ (s₂ :: rest), s ≠ [] :=
        fun s hs => hne s (List.mem_cons_of_mem _ hs)
      have hch_tail : ∀ s ∈ (s₂ :: rest), s.IsChain R :=
        fun s hs => hch s (List.mem_cons_of_mem _ hs)
      have hlink_tail : ∀ i : ℕ, (hi : i + 1 < (s₂ :: rest).length) →
          R (((s₂ :: rest)[i]'(by omega)).getLast (hne_tail _ (List.getElem_mem _)))
            (((s₂ :: rest)[i + 1]'hi).head (hne_tail _ (List.getElem_mem _))) := by
        intro i hi
        exact hlink (i + 1) (by simp only [List.length_cons] at hi ⊢; omega)
      have ih := isChain_flatten_of_links R (s₂ :: rest) hne_tail hch_tail hlink_tail
      rw [List.isChain_append]
      refine ⟨hch s₁ (by simp), ih, ?_⟩
      intro x hx y hy
      have hs1_ne : s₁ ≠ [] := hne s₁ (by simp)
      have hs2_ne : s₂ ≠ [] := hne s₂ (by simp)
      have hflat_ne : s₂ ++ rest.flatten ≠ [] :=
        List.append_ne_nil_of_left_ne_nil hs2_ne _
      rw [List.getLast?_eq_some_getLast hs1_ne, Option.mem_def, Option.some.injEq] at hx
      rw [List.head?_eq_some_head hflat_ne, Option.mem_def, Option.some.injEq] at hy
      have hhead_eq : (s₂ ++ rest.flatten).head hflat_ne = s₂.head hs2_ne :=
        List.head_append_of_ne_nil hs2_ne
      rw [← hx, ← hy, hhead_eq]
      exact hlink 0 (by simp)

private lemma head_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) : l₁.head h1 = l₂.head h2 := by
  subst h; rfl

private lemma getLast_eq_of_eq {α : Type*} {l₁ l₂ : List α} (h : l₁ = l₂)
    (h1 : l₁ ≠ []) (h2 : l₂ ≠ []) : l₁.getLast h1 = l₂.getLast h2 := by
  subst h; rfl

/-- Elimination of quotient orders `|W| ∈ {0, 2, 4, 6}` under the quotient cycle constraints. -/
private lemma quotient_card_ge_8 {W : Type*} [Fintype W] [DecidableEq W]
    (Q : SimpleGraph W) [DecidableRel Q.Adj] (T : Finset W)
    (hdeg : ∀ w, Q.degree w = 3)
    (hT_ne : T.Nonempty)
    (heven : Even (Fintype.card W))
    (_htri_T : ∀ a b c, Q.Adj a b → Q.Adj b c → Q.Adj c a → a ∈ T ∨ b ∈ T ∨ c ∈ T)
    (hforb : ∀ C : List W, 3 ≤ C.length → C.Nodup → C.IsChain Q.Adj →
      (∀ h : C ≠ [], Q.Adj (C.getLast h) (C.head h)) →
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 4 ∧ 4 ≤ C.length + 2 * (C.toFinset ∩ T).card) ∧
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 8 ∧ 8 ≤ C.length + 2 * (C.toFinset ∩ T).card)) :
    8 ≤ Fintype.card W := by
  obtain ⟨w₀, hw₀T⟩ := hT_ne
  have hN0_card : (Q.neighborFinset w₀).card = 3 :=
    (Q.card_neighborFinset_eq_degree w₀).trans (hdeg w₀)
  have hge4 : 4 ≤ Fintype.card W := by
    have h4 : (insert w₀ (Q.neighborFinset w₀)).card = 4 := by
      rw [Finset.card_insert_of_notMem (Q.notMem_neighborFinset_self w₀), hN0_card]
    have hle := Finset.card_le_card (Finset.subset_univ (insert w₀ (Q.neighborFinset w₀)))
    rw [h4, Finset.card_univ] at hle
    exact hle
  -- Helper: every simple 4-cycle [a, b, c, d] in Q has iv a + iv b + iv c + iv d = 1
  let iv : W → ℕ := fun z => if z ∈ T then 1 else 0
  have hc4_one : ∀ a b c d : W,
      ([a, b, c, d] : List W).Nodup →
      Q.Adj a b → Q.Adj b c → Q.Adj c d → Q.Adj d a →
      iv a + iv b + iv c + iv d = 1 := by
    intro a b c d hnd hab hbc hcd hda
    have hch : ([a, b, c, d] : List W).IsChain Q.Adj := by
      simp [hab, hbc, hcd]
    have hf := hforb [a, b, c, d] (by simp) hnd hch (by intro _; exact hda)
    simp only [List.length_cons, List.length_nil] at hf
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnd
    rcases hnd with ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩
    have htf : ([a, b, c, d] : List W).toFinset = {a, b, c, d} := by
      ext z; simp
    have hcard_eq : (([a, b, c, d] : List W).toFinset ∩ T).card = iv a + iv b + iv c + iv d := by
      rw [htf, ← Finset.filter_mem_eq_inter, Finset.card_filter]
      rw [Finset.sum_insert (by simp [hab_ne, hac_ne, had_ne]),
        Finset.sum_insert (by simp [hbc_ne, hbd_ne]),
        Finset.sum_insert (by simp [hcd_ne]), Finset.sum_singleton]
      dsimp [iv]; omega
    rw [hcard_eq] at hf
    have ha_le : iv a ≤ 1 := by dsimp [iv]; split_ifs <;> omega
    have hb_le : iv b ≤ 1 := by dsimp [iv]; split_ifs <;> omega
    have hc_le : iv c ≤ 1 := by dsimp [iv]; split_ifs <;> omega
    have hd_le : iv d ≤ 1 := by dsimp [iv]; split_ifs <;> omega
    omega
  -- Eliminate |W| = 4
  have hne4 : Fintype.card W ≠ 4 := by
    intro h4
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hN0_eq⟩ := Finset.card_eq_three.mp hN0_card
    have hw_ne1 : w₀ ≠ u₁ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hw_ne2 : w₀ ≠ u₂ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hw_ne3 : w₀ ≠ u₃ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hadj_w1 : Q.Adj w₀ u₁ := (Q.mem_neighborFinset w₀ u₁).mp (by rw [hN0_eq]; simp)
    have hadj_w2 : Q.Adj w₀ u₂ := (Q.mem_neighborFinset w₀ u₂).mp (by rw [hN0_eq]; simp)
    have hadj_w3 : Q.Adj w₀ u₃ := (Q.mem_neighborFinset w₀ u₃).mp (by rw [hN0_eq]; simp)
    have huniv4 : (Finset.univ : Finset W) = {w₀, u₁, u₂, u₃} := by
      symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, h4,
        Finset.card_insert_of_notMem (by simp [hw_ne1, hw_ne2, hw_ne3]),
        Finset.card_insert_of_notMem (by simp [hu12, hu13]),
        Finset.card_insert_of_notMem (by simp [hu23]), Finset.card_singleton]
    -- Every vertex x has Q.neighborFinset x = Finset.univ.erase x
    have hK4 : ∀ x y : W, x ≠ y → Q.Adj x y := by
      intro x y hxy
      have hsub : Q.neighborFinset x ⊆ Finset.univ.erase x :=
        fun z hz => Finset.mem_erase.mpr ⟨((Q.mem_neighborFinset x z).mp hz).ne.symm, Finset.mem_univ z⟩
      have heq : Q.neighborFinset x = Finset.univ.erase x := by
        apply Finset.eq_of_subset_of_card_le hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, h4,
          Q.card_neighborFinset_eq_degree x, hdeg x]
      exact (Q.mem_neighborFinset x y).mp (by rw [heq]; exact Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩)
    -- 3-cycle [w₀, u₁, u₂] forces iv w₀ + iv u₁ + iv u₂ ≥ 2
    have h3_nd : ([w₀, u₁, u₂] : List W).Nodup := by
      simp [hw_ne1, hw_ne2, hu12]
    have h3_forb := (hforb [w₀, u₁, u₂] (by simp) h3_nd
      (by simp [hadj_w1, hK4 u₁ u₂ hu12]) (by intro _; exact hadj_w2.symm)).1
    have h3_tf : ([w₀, u₁, u₂] : List W).toFinset = {w₀, u₁, u₂} := by ext z; simp
    have h3_card : (([w₀, u₁, u₂] : List W).toFinset ∩ T).card = iv w₀ + iv u₁ + iv u₂ := by
      rw [h3_tf, ← Finset.filter_mem_eq_inter, Finset.card_filter,
        Finset.sum_insert (by simp [hw_ne1, hw_ne2]),
        Finset.sum_insert (by simp [hu12]), Finset.sum_singleton]
      dsimp [iv]; omega
    simp only [List.length_cons, List.length_nil, h3_card] at h3_forb
    have hw₀_iv : iv w₀ = 1 := if_pos hw₀T
    -- 4-cycle [w₀, u₁, u₂, u₃] gives iv w₀ + iv u₁ + iv u₂ + iv u₃ = 1, contradiction!
    have h4_nd : ([w₀, u₁, u₂, u₃] : List W).Nodup := by
      simp [hw_ne1, hw_ne2, hw_ne3, hu12, hu13, hu23]
    have h4_eq := hc4_one w₀ u₁ u₂ u₃ h4_nd hadj_w1 (hK4 u₁ u₂ hu12) (hK4 u₂ u₃ hu23) hadj_w3.symm
    omega
  -- Eliminate |W| = 6
  have hne6 : Fintype.card W ≠ 6 := by
    intro h6
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hN0_eq⟩ := Finset.card_eq_three.mp hN0_card
    have hw_ne1 : w₀ ≠ u₁ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hw_ne2 : w₀ ≠ u₂ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hw_ne3 : w₀ ≠ u₃ := fun h => Q.notMem_neighborFinset_self w₀ (by rw [hN0_eq, ← h]; simp)
    have hadj_w1 : Q.Adj w₀ u₁ := (Q.mem_neighborFinset w₀ u₁).mp (by rw [hN0_eq]; simp)
    have hadj_w2 : Q.Adj w₀ u₂ := (Q.mem_neighborFinset w₀ u₂).mp (by rw [hN0_eq]; simp)
    have hadj_w3 : Q.Adj w₀ u₃ := (Q.mem_neighborFinset w₀ u₃).mp (by rw [hN0_eq]; simp)
    let B1 : Finset W := insert w₀ (Q.neighborFinset w₀)
    have hB1_card : B1.card = 4 := by
      dsimp [B1]
      rw [Finset.card_insert_of_notMem (Q.notMem_neighborFinset_self w₀), hN0_card]
    have hR_card : (Finset.univ \ B1).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B1), Finset.card_univ, h6, hB1_card]
    obtain ⟨r₁, r₂, hr12, hR_eq⟩ := Finset.card_eq_two.mp hR_card
    have hr1_not : r₁ ∉ B1 := (Finset.mem_sdiff.mp (by rw [hR_eq]; simp : r₁ ∈ Finset.univ \ B1)).2
    have hr2_not : r₂ ∉ B1 := (Finset.mem_sdiff.mp (by rw [hR_eq]; simp : r₂ ∈ Finset.univ \ B1)).2
    have hr1_ne_w : r₁ ≠ w₀ := fun h => hr1_not (h ▸ Finset.mem_insert_self _ _)
    have hr2_ne_w : r₂ ≠ w₀ := fun h => hr2_not (h ▸ Finset.mem_insert_self _ _)
    have hr1_not_N0 : ¬ Q.Adj w₀ r₁ :=
      fun h => hr1_not (Finset.mem_insert_of_mem ((Q.mem_neighborFinset w₀ r₁).mpr h))
    have hr2_not_N0 : ¬ Q.Adj w₀ r₂ :=
      fun h => hr2_not (Finset.mem_insert_of_mem ((Q.mem_neighborFinset w₀ r₂).mpr h))
    have hr_ne_u : ∀ r ∈ ({r₁, r₂} : Finset W), ∀ u ∈ Q.neighborFinset w₀, r ≠ u := by
      intro r hr u hu hru
      rw [← hR_eq, Finset.mem_sdiff] at hr
      exact hr.2 (hru ▸ Finset.mem_insert_of_mem hu)
    have hr1_u1 : r₁ ≠ u₁ := hr_ne_u r₁ (by simp) u₁ (by rw [hN0_eq]; simp)
    have hr1_u2 : r₁ ≠ u₂ := hr_ne_u r₁ (by simp) u₂ (by rw [hN0_eq]; simp)
    have hr1_u3 : r₁ ≠ u₃ := hr_ne_u r₁ (by simp) u₃ (by rw [hN0_eq]; simp)
    have hr2_u1 : r₂ ≠ u₁ := hr_ne_u r₂ (by simp) u₁ (by rw [hN0_eq]; simp)
    have hr2_u2 : r₂ ≠ u₂ := hr_ne_u r₂ (by simp) u₂ (by rw [hN0_eq]; simp)
    have hr2_u3 : r₂ ≠ u₃ := hr_ne_u r₂ (by simp) u₃ (by rw [hN0_eq]; simp)
    have huniv_mem : ∀ z : W, z = w₀ ∨ z ∈ Q.neighborFinset w₀ ∨ z = r₁ ∨ z = r₂ := by
      intro z
      by_cases hz : z ∈ B1
      · rcases Finset.mem_insert.mp hz with rfl | hzN
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hzN)
      · have hzR : z ∈ Finset.univ \ B1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩
        rw [hR_eq] at hzR
        rcases Finset.mem_insert.mp hzR with rfl | h2
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp h2)))
    by_cases hrr : Q.Adj r₁ r₂
    · -- Prism case: Q.Adj r₁ r₂
      let A1 : Finset W := (Q.neighborFinset w₀).filter (Q.Adj r₁)
      let A2 : Finset W := (Q.neighborFinset w₀).filter (Q.Adj r₂)
      have hA1_eq : Q.neighborFinset r₁ = insert r₂ A1 := by
        ext z
        constructor
        · intro hrz_mem
          have hrz : Q.Adj r₁ z := (Q.mem_neighborFinset r₁ z).mp hrz_mem
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; exact absurd hrz.symm hr1_not_N0
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzN, hrz⟩)
          · subst z; exact absurd hrz (Q.loopless.irrefl r₁)
          · subst z; exact Finset.mem_insert_self _ _
        · intro hz_ins
          rw [Q.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz_ins with hzr2 | hzA
          · subst z; exact hrr
          · exact (Finset.mem_filter.mp hzA).2
      have hA2_eq : Q.neighborFinset r₂ = insert r₁ A2 := by
        ext z
        constructor
        · intro hrz_mem
          have hrz : Q.Adj r₂ z := (Q.mem_neighborFinset r₂ z).mp hrz_mem
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; exact absurd hrz.symm hr2_not_N0
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hzN, hrz⟩)
          · subst z; exact Finset.mem_insert_self _ _
          · subst z; exact absurd hrz (Q.loopless.irrefl r₂)
        · intro hz_ins
          rw [Q.mem_neighborFinset]
          rcases Finset.mem_insert.mp hz_ins with hzr1 | hzA
          · subst z; exact hrr.symm
          · exact (Finset.mem_filter.mp hzA).2
      have hr2_not_A1 : r₂ ∉ A1 := fun h => hr2_not (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
      have hr1_not_A2 : r₁ ∉ A2 := fun h => hr1_not (Finset.mem_insert_of_mem (Finset.mem_filter.mp h).1)
      have hA1_card : A1.card = 2 := by
        have hc := (Q.card_neighborFinset_eq_degree r₁).trans (hdeg r₁)
        rw [hA1_eq, Finset.card_insert_of_notMem hr2_not_A1] at hc; omega
      have hA2_card : A2.card = 2 := by
        have hc := (Q.card_neighborFinset_eq_degree r₂).trans (hdeg r₂)
        rw [hA2_eq, Finset.card_insert_of_notMem hr1_not_A2] at hc; omega
      have hA_u_le : (A1 ∪ A2).card ≤ 3 := by
        have hsub : A1 ∪ A2 ⊆ Q.neighborFinset w₀ :=
          Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        exact (Finset.card_le_card hsub).trans hN0_card.le
      have hA_i_ge1 : 1 ≤ (A1 ∩ A2).card := by
        have := Finset.card_union_add_card_inter A1 A2; omega
      have hA_i_le2 : (A1 ∩ A2).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_left).trans hA1_card.le
      by_cases hi2 : (A1 ∩ A2).card = 2
      · -- A1 = A2: the unused neighbor u_om in N(w₀) \ A1 forces degree 4 on A1!
        have hA1_eq_A2 : A1 = A2 := by
          have h1 : A1 ∩ A2 = A1 := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : A1 ∩ A2 = A2 := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact h1.symm.trans h2
        have hom_card : (Q.neighborFinset w₀ \ A1).card = 1 := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hN0_card, hA1_card]
        obtain ⟨u_om, hu_om_eq⟩ := Finset.card_eq_one.mp hom_card
        have hu_om_mem : u_om ∈ Q.neighborFinset w₀ \ A1 := by rw [hu_om_eq]; simp
        rcases Finset.mem_sdiff.mp hu_om_mem with ⟨hu_om_N0, hu_om_notA1⟩
        have hnot_r1_om : ¬ Q.Adj r₁ u_om := fun h => hu_om_notA1 (Finset.mem_filter.mpr ⟨hu_om_N0, h⟩)
        have hnot_r2_om : ¬ Q.Adj r₂ u_om := by
          intro h; rw [hA1_eq_A2] at hu_om_notA1
          exact hu_om_notA1 (Finset.mem_filter.mpr ⟨hu_om_N0, h⟩)
        have hom_sub : Q.neighborFinset u_om ⊆ insert w₀ A1 := by
          intro z hz
          have hoz : Q.Adj u_om z := (Q.mem_neighborFinset u_om z).mp hz
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem ?_
            by_contra hz_notA1
            have : z ∈ Q.neighborFinset w₀ \ A1 := Finset.mem_sdiff.mpr ⟨hzN, hz_notA1⟩
            rw [hu_om_eq, Finset.mem_singleton] at this
            exact Q.loopless.irrefl u_om (this ▸ hoz)
          · subst z; exact absurd hoz.symm hnot_r1_om
          · subst z; exact absurd hoz.symm hnot_r2_om
        have hom_eq : Q.neighborFinset u_om = insert w₀ A1 := by
          apply Finset.eq_of_subset_of_card_le hom_sub
          rw [Finset.card_insert_of_notMem
            (fun h => Q.notMem_neighborFinset_self w₀ (Finset.mem_filter.mp h).1),
            hA1_card, Q.card_neighborFinset_eq_degree u_om, hdeg u_om]
        obtain ⟨v_a, hv_a_A1⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
        have hv_a_A2 : v_a ∈ A2 := hA1_eq_A2 ▸ hv_a_A1
        have hadj_va_w : Q.Adj v_a w₀ := ((Q.mem_neighborFinset w₀ v_a).mp (Finset.mem_filter.mp hv_a_A1).1).symm
        have hadj_va_r1 : Q.Adj v_a r₁ := (Finset.mem_filter.mp hv_a_A1).2.symm
        have hadj_va_r2 : Q.Adj v_a r₂ := (Finset.mem_filter.mp hv_a_A2).2.symm
        have hadj_va_om : Q.Adj v_a u_om := by
          have : v_a ∈ Q.neighborFinset u_om := by rw [hom_eq]; exact Finset.mem_insert_of_mem hv_a_A1
          exact ((Q.mem_neighborFinset u_om v_a).mp this).symm
        have h4_sub : ({w₀, r₁, r₂, u_om} : Finset W) ⊆ Q.neighborFinset v_a := by
          intro z hz
          rw [Q.mem_neighborFinset]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        have hw_ne_om : w₀ ≠ u_om := fun h => Q.notMem_neighborFinset_self w₀ (h ▸ hu_om_N0)
        have hr1_ne_om : r₁ ≠ u_om := hr_ne_u r₁ (by simp) u_om hu_om_N0
        have hr2_ne_om : r₂ ≠ u_om := hr_ne_u r₂ (by simp) u_om hu_om_N0
        have hcard4 : ({w₀, r₁, r₂, u_om} : Finset W).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hr1_ne_w.symm, hr2_ne_w.symm, hw_ne_om]),
            Finset.card_insert_of_notMem (by simp [hr12, hr1_ne_om]),
            Finset.card_insert_of_notMem (by simp [hr2_ne_om]), Finset.card_singleton]
        have hle := Finset.card_le_card h4_sub
        rw [hcard4, Q.card_neighborFinset_eq_degree v_a, hdeg v_a] at hle
        omega
      · -- (A1 ∩ A2).card = 1: Prism K_3 □ K_2 -> three 4-cycles give 2 * sum iv = 3!
        have hi1 : (A1 ∩ A2).card = 1 := by omega
        obtain ⟨v_m, hv_m_eq⟩ := Finset.card_eq_one.mp hi1
        have hv_m_in : v_m ∈ A1 ∩ A2 := by rw [hv_m_eq]; simp
        rcases Finset.mem_inter.mp hv_m_in with ⟨hvm_A1, hvm_A2⟩
        have hv1_card : (A1.erase v_m).card = 1 := by rw [Finset.card_erase_of_mem hvm_A1, hA1_card]
        have hv2_card : (A2.erase v_m).card = 1 := by rw [Finset.card_erase_of_mem hvm_A2, hA2_card]
        obtain ⟨v₁, hv₁_eq⟩ := Finset.card_eq_one.mp hv1_card
        obtain ⟨v₂, hv₂_eq⟩ := Finset.card_eq_one.mp hv2_card
        have hv₁_er : v₁ ∈ A1.erase v_m := by rw [hv₁_eq]; simp
        have hv₂_er : v₂ ∈ A2.erase v_m := by rw [hv₂_eq]; simp
        rcases Finset.mem_erase.mp hv₁_er with ⟨hv1_ne_vm, hv1_A1⟩
        rcases Finset.mem_erase.mp hv₂_er with ⟨hv2_ne_vm, hv2_A2⟩
        have hv1_not_A2 : v₁ ∉ A2 := by
          intro h; have : v₁ ∈ A1 ∩ A2 := Finset.mem_inter.mpr ⟨hv1_A1, h⟩
          rw [hv_m_eq, Finset.mem_singleton] at this; exact hv1_ne_vm this
        have hv1_ne_v2 : v₁ ≠ v₂ := fun h => hv1_not_A2 (h ▸ hv2_A2)
        have hvm_N0 : v_m ∈ Q.neighborFinset w₀ := (Finset.mem_filter.mp hvm_A1).1
        have hv1_N0 : v₁ ∈ Q.neighborFinset w₀ := (Finset.mem_filter.mp hv1_A1).1
        have hv2_N0 : v₂ ∈ Q.neighborFinset w₀ := (Finset.mem_filter.mp hv2_A2).1
        -- v_m has neighbors {w₀, r₁, r₂}, hence ¬ Q.Adj v_m v₁
        have hvm_nbr : Q.neighborFinset v_m = {w₀, r₁, r₂} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rw [Q.mem_neighborFinset]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hzw | hzr1 | hzr2
            · subst z; exact ((Q.mem_neighborFinset w₀ v_m).mp hvm_N0).symm
            · subst z; exact (Finset.mem_filter.mp hvm_A1).2.symm
            · subst z; exact (Finset.mem_filter.mp hvm_A2).2.symm
          · rw [Q.card_neighborFinset_eq_degree v_m, hdeg v_m,
              Finset.card_insert_of_notMem (by simp [hr1_ne_w.symm, hr2_ne_w.symm]),
              Finset.card_pair hr12]
        have hnot_vm_v1 : ¬ Q.Adj v_m v₁ := by
          intro h
          have : v₁ ∈ Q.neighborFinset v_m := (Q.mem_neighborFinset v_m v₁).mpr h
          rw [hvm_nbr] at this
          simp only [Finset.mem_insert, Finset.mem_singleton] at this
          rcases this with hv1w | hv1r1 | hv1r2
          · exact Q.notMem_neighborFinset_self w₀ (hv1w ▸ hv1_N0)
          · exact (hr_ne_u r₁ (by simp) v₁ hv1_N0) hv1r1.symm
          · exact (hr_ne_u r₂ (by simp) v₁ hv1_N0) hv1r2.symm
        -- v₁ has degree 3 inside {w₀, r₁, v₂}, so Q.Adj v₁ v₂!
        have hv1_sub : Q.neighborFinset v₁ ⊆ {w₀, r₁, v₂} := by
          intro z hz
          have hv1z : Q.Adj v₁ z := (Q.mem_neighborFinset v₁ z).mp hz
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; simp
          · have hN0_3 : Q.neighborFinset w₀ = {v_m, v₁, v₂} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl | rfl <;> assumption
              · rw [hN0_card, Finset.card_insert_of_notMem (by simp [hv1_ne_vm.symm, hv2_ne_vm.symm]),
                  Finset.card_pair hv1_ne_v2]
            rw [hN0_3] at hzN
            simp only [Finset.mem_insert, Finset.mem_singleton] at hzN
            rcases hzN with hzm | hzv1 | hzv2
            · subst z; exact absurd hv1z.symm hnot_vm_v1
            · subst z; exact absurd hv1z (Q.loopless.irrefl v₁)
            · subst z; simp
          · subst z; simp
          · subst z; exact absurd hv1z.symm (fun h => hv1_not_A2 (Finset.mem_filter.mpr ⟨hv1_N0, h⟩))
        have hv1_eq_nbr : Q.neighborFinset v₁ = {w₀, r₁, v₂} := by
          apply Finset.eq_of_subset_of_card_le hv1_sub
          have hw_ne_v2 : w₀ ≠ v₂ := fun h => Q.notMem_neighborFinset_self w₀ (h ▸ hv2_N0)
          have hr1_ne_v2 : r₁ ≠ v₂ := hr_ne_u r₁ (by simp) v₂ hv2_N0
          rw [Q.card_neighborFinset_eq_degree v₁, hdeg v₁,
            Finset.card_insert_of_notMem (by simp [hr1_ne_w.symm, hw_ne_v2]),
            Finset.card_pair hr1_ne_v2]
        have hadj_v1_v2 : Q.Adj v₁ v₂ :=
          (Q.mem_neighborFinset v₁ v₂).mp (by rw [hv1_eq_nbr]; simp)
        -- Three 4-cycles: [w₀, v₁, r₁, v_m], [v₁, v₂, r₂, r₁], [v₂, w₀, v_m, r₂]
        have hw_ne_vm : w₀ ≠ v_m := fun h => Q.notMem_neighborFinset_self w₀ (h ▸ hvm_N0)
        have hw_ne_v1 : w₀ ≠ v₁ := fun h => Q.notMem_neighborFinset_self w₀ (h ▸ hv1_N0)
        have hw_ne_v2 : w₀ ≠ v₂ := fun h => Q.notMem_neighborFinset_self w₀ (h ▸ hv2_N0)
        have hr1_ne_vm : r₁ ≠ v_m := hr_ne_u r₁ (by simp) v_m hvm_N0
        have hr1_ne_v1 : r₁ ≠ v₁ := hr_ne_u r₁ (by simp) v₁ hv1_N0
        have hr1_ne_v2 : r₁ ≠ v₂ := hr_ne_u r₁ (by simp) v₂ hv2_N0
        have hr2_ne_vm : r₂ ≠ v_m := hr_ne_u r₂ (by simp) v_m hvm_N0
        have hr2_ne_v1 : r₂ ≠ v₁ := hr_ne_u r₂ (by simp) v₁ hv1_N0
        have hr2_ne_v2 : r₂ ≠ v₂ := hr_ne_u r₂ (by simp) v₂ hv2_N0
        have eq1 := hc4_one w₀ v₁ r₁ v_m
          (by simp [hw_ne_v1, hr1_ne_w.symm, hw_ne_vm, hr1_ne_v1.symm, hv1_ne_vm, hr1_ne_vm])
          ((Q.mem_neighborFinset w₀ v₁).mp hv1_N0)
          (Finset.mem_filter.mp hv1_A1).2.symm
          (Finset.mem_filter.mp hvm_A1).2
          ((Q.mem_neighborFinset w₀ v_m).mp hvm_N0).symm
        have eq2 := hc4_one v₁ v₂ r₂ r₁
          (by simp [hv1_ne_v2, hr2_ne_v1.symm, hr1_ne_v1.symm, hr2_ne_v2.symm, hr1_ne_v2.symm, hr12.symm])
          hadj_v1_v2
          (Finset.mem_filter.mp hv2_A2).2.symm
          hrr.symm
          (Finset.mem_filter.mp hv1_A1).2
        have eq3 := hc4_one v₂ w₀ v_m r₂
          (by simp [hw_ne_v2.symm, hv2_ne_vm, hr2_ne_v2.symm, hw_ne_vm, hr2_ne_w.symm, hr2_ne_vm.symm])
          ((Q.mem_neighborFinset w₀ v₂).mp hv2_N0).symm
          ((Q.mem_neighborFinset w₀ v_m).mp hvm_N0)
          (Finset.mem_filter.mp hvm_A2).2.symm
          (Finset.mem_filter.mp hv2_A2).2
        omega
    · -- K_{3, 3} case: ¬ Q.Adj r₁ r₂ -> N(r₁) = N(r₂) = {u₁, u₂, u₃}
      have hr1_eq : Q.neighborFinset r₁ = Q.neighborFinset w₀ := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          have hrz : Q.Adj r₁ z := (Q.mem_neighborFinset r₁ z).mp hz
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; exact absurd hrz.symm hr1_not_N0
          · exact hzN
          · subst z; exact absurd hrz (Q.loopless.irrefl r₁)
          · subst z; exact absurd hrz hrr
        · rw [hN0_card, Q.card_neighborFinset_eq_degree r₁, hdeg r₁]
      have hr2_eq : Q.neighborFinset r₂ = Q.neighborFinset w₀ := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          have hrz : Q.Adj r₂ z := (Q.mem_neighborFinset r₂ z).mp hz
          rcases huniv_mem z with hzw | hzN | hzr1 | hzr2
          · subst z; exact absurd hrz.symm hr2_not_N0
          · exact hzN
          · subst z; exact absurd hrz.symm hrr
          · subst z; exact absurd hrz (Q.loopless.irrefl r₂)
        · rw [hN0_card, Q.card_neighborFinset_eq_degree r₂, hdeg r₂]
      have hadj_r1 : ∀ u ∈ Q.neighborFinset w₀, Q.Adj r₁ u :=
        fun u hu => (Q.mem_neighborFinset r₁ u).mp (hr1_eq.symm ▸ hu)
      have hadj_r2 : ∀ u ∈ Q.neighborFinset w₀, Q.Adj r₂ u :=
        fun u hu => (Q.mem_neighborFinset r₂ u).mp (hr2_eq.symm ▸ hu)
      have hu1N : u₁ ∈ Q.neighborFinset w₀ := by rw [hN0_eq]; simp
      have hu2N : u₂ ∈ Q.neighborFinset w₀ := by rw [hN0_eq]; simp
      have hu3N : u₃ ∈ Q.neighborFinset w₀ := by rw [hN0_eq]; simp
      have eq1 := hc4_one w₀ u₁ r₁ u₂
        (by simp [hw_ne1, hr1_ne_w.symm, hw_ne2, hr1_u1.symm, hu12, hr1_u2])
        hadj_w1 (hadj_r1 u₁ hu1N).symm (hadj_r1 u₂ hu2N) hadj_w2.symm
      have eq2 := hc4_one r₁ u₂ r₂ u₃
        (by simp [hr1_u2, hr12, hr1_u3, hr2_u2.symm, hu23, hr2_u3])
        (hadj_r1 u₂ hu2N) (hadj_r2 u₂ hu2N).symm (hadj_r2 u₃ hu3N) (hadj_r1 u₃ hu3N).symm
      have eq3 := hc4_one r₂ u₃ w₀ u₁
        (by simp [hr2_u3, hr2_ne_w, hr2_u1, hw_ne3.symm, hu13.symm, hw_ne1])
        (hadj_r2 u₃ hu3N) hadj_w3.symm hadj_w1 (hadj_r2 u₁ hu1N).symm
      omega
  rcases heven with ⟨k, hk⟩
  omega

/-- Main triangle-contraction theorem: given `H1`, any connected cubic `{C_4, C_8}`-free graph `G`
on `|V| >= 12` containing a triangle has a `2 ^ k`-cycle (`k >= 2`). -/
private lemma pow2_cycle_of_triangle_cubic (hH1 : H1)
    {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected)
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (h12 : 12 ≤ Fintype.card V)
    (htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  let Tset : Finset (Finset V) :=
    (Finset.univ.powersetCard 3).filter (fun Δ => ∀ x ∈ Δ, ∀ y ∈ Δ, x ≠ y → G.Adj x y)
  have hT_card3 : ∀ {Δ : Finset V}, Δ ∈ Tset → Δ.card = 3 :=
    fun h => (Finset.mem_powersetCard.mp (Finset.mem_filter.mp h).1).2
  have hT_adj : ∀ {Δ : Finset V}, Δ ∈ Tset → ∀ {x y : V}, x ∈ Δ → y ∈ Δ → x ≠ y → G.Adj x y :=
    fun h _ _ hx hy hxy => (Finset.mem_filter.mp h).2 _ hx _ hy hxy
  have hmk_tri : ∀ {a b c : V}, G.Adj a b → G.Adj b c → G.Adj c a → {a, b, c} ∈ Tset := by
    intro a b c hab hbc hca
    rw [Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
    · rw [Finset.card_insert_of_notMem (by simp [hab.ne, hca.ne.symm]),
        Finset.card_pair hbc.ne]
    · intro x hx y hy hxy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact hab
      · exact hca.symm
      · exact hab.symm
      · exact absurd rfl hxy
      · exact hbc
      · exact hca
      · exact hbc.symm
      · exact absurd rfl hxy
  have hTset_ne : Tset.Nonempty := by
    rcases htri with ⟨a, b, c, hab, hbc, hca⟩
    exact ⟨{a, b, c}, hmk_tri hab hbc hca⟩
  -- Distinct triangles in Tset are vertex-disjoint!
  have hTset_disj : ∀ {Δ₁ Δ₂ : Finset V}, Δ₁ ∈ Tset → Δ₂ ∈ Tset → Δ₁ ≠ Δ₂ → Disjoint Δ₁ Δ₂ := by
    intro Δ₁ Δ₂ h1 h2 hne
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne_emp
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne_emp
    rcases Finset.mem_inter.mp hv with ⟨hv1, hv2⟩
    by_cases hi2 : 2 ≤ (Δ₁ ∩ Δ₂).card
    · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv]; omega)
      rcases Finset.mem_erase.mp hu with ⟨huv, hu_int⟩
      rcases Finset.mem_inter.mp hu_int with ⟨hu1, hu2⟩
      have hrem1 : ((Δ₁.erase v).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, hu1⟩),
          Finset.card_erase_of_mem hv1, hT_card3 h1]
      have hrem2 : ((Δ₂.erase v).erase u).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv, hu2⟩),
          Finset.card_erase_of_mem hv2, hT_card3 h2]
      obtain ⟨x₁, hx₁_eq⟩ := Finset.card_eq_one.mp hrem1
      obtain ⟨x₂, hx₂_eq⟩ := Finset.card_eq_one.mp hrem2
      have hx₁_in : x₁ ∈ (Δ₁.erase v).erase u := by rw [hx₁_eq]; simp
      have hx₂_in : x₂ ∈ (Δ₂.erase v).erase u := by rw [hx₂_eq]; simp
      rcases Finset.mem_erase.mp hx₁_in with ⟨hx1u, hx1_ev⟩
      rcases Finset.mem_erase.mp hx1_ev with ⟨hx1v, hx1_1⟩
      rcases Finset.mem_erase.mp hx₂_in with ⟨hx2u, hx2_ev⟩
      rcases Finset.mem_erase.mp hx2_ev with ⟨hx2v, hx2_2⟩
      have hx12_eq : x₁ = x₂ := unique_common_nbr hc4 huv
        (hT_adj h1 hx1_1 hu1 hx1u) (hT_adj h1 hx1_1 hv1 hx1v)
        (hT_adj h2 hx2_2 hu2 hx2u) (hT_adj h2 hx2_2 hv2 hx2v)
      apply hne
      have hd1 : Δ₁ = insert v (insert u {x₁}) := by
        rw [← hx₁_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv, hu1⟩),
          Finset.insert_erase hv1]
      have hd2 : Δ₂ = insert v (insert u {x₂}) := by
        rw [← hx₂_eq, Finset.insert_erase (Finset.mem_erase.mpr ⟨huv, hu2⟩),
          Finset.insert_erase hv2]
      rw [hd1, hd2, hx12_eq]
    · have hdisj_er : Disjoint (Δ₁.erase v) (Δ₂.erase v) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hvz_ne : z ≠ v := (Finset.mem_erase.mp hz1).1
        have hsub2 : ({v, z} : Finset V) ⊆ Δ₁ ∩ Δ₂ := by
          intro y hy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl
          · exact hv
          · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
        have hc2 := Finset.card_le_card hsub2
        rw [Finset.card_pair hvz_ne.symm] at hc2
        omega
      have hunion_sub : (Δ₁.erase v) ∪ (Δ₂.erase v) ⊆ G.neighborFinset v := by
        intro z hz
        rw [G.mem_neighborFinset]
        rcases Finset.mem_union.mp hz with hz1 | hz2
        · exact hT_adj h1 hv1 (Finset.mem_of_mem_erase hz1) (Finset.mem_erase.mp hz1).1.symm
        · exact hT_adj h2 hv2 (Finset.mem_of_mem_erase hz2) (Finset.mem_erase.mp hz2).1.symm
      have hc4_le := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj_er, Finset.card_erase_of_mem hv1,
        Finset.card_erase_of_mem hv2, hT_card3 h1, hT_card3 h2,
        G.card_neighborFinset_eq_degree v, hdeg v] at hc4_le
      omega
  -- Partition V into Blocks = Tset ∪ Sing
  let V_tri : Finset V := Tset.biUnion (fun Δ => Δ)
  let Sing : Finset (Finset V) := (Finset.univ \ V_tri).image (fun v => ({v} : Finset V))
  let Blocks : Finset (Finset V) := Tset ∪ Sing
  have hS_card1 : ∀ {S : Finset V}, S ∈ Sing → S.card = 1 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨v, _, rfl⟩
    exact Finset.card_singleton v
  have hTS_disj : Disjoint Tset Sing := by
    rw [Finset.disjoint_left]
    intro B hBT hBS
    have h3 := hT_card3 hBT; have h1 := hS_card1 hBS; omega
  have hBlocks_disj : ∀ {B₁ B₂ : Finset V}, B₁ ∈ Blocks → B₂ ∈ Blocks → B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro B₁ B₂ hB1 hB2 hne
    rcases Finset.mem_union.mp hB1 with h1T | h1S <;> rcases Finset.mem_union.mp hB2 with h2T | h2S
    · exact hTset_disj h1T h2T hne
    · rcases Finset.mem_image.mp h2S with ⟨v, hv, rfl⟩
      rw [Finset.disjoint_singleton_right]
      intro hvB1
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨B₁, h1T, hvB1⟩)
    · rcases Finset.mem_image.mp h1S with ⟨v, hv, rfl⟩
      rw [Finset.disjoint_singleton_left]
      intro hvB2
      exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_biUnion.mpr ⟨B₂, h2T, hvB2⟩)
    · rcases Finset.mem_image.mp h1S with ⟨v₁, _, rfl⟩
      rcases Finset.mem_image.mp h2S with ⟨v₂, _, rfl⟩
      rw [Finset.disjoint_singleton]
      exact fun h => hne (congrArg _ h)
  have hex_blk : ∀ x : V, ∃ B : ↥Blocks, x ∈ B.val := by
    intro x
    by_cases hx : x ∈ V_tri
    · rcases Finset.mem_biUnion.mp hx with ⟨Δ, hΔ, hxΔ⟩
      exact ⟨⟨Δ, Finset.mem_union_left _ hΔ⟩, hxΔ⟩
    · have hxS : ({x} : Finset V) ∈ Sing :=
        Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩)
      exact ⟨⟨{x}, Finset.mem_union_right _ hxS⟩, Finset.mem_singleton_self x⟩
  let blk : V → ↥Blocks := fun x => Classical.choose (hex_blk x)
  have hblk_mem : ∀ x : V, x ∈ (blk x).val := fun x => Classical.choose_spec (hex_blk x)
  have hblk_uniq : ∀ (x : V) (B : ↥Blocks), x ∈ B.val ↔ B = blk x := by
    intro x B
    constructor
    · intro hxB
      by_contra hne
      exact Finset.disjoint_left.mp
        (hBlocks_disj B.property (blk x).property (Subtype.coe_ne_coe.mpr hne))
        hxB (hblk_mem x)
    · rintro rfl; exact hblk_mem x
  -- Cardinality equation: Fintype.card V = Fintype.card ↥Blocks + 2 * Tset.card
  have hV_tri_card : V_tri.card = 3 * Tset.card := by
    dsimp [V_tri]
    rw [Finset.card_biUnion (fun Δ₁ h1 Δ₂ h2 hne => hTset_disj h1 h2 hne),
      Finset.sum_congr rfl (fun Δ hΔ => hT_card3 hΔ),
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hSing_card : Sing.card = Fintype.card V - 3 * Tset.card := by
    dsimp [Sing]
    rw [Finset.card_image_of_injective _ (fun a b h => Finset.singleton_injective h),
      Finset.card_sdiff_of_subset (Finset.subset_univ V_tri), Finset.card_univ, hV_tri_card]
  have hV_tri_le : 3 * Tset.card ≤ Fintype.card V := by
    rw [← hV_tri_card, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ V_tri)
  have hBlocks_card : Fintype.card ↥Blocks = Tset.card + Sing.card := by
    rw [Fintype.card_coe, Finset.card_union_of_disjoint hTS_disj]
  -- Define quotient graph Q on W := ↥Blocks
  let Q : SimpleGraph ↥Blocks := {
    Adj := fun B₁ B₂ => B₁ ≠ B₂ ∧ ∃ x ∈ B₁.val, ∃ y ∈ B₂.val, G.Adj x y
    symm := ⟨by
      rintro B₁ B₂ ⟨hne, x, hx, y, hy, hxy⟩
      exact ⟨hne.symm, y, hy, x, hx, hxy.symm⟩⟩
    loopless := ⟨fun B h => h.1 rfl⟩
  }
  let T : Finset ↥Blocks := Finset.univ.filter (fun B : ↥Blocks => B.val ∈ Tset)
  have hT_card_eq : T.card = Tset.card := by
    apply Finset.card_bij (fun (B : ↥Blocks) _ => B.val)
    · intro B hB; exact (Finset.mem_filter.mp hB).2
    · intro B₁ _ B₂ _ h; exact Subtype.ext h
    · intro Δ hΔ
      refine ⟨⟨Δ, Finset.mem_union_left _ hΔ⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ⟩
  have hT_ne : T.Nonempty := by
    rcases hTset_ne with ⟨Δ, hΔ⟩
    exact ⟨⟨Δ, Finset.mem_union_left _ hΔ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hΔ⟩⟩
  have h12_W : 12 ≤ Fintype.card ↥Blocks + 2 * T.card := by
    rw [hBlocks_card, hT_card_eq, hSing_card]; omega
  -- Key lemma: no external vertex z ∉ B.val can be adjacent to two distinct vertices of B.val
  have hno_two_in_blk : ∀ (B : ↥Blocks) {z u v : V},
      z ∉ B.val → u ∈ B.val → v ∈ B.val → G.Adj z u → G.Adj z v → u = v := by
    intro B z u v hzB huB hvB hzu hzv
    by_contra huv
    rcases Finset.mem_union.mp B.property with hBT | hBS
    · have huv_adj : G.Adj u v := hT_adj hBT huB hvB huv
      have hΔz : ({z, u, v} : Finset V) ∈ Tset := hmk_tri hzu huv_adj hzv.symm
      by_cases heq : ({z, u, v} : Finset V) = B.val
      · exact hzB (heq ▸ by simp)
      · exact Finset.disjoint_left.mp (hTset_disj hΔz hBT heq) (by simp) huB
    · rcases Finset.mem_image.mp hBS with ⟨w, _, hw⟩
      rw [← hw] at huB hvB
      exact huv ((Finset.mem_singleton.mp huB).trans (Finset.mem_singleton.mp hvB).symm)
  -- Unique bridge edge between any two distinct blocks B₁ ≠ B₂
  have hbridge_uniq : ∀ {B₁ B₂ : ↥Blocks} (hne : B₁ ≠ B₂)
      {x₁ y₁ x₂ y₂ : V},
      x₁ ∈ B₁.val → y₁ ∈ B₂.val → G.Adj x₁ y₁ →
      x₂ ∈ B₁.val → y₂ ∈ B₂.val → G.Adj x₂ y₂ →
      x₁ = x₂ ∧ y₁ = y₂ := by
    intro B₁ B₂ hne x₁ y₁ x₂ y₂ hx1 hy1 ha1 hx2 hy2 ha2
    have hdisj := hBlocks_disj B₁.property B₂.property (Subtype.coe_ne_coe.mpr hne)
    have hx1_not2 : x₁ ∉ B₂.val := Finset.disjoint_left.mp hdisj hx1
    have hy1_not1 : y₁ ∉ B₁.val := Finset.disjoint_right.mp hdisj hy1
    by_cases hx_eq : x₁ = x₂
    · subst hx_eq
      exact ⟨rfl, hno_two_in_blk B₂ hx1_not2 hy1 hy2 ha1 ha2⟩
    · by_cases hy_eq : y₁ = y₂
      · subst hy_eq
        exact ⟨hno_two_in_blk B₁ hy1_not1 hx1 hx2 ha1.symm ha2.symm, rfl⟩
      · exfalso
        have hB1T : B₁.val ∈ Tset := by
          rcases Finset.mem_union.mp B₁.property with hT | hS
          · exact hT
          · rcases Finset.mem_image.mp hS with ⟨w, _, hw⟩
            rw [← hw] at hx1 hx2
            exact absurd ((Finset.mem_singleton.mp hx1).trans (Finset.mem_singleton.mp hx2).symm) hx_eq
        have hB2T : B₂.val ∈ Tset := by
          rcases Finset.mem_union.mp B₂.property with hT | hS
          · exact hT
          · rcases Finset.mem_image.mp hS with ⟨w, _, hw⟩
            rw [← hw] at hy1 hy2
            exact absurd ((Finset.mem_singleton.mp hy1).trans (Finset.mem_singleton.mp hy2).symm) hy_eq
        have hx12 : G.Adj x₁ x₂ := hT_adj hB1T hx1 hx2 hx_eq
        have hy12 : G.Adj y₁ y₂ := hT_adj hB2T hy1 hy2 hy_eq
        rcases no_c4 hc4 hx12 ha2 hy12.symm ha1.symm with h | h
        · exact hy_eq (Finset.disjoint_left.mp hdisj hx1 (h ▸ hy2)).elim
        · exact hx_eq (Finset.disjoint_left.mp hdisj hx2 (h ▸ hy1)).elim
  -- Distinct entry vertices at any triangle block B ∈ T from distinct adjacent blocks B₁ ≠ B₂
  have htri_entry_ne : ∀ {B B₁ B₂ : ↥Blocks} (hBT : B ∈ T)
      (hne1 : B ≠ B₁) (hne2 : B ≠ B₂) (h12 : B₁ ≠ B₂)
      {x₁ y₁ x₂ y₂ : V},
      x₁ ∈ B.val → y₁ ∈ B₁.val → G.Adj x₁ y₁ →
      x₂ ∈ B.val → y₂ ∈ B₂.val → G.Adj x₂ y₂ →
      x₁ ≠ x₂ := by
    intro B B₁ B₂ hBT hne1 hne2 h12 x₁ y₁ x₂ y₂ hx1 hy1 ha1 hx2 hy2 ha2 hx_eq
    subst hx_eq
    have hBT' : B.val ∈ Tset := (Finset.mem_filter.mp hBT).2
    have hdisj1 := hBlocks_disj B.property B₁.property (Subtype.coe_ne_coe.mpr hne1)
    have hdisj2 := hBlocks_disj B.property B₂.property (Subtype.coe_ne_coe.mpr hne2)
    have hdisj12 := hBlocks_disj B₁.property B₂.property (Subtype.coe_ne_coe.mpr h12)
    have hy1_notB : y₁ ∉ B.val := Finset.disjoint_right.mp hdisj1 hy1
    have hy2_notB : y₂ ∉ B.val := Finset.disjoint_right.mp hdisj2 hy2
    have hy12_ne : y₁ ≠ y₂ := fun h => Finset.disjoint_left.mp hdisj12 hy1 (h ▸ hy2)
    have hsub : insert y₁ (insert y₂ (B.val.erase x₁)) ⊆ G.neighborFinset x₁ := by
      intro z hz
      rw [G.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact ha1
      · rcases Finset.mem_insert.mp hz' with rfl | hzB
        · exact ha2
        · exact hT_adj hBT' hx1 (Finset.mem_of_mem_erase hzB) (Finset.mem_erase.mp hzB).1.symm
    have hc4_le := Finset.card_le_card hsub
    have hy2_not_er : y₂ ∉ B.val.erase x₁ := fun h => hy2_notB (Finset.mem_of_mem_erase h)
    have hy1_not_ins : y₁ ∉ insert y₂ (B.val.erase x₁) := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨hy12_ne, fun h => hy1_notB (Finset.mem_of_mem_erase h)⟩
    rw [Finset.card_insert_of_notMem hy1_not_ins, Finset.card_insert_of_notMem hy2_not_er,
      Finset.card_erase_of_mem hx1, hT_card3 hBT',
      G.card_neighborFinset_eq_degree x₁, hdeg x₁] at hc4_le
    omega
  -- Q is Connected
  have hQ_conn : Q.Connected := by
    have hreach : ∀ u v : V, G.Reachable u v → Q.Reachable (blk u) (blk v) := by
      intro u v huv_r
      obtain ⟨wG⟩ := huv_r
      induction wG with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
        by_cases hbab : blk a = blk b
        · rwa [hbab]
        · have hadjQ : Q.Adj (blk a) (blk b) := ⟨hbab, a, hblk_mem a, b, hblk_mem b, hab⟩
          exact hadjQ.reachable.trans ih
    have : Nonempty ↥Blocks := ⟨hT_ne.choose⟩
    refine SimpleGraph.Connected.mk ?_
    intro B₁ B₂
    obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by
      rcases Finset.mem_union.mp B₁.property with hT | hS
      · rw [hT_card3 hT]; omega
      · rw [hS_card1 hS]; omega)
    obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by
      rcases Finset.mem_union.mp B₂.property with hT | hS
      · rw [hT_card3 hT]; omega
      · rw [hS_card1 hS]; omega)
    have hb1 : blk x₁ = B₁ := ((hblk_uniq x₁ B₁).mp hx₁).symm
    have hb2 : blk x₂ = B₂ := ((hblk_uniq x₂ B₂).mp hx₂).symm
    rw [← hb1, ← hb2]
    exact hreach x₁ x₂ (hconn.preconnected x₁ x₂)
  -- Q is 3-regular (∀ B, Q.degree B = 3)
  have hQ_deg : ∀ B : ↥Blocks, Q.degree B = 3 := by
    intro B
    rw [← Q.card_neighborFinset_eq_degree]
    rcases Finset.mem_union.mp B.property with hBT | hBS
    · -- B.val ∈ Tset (card 3): each x ∈ B.val has unique external neighbor
      have hex_out : ∀ x ∈ B.val, ∃ y : V, y ∉ B.val ∧ G.Adj x y := by
        intro x hxB
        have hsub : B.val.erase x ⊆ G.neighborFinset x := by
          intro z hz
          rw [G.mem_neighborFinset]
          exact hT_adj hBT hxB (Finset.mem_of_mem_erase hz) (Finset.mem_erase.mp hz).1.symm
        have hlt : (B.val.erase x).card < (G.neighborFinset x).card := by
          rw [Finset.card_erase_of_mem hxB, hT_card3 hBT,
            G.card_neighborFinset_eq_degree x, hdeg x]
          omega
        obtain ⟨y, hy_nbr, hy_not_er⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy_nbr
        refine ⟨y, fun hyB => hy_not_er (Finset.mem_erase.mpr ⟨hxy.ne.symm, hyB⟩), hxy⟩
      let outB : (x : V) → x ∈ B.val → ↥Blocks :=
        fun x hxB => blk (Classical.choose (hex_out x hxB))
      have hbij : (Q.neighborFinset B).card = B.val.card := by
        symm
        apply Finset.card_bij outB
        · intro x hxB
          let y := Classical.choose (hex_out x hxB)
          have hsp : y ∉ B.val ∧ G.Adj x y := Classical.choose_spec (hex_out x hxB)
          rw [Q.mem_neighborFinset]
          dsimp [outB]
          refine ⟨?_, x, hxB, y, hblk_mem y, hsp.2⟩
          intro hB_eq
          have hyB : y ∈ B.val := by rw [hB_eq]; exact hblk_mem y
          exact hsp.1 hyB
        · intro x₁ hx1 x₂ hx2 heq
          let y₁ := Classical.choose (hex_out x₁ hx1)
          let y₂ := Classical.choose (hex_out x₂ hx2)
          have hsp1 : y₁ ∉ B.val ∧ G.Adj x₁ y₁ := Classical.choose_spec (hex_out x₁ hx1)
          have hsp2 : y₂ ∉ B.val ∧ G.Adj x₂ y₂ := Classical.choose_spec (hex_out x₂ hx2)
          have heq_blk : blk y₁ = blk y₂ := heq
          have hne_B : B ≠ blk y₁ := by
            intro hB_eq
            have hy1B : y₁ ∈ B.val := by rw [hB_eq]; exact hblk_mem y₁
            exact hsp1.1 hy1B
          have hy2_in : y₂ ∈ (blk y₁).val := by rw [heq_blk]; exact hblk_mem y₂
          exact (hbridge_uniq hne_B hx1 (hblk_mem y₁) hsp1.2 hx2 hy2_in hsp2.2).1
        · intro B' hB'
          rcases (Q.mem_neighborFinset B B').mp hB' with ⟨hne, x, hxB, y, hyB', hxy⟩
          refine ⟨x, hxB, ?_⟩
          have hsp := Classical.choose_spec (hex_out x hxB)
          have hy_not_B : y ∉ B.val :=
            Finset.disjoint_right.mp (hBlocks_disj B.property B'.property (Subtype.coe_ne_coe.mpr hne)) hyB'
          have hsub : insert y (B.val.erase x) = G.neighborFinset x := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              rw [G.mem_neighborFinset]
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hxy
              · exact hT_adj hBT hxB (Finset.mem_of_mem_erase hz') (Finset.mem_erase.mp hz').1.symm
            · rw [G.card_neighborFinset_eq_degree x, hdeg x,
                Finset.card_insert_of_notMem (fun h => hy_not_B (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hxB, hT_card3 hBT]
          have hcy_in : Classical.choose (hex_out x hxB) ∈ insert y (B.val.erase x) := by
            rw [hsub, G.mem_neighborFinset]; exact hsp.2
          rcases Finset.mem_insert.mp hcy_in with hcy_eq | hcy_er
          · dsimp [outB]; rw [hcy_eq]; exact ((hblk_uniq y B').mp hyB').symm
          · exact absurd (Finset.mem_of_mem_erase hcy_er) hsp.1
      rw [hbij, hT_card3 hBT]
    · -- B.val ∈ Sing: B.val = {v}
      rcases Finset.mem_image.mp hBS with ⟨v, _, hv_eq⟩
      have hbij : (Q.neighborFinset B).card = (G.neighborFinset v).card := by
        symm
        apply Finset.card_bij (fun u _ => blk u)
        · intro u hu
          have hvu : G.Adj v u := (G.mem_neighborFinset v u).mp hu
          rw [Q.mem_neighborFinset]
          refine ⟨?_, v, by rw [← hv_eq]; simp, u, hblk_mem u, hvu⟩
          intro hB_eq
          have huB : u ∈ B.val := hB_eq ▸ hblk_mem u
          rw [← hv_eq, Finset.mem_singleton] at huB
          exact hvu.ne huB.symm
        · intro u₁ hu1 u₂ hu2 heq
          have hv1 : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu1
          have hv2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp hu2
          have hne_B : B ≠ blk u₁ := by
            intro hB_eq
            have huB : u₁ ∈ B.val := hB_eq ▸ hblk_mem u₁
            rw [← hv_eq, Finset.mem_singleton] at huB
            exact hv1.ne huB.symm
          exact (hbridge_uniq hne_B (by rw [← hv_eq]; simp) (hblk_mem u₁) hv1
            (by rw [← hv_eq]; simp) (heq ▸ hblk_mem u₂) hv2).2
        · intro B' hB'
          rcases (Q.mem_neighborFinset B B').mp hB' with ⟨_, x, hxB, y, hyB', hxy⟩
          rw [← hv_eq, Finset.mem_singleton] at hxB
          subst hxB
          exact ⟨y, (G.mem_neighborFinset x y).mpr hxy, ((hblk_uniq y B').mp hyB').symm⟩
      rw [hbij, G.card_neighborFinset_eq_degree v, hdeg v]
  have hQ_even : Even (Fintype.card ↥Blocks) := even_card_of_cubic Q hQ_deg
  -- Interval Cycle-Lifting Lemma: any simple cycle C in Q lifts to C_{L + t + s} in G for all s ≤ t!
  have hcycle_lift : ∀ (C : List ↥Blocks),
      3 ≤ C.length → C.Nodup → C.IsChain Q.Adj →
      (∀ h : C ≠ [], Q.Adj (C.getLast h) (C.head h)) →
      ∀ s : ℕ, s ≤ (C.toFinset ∩ T).card →
      cycleGraph (C.length + (C.toFinset ∩ T).card + s) ⊑ G := by
    intro C hL3 hC_nd hC_ch hC_close s hs_le
    set L : ℕ := C.length
    let cFn : Fin L → ↥Blocks := fun i => C[i.val]'i.isLt
    have hcFn_inj : Function.Injective cFn := List.nodup_iff_injective_getElem.mp hC_nd
    let nextI : Fin L → Fin L := fun i => ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let prevI : Fin L → Fin L := fun i => ⟨(i.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hnext_prev : ∀ i : Fin L, nextI (prevI i) = i := by
      intro i; ext; dsimp [nextI, prevI]
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          Nat.sub_add_cancel (by omega), Nat.mod_self]
      · rw [show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : i.val - 1 < L),
          show i.val - 1 + 1 = i.val by omega, Nat.mod_eq_of_lt hi]
    have hprev_next : ∀ i : Fin L, prevI (nextI i) = i := by
      intro i; ext; dsimp [nextI, prevI]
      have hi := i.isLt
      by_cases hlast : i.val + 1 = L
      · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L)]; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L),
          show i.val + 1 + L - 1 = i.val + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
    have hprev_ne_next : ∀ i : Fin L, prevI i ≠ nextI i := by
      intro i heq
      have hv := congrArg Fin.val heq
      dsimp [prevI, nextI] at hv
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : L - 1 < L),
          Nat.mod_eq_of_lt (by omega : 1 < L)] at hv; omega
      · by_cases hlast : i.val + 1 = L
        · rw [hlast, Nat.mod_self,
            show i.val + L - 1 = (L - 2) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : L - 2 < L)] at hv; omega
        · rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < L),
            show i.val + L - 1 = (i.val - 1) + L by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i.val - 1 < L)] at hv; omega
    have hcFn_step : ∀ i : Fin L, Q.Adj (cFn i) (cFn (nextI i)) := by
      intro i
      have hi := i.isLt
      by_cases h1 : i.val + 1 < L
      · have hch := List.isChain_iff_getElem.mp hC_ch i.val h1
        have hidx : (nextI i).val = i.val + 1 := Nat.mod_eq_of_lt h1
        dsimp [cFn]; simp only [hidx]; exact hch
      · have hC_ne : C ≠ [] := by rw [← List.length_pos_iff]; omega
        have hcl := hC_close hC_ne
        rw [List.getLast_eq_getElem, ← List.getElem_zero (by omega)] at hcl
        have hidx0 : (nextI i).val = 0 := by
          dsimp [nextI]; rw [show i.val + 1 = L by omega, Nat.mod_self]
        have hidxl : i.val = C.length - 1 := by omega
        dsimp [cFn]; simp only [hidx0, hidxl]; exact hcl
    -- Choose the unique directed G-edge (eSrc i, eDst i) for each step i -> nextI i
    have hex_edge : ∀ i : Fin L, ∃ p : V × V,
        p.1 ∈ (cFn i).val ∧ p.2 ∈ (cFn (nextI i)).val ∧ G.Adj p.1 p.2 := by
      intro i
      rcases (hcFn_step i).2 with ⟨x, hx, y, hy, hxy⟩
      exact ⟨(x, y), hx, hy, hxy⟩
    let eSrc : Fin L → V := fun i => (Classical.choose (hex_edge i)).1
    let eDst : Fin L → V := fun i => (Classical.choose (hex_edge i)).2
    have heSrc_mem : ∀ i : Fin L, eSrc i ∈ (cFn i).val :=
      fun i => (Classical.choose_spec (hex_edge i)).1
    have heDst_mem : ∀ i : Fin L, eDst i ∈ (cFn (nextI i)).val :=
      fun i => (Classical.choose_spec (hex_edge i)).2.1
    have he_adj : ∀ i : Fin L, G.Adj (eSrc i) (eDst i) :=
      fun i => (Classical.choose_spec (hex_edge i)).2.2
    let uIn : Fin L → V := fun i => eDst (prevI i)
    let uOut : Fin L → V := fun i => eSrc i
    have huIn_mem : ∀ i : Fin L, uIn i ∈ (cFn i).val := by
      intro i; dsimp [uIn]; have h := heDst_mem (prevI i); rwa [hnext_prev i] at h
    have huOut_mem : ∀ i : Fin L, uOut i ∈ (cFn i).val := heSrc_mem
    have hlink_adj : ∀ i : Fin L, G.Adj (uOut i) (uIn (nextI i)) := by
      intro i; dsimp [uOut, uIn]; rw [hprev_next i]; exact he_adj i
    -- Match (C.toFinset ∩ T).card with T_idx.card
    let T_idx : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => cFn i ∈ T)
    have hT_idx_card : T_idx.card = (C.toFinset ∩ T).card := by
      apply Finset.card_bij (fun (i : Fin L) _ => cFn i)
      · intro i hi
        exact Finset.mem_inter.mpr
          ⟨List.mem_toFinset.mpr (List.getElem_mem _), (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ h; exact hcFn_inj h
      · intro B hB
        rcases Finset.mem_inter.mp hB with ⟨hBC, hBT⟩
        rw [List.mem_toFinset, List.mem_iff_getElem] at hBC
        rcases hBC with ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBT⟩, rfl⟩
    obtain ⟨S_det, hS_sub, hS_card⟩ :=
      Finset.exists_subset_card_eq (by rw [hT_idx_card]; exact hs_le : s ≤ T_idx.card)
    -- At every triangle index i ∈ T_idx, uIn i ≠ uOut i and there is a third vertex uMid i
    have huIn_ne_uOut : ∀ i ∈ T_idx, uIn i ≠ uOut i := by
      intro i hi
      have hiT : cFn i ∈ T := (Finset.mem_filter.mp hi).2
      have hadj_prev := hcFn_step (prevI i)
      rw [hnext_prev i] at hadj_prev
      have hadj_next := hcFn_step i
      exact htri_entry_ne hiT hadj_prev.1.symm hadj_next.1
        (fun h => hprev_ne_next i (hcFn_inj h))
        (huIn_mem i) (heSrc_mem (prevI i)) (he_adj (prevI i)).symm
        (huOut_mem i) (heDst_mem i) (he_adj i)
    have hex_mid : ∀ i : Fin L, cFn i ∈ T →
        ∃ m : V, m ∈ (cFn i).val ∧ m ≠ uIn i ∧ m ≠ uOut i := by
      intro i hiT
      have hi_idx : i ∈ T_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩
      have hBT : (cFn i).val ∈ Tset := (Finset.mem_filter.mp hiT).2
      have hpos : 0 < (((cFn i).val.erase (uIn i)).erase (uOut i)).card := by
        rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨(huIn_ne_uOut i hi_idx).symm, huOut_mem i⟩),
          Finset.card_erase_of_mem (huIn_mem i), hT_card3 hBT]
        omega
      obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
      rcases Finset.mem_erase.mp hm with ⟨hm_out, hm_er⟩
      rcases Finset.mem_erase.mp hm_er with ⟨hm_in, hm_mem⟩
      exact ⟨m, hm_mem, hm_in, hm_out⟩
    let seg : Fin L → List V := fun i =>
      if hiT : cFn i ∈ T then
        if i ∈ S_det then
          [uIn i, Classical.choose (hex_mid i hiT), uOut i]
        else
          [uIn i, uOut i]
      else
        [uOut i]
    have hseg_ne : ∀ i : Fin L, seg i ≠ [] := by
      intro i; dsimp only [seg]; split_ifs <;> simp
    have hseg_head : ∀ i : Fin L, (seg i).head (hseg_ne i) = uIn i := by
      intro i; dsimp only [seg]
      by_cases hiT : cFn i ∈ T
      · by_cases hiS : i ∈ S_det
        · simp [dif_pos hiT, if_pos hiS]
        · simp [dif_pos hiT, if_neg hiS]
      · simp only [dif_neg hiT, List.head_cons]
        rcases Finset.mem_union.mp (cFn i).property with hBT | hBS
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (cFn i), hBT⟩) hiT
        · rcases Finset.mem_image.mp hBS with ⟨v, _, hv_eq⟩
          have h1 := huIn_mem i; have h2 := huOut_mem i
          rw [← hv_eq, Finset.mem_singleton] at h1 h2
          exact (h2.trans h1.symm)
    have hseg_last : ∀ i : Fin L, (seg i).getLast (hseg_ne i) = uOut i := by
      intro i; dsimp only [seg]; split_ifs <;> simp
    have hseg_mem : ∀ i : Fin L, ∀ x ∈ seg i, x ∈ (cFn i).val := by
      intro i x hx; dsimp only [seg] at hx
      by_cases hiT : cFn i ∈ T
      · by_cases hiS : i ∈ S_det
        · simp only [dif_pos hiT, if_pos hiS, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl
          · exact huIn_mem i
          · exact (Classical.choose_spec (hex_mid i hiT)).1
          · exact huOut_mem i
        · simp only [dif_pos hiT, if_neg hiS, List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl
          · exact huIn_mem i
          · exact huOut_mem i
      · simp only [dif_neg hiT, List.mem_singleton] at hx
        rw [hx]; exact huOut_mem i
    have hseg_nd : ∀ i : Fin L, (seg i).Nodup := by
      intro i; dsimp only [seg]
      by_cases hiT : cFn i ∈ T
      · have hne_io := huIn_ne_uOut i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩)
        by_cases hiS : i ∈ S_det
        · rw [dif_pos hiT, if_pos hiS]
          have hsp := Classical.choose_spec (hex_mid i hiT)
          simp [hne_io, hsp.2.1.symm, hsp.2.2]
        · rw [dif_pos hiT, if_neg hiS]; simp [hne_io]
      · rw [dif_neg hiT]; simp
    have hseg_ch : ∀ i : Fin L, (seg i).IsChain G.Adj := by
      intro i; dsimp only [seg]
      by_cases hiT : cFn i ∈ T
      · have hBT : (cFn i).val ∈ Tset := (Finset.mem_filter.mp hiT).2
        have hne_io := huIn_ne_uOut i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩)
        by_cases hiS : i ∈ S_det
        · rw [dif_pos hiT, if_pos hiS]
          have hsp := Classical.choose_spec (hex_mid i hiT)
          simp [hT_adj hBT (huIn_mem i) hsp.1 hsp.2.1.symm,
            hT_adj hBT hsp.1 (huOut_mem i) hsp.2.2]
        · rw [dif_pos hiT, if_neg hiS]
          simp [hT_adj hBT (huIn_mem i) (huOut_mem i) hne_io]
      · rw [dif_neg hiT]; simp
    have hseg_len : ∀ i : Fin L,
        (seg i).length = 1 + (if i ∈ T_idx then 1 else 0) + (if i ∈ S_det then 1 else 0) := by
      intro i; dsimp only [seg]
      by_cases hiT : cFn i ∈ T
      · have hi_idx : i ∈ T_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hiT⟩
        by_cases hiS : i ∈ S_det
        · simp [dif_pos hiT, if_pos hiS, if_pos hi_idx]
        · simp [dif_pos hiT, if_neg hiS, if_pos hi_idx]
      · have hi_not_idx : i ∉ T_idx := fun h => hiT (Finset.mem_filter.mp h).2
        have hi_not_S : i ∉ S_det := fun h => hi_not_idx (hS_sub h)
        simp [dif_neg hiT, if_neg hi_not_idx, if_neg hi_not_S]
    -- Assemble segs := (List.finRange L).map seg and its flatten L_G
    let segs : List (List V) := (List.finRange L).map seg
    let L_G : List V := segs.flatten
    have hLG_len : L_G.length = L + (C.toFinset ∩ T).card + s := by
      dsimp [L_G, segs]
      rw [List.length_flatten, List.map_map]
      have hsum_fin : ((List.finRange L).map (List.length ∘ seg)).sum =
          ∑ i : Fin L, (seg i).length := (Fin.sum_univ_def (fun i : Fin L => (seg i).length)).symm
      rw [hsum_fin]
      calc ∑ i : Fin L, (seg i).length
          = ∑ i : Fin L, (1 + (if i ∈ T_idx then 1 else 0) + (if i ∈ S_det then 1 else 0)) :=
            Finset.sum_congr rfl (fun i _ => hseg_len i)
        _ = (∑ _i : Fin L, 1) + (∑ i : Fin L, if i ∈ T_idx then 1 else 0) +
              (∑ i : Fin L, if i ∈ S_det then 1 else 0) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        _ = L + (C.toFinset ∩ T).card + s := by
            have h1 : (∑ _i : Fin L, (1 : ℕ)) = L := by simp
            have h2 : (∑ i : Fin L, if i ∈ T_idx then (1 : ℕ) else 0) = T_idx.card := by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            have h3 : (∑ i : Fin L, if i ∈ S_det then (1 : ℕ) else 0) = S_det.card := by
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            rw [h1, h2, h3, hT_idx_card, hS_card]
    have hLG_nd : L_G.Nodup := by
      change ((List.finRange L).flatMap seg).Nodup
      rw [List.nodup_flatMap]
      refine ⟨fun i _ => hseg_nd i, ?_⟩
      refine List.Pairwise.imp ?_ (List.nodup_finRange L)
      intro i j hij x hxi hxj
      exact Finset.disjoint_left.mp
        (hBlocks_disj (cFn i).property (cFn j).property
          (Subtype.coe_ne_coe.mpr (fun h => hij (hcFn_inj h))))
        (hseg_mem i x hxi) (hseg_mem j x hxj)
    have hsegs_ne : ∀ l ∈ segs, l ≠ [] := by
      intro l hl
      rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
      exact hseg_ne i
    have hsegs_len : segs.length = L := by
      dsimp [segs]; rw [List.length_map, List.length_finRange]
    have hsegs_get : ∀ (k : ℕ) (hk : k < segs.length),
        segs[k]'hk = seg ⟨k, hsegs_len ▸ hk⟩ := by
      intro k hk
      dsimp [segs]
      rw [List.getElem_map, List.getElem_finRange]
      rfl
    have hLG_ch : L_G.IsChain G.Adj := by
      apply isChain_flatten_of_links G.Adj segs hsegs_ne
      · intro l hl
        rcases List.mem_map.mp hl with ⟨i, _, rfl⟩
        exact hseg_ch i
      · intro k hk
        have hk0 : k < segs.length := by omega
        have hkL : k + 1 < L := by omega
        have hget0 := hsegs_get k hk0
        have hget1 := hsegs_get (k + 1) hk
        have hlast_eq : (segs[k]'hk0).getLast (hsegs_ne _ (List.getElem_mem _)) =
            uOut ⟨k, by omega⟩ :=
          (getLast_eq_of_eq hget0 _ (hseg_ne ⟨k, by omega⟩)).trans (hseg_last ⟨k, by omega⟩)
        have hhead_eq : (segs[k + 1]'hk).head (hsegs_ne _ (List.getElem_mem _)) =
            uIn ⟨k + 1, hkL⟩ :=
          (head_eq_of_eq hget1 _ (hseg_ne ⟨k + 1, hkL⟩)).trans (hseg_head ⟨k + 1, hkL⟩)
        rw [hlast_eq, hhead_eq]
        have hnext_eq : nextI ⟨k, by omega⟩ = ⟨k + 1, hkL⟩ := by
          ext; dsimp [nextI]; exact Nat.mod_eq_of_lt hkL
        rw [← hnext_eq]
        exact hlink_adj ⟨k, by omega⟩
    have hLG_close : ∀ h : L_G ≠ [], G.Adj (L_G.getLast h) (L_G.head h) := by
      intro hne_LG
      have hsegs_nn : segs ≠ [] := by rw [← List.length_pos_iff, hsegs_len]; omega
      have hhead_LG : L_G.head hne_LG = uIn ⟨0, by omega⟩ := by
        have h0_lt : 0 < segs.length := by omega
        have hcons : segs = seg ⟨0, by omega⟩ :: segs.tail := by
          conv_lhs => rw [← List.cons_head_tail hsegs_nn]
          congr 1
          rw [← List.getElem_zero h0_lt, hsegs_get 0 h0_lt]
        have hflat : L_G = seg ⟨0, by omega⟩ ++ segs.tail.flatten := by
          dsimp [L_G]; conv_lhs => rw [hcons, List.flatten_cons]
        have hne_rhs : seg ⟨0, by omega⟩ ++ segs.tail.flatten ≠ [] :=
          List.append_ne_nil_of_left_ne_nil (hseg_ne ⟨0, by omega⟩) _
        exact (head_eq_of_eq hflat hne_LG hne_rhs).trans
          ((List.head_append_of_ne_nil (hseg_ne ⟨0, by omega⟩)).trans (hseg_head ⟨0, by omega⟩))
      have hlast_LG : L_G.getLast hne_LG = uOut ⟨L - 1, by omega⟩ := by
        have hdrop : segs = segs.dropLast ++ [seg ⟨L - 1, by omega⟩] := by
          conv_lhs => rw [← List.dropLast_append_getLast hsegs_nn]
          congr 1; congr 1
          rw [List.getLast_eq_getElem, hsegs_get (segs.length - 1) (by omega)]
          congr 1; ext; dsimp; omega
        have hflat : L_G = segs.dropLast.flatten ++ seg ⟨L - 1, by omega⟩ := by
          dsimp [L_G]
          conv_lhs => rw [hdrop, List.flatten_append, List.flatten_cons, List.flatten_nil,
            List.append_nil]
        have hne_rhs : segs.dropLast.flatten ++ seg ⟨L - 1, by omega⟩ ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (hseg_ne ⟨L - 1, by omega⟩)
        exact (getLast_eq_of_eq hflat hne_LG hne_rhs).trans
          ((List.getLast_append_of_ne_nil _ (hseg_ne ⟨L - 1, by omega⟩)).trans
            (hseg_last ⟨L - 1, by omega⟩))
      rw [hlast_LG, hhead_LG]
      have hnext_last : nextI ⟨L - 1, by omega⟩ = ⟨0, by omega⟩ := by
        ext; dsimp [nextI]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
      rw [← hnext_last]
      exact hlink_adj ⟨L - 1, by omega⟩
    have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G L_G
      (by rw [hLG_len]; omega) hLG_nd hLG_ch hLG_close
    rwa [hLG_len] at hring
  -- Verify no singleton triangle in Q
  have hQ_tri_T : ∀ a b c : ↥Blocks, Q.Adj a b → Q.Adj b c → Q.Adj c a →
      a ∈ T ∨ b ∈ T ∨ c ∈ T := by
    intro a b c hab hbc hca
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨haT, hbT, hcT⟩
    have haS : a.val ∈ Sing := by
      rcases Finset.mem_union.mp a.property with h | h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩) haT
      · exact h
    rcases Finset.mem_image.mp haS with ⟨va, hva_sdiff, hva_eq⟩
    rcases Finset.mem_union.mp b.property with h | hbS
    · exact hbT (Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩)
    · rcases Finset.mem_union.mp c.property with h | hcS
      · exact hcT (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
      · rcases Finset.mem_image.mp hbS with ⟨vb, _, hvb_eq⟩
        rcases Finset.mem_image.mp hcS with ⟨vc, _, hvc_eq⟩
        rcases hab.2 with ⟨xa, hxa, xb, hxb, hxab⟩
        rcases hbc.2 with ⟨yb, hyb, yc, hyc, hybc⟩
        rcases hca.2 with ⟨zc, hzc, za, hza, hzca⟩
        rw [← hva_eq, Finset.mem_singleton] at hxa hza
        rw [← hvb_eq, Finset.mem_singleton] at hxb hyb
        rw [← hvc_eq, Finset.mem_singleton] at hyc hzc
        rw [hxa, hxb] at hxab
        rw [hyb, hyc] at hybc
        rw [hzc, hza] at hzca
        have hΔ : ({va, vb, vc} : Finset V) ∈ Tset := hmk_tri hxab hybc hzca
        exact (Finset.mem_sdiff.mp hva_sdiff).2
          (Finset.mem_biUnion.mpr ⟨{va, vb, vc}, hΔ, by simp⟩)
  -- Verify forbidden-interval obstruction on Q from ¬ C_4 ⊑ G and ¬ C_8 ⊑ G
  have hQ_forb : ∀ C : List ↥Blocks, 3 ≤ C.length → C.Nodup → C.IsChain Q.Adj →
      (∀ h : C ≠ [], Q.Adj (C.getLast h) (C.head h)) →
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 4 ∧ 4 ≤ C.length + 2 * (C.toFinset ∩ T).card) ∧
      ¬ (C.length + (C.toFinset ∩ T).card ≤ 8 ∧ 8 ≤ C.length + 2 * (C.toFinset ∩ T).card) := by
    intro C hL3 hnd hch hcl
    constructor
    · rintro ⟨hle4, hge4⟩
      have hcopy := hcycle_lift C hL3 hnd hch hcl (4 - (C.length + (C.toFinset ∩ T).card)) (by omega)
      rw [show C.length + (C.toFinset ∩ T).card + (4 - (C.length + (C.toFinset ∩ T).card)) = 4 by omega] at hcopy
      exact hc4 hcopy
    · rintro ⟨hle8, hge8⟩
      have hcopy := hcycle_lift C hL3 hnd hch hcl (8 - (C.length + (C.toFinset ∩ T).card)) (by omega)
      rw [show C.length + (C.toFinset ∩ T).card + (8 - (C.length + (C.toFinset ∩ T).card)) = 8 by omega] at hcopy
      exact hc8 hcopy
  -- Deduce 8 ≤ Fintype.card ↥Blocks
  have hQ_ge8 : 8 ≤ Fintype.card ↥Blocks :=
    quotient_card_ge_8 Q T hQ_deg hT_ne hQ_even hQ_tri_T hQ_forb
  -- Apply H1 to (↥Blocks, Q, T) and lift the resulting cycle to G!
  obtain ⟨C, k, hL3, hk2, hC_nd, hC_ch, hC_cl, hlow, hhigh⟩ :=
    hH1 ↥Blocks Q T hQ_conn hQ_deg hT_ne hQ_even hQ_ge8 h12_W hQ_tri_T hQ_forb
  refine ⟨k, hk2, ?_⟩
  have hcopy := hcycle_lift C hL3 hC_nd hC_ch hC_cl
    (2 ^ k - (C.length + (C.toFinset ∩ T).card)) (by omega)
  rwa [show C.length + (C.toFinset ∩ T).card + (2 ^ k - (C.length + (C.toFinset ∩ T).card)) =
    2 ^ k by omega] at hcopy

end TriangleContractionQuotient

/- ### Section 2: Pentagon & Hexagon Spoke Collars, Girth-6 Bound 18 <= |V|, McGee 24 <= |V|, and 46 <= |V| -/

section PentagonHexagonCollarsAndMoore

private lemma fin5_cycle_step (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma fin5_add_1_1 (i : Fin 5) : (i + 1) + 1 = i + 2 := by
  fin_cases i <;> decide

private lemma fin5_4_add_1 (i : Fin 5) : (i + 4) + 1 = i := by
  fin_cases i <;> decide

/-- Every `5`-cycle copy in a triangle-free graph `G` is chordless. -/
private lemma pentagon_induced {V : Type*} {G : SimpleGraph V}
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (c : (cycleGraph 5).Copy G) (i j : Fin 5) :
    G.Adj (c i) (c j) ↔ j = i + 1 ∨ i = j + 1 := by
  constructor
  · intro hadj
    by_contra hnot
    push Not at hnot
    have hij : i ≠ j := fun h => hadj.ne (congrArg c h)
    have hcases : j = i + 2 ∨ i = j + 2 := by
      clear hadj
      revert i j hij hnot
      decide
    rcases hcases with rfl | rfl
    · have e1 : G.Adj (c i) (c (i + 1)) := c.toHom.map_rel' (fin5_cycle_step i)
      have e2 : G.Adj (c (i + 1)) (c (i + 2)) := by
        rw [← fin5_add_1_1 i]
        exact c.toHom.map_rel' (fin5_cycle_step (i + 1))
      exact hc3 (c i) (c (i + 1)) (c (i + 2)) e1 e2 hadj.symm
    · have e1 : G.Adj (c j) (c (j + 1)) := c.toHom.map_rel' (fin5_cycle_step j)
      have e2 : G.Adj (c (j + 1)) (c (j + 2)) := by
        rw [← fin5_add_1_1 j]
        exact c.toHom.map_rel' (fin5_cycle_step (j + 1))
      exact hc3 (c j) (c (j + 1)) (c (j + 2)) e1 e2 hadj
  · rintro (rfl | rfl)
    · exact c.toHom.map_rel' (fin5_cycle_step i)
    · exact (c.toHom.map_rel' (fin5_cycle_step j)).symm

/-- Pentagon `5`-spoke collar and single-spoke-chord theorem in any cubic `{C_3, C_4, C_8}`-free graph. -/
private lemma pentagon_collar_single_chord {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 5).Copy G) :
    ∃ s : Fin 5 ↪ V,
      (∀ i j, c i ≠ s j) ∧
      (∀ i, G.Adj (c i) (s i)) ∧
      (∀ i : Fin 5, ¬ G.Adj (s i) (s (i + 1))) ∧
      (∀ i j : Fin 5, G.Adj (s i) (s (i + 2)) → G.Adj (s j) (s (j + 2)) → i = j) := by
  have hc_step : ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin5_cycle_step i)
  have hc_prev : ∀ i : Fin 5, G.Adj (c i) (c (i + 4)) := by
    intro i
    have h := (hc_step (i + 4)).symm
    rwa [fin5_4_add_1 i] at h
  have hc_ne : ∀ i j : Fin 5, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
  have hs_ex : ∀ i : Fin 5, ∃ x : V, G.Adj (c i) x ∧ x ≠ c (i + 1) ∧ x ≠ c (i + 4) := by
    intro i
    have h14 : i + 1 ≠ i + 4 := by fin_cases i <;> decide
    exact exists_third_nbr hdeg (hc_step i) (hc_prev i) (hc_ne _ _ h14)
  let sf : Fin 5 → V := fun i => Classical.choose (hs_ex i)
  have hsf_adj : ∀ i : Fin 5, G.Adj (c i) (sf i) := fun i => (Classical.choose_spec (hs_ex i)).1
  have hsf_ne1 : ∀ i : Fin 5, sf i ≠ c (i + 1) := fun i => (Classical.choose_spec (hs_ex i)).2.1
  have hsf_ne4 : ∀ i : Fin 5, sf i ≠ c (i + 4) := fun i => (Classical.choose_spec (hs_ex i)).2.2
  have hcs : ∀ i j : Fin 5, c i ≠ sf j := by
    intro i j hij
    have hadj : G.Adj (c j) (c i) := hij ▸ hsf_adj j
    rcases (pentagon_induced hc3 c j i).mp hadj with rfl | hji
    · exact hsf_ne1 j hij.symm
    · have hi4 : i = j + 4 := by clear hadj hij; revert i j hji; decide
      exact hsf_ne4 j (hij.symm.trans (congrArg c hi4))
  have hsf_inj : Function.Injective sf := by
    intro i j hij
    by_contra hne
    have hcases : ∀ a b : Fin 5, a ≠ b →
        b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 := by decide
    rcases hcases i j hne with rfl | rfl | rfl | rfl
    · exact hc3 (c i) (c (i + 1)) (sf i) (hc_step i) (hij ▸ hsf_adj (i + 1)) (hsf_adj i).symm
    · exact hc3 (c j) (c (j + 1)) (sf j) (hc_step j) (hij.symm ▸ hsf_adj (j + 1)) (hsf_adj j).symm
    · have h12 : (i + 1) + 1 = i + 2 := fin5_add_1_1 i
      rcases no_c4 hc4 (hc_step i) (h12 ▸ hc_step (i + 1))
          (hij ▸ hsf_adj (i + 2)) (hsf_adj i).symm with h02 | h1s
      · exact hc_ne i (i + 2) (by fin_cases i <;> decide) h02
      · exact hcs (i + 1) i h1s
    · have h12 : (j + 1) + 1 = j + 2 := fin5_add_1_1 j
      rcases no_c4 hc4 (hc_step j) (h12 ▸ hc_step (j + 1))
          (hij.symm ▸ hsf_adj (j + 2)) (hsf_adj j).symm with h02 | h1s
      · exact hc_ne j (j + 2) (by fin_cases j <;> decide) h02
      · exact hcs (j + 1) j h1s
  let s : Fin 5 ↪ V := ⟨sf, hsf_inj⟩
  have hs_ne : ∀ i j : Fin 5, i ≠ j → s i ≠ s j := fun i j hij h => hij (s.injective h)
  have hs_adj1 : ∀ i : Fin 5, ¬ G.Adj (s i) (s (i + 1)) := by
    intro i hadj
    rcases no_c4 hc4 (hc_step i) (hsf_adj (i + 1)) hadj.symm (hsf_adj i).symm with h1 | h2
    · exact hcs i (i + 1) h1
    · exact hcs (i + 1) i h2
  have hno_24 : ∀ k : Fin 5, G.Adj (s k) (s (k + 2)) → G.Adj (s (k + 2)) (s (k + 4)) → False := by
    intro k hk02 hk24
    have h34 : (k + 3) + 1 = k + 4 := by fin_cases k <;> decide
    have h23 : (k + 2) + 1 = k + 3 := by fin_cases k <;> decide
    have h12 : (k + 1) + 1 = k + 2 := fin5_add_1_1 k
    apply hc8
    refine copy_eight_of_list (s k) (s (k + 2)) (s (k + 4))
      (c (k + 4)) (c (k + 3)) (c (k + 2)) (c (k + 1)) (c k)
      hk02 hk24 (hsf_adj (k + 4)).symm
      (h34 ▸ (hc_step (k + 3)).symm) (h23 ▸ (hc_step (k + 2)).symm)
      (h12 ▸ (hc_step (k + 1)).symm) (hc_step k).symm (hsf_adj k) ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hs_ne k (k + 2) (by fin_cases k <;> decide),
        hs_ne k (k + 4) (by fin_cases k <;> decide),
        (hcs (k + 4) k).symm, (hcs (k + 3) k).symm, (hcs (k + 2) k).symm,
        (hcs (k + 1) k).symm, (hcs k k).symm⟩,
      ⟨hs_ne (k + 2) (k + 4) (by fin_cases k <;> decide),
        (hcs (k + 4) (k + 2)).symm, (hcs (k + 3) (k + 2)).symm, (hcs (k + 2) (k + 2)).symm,
        (hcs (k + 1) (k + 2)).symm, (hcs k (k + 2)).symm⟩,
      ⟨(hcs (k + 4) (k + 4)).symm, (hcs (k + 3) (k + 4)).symm, (hcs (k + 2) (k + 4)).symm,
        (hcs (k + 1) (k + 4)).symm, (hcs k (k + 4)).symm⟩,
      ⟨hc_ne (k + 4) (k + 3) (by fin_cases k <;> decide),
        hc_ne (k + 4) (k + 2) (by fin_cases k <;> decide),
        hc_ne (k + 4) (k + 1) (by fin_cases k <;> decide),
        hc_ne (k + 4) k (by fin_cases k <;> decide)⟩,
      ⟨hc_ne (k + 3) (k + 2) (by fin_cases k <;> decide),
        hc_ne (k + 3) (k + 1) (by fin_cases k <;> decide),
        hc_ne (k + 3) k (by fin_cases k <;> decide)⟩,
      ⟨hc_ne (k + 2) (k + 1) (by fin_cases k <;> decide),
        hc_ne (k + 2) k (by fin_cases k <;> decide)⟩,
      hc_ne (k + 1) k (by fin_cases k <;> decide)⟩
  have hno_13 : ∀ k : Fin 5, G.Adj (s k) (s (k + 2)) → G.Adj (s (k + 1)) (s (k + 3)) → False := by
    intro k hk02 hk13
    have h23 : (k + 2) + 1 = k + 3 := by fin_cases k <;> decide
    apply hc8
    refine copy_eight_of_list (s k) (s (k + 2)) (c (k + 2)) (c (k + 3))
      (s (k + 3)) (s (k + 1)) (c (k + 1)) (c k)
      hk02 (hsf_adj (k + 2)).symm (h23 ▸ hc_step (k + 2)) (hsf_adj (k + 3))
      hk13.symm (hsf_adj (k + 1)).symm (hc_step k).symm (hsf_adj k) ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨hs_ne k (k + 2) (by fin_cases k <;> decide),
        (hcs (k + 2) k).symm, (hcs (k + 3) k).symm,
        hs_ne k (k + 3) (by fin_cases k <;> decide),
        hs_ne k (k + 1) (by fin_cases k <;> decide),
        (hcs (k + 1) k).symm, (hcs k k).symm⟩,
      ⟨(hcs (k + 2) (k + 2)).symm, (hcs (k + 3) (k + 2)).symm,
        hs_ne (k + 2) (k + 3) (by fin_cases k <;> decide),
        hs_ne (k + 2) (k + 1) (by fin_cases k <;> decide),
        (hcs (k + 1) (k + 2)).symm, (hcs k (k + 2)).symm⟩,
      ⟨hc_ne (k + 2) (k + 3) (by fin_cases k <;> decide),
        hcs (k + 2) (k + 3), hcs (k + 2) (k + 1),
        hc_ne (k + 2) (k + 1) (by fin_cases k <;> decide),
        hc_ne (k + 2) k (by fin_cases k <;> decide)⟩,
      ⟨hcs (k + 3) (k + 3), hcs (k + 3) (k + 1),
        hc_ne (k + 3) (k + 1) (by fin_cases k <;> decide),
        hc_ne (k + 3) k (by fin_cases k <;> decide)⟩,
      ⟨hs_ne (k + 3) (k + 1) (by fin_cases k <;> decide),
        (hcs (k + 1) (k + 3)).symm, (hcs k (k + 3)).symm⟩,
      ⟨(hcs (k + 1) (k + 1)).symm, (hcs k (k + 1)).symm⟩,
      hc_ne (k + 1) k (by fin_cases k <;> decide)⟩
  have hs_chord_uniq : ∀ i j : Fin 5,
      G.Adj (s i) (s (i + 2)) → G.Adj (s j) (s (j + 2)) → i = j := by
    intro i j hi hj
    by_contra hne
    have hcases : ∀ a b : Fin 5, a ≠ b →
        b = a + 2 ∨ a = b + 2 ∨ b = a + 1 ∨ a = b + 1 := by decide
    rcases hcases i j hne with h | h | h | h
    · have h24 : (i + 2) + 2 = i + 4 := by fin_cases i <;> decide
      rw [h, h24] at hj
      exact hno_24 i hi hj
    · have h24 : (j + 2) + 2 = j + 4 := by fin_cases j <;> decide
      rw [h, h24] at hi
      exact hno_24 j hj hi
    · have h13 : (i + 1) + 2 = i + 3 := by fin_cases i <;> decide
      rw [h, h13] at hj
      exact hno_13 i hi hj
    · have h13 : (j + 1) + 2 = j + 3 := by fin_cases j <;> decide
      rw [h, h13] at hi
      exact hno_13 j hj hi
  exact ⟨s, hcs, hsf_adj, hs_adj1, hs_chord_uniq⟩

private lemma fin6_cycle_step (i : Fin 6) : (cycleGraph 6).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma fin6_5_add_1 (i : Fin 6) : (i + 5) + 1 = i := by
  fin_cases i <;> decide

private lemma hex_induced {V : Type*} {G : SimpleGraph V}
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (c : (cycleGraph 6).Copy G) (i j : Fin 6) :
    G.Adj (c i) (c j) ↔ j = i + 1 ∨ i = j + 1 := by
  have hstep : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_cycle_step k)
  constructor
  · intro hadj
    by_contra hnot
    push Not at hnot
    have hij : i ≠ j := fun h => hadj.ne (congrArg c h)
    have hcases : ∀ a b : Fin 6, a ≠ b → b ≠ a + 1 → a ≠ b + 1 →
        b = a + 2 ∨ a = b + 2 ∨ b = a + 3 := by decide
    rcases hcases i j hij hnot.1 hnot.2 with rfl | rfl | rfl
    · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      exact hc3 (c i) (c (i + 1)) (c (i + 2)) (hstep i) (h12 ▸ hstep (i + 1)) hadj.symm
    · have h12 : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
      exact hc3 (c j) (c (j + 1)) (c (j + 2)) (hstep j) (h12 ▸ hstep (j + 1)) hadj
    · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have h23 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
      rcases no_c4 hc4 (hstep i) (h12 ▸ hstep (i + 1)) (h23 ▸ hstep (i + 2)) hadj.symm with h02 | h13
      · have : i = i + 2 := c.injective h02
        exact absurd this (by fin_cases i <;> decide)
      · have : i + 1 = i + 3 := c.injective h13
        exact absurd this (by fin_cases i <;> decide)
  · rintro (rfl | rfl)
    · exact hstep i
    · exact (hstep j).symm

/-- Raw 6-spoke collar around any 6-cycle copy in a cubic `{C_3, C_4, C_5, C_8}`-free graph. -/
private lemma exists_spoke_collar_raw {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c : (cycleGraph 6).Copy G) :
    ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3) ∧
      (∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) → j = i ∨ j = i + 3) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
  have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
    fun i => c.toHom.map_rel' (fin6_cycle_step i)
  have hc_prev : ∀ i : Fin 6, G.Adj (c i) (c (i + 5)) := by
    intro i
    have h := (hc_step (i + 5)).symm
    rwa [fin6_5_add_1 i] at h
  have hc_ne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
  have hw_ex : ∀ i : Fin 6, ∃ x : V, G.Adj (c i) x ∧ x ≠ c (i + 1) ∧ x ≠ c (i + 5) := by
    intro i
    have h15 : i + 1 ≠ i + 5 := by fin_cases i <;> decide
    exact exists_third_nbr hdeg (hc_step i) (hc_prev i) (hc_ne _ _ h15)
  let wf : Fin 6 → V := fun i => Classical.choose (hw_ex i)
  have hwf_adj : ∀ i : Fin 6, G.Adj (c i) (wf i) := fun i => (Classical.choose_spec (hw_ex i)).1
  have hwf_ne1 : ∀ i : Fin 6, wf i ≠ c (i + 1) := fun i => (Classical.choose_spec (hw_ex i)).2.1
  have hwf_ne5 : ∀ i : Fin 6, wf i ≠ c (i + 5) := fun i => (Classical.choose_spec (hw_ex i)).2.2
  have hcw : ∀ i j : Fin 6, c i ≠ wf j := by
    intro i j hij
    have hadj : G.Adj (c j) (c i) := hij ▸ hwf_adj j
    rcases (hex_induced hc3 hc4 c j i).mp hadj with rfl | hji
    · exact hwf_ne1 j hij.symm
    · have hi5 : i = j + 5 := by clear hadj hij; revert i j hji; decide
      exact hwf_ne5 j (hij.symm.trans (congrArg c hi5))
  have hwf_inj : Function.Injective wf := by
    intro i j hij
    by_contra hne
    have hcases : ∀ a b : Fin 6, a ≠ b →
        b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 ∨ b = a + 3 := by decide
    rcases hcases i j hne with rfl | rfl | rfl | rfl | rfl
    · exact hc3 (c i) (c (i + 1)) (wf i) (hc_step i) (hij ▸ hwf_adj (i + 1)) (hwf_adj i).symm
    · exact hc3 (c j) (c (j + 1)) (wf j) (hc_step j) (hij.symm ▸ hwf_adj (j + 1)) (hwf_adj j).symm
    · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      rcases no_c4 hc4 (hc_step i) (h12 ▸ hc_step (i + 1))
          (hij ▸ hwf_adj (i + 2)) (hwf_adj i).symm with h02 | h1w
      · exact hc_ne i (i + 2) (by fin_cases i <;> decide) h02
      · exact hcw (i + 1) i h1w
    · have h12 : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
      rcases no_c4 hc4 (hc_step j) (h12 ▸ hc_step (j + 1))
          (hij.symm ▸ hwf_adj (j + 2)) (hwf_adj j).symm with h02 | h1w
      · exact hc_ne j (j + 2) (by fin_cases j <;> decide) h02
      · exact hcw (j + 1) j h1w
    · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      have h23 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
      apply hc5
      refine copy_five_of_list (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (wf i)
        (hc_step i) (h12 ▸ hc_step (i + 1)) (h23 ▸ hc_step (i + 2))
        (hij ▸ hwf_adj (i + 3)) (hwf_adj i).symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hc_ne i (i + 1) (by fin_cases i <;> decide),
          hc_ne i (i + 2) (by fin_cases i <;> decide),
          hc_ne i (i + 3) (by fin_cases i <;> decide), hcw i i⟩,
        ⟨hc_ne (i + 1) (i + 2) (by fin_cases i <;> decide),
          hc_ne (i + 1) (i + 3) (by fin_cases i <;> decide), hcw (i + 1) i⟩,
        ⟨hc_ne (i + 2) (i + 3) (by fin_cases i <;> decide), hcw (i + 2) i⟩,
        hcw (i + 3) i⟩
  let w : Fin 6 ↪ V := ⟨wf, hwf_inj⟩
  have hw_ne : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j hij h => hij (w.injective h)
  have hw_int : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j hadj
    by_contra hj3
    have hij : i ≠ j := fun h => hadj.ne (congrArg w h)
    have hcases : ∀ a b : Fin 6, a ≠ b → b ≠ a + 3 →
        b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 := by decide
    rcases hcases i j hij hj3 with rfl | rfl | rfl | rfl
    · rcases no_c4 hc4 (hc_step i) (hwf_adj (i + 1)) hadj.symm (hwf_adj i).symm with hcw1 | hcw2
      · exact hcw i (i + 1) hcw1
      · exact hcw (i + 1) i hcw2
    · rcases no_c4 hc4 (hc_step j) (hwf_adj (j + 1)) hadj (hwf_adj j).symm with hcw1 | hcw2
      · exact hcw j (j + 1) hcw1
      · exact hcw (j + 1) j hcw2
    · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
      apply hc5
      refine copy_five_of_list (c i) (c (i + 1)) (c (i + 2)) (w (i + 2)) (w i)
        (hc_step i) (h12 ▸ hc_step (i + 1)) (hwf_adj (i + 2)) hadj.symm (hwf_adj i).symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hc_ne i (i + 1) (by fin_cases i <;> decide),
          hc_ne i (i + 2) (by fin_cases i <;> decide), hcw i (i + 2), hcw i i⟩,
        ⟨hc_ne (i + 1) (i + 2) (by fin_cases i <;> decide), hcw (i + 1) (i + 2), hcw (i + 1) i⟩,
        ⟨hcw (i + 2) (i + 2), hcw (i + 2) i⟩,
        hw_ne (i + 2) i (by fin_cases i <;> decide)⟩
    · have h12 : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
      apply hc5
      refine copy_five_of_list (c j) (c (j + 1)) (c (j + 2)) (w (j + 2)) (w j)
        (hc_step j) (h12 ▸ hc_step (j + 1)) (hwf_adj (j + 2)) hadj (hwf_adj j).symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hc_ne j (j + 1) (by fin_cases j <;> decide),
          hc_ne j (j + 2) (by fin_cases j <;> decide), hcw j (j + 2), hcw j j⟩,
        ⟨hc_ne (j + 1) (j + 2) (by fin_cases j <;> decide), hcw (j + 1) (j + 2), hcw (j + 1) j⟩,
        ⟨hcw (j + 2) (j + 2), hcw (j + 2) j⟩,
        hw_ne (j + 2) j (by fin_cases j <;> decide)⟩
  have hw_one : ∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) →
      j = i ∨ j = i + 3 := by
    intro i j hi hj
    by_contra hnot
    push Not at hnot
    have hcases : ∀ a b : Fin 6, b ≠ a → b ≠ a + 3 →
        (b = a + 1 ∨ b = a + 4) ∨ (b = a + 2 ∨ b = a + 5) := by decide
    rcases hcases i j hnot.1 hnot.2 with hj14 | hj25
    · have h14 : G.Adj (w (i + 1)) (w (i + 4)) := by
        rcases hj14 with rfl | rfl
        · have : (i + 1) + 3 = i + 4 := by fin_cases i <;> decide
          rwa [this] at hj
        · have : (i + 4) + 3 = i + 1 := by fin_cases i <;> decide
          rw [this] at hj
          exact hj.symm
      have h34 : (i + 3) + 1 = i + 4 := by fin_cases i <;> decide
      apply hc8
      refine copy_eight_of_list (w i) (c i) (c (i + 1)) (w (i + 1))
        (w (i + 4)) (c (i + 4)) (c (i + 3)) (w (i + 3))
        (hwf_adj i).symm (hc_step i) (hwf_adj (i + 1)) h14
        (hwf_adj (i + 4)).symm (h34 ▸ (hc_step (i + 3)).symm) (hwf_adj (i + 3)) hi.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(hcw i i).symm, (hcw (i + 1) i).symm, hw_ne i (i + 1) (by fin_cases i <;> decide),
          hw_ne i (i + 4) (by fin_cases i <;> decide), (hcw (i + 4) i).symm,
          (hcw (i + 3) i).symm, hw_ne i (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨hc_ne i (i + 1) (by fin_cases i <;> decide), hcw i (i + 1), hcw i (i + 4),
          hc_ne i (i + 4) (by fin_cases i <;> decide),
          hc_ne i (i + 3) (by fin_cases i <;> decide), hcw i (i + 3)⟩,
        ⟨hcw (i + 1) (i + 1), hcw (i + 1) (i + 4),
          hc_ne (i + 1) (i + 4) (by fin_cases i <;> decide),
          hc_ne (i + 1) (i + 3) (by fin_cases i <;> decide), hcw (i + 1) (i + 3)⟩,
        ⟨hw_ne (i + 1) (i + 4) (by fin_cases i <;> decide), (hcw (i + 4) (i + 1)).symm,
          (hcw (i + 3) (i + 1)).symm, hw_ne (i + 1) (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨(hcw (i + 4) (i + 4)).symm, (hcw (i + 3) (i + 4)).symm,
          hw_ne (i + 4) (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨hc_ne (i + 4) (i + 3) (by fin_cases i <;> decide), hcw (i + 4) (i + 3)⟩,
        hcw (i + 3) (i + 3)⟩
    · have h25 : G.Adj (w (i + 2)) (w (i + 5)) := by
        rcases hj25 with rfl | rfl
        · have : (i + 2) + 3 = i + 5 := by fin_cases i <;> decide
          rwa [this] at hj
        · have : (i + 5) + 3 = i + 2 := by fin_cases i <;> decide
          rw [this] at hj
          exact hj.symm
      have h23 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
      apply hc8
      refine copy_eight_of_list (w i) (c i) (c (i + 5)) (w (i + 5))
        (w (i + 2)) (c (i + 2)) (c (i + 3)) (w (i + 3))
        (hwf_adj i).symm (hc_prev i) (hwf_adj (i + 5)) h25.symm
        (hwf_adj (i + 2)).symm (h23 ▸ hc_step (i + 2)) (hwf_adj (i + 3)) hi.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(hcw i i).symm, (hcw (i + 5) i).symm, hw_ne i (i + 5) (by fin_cases i <;> decide),
          hw_ne i (i + 2) (by fin_cases i <;> decide), (hcw (i + 2) i).symm,
          (hcw (i + 3) i).symm, hw_ne i (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨hc_ne i (i + 5) (by fin_cases i <;> decide), hcw i (i + 5), hcw i (i + 2),
          hc_ne i (i + 2) (by fin_cases i <;> decide),
          hc_ne i (i + 3) (by fin_cases i <;> decide), hcw i (i + 3)⟩,
        ⟨hcw (i + 5) (i + 5), hcw (i + 5) (i + 2),
          hc_ne (i + 5) (i + 2) (by fin_cases i <;> decide),
          hc_ne (i + 5) (i + 3) (by fin_cases i <;> decide), hcw (i + 5) (i + 3)⟩,
        ⟨hw_ne (i + 5) (i + 2) (by fin_cases i <;> decide), (hcw (i + 2) (i + 5)).symm,
          (hcw (i + 3) (i + 5)).symm, hw_ne (i + 5) (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨(hcw (i + 2) (i + 2)).symm, (hcw (i + 3) (i + 2)).symm,
          hw_ne (i + 2) (i + 3) (by fin_cases i <;> decide)⟩,
        ⟨hc_ne (i + 2) (i + 3) (by fin_cases i <;> decide), hcw (i + 2) (i + 3)⟩,
        hcw (i + 3) (i + 3)⟩
  have hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3 := by
    intro u huc huw i j hui huj
    by_contra hnot
    push Not at hnot
    have hcases : ∀ a b : Fin 6, b ≠ a → b ≠ a + 3 →
        b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 := by decide
    have h_adj1 : ∀ k : Fin 6, G.Adj u (w k) → G.Adj u (w (k + 1)) → False := by
      intro k hk1 hk2
      apply hc5
      refine copy_five_of_list u (w k) (c k) (c (k + 1)) (w (k + 1))
        hk1 (hwf_adj k).symm (hc_step k) (hwf_adj (k + 1)) hk2.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨huw k, huc k, huc (k + 1), huw (k + 1)⟩,
        ⟨(hcw k k).symm, (hcw (k + 1) k).symm, hw_ne k (k + 1) (by fin_cases k <;> decide)⟩,
        ⟨hc_ne k (k + 1) (by fin_cases k <;> decide), hcw k (k + 1)⟩,
        hcw (k + 1) (k + 1)⟩
    have h_adj2 : ∀ k : Fin 6, G.Adj u (w k) → G.Adj u (w (k + 2)) → False := by
      intro k hk1 hk2
      have h54 : (k + 4) + 1 = k + 5 := by fin_cases k <;> decide
      have h43 : (k + 3) + 1 = k + 4 := by fin_cases k <;> decide
      have h32 : (k + 2) + 1 = k + 3 := by fin_cases k <;> decide
      apply hc8
      refine copy_eight_of_list u (w k) (c k) (c (k + 5)) (c (k + 4)) (c (k + 3)) (c (k + 2)) (w (k + 2))
        hk1 (hwf_adj k).symm (hc_prev k) (h54 ▸ (hc_step (k + 4)).symm)
        (h43 ▸ (hc_step (k + 3)).symm) (h32 ▸ (hc_step (k + 2)).symm)
        (hwf_adj (k + 2)) hk2.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨huw k, huc k, huc (k + 5), huc (k + 4), huc (k + 3), huc (k + 2), huw (k + 2)⟩,
        ⟨(hcw k k).symm, (hcw (k + 5) k).symm, (hcw (k + 4) k).symm, (hcw (k + 3) k).symm,
          (hcw (k + 2) k).symm, hw_ne k (k + 2) (by fin_cases k <;> decide)⟩,
        ⟨hc_ne k (k + 5) (by fin_cases k <;> decide), hc_ne k (k + 4) (by fin_cases k <;> decide),
          hc_ne k (k + 3) (by fin_cases k <;> decide), hc_ne k (k + 2) (by fin_cases k <;> decide),
          hcw k (k + 2)⟩,
        ⟨hc_ne (k + 5) (k + 4) (by fin_cases k <;> decide),
          hc_ne (k + 5) (k + 3) (by fin_cases k <;> decide),
          hc_ne (k + 5) (k + 2) (by fin_cases k <;> decide), hcw (k + 5) (k + 2)⟩,
        ⟨hc_ne (k + 4) (k + 3) (by fin_cases k <;> decide),
          hc_ne (k + 4) (k + 2) (by fin_cases k <;> decide), hcw (k + 4) (k + 2)⟩,
        ⟨hc_ne (k + 3) (k + 2) (by fin_cases k <;> decide), hcw (k + 3) (k + 2)⟩,
        hcw (k + 2) (k + 2)⟩
    rcases hcases i j hnot.1 hnot.2 with rfl | rfl | rfl | rfl
    · exact h_adj1 i hui huj
    · exact h_adj1 j huj hui
    · exact h_adj2 i hui huj
    · exact h_adj2 j huj hui
  exact ⟨w, hcw, hwf_adj, hw_int, hw_one, hw_ext⟩

/-- Periodic locally non-backtracking walk of period `L >= 3` yields a simple cycle of length `<= L`. -/
private lemma cycle_of_periodic_nbt {V : Type*} {G : SimpleGraph V}
    {L : ℕ} (hL3 : 3 ≤ L) (w : ℕ → V)
    (hper : ∀ t : ℕ, w (t + L) = w t)
    (hadj : ∀ t : ℕ, G.Adj (w t) (w (t + 1)))
    (hnbt : ∀ t : ℕ, w t ≠ w (t + 2)) :
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ L ∧ cycleGraph d ⊑ G := by
  have hex : ∃ d : ℕ, 1 ≤ d ∧ ∃ i : ℕ, w (i + d) = w i := ⟨L, by omega, 0, hper 0⟩
  let d : ℕ := Nat.find hex
  obtain ⟨hd1, i₀, hi₀⟩ := Nat.find_spec hex
  have hd_le : d ≤ L := Nat.find_min' hex ⟨by omega, 0, hper 0⟩
  have hd_ne1 : d ≠ 1 := fun h => (hadj i₀).ne.symm (h ▸ hi₀)
  have hd_ne2 : d ≠ 2 := fun h => (hnbt i₀).symm (h ▸ hi₀)
  have hd3 : 3 ≤ d := by omega
  let C : List V := (List.range d).map (fun s => w (i₀ + s))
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
  have hC_ch : C.IsChain G.Adj := by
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
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G C (by rw [hC_len]; exact hd3)
    hC_nd hC_ch (by
      intro _
      rw [hC_lst, hC_hd, ← hi₀, show i₀ + d = (i₀ + (d - 1)) + 1 by omega]
      exact hadj (i₀ + (d - 1)))
  rw [hC_len] at hring
  exact ⟨d, hd3, hd_le, hring⟩

private lemma cycle_of_open_nbt_loop {V : Type*} {G : SimpleGraph V}
    {a k : ℕ} (hka : k < a) (F : ℕ → V)
    (hadj : ∀ i : ℕ, i < a → G.Adj (F i) (F (i + 1)))
    (hnbt : ∀ i : ℕ, i + 2 ≤ a → F i ≠ F (i + 2))
    (hloop : F k = F a) :
    ∃ d : ℕ, 3 ≤ d ∧ d ≤ a - k ∧ cycleGraph d ⊑ G := by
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
  let C : List V := (List.range d).map (fun s => F (i + s))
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
  have hC_ch : C.IsChain G.Adj := by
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
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G C (by rw [hC_len]; exact hd3)
    hC_nd hC_ch (by
      intro _
      rw [hC_lst, hC_hd, hfij, show j = (j - 1) + 1 by omega]
      exact hadj (j - 1) (by omega))
  rw [hC_len] at hring
  exact ⟨d, hd3, by omega, hring⟩

/-- Cubic Moore ball lower bound: if `G` is cubic and has no `L`-cycle for `3 <= L <= 2 * D`,
the non-backtracking walks of length `<= D` from `r₀` map injectively to `V`. -/
private lemma nbt_ball_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (r₀ : V)
    (hdeg : ∀ x, G.degree x = 3)
    (D : ℕ)
    (hno_cyc : ∀ L : ℕ, 3 ≤ L → L ≤ 2 * D → ¬ cycleGraph L ⊑ G) :
    (∑ d ∈ Finset.range (D + 1), if d = 0 then 1 else 3 * 2 ^ (d - 1)) ≤ Fintype.card V := by
  let P : (d : ℕ) → Finset (Fin (d + 1) → V) := fun d =>
    Finset.univ.filter (fun f : Fin (d + 1) → V =>
      f 0 = r₀ ∧
      (∀ i : ℕ, (hi : i + 1 < d + 1) → G.Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩)) ∧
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
  have hP1_card : (P 1).card = 3 := by
    have hbij : (P 1).card = (G.neighborFinset r₀).card := by
      apply Finset.card_bij (fun (f : Fin 2 → V) _ => f 1)
      · intro f hf
        rcases (Finset.mem_filter.mp hf).2 with ⟨hf0, hadj, _⟩
        rw [G.mem_neighborFinset, ← hf0]
        exact hadj 0 (by omega)
      · intro f₁ hf₁ f₂ hf₂ heq
        rcases (Finset.mem_filter.mp hf₁).2 with ⟨hf10, _, _⟩
        rcases (Finset.mem_filter.mp hf₂).2 with ⟨hf20, _, _⟩
        ext i; fin_cases i
        · exact hf10.trans hf20.symm
        · exact heq
      · intro v hv
        rw [G.mem_neighborFinset] at hv
        refine ⟨![r₀, v], ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, rfl, ?_, ?_⟩
        · intro i hi
          have hi0 : i = 0 := by omega
          subst hi0; exact hv
        · intro i hi; omega
    rw [hbij, card_neighborFinset_eq_degree, hdeg r₀]
  have hP_step : ∀ d : ℕ, (P (d + 2)).card = 2 * (P (d + 1)).card := by
    intro d
    let F : (Fin (d + 2) → V) → Finset V := fun f =>
      (G.neighborFinset (f ⟨d + 1, by omega⟩)).erase (f ⟨d, by omega⟩)
    have hbij : (P (d + 2)).card = ((P (d + 1)).sigma F).card := by
      apply Finset.card_bij
        (fun (g : Fin (d + 3) → V) _ => ⟨fun j => g ⟨j.val, by omega⟩, g ⟨d + 2, by omega⟩⟩)
      · intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hg0, hadj, hnbt⟩
        rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, hg0,
            fun i hi => hadj i (by omega), fun i hi => hnbt i (by omega)⟩
        · dsimp only [F]
          rw [Finset.mem_erase, G.mem_neighborFinset]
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
        rw [G.mem_neighborFinset] at hw_adj
        let g : Fin (d + 3) → V := fun j =>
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
    have hF_card : ∀ f ∈ P (d + 1), (F f).card = 2 := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨_, hadj_f, _⟩
      have hmem : f ⟨d, by omega⟩ ∈ G.neighborFinset (f ⟨d + 1, by omega⟩) := by
        rw [G.mem_neighborFinset]
        exact (hadj_f d (by omega)).symm
      dsimp only [F]
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree, hdeg]
    rw [hbij, Finset.card_sigma, Finset.sum_congr rfl hF_card,
      Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hP_card : ∀ d : ℕ, (P d).card = if d = 0 then 1 else 3 * 2 ^ (d - 1) := by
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
    let F : ℕ → V := fun i => if hi : i < a + 1 then f ⟨i, hi⟩ else r₀
    let Gf : ℕ → V := fun i => if hi : i < b + 1 then g ⟨i, hi⟩ else r₀
    have hF_eq : ∀ (i : ℕ) (hi : i < a + 1), F i = f ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hG_eq : ∀ (i : ℕ) (hi : i < b + 1), Gf i = g ⟨i, hi⟩ := fun i hi => dif_pos hi
    have hF0 : F 0 = r₀ := by rw [hF_eq 0 (by omega)]; exact hf0
    have hG0 : Gf 0 = r₀ := by rw [hG_eq 0 (by omega)]; exact hg0
    have hF_adj : ∀ i : ℕ, i < a → G.Adj (F i) (F (i + 1)) := by
      intro i hi
      rw [hF_eq i (by omega), hF_eq (i + 1) (by omega)]
      exact hadj_f i (by omega)
    have hG_adj : ∀ i : ℕ, i < b → G.Adj (Gf i) (Gf (i + 1)) := by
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
      let u : Σ d, Fin (d + 1) → V := ⟨a', fun j => f ⟨j.val, by omega⟩⟩
      let v : Σ d, Fin (d + 1) → V := ⟨b', fun j => g ⟨j.val, by omega⟩⟩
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
        let w : ℕ → V := fun t =>
          if t % L < p₁ then F (k + t % L) else Gf (b - (t % L - p₁))
        have hw_per : ∀ t : ℕ, w (t + L) = w t := by
          intro t; dsimp only [w]; rw [Nat.add_mod_right]
        have hw_mod : ∀ t : ℕ, w t = w (t % L) := by
          intro t; dsimp only [w]; rw [Nat.mod_mod]
        have hw_val : ∀ r : ℕ, r < L →
            w r = (if r < p₁ then F (k + r) else Gf (b - (r - p₁))) := by
          intro r hrL; dsimp only [w]; rw [Nat.mod_eq_of_lt hrL]
        have hw_adj : ∀ t : ℕ, G.Adj (w t) (w (t + 1)) := by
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
  have hcard_le : Ball.card ≤ (Finset.univ : Finset V).card :=
    Finset.card_le_card_of_injOn (fun x => x.2 ⟨x.1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) hend_inj
  rw [Finset.card_univ] at hcard_le
  have hBall_eq : Ball.card =
      ∑ d ∈ Finset.range (D + 1), (if d = 0 then 1 else 3 * 2 ^ (d - 1)) := by
    dsimp only [Ball]
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl (fun d _ => hP_card d)
  rwa [hBall_eq] at hcard_le

/-- McGee cage bound `24 <= |V|` in any cubic `{C_3..C_6, C_8}`-free graph of even order
(eliminating `|V| = 22` directly via `¬ cycleGraph 8 ⊑ G`, without vertex-transitivity). -/
private lemma card_ge_24_mcgee_no_c8 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h14 : 14 ≤ Fintype.card V)
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (heven : Even (Fintype.card V)) :
    24 ≤ Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r₀⟩ := hne
  have hc3_copy : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨c⟩
    exact hc3 (c 0) (c 1) (c 2)
      (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide))
  have h22 : 22 ≤ Fintype.card V := by
    have hb := nbt_ball_bound r₀ hdeg 3 (by
      intro L hL3 hL6
      have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 := by omega
      rcases hcases with rfl | rfl | rfl | rfl
      · exact hc3_copy
      · exact hc4
      · exact hc5
      · exact hc6)
    have hsum : (∑ d ∈ Finset.range 4, if d = 0 then 1 else 3 * 2 ^ (d - 1)) = 22 := by decide
    rwa [hsum] at hb
  have hne22 : Fintype.card V ≠ 22 := by
    intro hcard22
    let N1 : Finset V := G.neighborFinset r₀
    have hN1_card : N1.card = 3 := (G.card_neighborFinset_eq_degree r₀).trans (hdeg r₀)
    have hr0_not_N1 : r₀ ∉ N1 := G.notMem_neighborFinset_self r₀
    let Bu : V → Finset V := fun u => (G.neighborFinset u).erase r₀
    have hBu_card : ∀ u ∈ N1, (Bu u).card = 2 := by
      intro u hu
      have hr0_u : r₀ ∈ G.neighborFinset u :=
        (G.mem_neighborFinset u r₀).mpr ((G.mem_neighborFinset r₀ u).mp hu).symm
      rw [Finset.card_erase_of_mem hr0_u, G.card_neighborFinset_eq_degree u, hdeg u]
    have hBu_disj : ∀ u₁ ∈ N1, ∀ u₂ ∈ N1, u₁ ≠ u₂ → Disjoint (Bu u₁) (Bu u₂) := by
      intro u₁ hu1 u₂ hu2 hne_u
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rcases Finset.mem_erase.mp hx1 with ⟨hxr0, hxu1⟩
      have hxu2 := Finset.mem_of_mem_erase hx2
      rcases no_c4 hc4 ((G.mem_neighborFinset r₀ u₁).mp hu1)
          ((G.mem_neighborFinset u₁ x).mp hxu1)
          ((G.mem_neighborFinset u₂ x).mp hxu2).symm
          ((G.mem_neighborFinset r₀ u₂).mp hu2).symm with h | h
      · exact hxr0 h.symm
      · exact hne_u h
    let N2 : Finset V := N1.biUnion Bu
    have hN2_card : N2.card = 6 := by
      dsimp [N2]
      rw [Finset.card_biUnion hBu_disj, Finset.sum_congr rfl hBu_card,
        Finset.sum_const, smul_eq_mul, hN1_card]
    have hr0_not_N2 : r₀ ∉ N2 := by
      intro h
      rcases Finset.mem_biUnion.mp h with ⟨u, _, hr0B⟩
      exact (Finset.mem_erase.mp hr0B).1 rfl
    have hN1_N2_disj : Disjoint N1 N2 := by
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_biUnion.mp hv2 with ⟨u, hu1, hvB⟩
      exact hc3 r₀ u v ((G.mem_neighborFinset r₀ u).mp hu1)
        ((G.mem_neighborFinset u v).mp (Finset.mem_of_mem_erase hvB))
        ((G.mem_neighborFinset r₀ v).mp hv1).symm
    -- N2 is an independent set (by hc3 and hc5)
    have hN2_indep : ∀ x ∈ N2, ∀ y ∈ N2, ¬ G.Adj x y := by
      intro x hx y hy hxy
      rcases Finset.mem_biUnion.mp hx with ⟨u₁, hu1, hxB⟩
      rcases Finset.mem_biUnion.mp hy with ⟨u₂, hu2, hyB⟩
      have hux : G.Adj u₁ x := (G.mem_neighborFinset u₁ x).mp (Finset.mem_of_mem_erase hxB)
      have huy : G.Adj u₂ y := (G.mem_neighborFinset u₂ y).mp (Finset.mem_of_mem_erase hyB)
      by_cases hu_eq : u₁ = u₂
      · subst hu_eq
        exact hc3 u₁ x y hux hxy huy.symm
      · apply hc5
        refine copy_five_of_list r₀ u₁ x y u₂
          ((G.mem_neighborFinset r₀ u₁).mp hu1) hux hxy huy.symm
          ((G.mem_neighborFinset r₀ u₂).mp hu2).symm ?_
        have hx_not_N1 : x ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx
        have hy_not_N1 : y ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hy
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hr0_not_N1 (h ▸ hu1), (Finset.mem_erase.mp hxB).1.symm,
            (Finset.mem_erase.mp hyB).1.symm, fun h => hr0_not_N1 (h ▸ hu2)⟩,
          ⟨hux.ne, fun h => hy_not_N1 (h ▸ hu1), hu_eq⟩,
          ⟨hxy.ne, fun h => hx_not_N1 (h ▸ hu2)⟩,
          huy.ne.symm⟩
    let B2 : Finset V := insert r₀ (N1 ∪ N2)
    have hB2_card : B2.card = 10 := by
      dsimp [B2]
      rw [Finset.card_insert_of_notMem (by simp [hr0_not_N1, hr0_not_N2]),
        Finset.card_union_of_disjoint hN1_N2_disj, hN1_card, hN2_card]
    let N3 : Finset V := Finset.univ \ B2
    have hN3_card : N3.card = 12 := by
      dsimp [N3]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ B2), Finset.card_univ, hcard22, hB2_card]
    have hN3_disj_r0 : ∀ z ∈ N3, z ≠ r₀ :=
      fun z hz h => (Finset.mem_sdiff.mp hz).2 (h ▸ Finset.mem_insert_self _ _)
    have hN3_not_N1 : ∀ z ∈ N3, z ∉ N1 :=
      fun z hz h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
    have hN3_not_N2 : ∀ z ∈ N3, z ∉ N2 :=
      fun z hz h => (Finset.mem_sdiff.mp hz).2 (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
    -- Every x ∈ N2 has exactly 2 neighbors in N3
    have hdeg_N2_to_N3 : ∀ x ∈ N2, (N3.filter (G.Adj x)).card = 2 := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨u, hu1, hxB⟩
      have hux : G.Adj x u := ((G.mem_neighborFinset u x).mp (Finset.mem_of_mem_erase hxB)).symm
      have heq : N3.filter (G.Adj x) = (G.neighborFinset x).erase u := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
        constructor
        · rintro ⟨hz3, hxz⟩
          exact ⟨fun hzu => hN3_not_N1 z hz3 (hzu ▸ hu1), hxz⟩
        · rintro ⟨hzu, hxz⟩
          refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, ?_⟩, hxz⟩
          intro hzB2
          rcases Finset.mem_insert.mp hzB2 with hzr0 | hz12
          · subst z
            exact Finset.disjoint_right.mp hN1_N2_disj hx ((G.mem_neighborFinset r₀ x).mpr hxz.symm)
          · rcases Finset.mem_union.mp hz12 with hz1 | hz2
            · have hxBz : x ∈ Bu z :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hxB).1, (G.mem_neighborFinset z x).mpr hxz.symm⟩
              exact Finset.disjoint_left.mp (hBu_disj u hu1 z hz1 hzu.symm) hxB hxBz
            · exact hN2_indep x hx z hz2 hxz
      rw [heq, Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux),
        G.card_neighborFinset_eq_degree x, hdeg x]
    -- Every z ∈ N3 has at most 1 neighbor in N2 (by hc4 and hc6)
    have hdeg_N3_to_N2_le : ∀ z ∈ N3, (N2.filter (G.Adj z)).card ≤ 1 := by
      intro z hz3
      by_contra hgt1
      have hge2 : 1 < (N2.filter (G.Adj z)).card := by omega
      obtain ⟨x₁, hx1_f, x₂, hx2_f, hx12_ne⟩ := Finset.one_lt_card.mp hge2
      rcases Finset.mem_filter.mp hx1_f with ⟨hx1_2, hzx1⟩
      rcases Finset.mem_filter.mp hx2_f with ⟨hx2_2, hzx2⟩
      rcases Finset.mem_biUnion.mp hx1_2 with ⟨u₁, hu1, hx1B⟩
      rcases Finset.mem_biUnion.mp hx2_2 with ⟨u₂, hu2, hx2B⟩
      have hu1x1 : G.Adj u₁ x₁ := (G.mem_neighborFinset u₁ x₁).mp (Finset.mem_of_mem_erase hx1B)
      have hu2x2 : G.Adj u₂ x₂ := (G.mem_neighborFinset u₂ x₂).mp (Finset.mem_of_mem_erase hx2B)
      by_cases hu_eq : u₁ = u₂
      · subst hu_eq
        rcases no_c4 hc4 hu1x1 hzx1.symm hzx2 hu2x2.symm with huz | hxx
        · exact hN3_not_N1 z hz3 (huz ▸ hu1)
        · exact hx12_ne hxx
      · apply hc6
        refine copy_six_of_list r₀ u₁ x₁ z x₂ u₂
          ((G.mem_neighborFinset r₀ u₁).mp hu1) hu1x1 hzx1.symm hzx2 hu2x2.symm
          ((G.mem_neighborFinset r₀ u₂).mp hu2).symm ?_
        have hx1_not1 : x₁ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx1_2
        have hx2_not1 : x₂ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx2_2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨fun h => hr0_not_N1 (h ▸ hu1), (Finset.mem_erase.mp hx1B).1.symm,
            (hN3_disj_r0 z hz3).symm, (Finset.mem_erase.mp hx2B).1.symm,
            fun h => hr0_not_N1 (h ▸ hu2)⟩,
          ⟨hu1x1.ne, fun h => hN3_not_N1 z hz3 (h ▸ hu1),
            fun h => hx2_not1 (h ▸ hu1), hu_eq⟩,
          ⟨fun h => hN3_not_N2 z hz3 (h ▸ hx1_2), hx12_ne,
            fun h => hx1_not1 (h ▸ hu2)⟩,
          ⟨fun h => hN3_not_N2 z hz3 (h ▸ hx2_2), fun h => hN3_not_N1 z hz3 (h ▸ hu2)⟩,
          fun h => hx2_not1 (h ▸ hu2)⟩
    -- Double-counting edges between N2 and N3 forces (N2.filter (G.Adj z)).card = 1 for all z ∈ N3!
    have hsum_12 : ∑ z ∈ N3, (N2.filter (G.Adj z)).card = 12 := by
      have hcomm : ∑ z ∈ N3, (N2.filter (G.Adj z)).card =
          ∑ x ∈ N2, (N3.filter (G.Adj x)).card := by
        simp only [Finset.card_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
        by_cases h : G.Adj z x
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun h' => h h'.symm)]
      rw [hcomm, Finset.sum_congr rfl hdeg_N2_to_N3, Finset.sum_const, smul_eq_mul, hN2_card]
    have hdeg_N3_to_N2_eq : ∀ z ∈ N3, (N2.filter (G.Adj z)).card = 1 := by
      intro z hz3
      by_contra hne1
      have h0 : (N2.filter (G.Adj z)).card = 0 := by
        have := hdeg_N3_to_N2_le z hz3; omega
      have hlt : ∑ w ∈ N3, (N2.filter (G.Adj w)).card < ∑ _w ∈ N3, 1 := by
        apply Finset.sum_lt_sum (fun w hw => hdeg_N3_to_N2_le w hw)
        exact ⟨z, hz3, by omega⟩
      rw [hsum_12, Finset.sum_const, smul_eq_mul, hN3_card] at hlt
      omega
    -- Every z ∈ N3 has no neighbors in {r₀} ∪ N1, hence 2 neighbors in N3!
    have hN3_nbr_sub : ∀ z ∈ N3, G.neighborFinset z ⊆ N2 ∪ N3 := by
      intro z hz3 w hw
      have hzw : G.Adj z w := (G.mem_neighborFinset z w).mp hw
      by_cases hwB2 : w ∈ B2
      · rcases Finset.mem_insert.mp hwB2 with hwr0 | hw12
        · subst w
          exact absurd ((G.mem_neighborFinset r₀ z).mpr hzw.symm) (hN3_not_N1 z hz3)
        · rcases Finset.mem_union.mp hw12 with hw1 | hw2
          · have hzBw : z ∈ Bu w :=
              Finset.mem_erase.mpr ⟨hN3_disj_r0 z hz3, (G.mem_neighborFinset w z).mpr hzw.symm⟩
            exact absurd (Finset.mem_biUnion.mpr ⟨w, hw1, hzBw⟩) (hN3_not_N2 z hz3)
          · exact Finset.mem_union_left _ hw2
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwB2⟩)
    have hdeg_N3_int : ∀ z ∈ N3, (N3.filter (G.Adj z)).card = 2 := by
      intro z hz3
      have hpart : G.neighborFinset z = (N2.filter (G.Adj z)) ∪ (N3.filter (G.Adj z)) := by
        ext w
        simp only [G.mem_neighborFinset, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hzw
          rcases Finset.mem_union.mp (hN3_nbr_sub z hz3 ((G.mem_neighborFinset z w).mpr hzw)) with h2 | h3
          · exact Or.inl ⟨h2, hzw⟩
          · exact Or.inr ⟨h3, hzw⟩
        · rintro (⟨_, hzw⟩ | ⟨_, hzw⟩) <;> exact hzw
      have hdisj23 : Disjoint (N2.filter (G.Adj z)) (N3.filter (G.Adj z)) := by
        rw [Finset.disjoint_left]
        intro w hw2 hw3
        exact hN3_not_N2 w (Finset.mem_filter.mp hw3).1 (Finset.mem_filter.mp hw2).1
      have hc := (G.card_neighborFinset_eq_degree z).trans (hdeg z)
      rw [hpart, Finset.card_union_of_disjoint hdisj23, hdeg_N3_to_N2_eq z hz3] at hc
      omega
    -- Pick z₁ ∈ N3 and two distinct N3-neighbors z₀, z₂ of z₁
    obtain ⟨z₁, hz1_3⟩ := Finset.card_pos.mp (by omega : 0 < N3.card)
    obtain ⟨z₀, hz0_f, z₂, hz2_f, hz02_ne⟩ :=
      Finset.one_lt_card.mp (by rw [hdeg_N3_int z₁ hz1_3]; omega)
    rcases Finset.mem_filter.mp hz0_f with ⟨hz0_3, hz10⟩
    rcases Finset.mem_filter.mp hz2_f with ⟨hz2_3, hz12⟩
    -- Pick N2-neighbors x₀ of z₀ and x₂ of z₂, and their N1-parents u₀, u₂
    obtain ⟨x₀, hx0_f⟩ := Finset.card_pos.mp (by rw [hdeg_N3_to_N2_eq z₀ hz0_3]; omega)
    obtain ⟨x₂, hx2_f⟩ := Finset.card_pos.mp (by rw [hdeg_N3_to_N2_eq z₂ hz2_3]; omega)
    rcases Finset.mem_filter.mp hx0_f with ⟨hx0_2, hz0x0⟩
    rcases Finset.mem_filter.mp hx2_f with ⟨hx2_2, hz2x2⟩
    rcases Finset.mem_biUnion.mp hx0_2 with ⟨u₀, hu0_1, hx0B⟩
    rcases Finset.mem_biUnion.mp hx2_2 with ⟨u₂, hu2_1, hx2B⟩
    have hu0x0 : G.Adj u₀ x₀ := (G.mem_neighborFinset u₀ x₀).mp (Finset.mem_of_mem_erase hx0B)
    have hu2x2 : G.Adj u₂ x₂ := (G.mem_neighborFinset u₂ x₂).mp (Finset.mem_of_mem_erase hx2B)
    have hx02_ne : x₀ ≠ x₂ := by
      intro hxx
      subst hxx
      rcases no_c4 hc4 hz0x0.symm hz10.symm hz12 hz2x2 with hxz1 | hzz
      · exact hN3_not_N2 z₁ hz1_3 (hxz1 ▸ hx0_2)
      · exact hz02_ne hzz
    have hu02_ne : u₀ ≠ u₂ := by
      intro huu
      subst huu
      apply hc6
      refine copy_six_of_list u₀ x₀ z₀ z₁ z₂ x₂
        hu0x0 hz0x0.symm hz10.symm hz12 hz2x2 hu2x2.symm ?_
      have hx0_not1 : x₀ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx0_2
      have hx2_not1 : x₂ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx2_2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hu0x0.ne, fun h => hN3_not_N1 z₀ hz0_3 (h ▸ hu0_1),
          fun h => hN3_not_N1 z₁ hz1_3 (h ▸ hu0_1),
          fun h => hN3_not_N1 z₂ hz2_3 (h ▸ hu0_1), hu2x2.ne⟩,
        ⟨fun h => hN3_not_N2 z₀ hz0_3 (h ▸ hx0_2),
          fun h => hN3_not_N2 z₁ hz1_3 (h ▸ hx0_2),
          fun h => hN3_not_N2 z₂ hz2_3 (h ▸ hx0_2), hx02_ne⟩,
        ⟨hz10.ne.symm, hz02_ne, fun h => hN3_not_N2 z₀ hz0_3 (h ▸ hx2_2)⟩,
        ⟨hz12.ne, fun h => hN3_not_N2 z₁ hz1_3 (h ▸ hx2_2)⟩,
        fun h => hN3_not_N2 z₂ hz2_3 (h ▸ hx2_2)⟩
    -- Close the 8-cycle [r₀, u₀, x₀, z₀, z₁, z₂, x₂, u₂], contradicting hc8!
    apply hc8
    refine copy_eight_of_list r₀ u₀ x₀ z₀ z₁ z₂ x₂ u₂
      ((G.mem_neighborFinset r₀ u₀).mp hu0_1) hu0x0 hz0x0.symm hz10.symm
      hz12 hz2x2 hu2x2.symm ((G.mem_neighborFinset r₀ u₂).mp hu2_1).symm ?_
    have hx0_not1 : x₀ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx0_2
    have hx2_not1 : x₂ ∉ N1 := Finset.disjoint_right.mp hN1_N2_disj hx2_2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨fun h => hr0_not_N1 (h ▸ hu0_1), (Finset.mem_erase.mp hx0B).1.symm,
        (hN3_disj_r0 z₀ hz0_3).symm, (hN3_disj_r0 z₁ hz1_3).symm,
        (hN3_disj_r0 z₂ hz2_3).symm, (Finset.mem_erase.mp hx2B).1.symm,
        fun h => hr0_not_N1 (h ▸ hu2_1)⟩,
      ⟨hu0x0.ne, fun h => hN3_not_N1 z₀ hz0_3 (h ▸ hu0_1),
        fun h => hN3_not_N1 z₁ hz1_3 (h ▸ hu0_1),
        fun h => hN3_not_N1 z₂ hz2_3 (h ▸ hu0_1),
        fun h => hx2_not1 (h ▸ hu0_1), hu02_ne⟩,
      ⟨fun h => hN3_not_N2 z₀ hz0_3 (h ▸ hx0_2),
        fun h => hN3_not_N2 z₁ hz1_3 (h ▸ hx0_2),
        fun h => hN3_not_N2 z₂ hz2_3 (h ▸ hx0_2),
        hx02_ne, fun h => hx0_not1 (h ▸ hu2_1)⟩,
      ⟨hz10.ne.symm, hz02_ne, fun h => hN3_not_N2 z₀ hz0_3 (h ▸ hx2_2),
        fun h => hN3_not_N1 z₀ hz0_3 (h ▸ hu2_1)⟩,
      ⟨hz12.ne, fun h => hN3_not_N2 z₁ hz1_3 (h ▸ hx2_2),
        fun h => hN3_not_N1 z₁ hz1_3 (h ▸ hu2_1)⟩,
      ⟨fun h => hN3_not_N2 z₂ hz2_3 (h ▸ hx2_2),
        fun h => hN3_not_N1 z₂ hz2_3 (h ▸ hu2_1)⟩,
      fun h => hx2_not1 (h ▸ hu2_1)⟩
  rcases heven with ⟨m, hm⟩
  omega

/-- Girth-`>= 6` order bound `18 <= |V|` in any cubic `{C_3, C_4, C_5, C_8}`-free graph of even order. -/
private lemma card_ge_18_of_no_c5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h14 : 14 ≤ Fintype.card V)
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (heven : Even (Fintype.card V)) :
    18 ≤ Fintype.card V := by
  by_cases hc6 : cycleGraph 6 ⊑ G
  · rcases hc6 with ⟨c⟩
    obtain ⟨w, hcw, hw_adj, hw_int, hw_one, hw_ext⟩ :=
      exists_spoke_collar_raw hdeg hc3 hc4 hc5 hc8 c
    have hc_step : ∀ i : Fin 6, G.Adj (c i) (c (i + 1)) :=
      fun i => c.toHom.map_rel' (fin6_cycle_step i)
    have hc_ne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
    have hw_ne : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j hij h => hij (w.injective h)
    -- w i has NO neighbor in C other than c i!
    have hw_c_only : ∀ i j : Fin 6, G.Adj (w i) (c j) → j = i := by
      intro i j hadj
      by_contra hne
      have hcases : ∀ a b : Fin 6, b ≠ a →
          b = a + 1 ∨ a = b + 1 ∨ b = a + 2 ∨ a = b + 2 ∨ b = a + 3 := by decide
      rcases hcases i j hne with rfl | rfl | rfl | rfl | rfl
      · exact hc3 (c i) (c (i + 1)) (w i) (hc_step i) hadj.symm (hw_adj i).symm
      · exact hc3 (c j) (c (j + 1)) (w (j + 1)) (hc_step j) (hw_adj (j + 1)) hadj
      · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        rcases no_c4 hc4 (hc_step i) (h12 ▸ hc_step (i + 1)) hadj.symm (hw_adj i).symm with h1 | h2
        · exact hc_ne i (i + 2) (by fin_cases i <;> decide) h1
        · exact hcw (i + 1) i h2
      · have h12 : (j + 1) + 1 = j + 2 := by fin_cases j <;> decide
        rcases no_c4 hc4 (hc_step j) (h12 ▸ hc_step (j + 1)) (hw_adj (j + 2)) hadj with h1 | h2
        · exact hc_ne j (j + 2) (by fin_cases j <;> decide) h1
        · exact hcw (j + 1) (j + 2) h2
      · have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
        have h23 : (i + 2) + 1 = i + 3 := by fin_cases i <;> decide
        apply hc5
        refine copy_five_of_list (c i) (c (i + 1)) (c (i + 2)) (c (i + 3)) (w i)
          (hc_step i) (h12 ▸ hc_step (i + 1)) (h23 ▸ hc_step (i + 2))
          hadj.symm (hw_adj i).symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hc_ne i (i + 1) (by fin_cases i <;> decide),
            hc_ne i (i + 2) (by fin_cases i <;> decide),
            hc_ne i (i + 3) (by fin_cases i <;> decide), hcw i i⟩,
          ⟨hc_ne (i + 1) (i + 2) (by fin_cases i <;> decide),
            hc_ne (i + 1) (i + 3) (by fin_cases i <;> decide), hcw (i + 1) i⟩,
          ⟨hc_ne (i + 2) (i + 3) (by fin_cases i <;> decide), hcw (i + 2) i⟩,
          hcw (i + 3) i⟩
    let Cset : Finset V := Finset.univ.image c
    let Wset : Finset V := Finset.univ.image w
    have hc_inj : Function.Injective (⇑c) := fun _ _ h => c.injective h
    have hC_card : Cset.card = 6 := by
      dsimp [Cset]
      rw [Finset.card_image_of_injective _ hc_inj, Finset.card_univ, Fintype.card_fin]
    have hW_card : Wset.card = 6 := by
      dsimp [Wset]
      rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
    have hCW_disj : Disjoint Cset Wset := by
      rw [Finset.disjoint_left]
      intro z hzC hzW
      rcases Finset.mem_image.mp hzC with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hzW with ⟨j, _, hj⟩
      exact hcw i j hj.symm
    let U : Finset V := Finset.univ \ (Cset ∪ Wset)
    have hCW_card : (Cset ∪ Wset).card = 12 := by
      rw [Finset.card_union_of_disjoint hCW_disj, hC_card, hW_card]
    have hCW_le : 12 ≤ Fintype.card V := by omega
    have hU_card_eq : Fintype.card V = 12 + U.card := by
      dsimp [U]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hCW_card]
      omega
    -- Each u ∈ U has ≤ 2 spoke neighbors
    have hU_deg_le2 : ∀ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card ≤ 2 := by
      intro u huU
      have huc : ∀ i : Fin 6, u ≠ c i :=
        fun i h => (Finset.mem_sdiff.mp huU).2
          (Finset.mem_union_left _ (h ▸ Finset.mem_image_of_mem c (Finset.mem_univ i)))
      have huw : ∀ i : Fin 6, u ≠ w i :=
        fun i h => (Finset.mem_sdiff.mp huU).2
          (Finset.mem_union_right _ (h ▸ Finset.mem_image_of_mem w (Finset.mem_univ i)))
      set Au := Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))
      by_cases hAu : Au.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hAu
        have hsub : Au ⊆ {i₀, i₀ + 3} := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hw_ext u huc huw i₀ j (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hj).2
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hAu, Finset.card_empty]; omega
    -- Each spoke w i has (U.filter (G.Adj (w i))).card = if G.Adj (w i) (w (i + 3)) then 1 else 2
    let Sch : Finset (Fin 6) := Finset.univ.filter (fun i : Fin 6 => G.Adj (w i) (w (i + 3)))
    have hSch_le2 : Sch.card ≤ 2 := by
      by_cases hne : Sch.Nonempty
      · obtain ⟨i₀, hi₀⟩ := hne
        have hsub : Sch ⊆ {i₀, i₀ + 3} := by
          intro j hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hw_one i₀ j (Finset.mem_filter.mp hi₀).2 (Finset.mem_filter.mp hj).2
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
    have hw_U_deg : ∀ i : Fin 6,
        (U.filter (G.Adj (w i))).card = if i ∈ Sch then 1 else 2 := by
      intro i
      have hpartC : G.neighborFinset (w i) ∩ Cset = {c i} := by
        ext z
        simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨hwz, hzC⟩
          rcases Finset.mem_image.mp hzC with ⟨j, _, rfl⟩
          exact congrArg c (hw_c_only i j hwz)
        · rintro rfl
          exact ⟨(hw_adj i).symm, Finset.mem_image_of_mem c (Finset.mem_univ i)⟩
      have hpartW : G.neighborFinset (w i) ∩ Wset = if i ∈ Sch then {w (i + 3)} else ∅ := by
        by_cases hiS : i ∈ Sch
        · rw [if_pos hiS]
          ext z
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_singleton]
          constructor
          · rintro ⟨hwz, hzW⟩
            rcases Finset.mem_image.mp hzW with ⟨j, _, rfl⟩
            exact congrArg w (hw_int i j hwz)
          · rintro rfl
            exact ⟨(Finset.mem_filter.mp hiS).2, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
        · rw [if_neg hiS]
          ext z
          simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
          intro hwz hzW
          rcases Finset.mem_image.mp hzW with ⟨j, _, rfl⟩
          have hj3 := hw_int i j hwz
          subst hj3
          exact hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hwz⟩)
      have hUf_eq : U.filter (G.Adj (w i)) = G.neighborFinset (w i) \ (Cset ∪ Wset) := by
        ext z
        simp only [U, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
          G.mem_neighborFinset]
        tauto
      have hsub_nbr : G.neighborFinset (w i) ∩ (Cset ∪ Wset) =
          (G.neighborFinset (w i) ∩ Cset) ∪ (G.neighborFinset (w i) ∩ Wset) :=
        Finset.inter_union_distrib_left _ _ _
      have hdisj_int : Disjoint (G.neighborFinset (w i) ∩ Cset) (G.neighborFinset (w i) ∩ Wset) :=
        Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hCW_disj
      have hcard_sdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset (w i)) (Cset ∪ Wset)
      rw [← hUf_eq, hsub_nbr, Finset.card_union_of_disjoint hdisj_int,
        hpartC, Finset.card_singleton, hpartW,
        G.card_neighborFinset_eq_degree (w i), hdeg (w i)] at hcard_sdiff
      by_cases hiS : i ∈ Sch
      · rw [if_pos hiS] at hcard_sdiff ⊢
        rw [Finset.card_singleton] at hcard_sdiff; omega
      · rw [if_neg hiS] at hcard_sdiff ⊢
        rw [Finset.card_empty] at hcard_sdiff; omega
    -- Double-count edges between Fin 6 (via w) and U
    have hsum_eq : ∑ i : Fin 6, (U.filter (G.Adj (w i))).card =
        ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun i _ => ?_))
      by_cases h : G.Adj (w i) u
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    have hlhs : 10 ≤ ∑ i : Fin 6, (U.filter (G.Adj (w i))).card := by
      have hsum_w : ∑ i : Fin 6, (U.filter (G.Adj (w i))).card = 12 - Sch.card := by
        calc ∑ i : Fin 6, (U.filter (G.Adj (w i))).card
            = ∑ i : Fin 6, (if i ∈ Sch then 1 else 2) := Finset.sum_congr rfl (fun i _ => hw_U_deg i)
          _ = ∑ i : Fin 6, (2 - if i ∈ Sch then 1 else 0) :=
              Finset.sum_congr rfl (fun i _ => by split_ifs <;> rfl)
          _ = 12 - Sch.card := by
              have hadd : (∑ i : Fin 6, (2 - if i ∈ Sch then 1 else 0)) +
                  (∑ i : Fin 6, if i ∈ Sch then 1 else 0) = ∑ _i : Fin 6, 2 := by
                rw [← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl (fun i _ => by split_ifs <;> omega)
              have hsc : (∑ i : Fin 6, if i ∈ Sch then (1 : ℕ) else 0) = Sch.card := by
                rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
              have h12_sum : (∑ _i : Fin 6, (2 : ℕ)) = 12 := by simp
              rw [hsc, h12_sum] at hadd; omega
      omega
    have hrhs : ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card ≤ 2 * U.card := by
      calc ∑ u ∈ U, (Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))).card
          ≤ ∑ _u ∈ U, 2 := Finset.sum_le_sum hU_deg_le2
        _ = 2 * U.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hU5 : 5 ≤ U.card := by omega
    rcases heven with ⟨m, hm⟩
    omega
  · have h24 := card_ge_24_mcgee_no_c8 h14 hdeg hc3 hc4 hc5 hc6 hc8 heven
    omega

/-- Girth-`>= 9` Moore bound `46 <= |V|` in any cubic `{C_3..C_8}`-free graph. -/
private lemma card_ge_46_of_girth9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h14 : 14 ≤ Fintype.card V)
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc7 : ¬ cycleGraph 7 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G) :
    46 ≤ Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r₀⟩ := hne
  have hc3_copy : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨c⟩
    exact hc3 (c 0) (c 1) (c 2)
      (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide))
      (c.toHom.map_rel' (by decide))
  have hb := nbt_ball_bound r₀ hdeg 4 (by
    intro L hL3 hL8
    have hcases : L = 3 ∨ L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hc3_copy
    · exact hc4
    · exact hc5
    · exact hc6
    · exact hc7
    · exact hc8)
  have hsum : (∑ d ∈ Finset.range 5, if d = 0 then 1 else 3 * 2 ^ (d - 1)) = 46 := by decide
  rwa [hsum] at hb

end PentagonHexagonCollarsAndMoore

/- ### Main Reduction Theorem -/

open Classical in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H3 := by
  intro hH1 hH2 V G _ _ hconn hdeg hnvt hc4 hc8 heven h12 h14_tf
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact pow2_cycle_of_triangle_cubic hH1 hconn hdeg hc4 hc8 h12 htri
  · have hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a :=
      fun a b c hab hbc hca => htri ⟨a, b, c, hab, hbc, hca⟩
    have h14 : 14 ≤ Fintype.card V := h14_tf hc3
    exact hH2 V G hconn hdeg hnvt hc3 hc4 hc8 heven h14
      (pentagon_collar_single_chord hdeg hc3 hc4 hc8)
      (fun hc5 c => exists_spoke_collar_raw hdeg hc3 hc4 hc5 hc8 c)
      (fun hc5 => card_ge_18_of_no_c5 h14 hdeg hc3 hc4 hc5 hc8 heven)
      (fun hc5 hc6 => card_ge_24_mcgee_no_c8 h14 hdeg hc3 hc4 hc5 hc6 hc8 heven)
      (fun hc5 hc6 hc7 => card_ge_46_of_girth9 h14 hdeg hc3 hc4 hc5 hc6 hc7 hc8)

end OMA.R_Erdos64_erdos_64_R4_H1_R1_H3_R1
