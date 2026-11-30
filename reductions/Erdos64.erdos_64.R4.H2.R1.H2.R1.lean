import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1
import Mathlib

/-!
# Unconditional girth-5 elimination, zero-chord hexagon collar, and Moore bounds for non-bipartite VT cubic graphs

Step `H2` of `Erdos64.erdos_64.R4.H2.R1` concerns connected bridgeless cubic vertex-transitive
non-bipartite triangle-free `{C4, C8}`-free graphs `G` of even order `|V| ≥ 18` (`|V| ≠ 2^k`,
`|V| ≠ 2p`), with no transitive-commuting involution.

This reduction proves three unconditional structural theorems in Lean 4, completely solving the
entire girth-`5` (`cycleGraph 5 ⊑ G`) regime unconditionally and splitting the remaining girth-`≥ 6`
branch into exact girth `6` (`H1`) and girth `≥ 7` (`H2`):

1. **Unconditional elimination of pentagons (`cycle_pow2_of_pentagon`, proving `¬ cycleGraph 5 ⊑ G`)**:
   - *Wedge unicity*: in any cubic vertex-transitive `{C3, C4, C8}`-free graph, every `2`-edge wedge
     lies on at most one `5`-cycle (transporting two pentagons sharing `(a, b, c)` to `a` forces an
     explicit `C3`, `C4`, or `C8` across every neighbor pair of `a`).
   - *Disjoint pentagon `2`-factor and simple `5`-regular quotient `Q`*: any two pentagons sharing a
     vertex share an edge by cubic pigeonhole and hence coincide (else their symmetric difference is
     an explicit `C8`), partitioning `V` into vertex-disjoint `5`-cycles (`h = 1`); any two edges
     between the same pair of pentagons form an explicit `C4` or `C8`.
   - *Cycle lifting and `[1, 1, 2]` port walk*: every simple `r`-cycle in `Q` with `A` distance-`1`
     pentagons and `B` distance-`2` pentagons realizes every simple cycle length
     `2A + 3B + 3a + b` (`0 ≤ a ≤ A`, `0 ≤ b ≤ B`). Any `4`-cycle in `Q` yields `C16` (since
     `B = 0` yields `C8`). When `Q` is `C4`-free, the greedy `[1, 1, 2]` port walk avoiding
     `{P_{t-2}, P_{t-4}}` produces a first pentagon return of length `r ≥ 4` with `r ≠ 5`, which
     always realizes a power of two `2^k` (`k ≥ 4`) because `2^k % 7 ∈ {1, 2, 4}` (`≠ 5`).
2. **Non-bipartite girth-`6` zero-chord collar, wedge unicity, and `24 ≤ |V|` (`H1`)**:
   When `cycleGraph 6 ⊑ G` (and `¬ cycleGraph 5 ⊑ G`), every `6`-cycle admits an injective `6`-spoke
   collar `w : Fin 6 ↪ V` disjoint from `c` with **zero internal spoke edges**
   (`∀ i j, ¬ G.Adj (w i) (w j)`), external vertices adjacent only to antipodal spoke pairs
   (`j = i ∨ j = i + 3`), **unique `6`-cycle per `2`-edge wedge**, and `24 ≤ |V|` (at most `3`
   external vertices have `2` spoke neighbors by `C4`-freeness, forcing `|V| ≥ 21`, hence `≥ 24`
   by parity and `22 = 2 · 11`).
3. **Non-bipartite girth-`≥ 7` and girth-`≥ 9` Moore bounds (`H2`)**:
   When `¬ cycleGraph 6 ⊑ G`, non-backtracking balls of radius `3` (`1 + 3 + 6 + 12 = 22` vertices,
   `22 = 2 · 11`) and, under `¬ cycleGraph 7 ⊑ G` (girth `≥ 9`), radius `4`
   (`1 + 3 + 6 + 12 + 24 = 46` vertices, `46 = 2 · 23`) prove `24 ≤ |V|` and
   `¬ cycleGraph 7 ⊑ G → 48 ≤ |V|`.
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1

open SimpleGraph Finset Function

/-- Non-bipartite exact girth-`6` branch (`¬ C5`, `C6`, `24 ≤ |V|`) with universal `6`-cycle
coverage, zero-chord `6`-spoke collar, antipodal-only external spoke attachments, and unique
`6`-cycle per `2`-edge wedge. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ¬ cycleGraph 4 ⊑ G →
    ¬ cycleGraph 5 ⊑ G →
    cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    (∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v) →
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) →
    (∀ c₁ c₂ : (cycleGraph 6).Copy G, c₁ 5 = c₂ 5 → c₁ 0 = c₂ 0 → c₁ 1 = c₂ 1 → c₁ = c₂) →
    Even (Fintype.card V) →
    24 ≤ Fintype.card V →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Non-bipartite high-girth branch (`¬ C5`, `¬ C6`, girth `≥ 7`, `24 ≤ |V|`, and `48 ≤ |V|`
whenever `¬ C7`, i.e. girth `≥ 9`). -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ ⦃a b⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ x, G.degree x = 3) →
    (∀ x y, ∃ g : G ≃g G, g x = y) →
    ¬ G.IsBipartite →
    (∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    ¬ cycleGraph 4 ⊑ G →
    ¬ cycleGraph 5 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    Even (Fintype.card V) →
    24 ≤ Fintype.card V →
    (¬ cycleGraph 7 ⊑ G → 48 ≤ Fintype.card V) →
    (∀ k : ℕ, Fintype.card V ≠ 2 ^ k) →
    (∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

open scoped Classical

/- ### Section 1: Cycle-Copy Utilities, Pentagon Wedge Unicity, and Disjoint Pentagon Partition -/

section PentagonUnicityAndPartition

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

private lemma copy_five_of_list {V : Type*} {G : SimpleGraph V}
    (v0 v1 v2 v3 v4 : V)
    (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3)
    (e34 : G.Adj v3 v4) (e40 : G.Adj v4 v0)
    (hnd : ([v0, v1, v2, v3, v4] : List V).Nodup) :
    cycleGraph 5 ⊑ G := by
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G [v0, v1, v2, v3, v4]
    (by simp) hnd (by simp [e01, e12, e23, e34]) (by simpa using e40)
  simpa using hring

private lemma deg3_mem_three {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3) {v a b c z : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hz : G.Adj v z) :
    z = a ∨ z = b ∨ z = c := by
  let S : Finset V := {a, b, c}
  have hScard : S.card = 3 := by
    simp [S, hab, hac, hbc]
  have hSsub : S ⊆ G.neighborFinset v := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rw [G.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hSeq : S = G.neighborFinset v :=
    Finset.eq_of_subset_of_card_le hSsub (by rw [card_neighborFinset_eq_degree, hdeg v, hScard])
  have hzS : z ∈ S := by
    rw [hSeq, G.mem_neighborFinset]
    exact hz
  simpa [S] using hzS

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

private lemma fin5_cycle_step (i : Fin 5) : (cycleGraph 5).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma fin5_add_1_1 (i : Fin 5) : (i + 1) + 1 = i + 2 := by
  fin_cases i <;> decide

private lemma fin5_1_add_4 (i : Fin 5) : 1 + (i + 4) = i := by
  fin_cases i <;> decide

private lemma fin5_4_add_1 (i : Fin 5) : (i + 4) + 1 = i := by
  fin_cases i <;> decide

private lemma shift_copy5 {V : Type*} {G : SimpleGraph V}
    (c : (cycleGraph 5).Copy G) (k : Fin 5) :
    ∃ c' : (cycleGraph 5).Copy G, ∀ i : Fin 5, c' i = c (i + k) := by
  refine ⟨⟨⟨fun i => c (i + k), ?_⟩, fun a b h => add_right_cancel (c.injective h)⟩, fun _ => rfl⟩
  intro i j hij
  have hadj : (cycleGraph 5).Adj (i + k) (j + k) := by
    revert i j k hij
    decide
  exact c.toHom.map_rel' hadj

private lemma rev_copy5_at_one {V : Type*} {G : SimpleGraph V}
    (c : (cycleGraph 5).Copy G) :
    ∃ c' : (cycleGraph 5).Copy G, ∀ i : Fin 5, c' i = c (2 - i) := by
  have hinj : Function.Injective (fun i : Fin 5 => (2 : Fin 5) - i) := by decide
  refine ⟨⟨⟨fun i => c (2 - i), ?_⟩, fun a b h => hinj (c.injective h)⟩, fun _ => rfl⟩
  intro i j hij
  have hadj : (cycleGraph 5).Adj (2 - i) (2 - j) := by
    revert i j hij
    decide
  exact c.toHom.map_rel' hadj

private lemma rev_copy5_zero {V : Type*} {G : SimpleGraph V}
    (c : (cycleGraph 5).Copy G) :
    ∃ c' : (cycleGraph 5).Copy G, ∀ i : Fin 5, c' i = c (-i) := by
  have hinj : Function.Injective (fun i : Fin 5 => -i) := by decide
  refine ⟨⟨⟨fun i => c (-i), ?_⟩, fun a b h => hinj (c.injective h)⟩, fun _ => rfl⟩
  intro i j hij
  have hadj : (cycleGraph 5).Adj (-i) (-j) := by
    revert i j hij
    decide
  exact c.toHom.map_rel' hadj

/-- Every `5`-cycle copy in a triangle-free graph `G` is an induced `5`-cycle (no chords). -/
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

/-- Wedge unicity for pentagons: in a cubic vertex-transitive `{C3, C4, C8}`-free graph `G`,
at most one `5`-cycle copy passes through any `2`-edge wedge `(c 0, c 1, c 2)`. -/
private lemma pentagon_wedge_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (C₁ C₂ : (cycleGraph 5).Copy G)
    (h0 : C₁ 0 = C₂ 0) (h1 : C₁ 1 = C₂ 1) (h2 : C₁ 2 = C₂ 2) :
    C₁ = C₂ := by
  by_contra hne_copy
  let a := C₁ 0
  let b := C₁ 1
  let c := C₁ 2
  let d₁ := C₁ 3
  let e₁ := C₁ 4
  let d₂ := C₂ 3
  let e₂ := C₂ 4
  have hC1_step : ∀ i : Fin 5, G.Adj (C₁ i) (C₁ (i + 1)) :=
    fun i => C₁.toHom.map_rel' (fin5_cycle_step i)
  have hC2_step : ∀ i : Fin 5, G.Adj (C₂ i) (C₂ (i + 1)) :=
    fun i => C₂.toHom.map_rel' (fin5_cycle_step i)
  have hab : G.Adj a b := hC1_step 0
  have hbc : G.Adj b c := hC1_step 1
  have hcd1 : G.Adj c d₁ := hC1_step 2
  have hd1e1 : G.Adj d₁ e₁ := hC1_step 3
  have he1a : G.Adj e₁ a := hC1_step 4
  have hcd2 : G.Adj c d₂ := by change G.Adj (C₁ 2) (C₂ 3); rw [h2]; exact hC2_step 2
  have hd2e2 : G.Adj d₂ e₂ := hC2_step 3
  have he2a : G.Adj e₂ a := by change G.Adj (C₂ 4) (C₁ 0); rw [h0]; exact hC2_step 4
  have hpair_ne : d₁ ≠ d₂ ∨ e₁ ≠ e₂ := by
    by_contra hboth
    push Not at hboth
    apply hne_copy
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact hboth.1
    · exact hboth.2
  have hd12 : d₁ ≠ d₂ := by
    intro hdd
    rcases hpair_ne with h | hee
    · exact h hdd
    · apply hee
      have hne_ad1 : a ≠ d₁ := fun h => absurd (C₁.injective h) (by decide)
      exact unique_common_nbr hc4 hne_ad1 he1a hd1e1.symm he2a (hdd ▸ hd2e2.symm)
  have he12 : e₁ ≠ e₂ := by
    intro hee
    apply hd12
    have hne_ce1 : c ≠ e₁ := fun h => absurd (C₁.injective h) (by decide)
    exact unique_common_nbr hc4 hne_ce1 hcd1.symm hd1e1 hcd2.symm (hee ▸ hd2e2)
  have hd1_ne_e2 : d₁ ≠ e₂ := by
    intro h
    have hadj_da : G.Adj d₁ a := h ▸ he2a
    have hch := (pentagon_induced hc3 C₁ 3 0).mp hadj_da
    exact absurd hch (by decide)
  have he1_ne_d2 : e₁ ≠ d₂ := by
    intro h
    have hadj_ce : G.Adj c e₁ := h ▸ hcd2
    have hch := (pentagon_induced hc3 C₁ 2 4).mp hadj_ce
    exact absurd hch (by decide)
  -- Distinctness of {a, b, c, d₁, e₁, d₂, e₂} and third neighbor w_b of b
  have ha_ne_c : a ≠ c := fun h => absurd (C₁.injective h) (by decide)
  rcases exists_third_nbr hdeg hab.symm hbc ha_ne_c with ⟨wb, hwb_adj, hwb_a, hwb_c⟩
  have hwb_not1 : ∀ i : Fin 5, wb ≠ C₁ i := by
    intro i hi
    fin_cases i
    · exact hwb_a hi
    · exact hwb_adj.ne.symm hi
    · exact hwb_c hi
    · have hch := (pentagon_induced hc3 C₁ 1 3).mp (hi ▸ hwb_adj)
      exact absurd hch (by decide)
    · have hch := (pentagon_induced hc3 C₁ 1 4).mp (hi ▸ hwb_adj)
      exact absurd hch (by decide)
  have hwb_not2 : ∀ i : Fin 5, wb ≠ C₂ i := by
    intro i hi
    fin_cases i
    · exact hwb_a (hi.trans h0.symm)
    · exact hwb_adj.ne.symm (hi.trans h1.symm)
    · exact hwb_c (hi.trans h2.symm)
    · have hch := (pentagon_induced hc3 C₂ 1 3).mp (hi ▸ (h1 ▸ hwb_adj))
      exact absurd hch (by decide)
    · have hch := (pentagon_induced hc3 C₂ 1 4).mp (hi ▸ (h1 ▸ hwb_adj))
      exact absurd hch (by decide)
  -- Helper 1: NO 5-cycle copy can pass through (e₁, a, e₂)
  have hno_e1_a_e2 : ∀ D : (cycleGraph 5).Copy G, D 0 = e₁ → D 1 = a → D 2 = e₂ → False := by
    intro D hD0 hD1 hD2
    let z := D 3
    let y := D 4
    have hD_step : ∀ i : Fin 5, G.Adj (D i) (D (i + 1)) :=
      fun i => D.toHom.map_rel' (fin5_cycle_step i)
    have he2z : G.Adj e₂ z := hD2 ▸ hD_step 2
    have hzy : G.Adj z y := hD_step 3
    have hye1 : G.Adj y e₁ := hD0 ▸ hD_step 4
    have hy_ne_a : y ≠ a := hD1 ▸ fun h => absurd (D.injective h) (by decide)
    have hz_ne_a : z ≠ a := hD1 ▸ fun h => absurd (D.injective h) (by decide)
    have hy_ne_e1 : y ≠ e₁ := hye1.ne
    have hy_ne_e2 : y ≠ e₂ := hD2 ▸ fun h => absurd (D.injective h) (by decide)
    have hz_ne_e2 : z ≠ e₂ := he2z.ne.symm
    have hz_ne_e1 : z ≠ e₁ := hD0 ▸ fun h => absurd (D.injective h) (by decide)
    have hy_ne_b : y ≠ b := fun h => by
      have hadj : G.Adj (C₁ 4) (C₁ 1) := by change G.Adj e₁ b; rw [← h]; exact hye1.symm
      exact absurd ((pentagon_induced hc3 C₁ 4 1).mp hadj) (by decide)
    have hy_ne_c : y ≠ c := fun h => by
      have hadj : G.Adj (C₁ 4) (C₁ 2) := by change G.Adj e₁ c; rw [← h]; exact hye1.symm
      exact absurd ((pentagon_induced hc3 C₁ 4 2).mp hadj) (by decide)
    have hz_ne_b : z ≠ b := fun h => by
      have hadj : G.Adj (C₂ 4) (C₂ 1) := by
        rw [← h1]; change G.Adj e₂ b; rw [← h]; exact he2z
      exact absurd ((pentagon_induced hc3 C₂ 4 1).mp hadj) (by decide)
    have hz_ne_c : z ≠ c := fun h => by
      have hadj : G.Adj (C₂ 4) (C₂ 2) := by
        rw [← h2]; change G.Adj e₂ c; rw [← h]; exact he2z
      exact absurd ((pentagon_induced hc3 C₂ 4 2).mp hadj) (by decide)
    have hy_ne_d2 : y ≠ d₂ := fun h => by
      rcases no_c4 hc4 he1a.symm (h ▸ hye1.symm) hd2e2 he2a with had | hee
      · exact absurd (C₂.injective (h0.symm.trans had)) (by decide)
      · exact he12 hee
    have hz_ne_d1 : z ≠ d₁ := fun h => by
      rcases no_c4 hc4 he2a.symm (h ▸ he2z) hd1e1 he1a with had | hee
      · exact absurd (C₁.injective had) (by decide)
      · exact he12 hee.symm
    have hC1_ne : ∀ i j : Fin 5, i ≠ j → C₁ i ≠ C₁ j :=
      fun i j hij h => hij (C₁.injective h)
    have hC2_ne : ∀ i j : Fin 5, i ≠ j → C₂ i ≠ C₂ j :=
      fun i j hij h => hij (C₂.injective h)
    by_cases hyd1 : y = d₁
    · by_cases hzd2 : z = d₂
      · exact hc3 c d₂ d₁ hcd2 (hzd2 ▸ hyd1 ▸ hzy) hcd1.symm
      · apply hc8
        refine copy_eight_of_list z d₁ e₁ a b c d₂ e₂
          (hyd1 ▸ hzy) hd1e1 he1a hab hbc hcd2 hd2e2 he2z ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hz_ne_d1, hz_ne_e1, hz_ne_a, hz_ne_b, hz_ne_c, hzd2, hz_ne_e2⟩,
          ⟨hC1_ne 3 4 (by decide), hC1_ne 3 0 (by decide), hC1_ne 3 1 (by decide),
            hC1_ne 3 2 (by decide), hd12, hd1_ne_e2⟩,
          ⟨hC1_ne 4 0 (by decide), hC1_ne 4 1 (by decide), hC1_ne 4 2 (by decide),
            he1_ne_d2, he12⟩,
          ⟨hC1_ne 0 1 (by decide), hC1_ne 0 2 (by decide),
            fun h => hC2_ne 0 3 (by decide) (h0.symm.trans h),
            fun h => hC2_ne 0 4 (by decide) (h0.symm.trans h)⟩,
          ⟨hC1_ne 1 2 (by decide),
            fun h => hC2_ne 1 3 (by decide) (h1.symm.trans h),
            fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h)⟩,
          ⟨fun h => hC2_ne 2 3 (by decide) (h2.symm.trans h),
            fun h => hC2_ne 2 4 (by decide) (h2.symm.trans h)⟩,
          hC2_ne 3 4 (by decide)⟩
    · by_cases hzd2 : z = d₂
      · apply hc8
        refine copy_eight_of_list y d₂ e₂ a b c d₁ e₁
          (hzd2 ▸ hzy.symm) hd2e2 he2a hab hbc hcd1 hd1e1 hye1.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hy_ne_d2, hy_ne_e2, hy_ne_a, hy_ne_b, hy_ne_c, hyd1, hy_ne_e1⟩,
          ⟨hC2_ne 3 4 (by decide),
            fun h => hC2_ne 3 0 (by decide) (h.trans h0),
            fun h => hC2_ne 3 1 (by decide) (h.trans h1),
            fun h => hC2_ne 3 2 (by decide) (h.trans h2),
            hd12.symm, he1_ne_d2.symm⟩,
          ⟨fun h => hC2_ne 4 0 (by decide) (h.trans h0),
            fun h => hC2_ne 4 1 (by decide) (h.trans h1),
            fun h => hC2_ne 4 2 (by decide) (h.trans h2),
            hd1_ne_e2.symm, he12.symm⟩,
          ⟨hC1_ne 0 1 (by decide), hC1_ne 0 2 (by decide),
            hC1_ne 0 3 (by decide), hC1_ne 0 4 (by decide)⟩,
          ⟨hC1_ne 1 2 (by decide), hC1_ne 1 3 (by decide), hC1_ne 1 4 (by decide)⟩,
          ⟨hC1_ne 2 3 (by decide), hC1_ne 2 4 (by decide)⟩,
          hC1_ne 3 4 (by decide)⟩
      · apply hc8
        refine copy_eight_of_list y e₁ d₁ c b a e₂ z
          hye1 hd1e1.symm hcd1.symm hbc.symm hab.symm he2a.symm he2z hzy ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hy_ne_e1, hyd1, hy_ne_c, hy_ne_b, hy_ne_a, hy_ne_e2, hzy.ne.symm⟩,
          ⟨hC1_ne 4 3 (by decide), hC1_ne 4 2 (by decide), hC1_ne 4 1 (by decide),
            hC1_ne 4 0 (by decide), he12, hz_ne_e1.symm⟩,
          ⟨hC1_ne 3 2 (by decide), hC1_ne 3 1 (by decide), hC1_ne 3 0 (by decide),
            hd1_ne_e2, hz_ne_d1.symm⟩,
          ⟨hC1_ne 2 1 (by decide), hC1_ne 2 0 (by decide),
            fun h => hC2_ne 2 4 (by decide) (h2.symm.trans h), hz_ne_c.symm⟩,
          ⟨hC1_ne 1 0 (by decide),
            fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h), hz_ne_b.symm⟩,
          ⟨fun h => hC2_ne 0 4 (by decide) (h0.symm.trans h), hz_ne_a.symm⟩,
          hz_ne_e2.symm⟩
  -- Helper 2: Any 5-cycle copy on (b, a, e_k) for (dk, ek, d_other, e_other) must have (D 3, D 4) = (dk, c)
  have hside_unique : ∀ (dk ek d_ot e_ot : V),
      G.Adj c dk → G.Adj dk ek → G.Adj ek a →
      G.Adj c d_ot → G.Adj d_ot e_ot → G.Adj e_ot a →
      (∀ x ∈ ([wb, b, c, d_ot, e_ot, a, ek] : List V), dk ≠ x) →
      ([wb, b, c, d_ot, e_ot, a, ek] : List V).Nodup →
      ek ≠ c → ek ≠ e_ot → a ≠ d_ot →
      ∀ D : (cycleGraph 5).Copy G, D 0 = b → D 1 = a → D 2 = ek → D 3 = dk ∧ D 4 = c := by
    intro dk ek d_ot e_ot hcdk hdke heka hcdot hdote heota hdk_disj h7_nd hekc heke hadot
      D hD0 hD1 hD2
    let y := D 3
    let z := D 4
    have hD_step : ∀ i : Fin 5, G.Adj (D i) (D (i + 1)) :=
      fun i => D.toHom.map_rel' (fin5_cycle_step i)
    have heky : G.Adj ek y := hD2 ▸ hD_step 2
    have hyz : G.Adj y z := hD_step 3
    have hzb : G.Adj z b := hD0 ▸ hD_step 4
    have hz_ne_a : z ≠ a := hD1 ▸ fun h => absurd (D.injective h) (by decide)
    have hz_cases := deg3_mem_three hdeg hab.symm hbc hwb_adj ha_ne_c hwb_a.symm hwb_c.symm hzb.symm
    rcases hz_cases with hza | hzc | hzwb
    · exact absurd hza hz_ne_a
    · refine ⟨?_, hzc⟩
      exact unique_common_nbr hc4 hekc heky.symm (hzc ▸ hyz) hdke hcdk.symm
    · exfalso
      have hy_ne_wb : y ≠ wb := hzwb ▸ fun h => absurd (D.injective h) (by decide)
      have hy_ne_b : y ≠ b := hD0 ▸ fun h => absurd (D.injective h) (by decide)
      have hy_ne_a : y ≠ a := hD1 ▸ fun h => absurd (D.injective h) (by decide)
      have hy_ne_ek : y ≠ ek := heky.ne.symm
      have hy_ne_c : y ≠ c := fun h => by
        rcases no_c4 hc4 heka hab hbc (h ▸ heky.symm) with heb | hac
        · exact absurd (D.injective (hD2.trans (heb.trans hD0.symm))) (by decide)
        · exact ha_ne_c hac
      have hy_ne_eot : y ≠ e_ot := fun h => hc3 a ek e_ot heka.symm (h ▸ heky) heota
      have hy_ne_dot : y ≠ d_ot := fun h => by
        rcases no_c4 hc4 heka.symm (h ▸ heky) hdote heota with had | hee
        · exact hadot had
        · exact heke hee
      apply hc8
      refine copy_eight_of_list y wb b c d_ot e_ot a ek
        (hzwb ▸ hyz) hwb_adj.symm hbc hcdot hdote heota heka.symm heky ?_
      rw [List.nodup_cons]
      refine ⟨?_, h7_nd⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro (h | h | h | h | h | h | h)
      · exact hy_ne_wb h
      · exact hy_ne_b h
      · exact hy_ne_c h
      · exact hy_ne_dot h
      · exact hy_ne_eot h
      · exact hy_ne_a h
      · exact hy_ne_ek h
  have hC1_ne : ∀ i j : Fin 5, i ≠ j → C₁ i ≠ C₁ j :=
    fun i j hij h => hij (C₁.injective h)
  have hC2_ne : ∀ i j : Fin 5, i ≠ j → C₂ i ≠ C₂ j :=
    fun i j hij h => hij (C₂.injective h)
  have hside1 : ∀ D : (cycleGraph 5).Copy G, D 0 = b → D 1 = a → D 2 = e₁ → D 3 = d₁ ∧ D 4 = c := by
    apply hside_unique d₁ e₁ d₂ e₂ hcd1 hd1e1 he1a hcd2 hd2e2 he2a
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (hwb_not1 3).symm
      · exact hC1_ne 3 1 (by decide)
      · exact hC1_ne 3 2 (by decide)
      · exact hd12
      · exact hd1_ne_e2
      · exact hC1_ne 3 0 (by decide)
      · exact hC1_ne 3 4 (by decide)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hwb_not1 1, hwb_not1 2, hwb_not2 3, hwb_not2 4, hwb_not1 0, hwb_not1 4⟩,
        ⟨hC1_ne 1 2 (by decide), fun h => hC2_ne 1 3 (by decide) (h1.symm.trans h),
          fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h),
          hC1_ne 1 0 (by decide), hC1_ne 1 4 (by decide)⟩,
        ⟨fun h => hC2_ne 2 3 (by decide) (h2.symm.trans h),
          fun h => hC2_ne 2 4 (by decide) (h2.symm.trans h),
          hC1_ne 2 0 (by decide), hC1_ne 2 4 (by decide)⟩,
        ⟨hC2_ne 3 4 (by decide), fun h => hC2_ne 3 0 (by decide) (h.trans h0), he1_ne_d2.symm⟩,
        ⟨fun h => hC2_ne 4 0 (by decide) (h.trans h0), he12.symm⟩,
        hC1_ne 0 4 (by decide)⟩
    · exact hC1_ne 4 2 (by decide)
    · exact he12
    · exact fun h => hC2_ne 0 3 (by decide) (h0.symm.trans h)
  have hside2 : ∀ D : (cycleGraph 5).Copy G, D 0 = b → D 1 = a → D 2 = e₂ → D 3 = d₂ ∧ D 4 = c := by
    apply hside_unique d₂ e₂ d₁ e₁ hcd2 hd2e2 he2a hcd1 hd1e1 he1a
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl)
      · exact (hwb_not2 3).symm
      · exact fun h => hC2_ne 3 1 (by decide) (h.trans h1)
      · exact fun h => hC2_ne 3 2 (by decide) (h.trans h2)
      · exact hd12.symm
      · exact he1_ne_d2.symm
      · exact fun h => hC2_ne 3 0 (by decide) (h.trans h0)
      · exact hC2_ne 3 4 (by decide)
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hwb_not1 1, hwb_not1 2, hwb_not1 3, hwb_not1 4, hwb_not1 0, hwb_not2 4⟩,
        ⟨hC1_ne 1 2 (by decide), hC1_ne 1 3 (by decide), hC1_ne 1 4 (by decide),
          hC1_ne 1 0 (by decide), fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h)⟩,
        ⟨hC1_ne 2 3 (by decide), hC1_ne 2 4 (by decide), hC1_ne 2 0 (by decide),
          fun h => hC2_ne 2 4 (by decide) (h2.symm.trans h)⟩,
        ⟨hC1_ne 3 4 (by decide), hC1_ne 3 0 (by decide), hd1_ne_e2⟩,
        ⟨hC1_ne 4 0 (by decide), he12⟩,
        fun h => hC2_ne 0 4 (by decide) (h0.symm.trans h)⟩
    · exact fun h => hC2_ne 4 2 (by decide) (h.trans h2)
    · exact he12.symm
    · exact hC1_ne 0 3 (by decide)
  -- Transport C₁ ≠ C₂ via g : b ↦ a
  obtain ⟨g, hgb⟩ := hvt b a
  let D₁ : (cycleGraph 5).Copy G := g.toCopy.comp C₁
  let D₂ : (cycleGraph 5).Copy G := g.toCopy.comp C₂
  have hD_ne : D₁ ≠ D₂ := by
    intro hD
    apply hne_copy
    ext i
    have hi : g (C₁ i) = g (C₂ i) :=
      congrFun (congrArg (fun x : (cycleGraph 5).Copy G => (x : Fin 5 → V)) hD) i
    exact g.injective hi
  have hD1_1 : D₁ 1 = a := hgb
  have hD2_1 : D₂ 1 = a := by change g (C₂ 1) = a; rw [← h1]; exact hgb
  have hD0_eq : D₁ 0 = D₂ 0 := congrArg g h0
  have hD2_eq : D₁ 2 = D₂ 2 := congrArg g h2
  have hga_adj : G.Adj a (D₁ 0) := by
    rw [← hgb]; exact g.map_rel_iff.mpr hab.symm
  have hgc_adj : G.Adj a (D₁ 2) := by
    rw [← hgb]; exact g.map_rel_iff.mpr hbc
  have hgac_ne : D₁ 0 ≠ D₁ 2 := fun h => ha_ne_c (g.injective h)
  have hcopy_eq_of_01234 : ∀ X Y : (cycleGraph 5).Copy G,
      X 0 = Y 0 → X 1 = Y 1 → X 2 = Y 2 → X 3 = Y 3 → X 4 = Y 4 → X = Y := by
    intro X Y e0 e1 e2 e3 e4
    ext i
    fin_cases i <;> assumption
  have hna_0 := deg3_mem_three hdeg hab he1a.symm he2a.symm
    (hC1_ne 1 4 (by decide)) (fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h)) he12 hga_adj
  have hna_2 := deg3_mem_three hdeg hab he1a.symm he2a.symm
    (hC1_ne 1 4 (by decide)) (fun h => hC2_ne 1 4 (by decide) (h1.symm.trans h)) he12 hgc_adj
  rcases hna_0 with h0b | h0e1 | h0e2 <;> rcases hna_2 with h2b | h2e1 | h2e2
  · exact hgac_ne (h0b.trans h2b.symm)
  · have hs1 := hside1 D₁ h0b hD1_1 h2e1
    have hs2 := hside1 D₂ (hD0_eq.symm.trans h0b) hD2_1 (hD2_eq.symm.trans h2e1)
    exact hD_ne (hcopy_eq_of_01234 D₁ D₂ hD0_eq (hD1_1.trans hD2_1.symm) hD2_eq
      (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm))
  · have hs1 := hside2 D₁ h0b hD1_1 h2e2
    have hs2 := hside2 D₂ (hD0_eq.symm.trans h0b) hD2_1 (hD2_eq.symm.trans h2e2)
    exact hD_ne (hcopy_eq_of_01234 D₁ D₂ hD0_eq (hD1_1.trans hD2_1.symm) hD2_eq
      (hs1.1.trans hs2.1.symm) (hs1.2.trans hs2.2.symm))
  · obtain ⟨R₁, hR₁⟩ := rev_copy5_at_one D₁
    obtain ⟨R₂, hR₂⟩ := rev_copy5_at_one D₂
    have hs1 := hside1 R₁ ((hR₁ 0).trans h2b) ((hR₁ 1).trans hD1_1) ((hR₁ 2).trans h0e1)
    have hs2 := hside1 R₂ ((hR₂ 0).trans (hD2_eq.symm.trans h2b)) ((hR₂ 1).trans hD2_1)
      ((hR₂ 2).trans (hD0_eq.symm.trans h0e1))
    apply hD_ne
    apply hcopy_eq_of_01234 D₁ D₂ hD0_eq (hD1_1.trans hD2_1.symm) hD2_eq
    · have : R₁ 4 = R₂ 4 := hs1.2.trans hs2.2.symm
      simpa [hR₁ 4, hR₂ 4] using this
    · have : R₁ 3 = R₂ 3 := hs1.1.trans hs2.1.symm
      simpa [hR₁ 3, hR₂ 3] using this
  · exact hgac_ne (h0e1.trans h2e1.symm)
  · exact hno_e1_a_e2 D₁ h0e1 hD1_1 h2e2
  · obtain ⟨R₁, hR₁⟩ := rev_copy5_at_one D₁
    obtain ⟨R₂, hR₂⟩ := rev_copy5_at_one D₂
    have hs1 := hside2 R₁ ((hR₁ 0).trans h2b) ((hR₁ 1).trans hD1_1) ((hR₁ 2).trans h0e2)
    have hs2 := hside2 R₂ ((hR₂ 0).trans (hD2_eq.symm.trans h2b)) ((hR₂ 1).trans hD2_1)
      ((hR₂ 2).trans (hD0_eq.symm.trans h0e2))
    apply hD_ne
    apply hcopy_eq_of_01234 D₁ D₂ hD0_eq (hD1_1.trans hD2_1.symm) hD2_eq
    · have : R₁ 4 = R₂ 4 := hs1.2.trans hs2.2.symm
      simpa [hR₁ 4, hR₂ 4] using this
    · have : R₁ 3 = R₂ 3 := hs1.1.trans hs2.1.symm
      simpa [hR₁ 3, hR₂ 3] using this
  · obtain ⟨R₁, hR₁⟩ := rev_copy5_at_one D₁
    exact hno_e1_a_e2 R₁ ((hR₁ 0).trans h2e1) ((hR₁ 1).trans hD1_1) ((hR₁ 2).trans h0e2)
  · exact hgac_ne (h0e2.trans h2e2.symm)

private lemma image_copy5_shift {V : Type*} {G : SimpleGraph V}
    (c c' : (cycleGraph 5).Copy G) (k : Fin 5) (hc' : ∀ i, c' i = c (i + k)) :
    Finset.univ.image c' = Finset.univ.image c := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨i + k, (hc' i).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨j - k, by rw [hc', sub_add_cancel]⟩

private lemma image_copy5_rev1 {V : Type*} {G : SimpleGraph V}
    (c c' : (cycleGraph 5).Copy G) (hc' : ∀ i, c' i = c (2 - i)) :
    Finset.univ.image c' = Finset.univ.image c := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨2 - i, (hc' i).symm⟩
  · rintro ⟨j, rfl⟩; exact ⟨2 - j, by rw [hc', sub_sub_cancel]⟩

/-- Any two `5`-cycle copies sharing an oriented edge `(0, 1)` are literally equal. -/
private lemma pentagon_edge_unique {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (B₁ B₂ : (cycleGraph 5).Copy G)
    (h0 : B₁ 0 = B₂ 0) (h1 : B₁ 1 = B₂ 1) :
    B₁ = B₂ := by
  by_cases h2 : B₁ 2 = B₂ 2
  · exact pentagon_wedge_unique hdeg hvt hc3 hc4 hc8 B₁ B₂ h0 h1 h2
  · exfalso
    have h4 : B₁ 4 ≠ B₂ 4 := by
      intro h4eq
      obtain ⟨S₁, hS₁⟩ := shift_copy5 B₁ 4
      obtain ⟨S₂, hS₂⟩ := shift_copy5 B₂ 4
      have hS := pentagon_wedge_unique hdeg hvt hc3 hc4 hc8 S₁ S₂
        (by simpa [hS₁ 0, hS₂ 0] using h4eq)
        (by simpa [hS₁ 1, hS₂ 1] using h0)
        (by simpa [hS₁ 2, hS₂ 2] using h1)
      have hS3 : S₁ 3 = S₂ 3 :=
        congrFun (congrArg (fun x : (cycleGraph 5).Copy G => (x : Fin 5 → V)) hS) 3
      apply h2
      simpa [hS₁ 3, hS₂ 3] using hS3
    have hB1_step : ∀ i : Fin 5, G.Adj (B₁ i) (B₁ (i + 1)) :=
      fun i => B₁.toHom.map_rel' (fin5_cycle_step i)
    have hB2_step : ∀ i : Fin 5, G.Adj (B₂ i) (B₂ (i + 1)) :=
      fun i => B₂.toHom.map_rel' (fin5_cycle_step i)
    have hB1_ne : ∀ i j : Fin 5, i ≠ j → B₁ i ≠ B₁ j :=
      fun i j hij h => hij (B₁.injective h)
    have hB2_ne : ∀ i j : Fin 5, i ≠ j → B₂ i ≠ B₂ j :=
      fun i j hij h => hij (B₂.injective h)
    have h4_ne_2 : B₁ 4 ≠ B₂ 2 := fun h => by
      have hadj : G.Adj (B₁ 4) (B₁ 1) := h1 ▸ h ▸ (hB2_step 1).symm
      exact absurd ((pentagon_induced hc3 B₁ 4 1).mp hadj) (by decide)
    have h2_ne_4 : B₁ 2 ≠ B₂ 4 := fun h => by
      have hadj : G.Adj (B₁ 2) (B₁ 0) := h0 ▸ h ▸ hB2_step 4
      exact absurd ((pentagon_induced hc3 B₁ 2 0).mp hadj) (by decide)
    have h4_ne_3 : B₁ 4 ≠ B₂ 3 := fun h => by
      have hadj : G.Adj (B₂ 3) (B₂ 0) := h0 ▸ h ▸ hB1_step 4
      exact absurd ((pentagon_induced hc3 B₂ 3 0).mp hadj) (by decide)
    have h3_ne_4 : B₁ 3 ≠ B₂ 4 := fun h => by
      have hadj : G.Adj (B₁ 3) (B₁ 0) := h0 ▸ h ▸ hB2_step 4
      exact absurd ((pentagon_induced hc3 B₁ 3 0).mp hadj) (by decide)
    have h3_ne_2 : B₁ 3 ≠ B₂ 2 := fun h => by
      have hadj : G.Adj (B₁ 1) (B₁ 3) := h ▸ h1 ▸ hB2_step 1
      exact absurd ((pentagon_induced hc3 B₁ 1 3).mp hadj) (by decide)
    have h2_ne_3 : B₁ 2 ≠ B₂ 3 := fun h => by
      have hadj : G.Adj (B₂ 1) (B₂ 3) := h ▸ h1 ▸ hB1_step 1
      exact absurd ((pentagon_induced hc3 B₂ 1 3).mp hadj) (by decide)
    have h3_ne_3 : B₁ 3 ≠ B₂ 3 := fun h => by
      rcases no_c4 hc4 (hB1_step 1) (h ▸ hB1_step 2) (hB2_step 2).symm (h1 ▸ (hB2_step 1).symm)
        with h13 | h22
      · exact hB2_ne 1 3 (by decide) (h1.symm.trans h13)
      · exact h2 h22
    apply hc8
    refine copy_eight_of_list (B₁ 0) (B₁ 4) (B₁ 3) (B₁ 2) (B₁ 1) (B₂ 2) (B₂ 3) (B₂ 4)
      (hB1_step 4).symm (hB1_step 3).symm (hB1_step 2).symm (hB1_step 1).symm
      (h1 ▸ hB2_step 1) (hB2_step 2) (hB2_step 3) (h0 ▸ hB2_step 4) ?_
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    refine ⟨⟨hB1_ne 0 4 (by decide), hB1_ne 0 3 (by decide), hB1_ne 0 2 (by decide),
        hB1_ne 0 1 (by decide),
        fun h => hB2_ne 0 2 (by decide) (h0.symm.trans h),
        fun h => hB2_ne 0 3 (by decide) (h0.symm.trans h),
        fun h => hB2_ne 0 4 (by decide) (h0.symm.trans h)⟩,
      ⟨hB1_ne 4 3 (by decide), hB1_ne 4 2 (by decide), hB1_ne 4 1 (by decide),
        h4_ne_2, h4_ne_3, h4⟩,
      ⟨hB1_ne 3 2 (by decide), hB1_ne 3 1 (by decide), h3_ne_2, h3_ne_3, h3_ne_4⟩,
      ⟨hB1_ne 2 1 (by decide), h2, h2_ne_3, h2_ne_4⟩,
      ⟨fun h => hB2_ne 1 2 (by decide) (h1.symm.trans h),
        fun h => hB2_ne 1 3 (by decide) (h1.symm.trans h),
        fun h => hB2_ne 1 4 (by decide) (h1.symm.trans h)⟩,
      ⟨hB2_ne 2 3 (by decide), hB2_ne 2 4 (by decide)⟩,
      hB2_ne 3 4 (by decide)⟩

/-- Disjoint pentagon `2`-factor (`h = 1`): any two `5`-cycle copies sharing at least one vertex
have identical vertex sets. -/
private lemma pentagon_set_disjoint {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (C₁ C₂ : (cycleGraph 5).Copy G) (i₀ j₀ : Fin 5) (hshare : C₁ i₀ = C₂ j₀) :
    Finset.univ.image C₁ = Finset.univ.image C₂ := by
  obtain ⟨A₁, hA₁⟩ := shift_copy5 C₁ (i₀ + 4)
  obtain ⟨A₂, hA₂⟩ := shift_copy5 C₂ (j₀ + 4)
  have him1 : Finset.univ.image A₁ = Finset.univ.image C₁ := image_copy5_shift C₁ A₁ _ hA₁
  have him2 : Finset.univ.image A₂ = Finset.univ.image C₂ := image_copy5_shift C₂ A₂ _ hA₂
  rw [← him1, ← him2]
  have hv : A₁ 1 = A₂ 1 := by
    rw [hA₁ 1, hA₂ 1, fin5_1_add_4 i₀, fin5_1_add_4 j₀]
    exact hshare
  -- Both {A₁ 0, A₁ 2} and {A₂ 0, A₂ 2} are 2-subsets of G.neighborFinset (A₁ 1) (card 3), so they intersect
  have h10 : G.Adj (A₁ 1) (A₁ 0) := (A₁.toHom.map_rel' (fin5_cycle_step 0)).symm
  have h12 : G.Adj (A₁ 1) (A₁ 2) := A₁.toHom.map_rel' (fin5_cycle_step 1)
  have h20 : G.Adj (A₁ 1) (A₂ 0) := hv ▸ (A₂.toHom.map_rel' (fin5_cycle_step 0)).symm
  have h22 : G.Adj (A₁ 1) (A₂ 2) := hv ▸ A₂.toHom.map_rel' (fin5_cycle_step 1)
  have hne1 : A₁ 0 ≠ A₁ 2 := fun h => absurd (A₁.injective h) (by decide)
  have hne2 : A₂ 0 ≠ A₂ 2 := fun h => absurd (A₂.injective h) (by decide)
  have hinter : ¬ Disjoint ({A₁ 0, A₁ 2} : Finset V) ({A₂ 0, A₂ 2} : Finset V) := by
    intro hdisj
    have hsub : ({A₁ 0, A₁ 2} ∪ {A₂ 0, A₂ 2} : Finset V) ⊆ G.neighborFinset (A₁ 1) := by
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with (rfl | rfl) | (rfl | rfl) <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hne1, Finset.card_pair hne2,
      card_neighborFinset_eq_degree, hdeg (A₁ 1)] at hcard
    omega
  rw [Finset.not_disjoint_iff] at hinter
  rcases hinter with ⟨u, hu1, hu2⟩
  have h_orient : ∀ A : (cycleGraph 5).Copy G, u ∈ ({A 0, A 2} : Finset V) →
      ∃ B : (cycleGraph 5).Copy G, B 0 = u ∧ B 1 = A 1 ∧
        Finset.univ.image B = Finset.univ.image A := by
    intro A huA
    simp only [Finset.mem_insert, Finset.mem_singleton] at huA
    rcases huA with rfl | rfl
    · exact ⟨A, rfl, rfl, rfl⟩
    · obtain ⟨R, hR⟩ := rev_copy5_at_one A
      exact ⟨R, hR 0, hR 1, image_copy5_rev1 A R hR⟩
  obtain ⟨B₁, hB10, hB11, hB1im⟩ := h_orient A₁ hu1
  obtain ⟨B₂, hB20, hB21, hB2im⟩ := h_orient A₂ hu2
  have hBeq := pentagon_edge_unique hdeg hvt hc3 hc4 hc8 B₁ B₂
    (hB10.trans hB20.symm) (hB11.trans (hv.trans hB21.symm))
  rw [← hB1im, ← hB2im, hBeq]

/-- Between two vertex-disjoint `5`-cycle copies, at most one edge exists in `G`. -/
private lemma pentagon_no_parallel_edges {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (C₁ C₂ : (cycleGraph 5).Copy G)
    (hdisj : ∀ i j : Fin 5, C₁ i ≠ C₂ j)
    (i₁ i₂ j₁ j₂ : Fin 5)
    (he1 : G.Adj (C₁ i₁) (C₂ j₁)) (he2 : G.Adj (C₁ i₂) (C₂ j₂)) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  by_cases hi : i₁ = i₂
  · refine ⟨hi, ?_⟩
    subst hi
    have hn1 : G.Adj (C₁ i₁) (C₁ (i₁ + 1)) := C₁.toHom.map_rel' (fin5_cycle_step i₁)
    have hn4 : G.Adj (C₁ i₁) (C₁ (i₁ + 4)) := by
      have hadj := (C₁.toHom.map_rel' (fin5_cycle_step (i₁ + 4))).symm
      change G.Adj (C₁ ((i₁ + 4) + 1)) (C₁ (i₁ + 4)) at hadj
      rwa [fin5_4_add_1 i₁] at hadj
    have hne14 : C₁ (i₁ + 1) ≠ C₁ (i₁ + 4) := fun h => by
      have : i₁ + 1 = i₁ + 4 := C₁.injective h
      exact absurd (add_left_cancel this) (by decide)
    rcases deg3_mem_three hdeg hn1 hn4 he1 hne14 (hdisj _ _) (hdisj _ _) he2 with h | h | h
    · exact absurd h.symm (hdisj _ _)
    · exact absurd h.symm (hdisj _ _)
    · exact (C₂.injective h).symm
  · by_cases hj : j₁ = j₂
    · exfalso
      subst hj
      have hn1 : G.Adj (C₂ j₁) (C₂ (j₁ + 1)) := C₂.toHom.map_rel' (fin5_cycle_step j₁)
      have hn4 : G.Adj (C₂ j₁) (C₂ (j₁ + 4)) := by
        have hadj := (C₂.toHom.map_rel' (fin5_cycle_step (j₁ + 4))).symm
        change G.Adj (C₂ ((j₁ + 4) + 1)) (C₂ (j₁ + 4)) at hadj
        rwa [fin5_4_add_1 j₁] at hadj
      have hne14 : C₂ (j₁ + 1) ≠ C₂ (j₁ + 4) := fun h => by
        have : j₁ + 1 = j₁ + 4 := C₂.injective h
        exact absurd (add_left_cancel this) (by decide)
      rcases deg3_mem_three hdeg hn1 hn4 he1.symm hne14 (fun h => hdisj _ _ h.symm)
          (fun h => hdisj _ _ h.symm) he2.symm with h | h | h
      · exact hdisj _ _ h
      · exact hdisj _ _ h
      · exact hi (C₁.injective h.symm)
    · exfalso
      -- Normalize (i₁, j₁) to (0, 0) and (i₂ - i₁, j₂ - j₁) to {1, 2} × {1, 2}
      have hnorm : ∀ (C : (cycleGraph 5).Copy G) (k₁ k₂ : Fin 5), k₁ ≠ k₂ →
          ∃ (D : (cycleGraph 5).Copy G) (a : Fin 5),
            D 0 = C k₁ ∧ D a = C k₂ ∧ (a = 1 ∨ a = 2) ∧ (∀ i, ∃ i', D i = C i') := by
        intro C k₁ k₂ hne
        obtain ⟨S, hS⟩ := shift_copy5 C k₁
        let d : Fin 5 := k₂ - k₁
        have hd0 : d ≠ 0 := sub_ne_zero.mpr hne.symm
        have hd_cases : ∀ x : Fin 5, x ≠ 0 → (x = 1 ∨ x = 2) ∨ (x = 3 ∨ x = 4) := by decide
        rcases hd_cases d hd0 with hd12 | hd34
        · refine ⟨S, d, by simp [hS 0], ?_, hd12, fun i => ⟨i + k₁, hS i⟩⟩
          simp [hS d, d, sub_add_cancel]
        · obtain ⟨R, hR⟩ := rev_copy5_zero S
          refine ⟨R, -d, by simp [hR 0, hS 0], ?_, ?_, fun i => ⟨-i + k₁, (hR i).trans (hS (-i))⟩⟩
          · rw [hR (-d), neg_neg, hS d]
            simp [d, sub_add_cancel]
          · rcases hd34 with hd | hd <;> rw [hd] <;> decide
      obtain ⟨D₁, a, hD10, hD1a, ha12, hD1_mem⟩ := hnorm C₁ i₁ i₂ hi
      obtain ⟨D₂, b, hD20, hD2b, hb12, hD2_mem⟩ := hnorm C₂ j₁ j₂ hj
      have hD_disj : ∀ i j : Fin 5, D₁ i ≠ D₂ j := by
        intro i j
        rcases hD1_mem i with ⟨i', hi'⟩
        rcases hD2_mem j with ⟨j', hj'⟩
        rw [hi', hj']
        exact hdisj i' j'
      have hf0 : G.Adj (D₁ 0) (D₂ 0) := by rw [hD10, hD20]; exact he1
      have hfab : G.Adj (D₁ a) (D₂ b) := by rw [hD1a, hD2b]; exact he2
      have hD1_step : ∀ i : Fin 5, G.Adj (D₁ i) (D₁ (i + 1)) :=
        fun i => D₁.toHom.map_rel' (fin5_cycle_step i)
      have hD2_step : ∀ i : Fin 5, G.Adj (D₂ i) (D₂ (i + 1)) :=
        fun i => D₂.toHom.map_rel' (fin5_cycle_step i)
      have hD1_ne : ∀ i j : Fin 5, i ≠ j → D₁ i ≠ D₁ j :=
        fun i j hij h => hij (D₁.injective h)
      have hD2_ne : ∀ i j : Fin 5, i ≠ j → D₂ i ≠ D₂ j :=
        fun i j hij h => hij (D₂.injective h)
      rcases ha12 with rfl | rfl <;> rcases hb12 with rfl | rfl
      · rcases no_c4 hc4 (hD1_step 0) hfab (hD2_step 0).symm hf0.symm with h01 | h10
        · exact hD_disj 0 1 h01
        · exact hD_disj 1 0 h10
      · apply hc8
        refine copy_eight_of_list (D₁ 0) (D₁ 4) (D₁ 3) (D₁ 2) (D₁ 1) (D₂ 2) (D₂ 1) (D₂ 0)
          (hD1_step 4).symm (hD1_step 3).symm (hD1_step 2).symm (hD1_step 1).symm
          hfab (hD2_step 1).symm (hD2_step 0).symm hf0.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hD1_ne 0 4 (by decide), hD1_ne 0 3 (by decide), hD1_ne 0 2 (by decide),
            hD1_ne 0 1 (by decide), hD_disj 0 2, hD_disj 0 1, hD_disj 0 0⟩,
          ⟨hD1_ne 4 3 (by decide), hD1_ne 4 2 (by decide), hD1_ne 4 1 (by decide),
            hD_disj 4 2, hD_disj 4 1, hD_disj 4 0⟩,
          ⟨hD1_ne 3 2 (by decide), hD1_ne 3 1 (by decide),
            hD_disj 3 2, hD_disj 3 1, hD_disj 3 0⟩,
          ⟨hD1_ne 2 1 (by decide), hD_disj 2 2, hD_disj 2 1, hD_disj 2 0⟩,
          ⟨hD_disj 1 2, hD_disj 1 1, hD_disj 1 0⟩,
          ⟨hD2_ne 2 1 (by decide), hD2_ne 2 0 (by decide)⟩,
          hD2_ne 1 0 (by decide)⟩
      · apply hc8
        refine copy_eight_of_list (D₁ 0) (D₁ 1) (D₁ 2) (D₂ 1) (D₂ 2) (D₂ 3) (D₂ 4) (D₂ 0)
          (hD1_step 0) (hD1_step 1) hfab (hD2_step 1) (hD2_step 2) (hD2_step 3) (hD2_step 4)
          hf0.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hD1_ne 0 1 (by decide), hD1_ne 0 2 (by decide),
            hD_disj 0 1, hD_disj 0 2, hD_disj 0 3, hD_disj 0 4, hD_disj 0 0⟩,
          ⟨hD1_ne 1 2 (by decide), hD_disj 1 1, hD_disj 1 2, hD_disj 1 3, hD_disj 1 4, hD_disj 1 0⟩,
          ⟨hD_disj 2 1, hD_disj 2 2, hD_disj 2 3, hD_disj 2 4, hD_disj 2 0⟩,
          ⟨hD2_ne 1 2 (by decide), hD2_ne 1 3 (by decide), hD2_ne 1 4 (by decide),
            hD2_ne 1 0 (by decide)⟩,
          ⟨hD2_ne 2 3 (by decide), hD2_ne 2 4 (by decide), hD2_ne 2 0 (by decide)⟩,
          ⟨hD2_ne 3 4 (by decide), hD2_ne 3 0 (by decide)⟩,
          hD2_ne 4 0 (by decide)⟩
      · apply hc8
        refine copy_eight_of_list (D₁ 0) (D₁ 4) (D₁ 3) (D₁ 2) (D₂ 2) (D₂ 3) (D₂ 4) (D₂ 0)
          (hD1_step 4).symm (hD1_step 3).symm (hD1_step 2).symm
          hfab (hD2_step 2) (hD2_step 3) (hD2_step 4) hf0.symm ?_
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨hD1_ne 0 4 (by decide), hD1_ne 0 3 (by decide), hD1_ne 0 2 (by decide),
            hD_disj 0 2, hD_disj 0 3, hD_disj 0 4, hD_disj 0 0⟩,
          ⟨hD1_ne 4 3 (by decide), hD1_ne 4 2 (by decide),
            hD_disj 4 2, hD_disj 4 3, hD_disj 4 4, hD_disj 4 0⟩,
          ⟨hD1_ne 3 2 (by decide), hD_disj 3 2, hD_disj 3 3, hD_disj 3 4, hD_disj 3 0⟩,
          ⟨hD_disj 2 2, hD_disj 2 3, hD_disj 2 4, hD_disj 2 0⟩,
          ⟨hD2_ne 2 3 (by decide), hD2_ne 2 4 (by decide), hD2_ne 2 0 (by decide)⟩,
          ⟨hD2_ne 3 4 (by decide), hD2_ne 3 0 (by decide)⟩,
          hD2_ne 4 0 (by decide)⟩

end PentagonUnicityAndPartition

/- ### Section 2: Pentagon Quotient Cycle Lifting and [1, 1, 2] Port Walk -/

section PentagonQuotientAndPortWalk

private lemma pow2_mod7 (k : ℕ) : 2 ^ k % 7 = 1 ∨ 2 ^ k % 7 = 2 ∨ 2 ^ k % 7 = 4 := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    have hstep : 2 ^ (k + 1) % 7 = (2 * (2 ^ k % 7)) % 7 := by
      rw [pow_succ']
      exact Nat.mul_mod 2 (2 ^ k) 7
    rcases ih with h | h | h <;> omega

private lemma exists_pow2_of_AB (A B : ℕ)
    (hcases : (A = 5 ∧ B = 1) ∨ (6 ≤ A + B ∧ 2 ≤ B ∧ 2 * B ≤ A + 4)) :
    ∃ k a b : ℕ, 4 ≤ k ∧ a ≤ A ∧ b ≤ B ∧ 2 * A + 3 * B + 3 * a + b = 2 ^ k := by
  rcases hcases with ⟨rfl, rfl⟩ | ⟨hAB, hB2, h2B⟩
  · exact ⟨4, 1, 0, by omega, by omega, by omega, by omega⟩
  · let lo : ℕ := 2 * A + 3 * B
    let hi : ℕ := 5 * A + 4 * B
    let k : ℕ := Nat.log 2 hi
    have hhi16 : 16 ≤ hi := by omega
    have hk4 : 4 ≤ k := Nat.le_log_of_pow_le (by decide) (by simpa using hhi16)
    have hpow_le_hi : 2 ^ k ≤ hi := Nat.pow_log_le_self 2 (by omega)
    have hhi_lt_succ : hi < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) hi
    have hhi_lt : hi < 2 * 2 ^ k := by simpa [pow_succ'] using hhi_lt_succ
    let P : ℕ := 2 ^ k
    have hP_le_hi : P ≤ hi := hpow_le_hi
    have hhi_lt_P : hi < 2 * P := hhi_lt
    have hP_mod7 : P % 7 = 1 ∨ P % 7 = 2 ∨ P % 7 = 4 := pow2_mod7 k
    have hlo_le_pow : lo ≤ P := by
      by_contra hlt
      have h_id : hi + 2 * B = 2 * lo + A := by dsimp only [lo, hi]; omega
      have h2B_cases : 2 * B = A + 3 ∨ 2 * B = A + 4 := by omega
      rcases h2B_cases with h2B3 | h2B4
      · have hP_val : P = 7 * (B - 1) := by dsimp only [lo, hi] at hhi_lt_P hlt; omega
        have hdiv : P % 7 = 0 := by rw [hP_val]; omega
        rcases hP_mod7 with hm | hm | hm <;> omega
      · have hB4 : 4 ≤ B := by omega
        have hP_val : P = 7 * (B - 2) + 5 := by dsimp only [lo, hi] at hhi_lt_P hlt; omega
        have hmod5 : P % 7 = 5 := by rw [hP_val]; omega
        rcases hP_mod7 with hm | hm | hm <;> omega
    let d : ℕ := P - lo
    let a : ℕ := min A (d / 3)
    let b : ℕ := d - 3 * a
    refine ⟨k, a, b, hk4, Nat.min_le_left _ _, ?_, ?_⟩
    · by_cases hle : d / 3 ≤ A
      · have ha : a = d / 3 := Nat.min_eq_right hle
        omega
      · have ha : a = A := Nat.min_eq_left (by omega)
        omega
    · by_cases hle : d / 3 ≤ A
      · have ha : a = d / 3 := Nat.min_eq_right hle
        omega
      · have ha : a = A := Nat.min_eq_left (by omega)
        omega

/-- Count of `% 3 = 2` hits in `m` consecutive steps starting at `t₀` is `≥ 1` for `m ≥ 5`,
`≥ 2` for `m ≥ 6`, and satisfies `3 * cnt ≤ m + 2`. -/
private lemma pat112_count_bounds (t₀ m : ℕ) :
    let cnt := ((Finset.range m).filter (fun s => (t₀ + s) % 3 = 2)).card
    3 * cnt ≤ m + 2 ∧ (5 ≤ m → 1 ≤ cnt) ∧ (6 ≤ m → 2 ≤ cnt) := by
  have hstep3 : ∀ k : ℕ,
      ((Finset.range (k + 3)).filter (fun s => (t₀ + s) % 3 = 2)).card =
        ((Finset.range k).filter (fun s => (t₀ + s) % 3 = 2)).card + 1 := by
    intro k
    let tail : Finset ℕ := {k, k + 1, k + 2}
    have hsplit : Finset.range (k + 3) = Finset.range k ∪ tail := by
      ext x
      simp only [Finset.mem_range, Finset.mem_union, tail, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hdisj : Disjoint (Finset.range k) tail := by
      rw [Finset.disjoint_left]
      intro x hx hxt
      simp only [Finset.mem_range] at hx
      simp only [tail, Finset.mem_insert, Finset.mem_singleton] at hxt
      omega
    rw [hsplit, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    suffices htail : (tail.filter (fun s => (t₀ + s) % 3 = 2)).card = 1 by omega
    have hmod : (t₀ + k) % 3 = 0 ∨ (t₀ + k) % 3 = 1 ∨ (t₀ + k) % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · have heq : tail.filter (fun s => (t₀ + s) % 3 = 2) = {k + 2} := by
        ext x
        simp only [tail, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [heq, Finset.card_singleton]
    · have heq : tail.filter (fun s => (t₀ + s) % 3 = 2) = {k + 1} := by
        ext x
        simp only [tail, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [heq, Finset.card_singleton]
    · have heq : tail.filter (fun s => (t₀ + s) % 3 = 2) = {k} := by
        ext x
        simp only [tail, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [heq, Finset.card_singleton]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · induction m using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n < 3
      · interval_cases n
        · simp
        · have hle : ((Finset.range 1).filter (fun s => (t₀ + s) % 3 = 2)).card ≤ 1 :=
            (Finset.card_filter_le _ _).trans (by simp)
          omega
        · have hnot : ¬ (0 ∈ (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2) ∧
              1 ∈ (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2)) := by
            simp only [Finset.mem_filter, Finset.mem_range]; omega
          have hsub : (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2) ⊆ {0, 1} := by
            intro x hx
            simp only [Finset.mem_filter, Finset.mem_range] at hx
            simp only [Finset.mem_insert, Finset.mem_singleton]; omega
          by_cases h0 : 0 ∈ (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2)
          · have hsub1 : (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2) ⊆ {0} := by
              intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
              · simp
              · rw [Finset.mem_singleton.mp hx1] at hx
                exact absurd ⟨h0, hx⟩ hnot
            have hc := Finset.card_le_card hsub1
            simp at hc; omega
          · have hsub1 : (Finset.range 2).filter (fun s => (t₀ + s) % 3 = 2) ⊆ {1} := by
              intro x hx
              rcases Finset.mem_insert.mp (hsub hx) with rfl | hx1
              · exact absurd hx h0
              · exact hx1
            have hc := Finset.card_le_card hsub1
            simp at hc; omega
      · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
        have ihk := ih k (by omega)
        rw [hstep3 k]
        omega
  · intro hm5
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    rw [hstep3 k]
    omega
  · intro hm6
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 6 := ⟨m - 6, by omega⟩
    rw [show k + 6 = (k + 3) + 3 by omega, hstep3 (k + 3), hstep3 k]
    omega

private lemma isChain_map_copy5 {V : Type*} {G : SimpleGraph V}
    (D : (cycleGraph 5).Copy G) :
    ∀ l : List (Fin 5), l.IsChain (cycleGraph 5).Adj → (l.map D).IsChain G.Adj
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: rest, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons]
    rw [List.isChain_cons_cons] at h
    exact ⟨D.toHom.map_rel' h.1, isChain_map_copy5 D (y :: rest) h.2⟩

/-- Short (`b = false`) and long (`b = true`) simple paths between any two distinct vertices
`C u` and `C v` inside a single `5`-cycle copy `C`. -/
private lemma exists_pentagon_arc {V : Type*} {G : SimpleGraph V}
    (C : (cycleGraph 5).Copy G) (u v : Fin 5) (huv : u ≠ v) (b : Bool) :
    ∃ s : List V,
      s ≠ [] ∧
      s.head? = some (C u) ∧
      s.getLast? = some (C v) ∧
      s.IsChain G.Adj ∧
      s.Nodup ∧
      (∀ x ∈ s, ∃ i : Fin 5, x = C i) ∧
      s.length = (if v - u = 1 ∨ v - u = 4 then (if b then 5 else 2) else (if b then 4 else 3)) := by
  obtain ⟨D, hD⟩ := shift_copy5 C u
  let d : Fin 5 := v - u
  have hd0 : d ≠ 0 := sub_ne_zero.mpr huv.symm
  have hD0 : D 0 = C u := by simp [hD 0]
  have hDd : D d = C v := by simp [hD d, d, sub_add_cancel]
  have hmk : ∀ idxs : List (Fin 5),
      idxs ≠ [] →
      idxs.head? = some 0 →
      idxs.getLast? = some d →
      idxs.IsChain (cycleGraph 5).Adj →
      idxs.Nodup →
      ∃ s : List V,
        s ≠ [] ∧ s.head? = some (C u) ∧ s.getLast? = some (C v) ∧
        s.IsChain G.Adj ∧ s.Nodup ∧ (∀ x ∈ s, ∃ i : Fin 5, x = C i) ∧
        s.length = idxs.length := by
    intro idxs hne hhd hlst hch hnd
    refine ⟨idxs.map D, by simp [hne], ?_, ?_,
      isChain_map_copy5 D idxs hch, hnd.map D.injective, ?_, List.length_map _⟩
    · rw [List.head?_map, hhd]; simp [hD0]
    · rw [List.getLast?_map, hlst]; simp [hDd]
    · intro x hx
      rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
      exact ⟨j + u, hD j⟩
  generalize hd_val : d = d' at hd0 hmk
  have hvu : v - u = d' := hd_val
  rw [hvu]
  fin_cases d'
  · exact absurd rfl hd0
  · cases b
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 1] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 4, 3, 2, 1] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
  · cases b
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 1, 2] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 4, 3, 2] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
  · cases b
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 4, 3] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 1, 2, 3] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
  · cases b
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 4] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩
    · obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, hsl⟩ :=
        hmk [0, 1, 2, 3, 4] (by simp) rfl rfl (by decide) (by decide)
      exact ⟨s, hs1, hs2, hs3, hs4, hs5, hs6, by simpa using hsl⟩

private lemma flatten_segments_props {V : Type*} {G : SimpleGraph V} :
    ∀ (segs : List (List V)),
      segs ≠ [] →
      (∀ s ∈ segs, s ≠ []) →
      (∀ s ∈ segs, s.IsChain G.Adj) →
      (∀ s ∈ segs, s.Nodup) →
      segs.Pairwise (fun s₁ s₂ => ∀ x ∈ s₁, ∀ y ∈ s₂, x ≠ y) →
      segs.IsChain (fun s₁ s₂ => ∀ x y, s₁.getLast? = some x → s₂.head? = some y → G.Adj x y) →
      segs.flatten ≠ [] ∧
      segs.flatten.head? = (segs.head?).bind List.head? ∧
      segs.flatten.getLast? = (segs.getLast?).bind List.getLast? ∧
      segs.flatten.IsChain G.Adj ∧
      segs.flatten.Nodup
  | [], hne, _, _, _, _, _ => absurd rfl hne
  | [s], _, hs_ne, hs_ch, hs_nd, _, _ => by
    have h1 : s ≠ [] := hs_ne s (by simp)
    simp [h1, hs_ch s (by simp), hs_nd s (by simp)]
  | s₁ :: s₂ :: rest, _, hs_ne, hs_ch, hs_nd, hpw, hch => by
    have hs1_ne : s₁ ≠ [] := hs_ne s₁ (by simp)
    have htail_ne : s₂ :: rest ≠ [] := by simp
    rw [List.pairwise_cons] at hpw
    rw [List.isChain_cons_cons] at hch
    obtain ⟨hfl_ne, hfl_hd, hfl_lst, hfl_ch, hfl_nd⟩ :=
      flatten_segments_props (s₂ :: rest) htail_ne
        (fun s hs => hs_ne s (List.mem_cons_of_mem _ hs))
        (fun s hs => hs_ch s (List.mem_cons_of_mem _ hs))
        (fun s hs => hs_nd s (List.mem_cons_of_mem _ hs))
        hpw.2 hch.2
    rw [List.flatten_cons]
    refine ⟨List.append_ne_nil_of_left_ne_nil hs1_ne _, ?_, ?_, ?_, ?_⟩
    · cases s₁ with
      | nil => exact absurd rfl hs1_ne
      | cons x xs => simp
    · rw [List.getLast?_append_of_ne_nil _ hfl_ne, hfl_lst]
      simp
    · refine (hs_ch s₁ (by simp)).append hfl_ch ?_
      intro x hx y hy
      rw [Option.mem_def] at hx hy
      have hy' : s₂.head? = some y := by
        simpa using hfl_hd.symm.trans hy
      exact hch.1 x y hx hy'
    · refine (hs_nd s₁ (by simp)).append hfl_nd ?_
      intro x hx1 hx2
      rcases List.mem_flatten.mp hx2 with ⟨t, ht_mem, hxt⟩
      exact hpw.1 t ht_mem x hx1 x hxt rfl

/-- Cycle-lifting engine: any cyclic sequence of `r ≥ 3` pairwise-disjoint `5`-cycle copies
with entry/exit indices `uIdx p ≠ vIdx p` lifts every `(a, b)` with `a ≤ A`, `b ≤ B` to an
injective cycle `cycleGraph (2 * A + 3 * B + 3 * a + b) ⊑ G`. -/
private lemma lift_pentagon_cycle {V : Type*} {G : SimpleGraph V}
    {r : ℕ} (hr3 : 3 ≤ r)
    (C : Fin r → (cycleGraph 5).Copy G)
    (hdisj : ∀ p q : Fin r, p ≠ q → ∀ i j : Fin 5, C p i ≠ C q j)
    (uIdx vIdx : Fin r → Fin 5)
    (huv : ∀ p : Fin r, uIdx p ≠ vIdx p)
    (hstep_adj : ∀ (k : ℕ) (hk : k + 1 < r),
      G.Adj (C ⟨k, by omega⟩ (vIdx ⟨k, by omega⟩)) (C ⟨k + 1, hk⟩ (uIdx ⟨k + 1, hk⟩)))
    (hclose_adj : G.Adj (C ⟨r - 1, by omega⟩ (vIdx ⟨r - 1, by omega⟩))
      (C ⟨0, by omega⟩ (uIdx ⟨0, by omega⟩)))
    (a b : ℕ)
    (ha : a ≤ (Finset.univ.filter (fun p : Fin r => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4)).card)
    (hb : b ≤ (Finset.univ.filter (fun p : Fin r => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))).card) :
    let A := (Finset.univ.filter (fun p : Fin r => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4)).card
    let B := (Finset.univ.filter (fun p : Fin r => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))).card
    cycleGraph (2 * A + 3 * B + 3 * a + b) ⊑ G := by
  intro A B
  let S₁ : Finset (Fin r) :=
    Finset.univ.filter (fun p : Fin r => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4)
  let S₂ : Finset (Fin r) :=
    Finset.univ.filter (fun p : Fin r => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))
  obtain ⟨T₁, hT1_sub, hT1_card⟩ := Finset.exists_subset_card_eq ha
  obtain ⟨T₂, hT2_sub, hT2_card⟩ := Finset.exists_subset_card_eq hb
  let long : Fin r → Bool := fun p => decide (p ∈ T₁ ∪ T₂)
  let seg : Fin r → List V := fun p =>
    Classical.choose (exists_pentagon_arc (C p) (uIdx p) (vIdx p) (huv p) (long p))
  have hseg_spec : ∀ p : Fin r,
      seg p ≠ [] ∧
      (seg p).head? = some (C p (uIdx p)) ∧
      (seg p).getLast? = some (C p (vIdx p)) ∧
      (seg p).IsChain G.Adj ∧
      (seg p).Nodup ∧
      (∀ x ∈ seg p, ∃ i : Fin 5, x = C p i) ∧
      (seg p).length = (if vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4 then
        (if long p then 5 else 2) else (if long p then 4 else 3)) :=
    fun p => Classical.choose_spec (exists_pentagon_arc (C p) (uIdx p) (vIdx p) (huv p) (long p))
  let segs : List (List V) := (List.finRange r).map seg
  have hr_ne0 : r ≠ 0 := by omega
  have hsegs_ne : segs ≠ [] := by
    simp [segs, hr_ne0]
  have hpw : segs.Pairwise (fun s₁ s₂ => ∀ x ∈ s₁, ∀ y ∈ s₂, x ≠ y) := by
    rw [List.pairwise_map]
    refine (List.nodup_finRange r).pairwise_of_forall_ne ?_
    intro p _ q _ hpq x hx y hy
    rcases (hseg_spec p).2.2.2.2.2.1 x hx with ⟨i, rfl⟩
    rcases (hseg_spec q).2.2.2.2.2.1 y hy with ⟨j, rfl⟩
    exact hdisj p q hpq i j
  have hch_segs : segs.IsChain
      (fun s₁ s₂ => ∀ x y, s₁.getLast? = some x → s₂.head? = some y → G.Adj x y) := by
    rw [List.isChain_iff_getElem]
    intro k hk
    simp only [segs, List.length_map, List.length_finRange] at hk
    simp only [segs, List.getElem_map, List.getElem_finRange]
    intro x y hx hy
    have hx' : x = C ⟨k, by omega⟩ (vIdx ⟨k, by omega⟩) :=
      (Option.some.inj (((hseg_spec ⟨k, by omega⟩).2.2.1).symm.trans hx)).symm
    have hy' : y = C ⟨k + 1, hk⟩ (uIdx ⟨k + 1, hk⟩) :=
      (Option.some.inj (((hseg_spec ⟨k + 1, hk⟩).2.1).symm.trans hy)).symm
    rw [hx', hy']
    exact hstep_adj k hk
  obtain ⟨hfl_ne, hfl_hd, hfl_lst, hfl_ch, hfl_nd⟩ :=
    flatten_segments_props segs hsegs_ne
      (fun s hs => by rcases List.mem_map.mp hs with ⟨p, _, rfl⟩; exact (hseg_spec p).1)
      (fun s hs => by rcases List.mem_map.mp hs with ⟨p, _, rfl⟩; exact (hseg_spec p).2.2.2.1)
      (fun s hs => by rcases List.mem_map.mp hs with ⟨p, _, rfl⟩; exact (hseg_spec p).2.2.2.2.1)
      hpw hch_segs
  have hsegs_hd : segs.head? = some (seg ⟨0, by omega⟩) := by
    rw [List.head?_eq_some_iff]
    refine ⟨(List.finRange r).tail.map seg, ?_⟩
    have hfr : List.finRange r ≠ [] := by simp [hr_ne0]
    have hcons := (List.cons_head_tail hfr).symm
    have hh0 : (List.finRange r).head hfr = ⟨0, by omega⟩ := by
      rw [← List.getElem_zero (by simp; omega)]
      simp
    rw [hh0] at hcons
    simpa [segs] using congrArg (List.map seg) hcons
  have hsegs_lst : segs.getLast? = some (seg ⟨r - 1, by omega⟩) := by
    rw [List.getLast?_eq_some_getLast hsegs_ne, List.getLast_eq_getElem]
    simp [segs]
  have hhead_val : segs.flatten.head hfl_ne = C ⟨0, by omega⟩ (uIdx ⟨0, by omega⟩) := by
    have h1 := List.head?_eq_some_head hfl_ne
    rw [hfl_hd, hsegs_hd] at h1
    simp only [Option.bind_some] at h1
    exact (Option.some.inj (h1.symm.trans (hseg_spec ⟨0, by omega⟩).2.1))
  have hlast_val : segs.flatten.getLast hfl_ne = C ⟨r - 1, by omega⟩ (vIdx ⟨r - 1, by omega⟩) := by
    have h1 := List.getLast?_eq_some_getLast hfl_ne
    rw [hfl_lst, hsegs_lst] at h1
    simp only [Option.bind_some] at h1
    exact (Option.some.inj (h1.symm.trans (hseg_spec ⟨r - 1, by omega⟩).2.2.1))
  have hdisj_S : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [S₁, S₂, Finset.mem_filter] at hp1 hp2
    exact hp2.2 hp1.2
  have hunion_S : S₁ ∪ S₂ = Finset.univ := by
    ext p
    simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    exact iff_of_true (em _) trivial
  have hr_eq : A + B = r := by
    have hc := congrArg Finset.card hunion_S
    rw [Finset.card_union_of_disjoint hdisj_S, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  -- Compute exact length of segs.flatten
  have hlen_sum : segs.flatten.length = 2 * A + 3 * B + 3 * a + b := by
    have hfl_len : segs.flatten.length = ∑ p : Fin r, (seg p).length := by
      rw [List.length_flatten, List.map_map, Fin.sum_univ_def]
      rfl
    rw [hfl_len]
    have hsum_split : ∑ p : Fin r, (seg p).length =
        (∑ p ∈ S₁, (seg p).length) + (∑ p ∈ S₂, (seg p).length) := by
      rw [← Finset.sum_union hdisj_S, hunion_S]
    have hsum1 : ∑ p ∈ S₁, (seg p).length = 2 * A + 3 * a := by
      have hsub1 : T₁ ⊆ S₁ := hT1_sub
      rw [← Finset.sdiff_union_of_subset hsub1,
        Finset.sum_union (Finset.sdiff_disjoint)]
      have h_on_diff : ∀ p ∈ S₁ \ T₁, (seg p).length = 2 := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpS1, hpnotT1⟩
        have hp_cond : vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4 := (Finset.mem_filter.mp hpS1).2
        have hpnotT2 : p ∉ T₂ := fun h => Finset.disjoint_left.mp hdisj_S hpS1 (hT2_sub h)
        have hlong_f : long p = false := by
          simp [long, hpnotT1, hpnotT2]
        rw [(hseg_spec p).2.2.2.2.2.2, if_pos hp_cond, hlong_f]
        simp
      have h_on_T1 : ∀ p ∈ T₁, (seg p).length = 5 := by
        intro p hp
        have hp_cond : vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4 :=
          (Finset.mem_filter.mp (hT1_sub hp)).2
        have hlong_t : long p = true := by simp [long, hp]
        rw [(hseg_spec p).2.2.2.2.2.2, if_pos hp_cond, hlong_t]
        simp
      rw [Finset.sum_congr rfl h_on_diff, Finset.sum_congr rfl h_on_T1,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hsub1, hT1_card]
      change (A - a) * 2 + a * 5 = 2 * A + 3 * a
      omega
    have hsum2 : ∑ p ∈ S₂, (seg p).length = 3 * B + b := by
      have hsub2 : T₂ ⊆ S₂ := hT2_sub
      rw [← Finset.sdiff_union_of_subset hsub2,
        Finset.sum_union (Finset.sdiff_disjoint)]
      have h_on_diff : ∀ p ∈ S₂ \ T₂, (seg p).length = 3 := by
        intro p hp
        rcases Finset.mem_sdiff.mp hp with ⟨hpS2, hpnotT2⟩
        have hp_cond : ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4) :=
          (Finset.mem_filter.mp hpS2).2
        have hpnotT1 : p ∉ T₁ := fun h => Finset.disjoint_right.mp hdisj_S hpS2 (hT1_sub h)
        have hlong_f : long p = false := by
          simp [long, hpnotT1, hpnotT2]
        rw [(hseg_spec p).2.2.2.2.2.2, if_neg hp_cond, hlong_f]
        simp
      have h_on_T2 : ∀ p ∈ T₂, (seg p).length = 4 := by
        intro p hp
        have hp_cond : ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4) :=
          (Finset.mem_filter.mp (hT2_sub hp)).2
        have hlong_t : long p = true := by simp [long, hp]
        rw [(hseg_spec p).2.2.2.2.2.2, if_neg hp_cond, hlong_t]
        simp
      rw [Finset.sum_congr rfl h_on_diff, Finset.sum_congr rfl h_on_T2,
        Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul,
        Finset.card_sdiff, Finset.inter_eq_left.mpr hsub2, hT2_card]
      change (B - b) * 3 + b * 4 = 3 * B + b
      omega
    rw [hsum_split, hsum1, hsum2]
    omega
  have hlen3 : 3 ≤ segs.flatten.length := by omega
  have hring := OMA.R_Erdos64_erdos_64_R4.cycle_of_ring G segs.flatten hlen3 hfl_nd hfl_ch
    (by intro _; rw [hlast_val, hhead_val]; exact hclose_adj)
  rwa [hlen_sum] at hring

/-- Any `4`-cycle of pairwise-disjoint `5`-cycle copies in a cubic `{C4, C8}`-free graph
produces `cycleGraph 16 ⊑ G`. -/
private lemma c4_quotient_gives_c16 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (C : Fin 4 → (cycleGraph 5).Copy G)
    (hdisj : ∀ p q : Fin 4, p ≠ q → ∀ i j : Fin 5, C p i ≠ C q j)
    (hedges : ∀ p : Fin 4, ∃ i j : Fin 5, G.Adj (C p i) (C (p + 1) j)) :
    cycleGraph 16 ⊑ G := by
  let vIdx : Fin 4 → Fin 5 := fun p => Classical.choose (hedges p)
  let uIdx : Fin 4 → Fin 5 := fun p =>
    Classical.choose (Classical.choose_spec (hedges (p - 1)))
  have hadj_step : ∀ p : Fin 4, G.Adj (C p (vIdx p)) (C (p + 1) (uIdx (p + 1))) := by
    intro p
    have hsub : (p + 1) - 1 = p := by fin_cases p <;> decide
    dsimp only [vIdx, uIdx]
    rw [hsub]
    exact Classical.choose_spec (Classical.choose_spec (hedges p))
  -- Entry and exit indices in each C p must be distinct because p - 1 ≠ p + 1 in Fin 4
  have huv : ∀ p : Fin 4, uIdx p ≠ vIdx p := by
    intro p h_eq
    have hin : G.Adj (C p (uIdx p)) (C (p - 1) (vIdx (p - 1))) := by
      have h1 := (hadj_step (p - 1)).symm
      have hp : (p - 1) + 1 = p := by fin_cases p <;> decide
      simpa [hp] using h1
    have hout : G.Adj (C p (uIdx p)) (C (p + 1) (uIdx (p + 1))) := h_eq ▸ hadj_step p
    let i := uIdx p
    have hn1 : G.Adj (C p i) (C p (i + 1)) := (C p).toHom.map_rel' (fin5_cycle_step i)
    have hn4 : G.Adj (C p i) (C p (i + 4)) := by
      have hadj := ((C p).toHom.map_rel' (fin5_cycle_step (i + 4))).symm
      change G.Adj (C p ((i + 4) + 1)) (C p (i + 4)) at hadj
      rwa [fin5_4_add_1 i] at hadj
    have hne14 : C p (i + 1) ≠ C p (i + 4) := fun h => by
      have : i + 1 = i + 4 := (C p).injective h
      exact absurd (add_left_cancel this) (by decide)
    have hp_pm : p - 1 ≠ p + 1 := by fin_cases p <;> decide
    have hp_m : p ≠ p - 1 := by fin_cases p <;> decide
    have hp_p : p ≠ p + 1 := by fin_cases p <;> decide
    rcases deg3_mem_three hdeg hn1 hn4 hin hne14 (hdisj p (p - 1) hp_m _ _)
        (hdisj p (p - 1) hp_m _ _) hout with h | h | h
    · exact hdisj p (p + 1) hp_p _ _ h.symm
    · exact hdisj p (p + 1) hp_p _ _ h.symm
    · exact hdisj (p + 1) (p - 1) hp_pm.symm _ _ h
  have hstep_nat : ∀ (k : ℕ) (hk : k + 1 < 4),
      G.Adj (C ⟨k, by omega⟩ (vIdx ⟨k, by omega⟩)) (C ⟨k + 1, hk⟩ (uIdx ⟨k + 1, hk⟩)) := by
    intro k hk
    have hfin : (⟨k, by omega⟩ : Fin 4) + 1 = ⟨k + 1, hk⟩ := by
      ext
      simpa [Fin.val_add] using Nat.mod_eq_of_lt hk
    simpa [hfin] using hadj_step ⟨k, by omega⟩
  have hclose_nat : G.Adj (C ⟨3, by omega⟩ (vIdx ⟨3, by omega⟩))
      (C ⟨0, by omega⟩ (uIdx ⟨0, by omega⟩)) := by
    simpa using hadj_step 3
  let A := (Finset.univ.filter (fun p : Fin 4 => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4)).card
  let B := (Finset.univ.filter (fun p : Fin 4 => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))).card
  have hAB : A + B = 4 := by
    have hd : Disjoint
        (Finset.univ.filter (fun p : Fin 4 => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))
        (Finset.univ.filter (fun p : Fin 4 => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : (Finset.univ.filter (fun p : Fin 4 => vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4)) ∪
        (Finset.univ.filter (fun p : Fin 4 => ¬ (vIdx p - uIdx p = 1 ∨ vIdx p - uIdx p = 4))) =
        Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (em _) trivial
    have hc := congrArg Finset.card hu
    rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc
    exact hc
  have hlift4 : ∀ a b : ℕ, a ≤ A → b ≤ B → cycleGraph (2 * A + 3 * B + 3 * a + b) ⊑ G := by
    intro a b ha hb
    exact lift_pentagon_cycle (by decide) C hdisj uIdx vIdx huv hstep_nat hclose_nat a b ha hb
  have hA_le : A ≤ 4 := by omega
  by_cases hA0 : A = 0
  · have h := hlift4 0 4 (by omega) (by omega)
    rwa [show 2 * A + 3 * B + 3 * 0 + 4 = 16 by omega] at h
  · by_cases hA1 : A = 1
    · have h := hlift4 1 2 (by omega) (by omega)
      rwa [show 2 * A + 3 * B + 3 * 1 + 2 = 16 by omega] at h
    · by_cases hA2 : A = 2
      · have h := hlift4 2 0 (by omega) (by omega)
        rwa [show 2 * A + 3 * B + 3 * 2 + 0 = 16 by omega] at h
      · by_cases hA3 : A = 3
        · have h := hlift4 2 1 (by omega) (by omega)
          rwa [show 2 * A + 3 * B + 3 * 2 + 1 = 16 by omega] at h
        · exfalso
          have h := hlift4 0 0 (by omega) (by omega)
          rw [show 2 * A + 3 * B + 3 * 0 + 0 = 8 by omega] at h
          exact hc8 h

/-- **Unconditional Girth-5 Elimination Theorem**: Every cubic vertex-transitive `{C3, C4, C8}`-free
graph containing a `5`-cycle contains `cycleGraph (2 ^ k)` for some `k ≥ 2`. -/
private lemma cycle_pow2_of_pentagon {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hc5 : cycleGraph 5 ⊑ G) :
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G := by
  obtain ⟨C₀⟩ := hc5
  -- Every vertex v belongs to at least one 5-cycle copy
  have hv_pent : ∀ v : V, ∃ C : (cycleGraph 5).Copy G, C 0 = v := by
    intro v
    obtain ⟨g, hg⟩ := hvt (C₀ 0) v
    exact ⟨g.toCopy.comp C₀, hg⟩
  let vCopy : V → (cycleGraph 5).Copy G := fun v => Classical.choose (hv_pent v)
  have hvCopy_0 : ∀ v : V, vCopy v 0 = v := fun v => Classical.choose_spec (hv_pent v)
  let pset : V → Finset V := fun v => Finset.univ.image (vCopy v)
  have hmem_pset : ∀ v : V, v ∈ pset v := fun v =>
    Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hvCopy_0 v⟩
  have hpset_of_copy : ∀ (C : (cycleGraph 5).Copy G) (i : Fin 5),
      Finset.univ.image C = pset (C i) := fun C i =>
    pentagon_set_disjoint hdeg hvt hc3 hc4 hc8 C (vCopy (C i)) i 0 (hvCopy_0 (C i)).symm
  have hpset_eq_of_mem : ∀ u v : V, u ∈ pset v → pset u = pset v := by
    intro u v huv
    rcases Finset.mem_image.mp huv with ⟨i, _, rfl⟩
    exact (hpset_of_copy (vCopy v) i).symm
  -- Canonical copy rep S for every pentagon Finset S (defaulting to C₀ outside range pset)
  let rep : Finset V → (cycleGraph 5).Copy G := fun S =>
    if hS : ∃ v : V, pset v = S then vCopy (Classical.choose hS) else C₀
  have hrep_im : ∀ v : V, Finset.univ.image (rep (pset v)) = pset v := by
    intro v
    have hex : ∃ w : V, pset w = pset v := ⟨v, rfl⟩
    have hw : pset (Classical.choose hex) = pset v := Classical.choose_spec hex
    simpa [rep, hex] using hw
  have hrep_disj : ∀ S₁ S₂ : Finset V,
      (∃ v, pset v = S₁) → (∃ v, pset v = S₂) → S₁ ≠ S₂ →
      ∀ i j : Fin 5, rep S₁ i ≠ rep S₂ j := by
    rintro S₁ S₂ ⟨v₁, hv1⟩ ⟨v₂, hv2⟩ hne i j hij
    subst hv1; subst hv2
    apply hne
    have him1 := hpset_of_copy (rep (pset v₁)) i
    have him2 := hpset_of_copy (rep (pset v₂)) j
    rw [hrep_im v₁] at him1
    rw [hrep_im v₂] at him2
    exact him1.trans ((congrArg pset hij).trans him2.symm)
  -- Index of u in rep (pset u)
  have hidx_ex : ∀ u : V, ∃ i : Fin 5, rep (pset u) i = u := by
    intro u
    have hu : u ∈ Finset.univ.image (rep (pset u)) := by
      rw [hrep_im u]; exact hmem_pset u
    rcases Finset.mem_image.mp hu with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  let idxOf : V → Fin 5 := fun u => Classical.choose (hidx_ex u)
  have hidx_spec : ∀ u : V, rep (pset u) (idxOf u) = u :=
    fun u => Classical.choose_spec (hidx_ex u)
  -- Unique external neighbor extNbr u outside pset u
  have hext_ex : ∀ u : V, ∃ y : V, G.Adj u y ∧ y ∉ pset u ∧
      ∀ z : V, G.Adj u z → z ∉ pset u → z = y := by
    intro u
    let C := rep (pset u)
    let i := idxOf u
    have hCi : C i = u := hidx_spec u
    have hn1 : G.Adj u (C (i + 1)) := hCi ▸ C.toHom.map_rel' (fin5_cycle_step i)
    have hn4 : G.Adj u (C (i + 4)) := by
      have hadj := (C.toHom.map_rel' (fin5_cycle_step (i + 4))).symm
      change G.Adj (C ((i + 4) + 1)) (C (i + 4)) at hadj
      rw [fin5_4_add_1 i, hCi] at hadj
      exact hadj
    have hne14 : C (i + 1) ≠ C (i + 4) := fun h => by
      have : i + 1 = i + 4 := C.injective h
      exact absurd (add_left_cancel this) (by decide)
    obtain ⟨y, hya, hy1, hy4⟩ := exists_third_nbr hdeg hn1 hn4 hne14
    have hy_not : y ∉ pset u := by
      rw [← hrep_im u]
      rintro hy_im
      rcases Finset.mem_image.mp hy_im with ⟨j, _, rfl⟩
      have hadj_ij : G.Adj (C i) (C j) := hCi.symm ▸ hya
      rcases (pentagon_induced hc3 C i j).mp hadj_ij with rfl | hij
      · exact hy1 rfl
      · have hj4_lem : ∀ a b : Fin 5, a = b + 1 → b = a + 4 := by decide
        exact hy4 (congrArg C (hj4_lem i j hij))
    refine ⟨y, hya, hy_not, ?_⟩
    intro z hza hz_not
    have hm1 : C (i + 1) ∈ pset u := by
      rw [← hrep_im u]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    have hm4 : C (i + 4) ∈ pset u := by
      rw [← hrep_im u]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rcases deg3_mem_three hdeg hn1 hn4 hya hne14
        (fun h => hy_not (h ▸ hm1)) (fun h => hy_not (h ▸ hm4)) hza with rfl | rfl | rfl
    · exact absurd hm1 hz_not
    · exact absurd hm4 hz_not
    · rfl
  let extNbr : V → V := fun u => Classical.choose (hext_ex u)
  have hext_adj : ∀ u : V, G.Adj u (extNbr u) := fun u => (Classical.choose_spec (hext_ex u)).1
  have hext_not : ∀ u : V, extNbr u ∉ pset u := fun u => (Classical.choose_spec (hext_ex u)).2.1
  have hext_uniq : ∀ u z : V, G.Adj u z → z ∉ pset u → z = extNbr u :=
    fun u z h1 h2 => (Classical.choose_spec (hext_ex u)).2.2 z h1 h2
  have hext_pset_ne : ∀ u : V, pset (extNbr u) ≠ pset u := by
    intro u h
    apply hext_not u
    rw [← h]; exact hmem_pset (extNbr u)
  have hext_inv : ∀ u : V, extNbr (extNbr u) = u := by
    intro u
    symm
    apply hext_uniq (extNbr u) u (hext_adj u).symm
    intro hu_in
    exact hext_pset_ne u (hpset_eq_of_mem u (extNbr u) hu_in).symm
  -- Either some 4 pairwise-distinct pentagon sets form a 4-cycle (-> C16), or Q is C4-free
  by_cases hq4 : ∃ (S : Fin 4 → Finset V),
      (∀ p, ∃ v, pset v = S p) ∧
      (∀ p q : Fin 4, p ≠ q → S p ≠ S q) ∧
      (∀ p : Fin 4, ∃ i j : Fin 5, G.Adj (rep (S p) i) (rep (S (p + 1)) j))
  · rcases hq4 with ⟨S, hS_ex, hS_ne, hS_adj⟩
    refine ⟨4, by omega, c4_quotient_gives_c16 hdeg hc8 (fun p => rep (S p)) ?_ hS_adj⟩
    intro p q hpq
    exact hrep_disj (S p) (S q) (hS_ex p) (hS_ex q) (hS_ne p q hpq)
  · -- Q has no 4-cycle: run the greedy [1, 1, 2] port walk avoiding {P_{t-2}, P_{t-4}}
    let stepFn : (ℕ × V × Finset V × Finset V × Finset V × Finset V) →
        (ℕ × V × Finset V × Finset V × Finset V × Finset V) :=
      fun st =>
        let t := st.1
        let u := st.2.1
        let p1 := st.2.2.1
        let p2 := st.2.2.2.1
        let p3 := st.2.2.2.2.1
        let p4 := st.2.2.2.2.2
        let C := rep (pset u)
        let i := idxOf u
        let d : Fin 5 := if t % 3 = 2 then 2 else 1
        let y₁ := extNbr (C (i + d))
        let y₂ := extNbr (C (i - d))
        let cond : Prop := (2 ≤ t ∧ pset y₁ = p2) ∨ (4 ≤ t ∧ pset y₁ = p4)
        let u' := if cond then y₂ else y₁
        (t + 1, u', pset u, p1, p2, p3)
    let st : ℕ → (ℕ × V × Finset V × Finset V × Finset V × Finset V) :=
      fun t => stepFn^[t] (0, C₀ 0, ∅, ∅, ∅, ∅)
    have hst_succ : ∀ t : ℕ, st (t + 1) = stepFn (st t) :=
      fun t => Function.iterate_succ_apply' stepFn t _
    have hst_t : ∀ t : ℕ, (st t).1 = t := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => rw [hst_succ t]; simp [stepFn, ih]
    let uSeq : ℕ → V := fun t => (st t).2.1
    let PSeq : ℕ → Finset V := fun t => pset (uSeq t)
    have hp1_eq : ∀ t : ℕ, 1 ≤ t → (st t).2.2.1 = PSeq (t - 1) := by
      intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
      rw [hst_succ k]
    have hp2_eq : ∀ t : ℕ, 2 ≤ t → (st t).2.2.2.1 = PSeq (t - 2) := by
      intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
      rw [show k + 2 = (k + 1) + 1 by omega, hst_succ (k + 1)]
      simpa [stepFn] using hp1_eq (k + 1) (by omega)
    have hp3_eq : ∀ t : ℕ, 3 ≤ t → (st t).2.2.2.2.1 = PSeq (t - 3) := by
      intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 3 := ⟨t - 3, by omega⟩
      rw [show k + 3 = (k + 2) + 1 by omega, hst_succ (k + 2)]
      simpa [stepFn] using hp2_eq (k + 2) (by omega)
    have hp4_eq : ∀ t : ℕ, 4 ≤ t → (st t).2.2.2.2.2 = PSeq (t - 4) := by
      intro t ht
      obtain ⟨k, rfl⟩ : ∃ k, t = k + 4 := ⟨t - 4, by omega⟩
      rw [show k + 4 = (k + 3) + 1 by omega, hst_succ (k + 3)]
      simpa [stepFn] using hp3_eq (k + 3) (by omega)
    -- Exit vertex vSeq t ∈ PSeq t chosen at step t so uSeq (t + 1) = extNbr (vSeq t)
    let vOutIdx : ℕ → Fin 5 := fun t =>
      let u := uSeq t
      let C := rep (pset u)
      let i := idxOf u
      let d : Fin 5 := if t % 3 = 2 then 2 else 1
      let y₁ := extNbr (C (i + d))
      if (2 ≤ t ∧ pset y₁ = (st t).2.2.2.1) ∨ (4 ≤ t ∧ pset y₁ = (st t).2.2.2.2.2) then
        i - d
      else
        i + d
    let vSeq : ℕ → V := fun t => rep (PSeq t) (vOutIdx t)
    have hu_succ : ∀ t : ℕ, uSeq (t + 1) = extNbr (vSeq t) := by
      intro t
      have ht_eq := hst_t t
      dsimp only [uSeq, vSeq, PSeq, vOutIdx]
      rw [hst_succ t]
      simp only [stepFn, ht_eq]
      split_ifs <;> rfl
    have hv_in_P : ∀ t : ℕ, pset (vSeq t) = PSeq t := by
      intro t
      have hm : vSeq t ∈ PSeq t := by
        dsimp only [PSeq]
        rw [← hrep_im (uSeq t)]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      exact hpset_eq_of_mem _ _ hm
    have hv_adj_u : ∀ t : ℕ, G.Adj (vSeq t) (uSeq (t + 1)) := by
      intro t; rw [hu_succ t]; exact hext_adj (vSeq t)
    have hext_u_succ : ∀ t : ℕ, extNbr (uSeq (t + 1)) = vSeq t := by
      intro t; rw [hu_succ t]; exact hext_inv (vSeq t)
    have hvOut_diff : ∀ t : ℕ,
        (t % 3 = 2 → vOutIdx t - idxOf (uSeq t) = 2 ∨ vOutIdx t - idxOf (uSeq t) = 3) ∧
        (t % 3 ≠ 2 → vOutIdx t - idxOf (uSeq t) = 1 ∨ vOutIdx t - idxOf (uSeq t) = 4) := by
      intro t
      have hsub_add : ∀ (k d : Fin 5), (k + d) - k = d := by decide
      have hsub_sub : ∀ (k d : Fin 5), (k - d) - k = -d := by decide
      constructor
      · intro hm3
        dsimp only [vOutIdx]
        rw [if_pos hm3]
        split_ifs
        · rw [hsub_sub]; right; decide
        · rw [hsub_add]; left; decide
      · intro hm3
        dsimp only [vOutIdx]
        rw [if_neg hm3]
        split_ifs
        · rw [hsub_sub]; right; decide
        · rw [hsub_add]; left; decide
    have hP_step_ne : ∀ t : ℕ, PSeq (t + 1) ≠ PSeq t := by
      intro t
      have hvP := hv_in_P t
      dsimp only [PSeq] at hvP ⊢
      rw [hu_succ t, ← hvP]
      exact hext_pset_ne (vSeq t)
    -- Any edge between PSeq a and PSeq b uses rep indices
    have hadj_PSeq : ∀ x y : ℕ, y = x + 1 ∨ x = y + 1 →
        ∃ i j : Fin 5, G.Adj (rep (PSeq x) i) (rep (PSeq y) j) := by
      intro x y hxy
      rcases hxy with rfl | rfl
      · exact ⟨vOutIdx x, idxOf (uSeq (x + 1)), by rw [hidx_spec]; exact hv_adj_u x⟩
      · exact ⟨idxOf (uSeq (y + 1)), vOutIdx y, by rw [hidx_spec]; exact (hv_adj_u y).symm⟩
    -- Core step avoidance properties at step t when P_0..P_t are pairwise distinct
    have hstep_avoid : ∀ t : ℕ,
        (∀ x ≤ t, ∀ y ≤ t, x ≠ y → PSeq x ≠ PSeq y) →
        (1 ≤ t → PSeq (t + 1) ≠ PSeq (t - 1)) ∧
        (2 ≤ t → PSeq (t + 1) ≠ PSeq (t - 2)) ∧
        (4 ≤ t → PSeq (t + 1) ≠ PSeq (t - 4)) := by
      intro t hdist
      let u := uSeq t
      let C := rep (PSeq t)
      let i := idxOf u
      let d : Fin 5 := if t % 3 = 2 then 2 else 1
      let y₁ := extNbr (C (i + d))
      let y₂ := extNbr (C (i - d))
      have hd12 : d = 1 ∨ d = 2 := by dsimp [d]; split_ifs <;> simp
      have hfin5_shifts : ∀ x : Fin 5,
          x + 1 ≠ x ∧ x + 2 ≠ x ∧ x - 1 ≠ x ∧ x - 2 ≠ x ∧ x + 1 ≠ x - 1 ∧ x + 2 ≠ x - 2 := by
        decide
      have hid_ne_pos : i + d ≠ i := by
        rcases hd12 with hd | hd <;> rw [hd]
        · exact (hfin5_shifts i).1
        · exact (hfin5_shifts i).2.1
      have hid_ne_neg : i - d ≠ i := by
        rcases hd12 with hd | hd <;> rw [hd]
        · exact (hfin5_shifts i).2.2.1
        · exact (hfin5_shifts i).2.2.2.1
      have hid_pos_ne_neg : i + d ≠ i - d := by
        rcases hd12 with hd | hd <;> rw [hd]
        · exact (hfin5_shifts i).2.2.2.2.1
        · exact (hfin5_shifts i).2.2.2.2.2
      have hy1_not_Pt : pset y₁ ≠ PSeq t := by
        have hm : C (i + d) ∈ PSeq t := by
          dsimp only [PSeq]
          rw [← hrep_im u]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hpeq := hpset_eq_of_mem _ _ hm
        dsimp only [PSeq]
        rw [← hpeq]
        exact hext_pset_ne (C (i + d))
      have hy2_not_Pt : pset y₂ ≠ PSeq t := by
        have hm : C (i - d) ∈ PSeq t := by
          dsimp only [PSeq]
          rw [← hrep_im u]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
        have hpeq := hpset_eq_of_mem _ _ hm
        dsimp only [PSeq]
        rw [← hpeq]
        exact hext_pset_ne (C (i - d))
      have hy1_ne_y2_pset : pset y₁ ≠ pset y₂ := by
        intro hsame
        have hdisj_y1 : ∀ a b : Fin 5, C a ≠ rep (pset y₁) b :=
          hrep_disj (PSeq t) (pset y₁) ⟨u, rfl⟩ ⟨y₁, rfl⟩ hy1_not_Pt.symm
        have he1 : G.Adj (C (i + d)) (rep (pset y₁) (idxOf y₁)) := by
          rw [hidx_spec y₁]; exact hext_adj (C (i + d))
        have he2 : G.Adj (C (i - d)) (rep (pset y₁) (idxOf y₂)) := by
          have : rep (pset y₁) (idxOf y₂) = y₂ := by
            rw [hsame]; exact hidx_spec y₂
          rw [this]; exact hext_adj (C (i - d))
        exact hid_pos_ne_neg
          (pentagon_no_parallel_edges hdeg hc4 hc8 C (rep (pset y₁)) hdisj_y1 _ _ _ _ he1 he2).1
      have hu_next_choice : uSeq (t + 1) =
          if (2 ≤ t ∧ pset y₁ = (st t).2.2.2.1) ∨ (4 ≤ t ∧ pset y₁ = (st t).2.2.2.2.2) then
            y₂
          else y₁ := by
        have ht_eq := hst_t t
        dsimp only [uSeq]
        rw [hst_succ t]
        simp only [stepFn, ht_eq]
        rfl
      refine ⟨?_, ?_, ?_⟩
      · -- 1 ≤ t -> PSeq (t + 1) ≠ PSeq (t - 1)
        intro ht1
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        have hprev_ne : PSeq (k + 1) ≠ PSeq k := hP_step_ne k
        have hdisj_prev : ∀ a b : Fin 5, C a ≠ rep (PSeq k) b :=
          hrep_disj (PSeq (k + 1)) (PSeq k) ⟨u, rfl⟩ ⟨uSeq k, rfl⟩ hprev_ne
        have he_base : G.Adj (C i) (rep (PSeq k) (vOutIdx k)) := by
          have hCi : C i = uSeq (k + 1) := hidx_spec (uSeq (k + 1))
          rw [hCi]; exact (hv_adj_u k).symm
        have hy_ne_Pk : ∀ (j : Fin 5), j ≠ i → pset (extNbr (C j)) ≠ PSeq k := by
          intro j hji h_eq
          have he_j : G.Adj (C j) (rep (PSeq k) (idxOf (extNbr (C j)))) := by
            have : rep (PSeq k) (idxOf (extNbr (C j))) = extNbr (C j) := by
              rw [← h_eq]; exact hidx_spec _
            rw [this]; exact hext_adj (C j)
          exact hji (pentagon_no_parallel_edges hdeg hc4 hc8 C (rep (PSeq k))
            hdisj_prev j i _ _ he_j he_base).1
        dsimp only [PSeq]
        rw [hu_next_choice]
        split_ifs
        · exact hy_ne_Pk (i - d) hid_ne_neg
        · exact hy_ne_Pk (i + d) hid_ne_pos
      · -- 2 ≤ t -> PSeq (t + 1) ≠ PSeq (t - 2)
        intro ht2
        dsimp only [PSeq]
        rw [hu_next_choice]
        split_ifs with hcond
        · intro hy2_eq2
          rcases hcond with ⟨_, hy1_eq⟩ | ⟨ht4, hy1_eq⟩
          · rw [hp2_eq t ht2] at hy1_eq
            exact hy1_ne_y2_pset (hy1_eq.trans hy2_eq2.symm)
          · rw [hp4_eq t ht4] at hy1_eq
            -- {pset y₁, pset y₂} = {P_{t-4}, P_{t-2}}, forming a 4-cycle in Q!
            apply hq4
            let S4 : Fin 4 → Finset V := ![PSeq (t - 4), PSeq (t - 3), PSeq (t - 2), PSeq t]
            refine ⟨S4, ?_, ?_, ?_⟩
            · intro p; fin_cases p <;> exact ⟨_, rfl⟩
            · intro p q hpq
              fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
              all_goals exact hdist _ (by omega) _ (by omega) (by omega)
            · intro p
              fin_cases p
              · exact hadj_PSeq (t - 4) (t - 3) (Or.inl (by omega))
              · exact hadj_PSeq (t - 3) (t - 2) (Or.inl (by omega))
              · refine ⟨idxOf y₂, i - d, ?_⟩
                change G.Adj (rep (PSeq (t - 2)) (idxOf y₂)) (C (i - d))
                have hy2_rep : rep (PSeq (t - 2)) (idxOf y₂) = y₂ := by
                  dsimp only [PSeq]; rw [← hy2_eq2]; exact hidx_spec y₂
                rw [hy2_rep]; exact (hext_adj (C (i - d))).symm
              · refine ⟨i + d, idxOf y₁, ?_⟩
                change G.Adj (C (i + d)) (rep (PSeq (t - 4)) (idxOf y₁))
                have hy1_rep : rep (PSeq (t - 4)) (idxOf y₁) = y₁ := by
                  rw [← hy1_eq]; exact hidx_spec y₁
                rw [hy1_rep]; exact hext_adj (C (i + d))
        · intro hy1_eq2
          apply hcond
          exact Or.inl ⟨ht2, hy1_eq2.trans (hp2_eq t ht2).symm⟩
      · -- 4 ≤ t -> PSeq (t + 1) ≠ PSeq (t - 4)
        intro ht4
        dsimp only [PSeq]
        rw [hu_next_choice]
        split_ifs with hcond
        · intro hy2_eq4
          rcases hcond with ⟨ht2, hy1_eq⟩ | ⟨_, hy1_eq⟩
          · rw [hp2_eq t ht2] at hy1_eq
            apply hq4
            let S4 : Fin 4 → Finset V := ![PSeq (t - 4), PSeq (t - 3), PSeq (t - 2), PSeq t]
            refine ⟨S4, ?_, ?_, ?_⟩
            · intro p; fin_cases p <;> exact ⟨_, rfl⟩
            · intro p q hpq
              fin_cases p <;> fin_cases q <;> try exact absurd rfl hpq
              all_goals exact hdist _ (by omega) _ (by omega) (by omega)
            · intro p
              fin_cases p
              · exact hadj_PSeq (t - 4) (t - 3) (Or.inl (by omega))
              · exact hadj_PSeq (t - 3) (t - 2) (Or.inl (by omega))
              · refine ⟨idxOf y₁, i + d, ?_⟩
                change G.Adj (rep (PSeq (t - 2)) (idxOf y₁)) (C (i + d))
                have hy1_rep : rep (PSeq (t - 2)) (idxOf y₁) = y₁ := by
                  rw [← hy1_eq]; exact hidx_spec y₁
                rw [hy1_rep]; exact (hext_adj (C (i + d))).symm
              · refine ⟨i - d, idxOf y₂, ?_⟩
                change G.Adj (C (i - d)) (rep (PSeq (t - 4)) (idxOf y₂))
                have hy2_rep : rep (PSeq (t - 4)) (idxOf y₂) = y₂ := by
                  dsimp only [PSeq]; rw [← hy2_eq4]; exact hidx_spec y₂
                rw [hy2_rep]; exact hext_adj (C (i - d))
          · rw [hp4_eq t ht4] at hy1_eq
            exact hy1_ne_y2_pset (hy1_eq.trans hy2_eq4.symm)
        · intro hy1_eq4
          apply hcond
          exact Or.inr ⟨ht4, hy1_eq4.trans (hp4_eq t ht4).symm⟩
    -- Finite pigeonhole on PSeq : ℕ → Finset V gives a first duplicate b
    have hex_dup : ∃ b : ℕ, ∃ a < b, PSeq a = PSeq b := by
      by_contra hnodup
      push Not at hnodup
      have hinj : Function.Injective (fun k : Fin (Fintype.card (Finset V) + 1) => PSeq k.val) := by
        intro x y hxy
        rcases lt_trichotomy x.val y.val with hlt | heq | hgt
        · exact absurd hxy (hnodup y.val x.val hlt)
        · exact Fin.ext heq
        · exact absurd hxy.symm (hnodup x.val y.val hgt)
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin] at hle
      omega
    let b : ℕ := Nat.find hex_dup
    obtain ⟨a, hab_lt, hPa_eq_Pb⟩ := Nat.find_spec hex_dup
    have hb_min : ∀ x < b, ∀ y < b, x ≠ y → PSeq x ≠ PSeq y := by
      intro x hx y hy hxy heq
      rcases lt_trichotomy x y with hlt | h | hgt
      · exact Nat.find_min hex_dup hy ⟨x, hlt, heq⟩
      · exact hxy h
      · exact Nat.find_min hex_dup hx ⟨y, hgt, heq.symm⟩
    let s : ℕ := b - 1
    have hs_lt : s < b := by omega
    have hb_eq_s : b = s + 1 := by omega
    have hs_dist : ∀ x ≤ s, ∀ y ≤ s, x ≠ y → PSeq x ≠ PSeq y :=
      fun x hx y hy hxy => hb_min x (by omega) y (by omega) hxy
    have havoid_s := hstep_avoid s hs_dist
    have ha_ne_s : a ≠ s := fun h => hP_step_ne s (by rw [← hb_eq_s, ← hPa_eq_Pb, h])
    have hs_ge1 : 1 ≤ s := by omega
    have ha_ne_sm1 : a ≠ s - 1 := fun h =>
      (havoid_s.1 hs_ge1) (by rw [← hb_eq_s, ← hPa_eq_Pb, h])
    have hs_ge2 : 2 ≤ s := by omega
    have ha_ne_sm2 : a ≠ s - 2 := fun h =>
      (havoid_s.2.1 hs_ge2) (by rw [← hb_eq_s, ← hPa_eq_Pb, h])
    let r : ℕ := b - a
    have hr_ge4 : 4 ≤ r := by omega
    have hr_ne5 : r ≠ 5 := by
      intro hr5
      have hs_ge4 : 4 ≤ s := by omega
      have ha_eq_sm4 : a = s - 4 := by omega
      exact (havoid_s.2.2 hs_ge4) (by rw [← hb_eq_s, ← hPa_eq_Pb, ha_eq_sm4])
    -- Simple r-cycle C_cyc in Q
    let C_cyc : Fin r → (cycleGraph 5).Copy G := fun p => rep (PSeq (a + p.val))
    have hC_disj : ∀ p q : Fin r, p ≠ q → ∀ i j : Fin 5, C_cyc p i ≠ C_cyc q j := by
      intro p q hpq
      have hne_idx : a + p.val ≠ a + q.val := fun h => hpq (Fin.ext (by omega))
      have hne_P : PSeq (a + p.val) ≠ PSeq (a + q.val) :=
        hb_min (a + p.val) (by omega) (a + q.val) (by omega) hne_idx
      exact hrep_disj _ _ ⟨_, rfl⟩ ⟨_, rfl⟩ hne_P
    -- r = 4 is impossible under ¬ hq4
    have hr_ge6 : 6 ≤ r := by
      by_contra hr_lt6
      have hr4 : r = 4 := by omega
      apply hq4
      let S4 : Fin 4 → Finset V := fun p => PSeq (a + p.val)
      refine ⟨S4, fun p => ⟨_, rfl⟩, ?_, ?_⟩
      · intro p q hpq
        exact hb_min (a + p.val) (by omega) (a + q.val) (by omega)
          (fun h => hpq (Fin.ext (by omega)))
      · intro p
        fin_cases p
        · exact hadj_PSeq (a + 0) (a + 1) (Or.inl (by omega))
        · exact hadj_PSeq (a + 1) (a + 2) (Or.inl (by omega))
        · exact hadj_PSeq (a + 2) (a + 3) (Or.inl (by omega))
        · change ∃ i j, G.Adj (rep (PSeq (a + 3)) i) (rep (PSeq (a + 0)) j)
          have hb4 : a + 3 + 1 = b := by omega
          have hPa_eq_Pb' : PSeq (a + 0) = PSeq (a + 3 + 1) := by
            rw [show a + 0 = a by omega, hb4]; exact hPa_eq_Pb
          rw [hPa_eq_Pb']
          exact hadj_PSeq (a + 3) (a + 3 + 1) (Or.inl rfl)
    -- Lift the r-cycle (r ≥ 6) with entry uIdx_cyc and exit vIdx_cyc
    let uIdx_cyc : Fin r → Fin 5 := fun p =>
      if p.val = 0 then idxOf (uSeq b) else idxOf (uSeq (a + p.val))
    let vIdx_cyc : Fin r → Fin 5 := fun p => vOutIdx (a + p.val)
    have hstep_cyc : ∀ (k : ℕ) (hk : k + 1 < r),
        G.Adj (C_cyc ⟨k, by omega⟩ (vIdx_cyc ⟨k, by omega⟩))
          (C_cyc ⟨k + 1, hk⟩ (uIdx_cyc ⟨k + 1, hk⟩)) := by
      intro k hk
      have hk1_ne0 : k + 1 ≠ 0 := by omega
      dsimp only [C_cyc, vIdx_cyc, uIdx_cyc]
      rw [if_neg hk1_ne0, hidx_spec (uSeq (a + (k + 1)))]
      rw [show a + (k + 1) = (a + k) + 1 by omega]
      exact hv_adj_u (a + k)
    have hclose_cyc : G.Adj (C_cyc ⟨r - 1, by omega⟩ (vIdx_cyc ⟨r - 1, by omega⟩))
        (C_cyc ⟨0, by omega⟩ (uIdx_cyc ⟨0, by omega⟩)) := by
      dsimp only [C_cyc, vIdx_cyc, uIdx_cyc]
      rw [if_pos rfl, show a + 0 = a by omega, hPa_eq_Pb, hidx_spec (uSeq b)]
      have hrm1 : a + (r - 1) = s := by omega
      rw [hrm1, hb_eq_s]
      exact hv_adj_u s
    have huv_cyc : ∀ p : Fin r, uIdx_cyc p ≠ vIdx_cyc p := by
      intro p
      by_cases hp0 : p.val = 0
      · dsimp only [uIdx_cyc, vIdx_cyc]
        rw [if_pos hp0, hp0, show a + 0 = a by omega]
        intro heq_idx
        have hub_eq_va : uSeq b = vSeq a := by
          have h1 : rep (PSeq b) (idxOf (uSeq b)) = uSeq b := hidx_spec (uSeq b)
          rw [← hPa_eq_Pb, heq_idx] at h1
          exact h1.symm
        -- extNbr (uSeq b) = vSeq s ∈ PSeq s, while extNbr (vSeq a) = uSeq (a + 1) ∈ PSeq (a + 1)
        have hext_b : extNbr (uSeq b) = vSeq s := by rw [hb_eq_s]; exact hext_u_succ s
        have hext_va : extNbr (vSeq a) = uSeq (a + 1) := (hu_succ a).symm
        have hv_eq_u : vSeq s = uSeq (a + 1) :=
          hext_b.symm.trans ((congrArg extNbr hub_eq_va).trans hext_va)
        have hP_eq : PSeq s = PSeq (a + 1) := by
          rw [← hv_in_P s, hv_eq_u]
        exact hb_min s (by omega) (a + 1) (by omega) (by omega) hP_eq
      · dsimp only [uIdx_cyc, vIdx_cyc]
        rw [if_neg hp0]
        intro heq_idx
        have hsub0 : vOutIdx (a + p.val) - idxOf (uSeq (a + p.val)) = 0 :=
          sub_eq_zero.mpr heq_idx.symm
        by_cases hm3 : (a + p.val) % 3 = 2
        · rcases (hvOut_diff (a + p.val)).1 hm3 with h | h <;>
            exact absurd (hsub0.symm.trans h) (by decide)
        · rcases (hvOut_diff (a + p.val)).2 hm3 with h | h <;>
            exact absurd (hsub0.symm.trans h) (by decide)
    -- Count A and B and apply pat112_count_bounds + exists_pow2_of_AB + lift_pentagon_cycle
    let S₁ : Finset (Fin r) := Finset.univ.filter
      (fun p : Fin r => vIdx_cyc p - uIdx_cyc p = 1 ∨ vIdx_cyc p - uIdx_cyc p = 4)
    let S₂ : Finset (Fin r) := Finset.univ.filter
      (fun p : Fin r => ¬ (vIdx_cyc p - uIdx_cyc p = 1 ∨ vIdx_cyc p - uIdx_cyc p = 4))
    let A := S₁.card
    let B := S₂.card
    have hAB_r : A + B = r := by
      have hd : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro p h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : S₁ ∪ S₂ = Finset.univ := by
        ext p
        simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact iff_of_true (em _) trivial
      have hc := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin] at hc
      exact hc
    -- Relate S₂ \ {0} to (Finset.range (r - 1)).filter (fun j => (a + 1 + j) % 3 = 2)
    let F_pat : Finset ℕ := (Finset.range (r - 1)).filter (fun j => (a + 1 + j) % 3 = 2)
    have hS2_sdiff_card : (S₂.erase ⟨0, by omega⟩).card = F_pat.card := by
      apply Finset.card_bij (fun (p : Fin r) _ => p.val - 1)
      · intro p hp
        rcases Finset.mem_erase.mp hp with ⟨hp_ne0, hpS2⟩
        have hp_pos : 0 < p.val := Nat.pos_of_ne_zero (fun h => hp_ne0 (Fin.ext h))
        have hp_not14 : ¬ (vIdx_cyc p - uIdx_cyc p = 1 ∨ vIdx_cyc p - uIdx_cyc p = 4) :=
          (Finset.mem_filter.mp hpS2).2
        dsimp only [vIdx_cyc, uIdx_cyc] at hp_not14
        rw [if_neg (by omega : p.val ≠ 0)] at hp_not14
        have hm3 : (a + p.val) % 3 = 2 := by
          by_contra hne2
          exact hp_not14 ((hvOut_diff (a + p.val)).2 hne2)
        simp only [F_pat, Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, ?_⟩
        rw [show a + 1 + (p.val - 1) = a + p.val by omega]
        exact hm3
      · intro p₁ hp₁ p₂ hp₂ heq
        have hp1_pos : 0 < p₁.val :=
          Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hp₁).1 (Fin.ext h))
        have hp2_pos : 0 < p₂.val :=
          Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hp₂).1 (Fin.ext h))
        exact Fin.ext (by omega)
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hj_lt, hj_mod⟩
        rw [Finset.mem_range] at hj_lt
        let p : Fin r := ⟨j + 1, by omega⟩
        refine ⟨p, ?_, by simp [p]⟩
        rw [Finset.mem_erase]
        refine ⟨by intro h; exact absurd (congrArg Fin.val h) (by simp [p]), ?_⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [vIdx_cyc, uIdx_cyc, p]
        rw [if_neg (by omega : j + 1 ≠ 0)]
        have hm3 : (a + (j + 1)) % 3 = 2 := by
          rwa [show a + (j + 1) = a + 1 + j by omega]
        rcases (hvOut_diff (a + (j + 1))).1 hm3 with h2 | h3
        · rw [h2]; decide
        · rw [h3]; decide
    have hB_bounds : F_pat.card ≤ B ∧ B ≤ F_pat.card + 1 := by
      by_cases h0S2 : (⟨0, by omega⟩ : Fin r) ∈ S₂
      · have hc : (S₂.erase ⟨0, by omega⟩).card = B - 1 := Finset.card_erase_of_mem h0S2
        have hpos : 1 ≤ B := Finset.card_pos.mpr ⟨_, h0S2⟩
        omega
      · have hc : S₂.erase ⟨0, by omega⟩ = S₂ := Finset.erase_eq_of_notMem h0S2
        rw [hc] at hS2_sdiff_card
        omega
    have hpat := pat112_count_bounds (a + 1) (r - 1)
    change 3 * F_pat.card ≤ (r - 1) + 2 ∧ (5 ≤ r - 1 → 1 ≤ F_pat.card) ∧
      (6 ≤ r - 1 → 2 ≤ F_pat.card) at hpat
    have hAB_cond : (A = 5 ∧ B = 1) ∨ (6 ≤ A + B ∧ 2 ≤ B ∧ 2 * B ≤ A + 4) := by
      by_cases hr6 : r = 6
      · have h1 : 1 ≤ F_pat.card := hpat.2.1 (by omega)
        by_cases hB1 : B = 1
        · exact Or.inl ⟨by omega, hB1⟩
        · exact Or.inr ⟨by omega, by omega, by omega⟩
      · have h2 : 2 ≤ F_pat.card := hpat.2.2 (by omega)
        exact Or.inr ⟨by omega, by omega, by omega⟩
    obtain ⟨k, ca, cb, hk4, hca, hcb, hpow_eq⟩ := exists_pow2_of_AB A B hAB_cond
    refine ⟨k, by omega, ?_⟩
    have hlift := lift_pentagon_cycle (by omega) C_cyc hC_disj uIdx_cyc vIdx_cyc huv_cyc
      hstep_cyc hclose_cyc ca cb hca hcb
    dsimp only at hlift
    rwa [hpow_eq] at hlift

end PentagonQuotientAndPortWalk

/- ### Section 3: Non-Bipartite Girth-6 Zero-Chord Collar, Wedge Unicity, and 24 <= |V| -/

section HexagonCollarAndNoChord

private lemma fin6_cycle_step (i : Fin 6) : (cycleGraph 6).Adj i (i + 1) := by
  fin_cases i <;> decide

private lemma fin6_5_add_1 (i : Fin 6) : (i + 5) + 1 = i := by
  fin_cases i <;> decide

private lemma mk_copy6 {V : Type*} {G : SimpleGraph V}
    (f : Fin 6 → V) (hinj : Function.Injective f)
    (hstep : ∀ i : Fin 6, G.Adj (f i) (f (i + 1))) :
    ∃ c : (cycleGraph 6).Copy G, ∀ i : Fin 6, c i = f i := by
  have hadj_cases : ∀ i j : Fin 6, (cycleGraph 6).Adj i j → j = i + 1 ∨ i = j + 1 := by
    decide
  refine ⟨⟨⟨f, ?_⟩, hinj⟩, fun _ => rfl⟩
  intro i j hij
  rcases hadj_cases i j hij with rfl | rfl
  · exact hstep i
  · exact (hstep j).symm

private lemma shift_copy6 {V : Type*} {G : SimpleGraph V}
    (c : (cycleGraph 6).Copy G) (k : Fin 6) :
    ∃ c' : (cycleGraph 6).Copy G, ∀ i : Fin 6, c' i = c (i + k) := by
  refine ⟨⟨⟨fun i => c (i + k), ?_⟩, fun a b h => add_right_cancel (c.injective h)⟩, fun _ => rfl⟩
  intro i j hij
  have hadj : (cycleGraph 6).Adj (i + k) (j + k) := by
    revert i j k hij
    decide
  exact c.toHom.map_rel' hadj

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

/-- Raw 6-spoke collar around any 6-cycle copy in a cubic `{C3, C4, C5, C8}`-free graph. -/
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
    · -- j = i + 3 gives a 5-cycle [c i, c (i + 1), c (i + 2), c (i + 3), wf i]
      have h12 : (i + 1) + 1 = i + 2 := by fin_cases i <;> decide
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
  have hw_apply : ∀ i : Fin 6, w i = wf i := fun _ => rfl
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

private lemma hex_neighbor_cases_nonbip {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw : ∀ i j, c i ≠ w j)
    (hw_adj : ∀ i, G.Adj (c i) (w i))
    (i : Fin 6) {z : V} (hz : G.Adj (c i) z) :
    z = c (i + 1) ∨ z = c (i + 5) ∨ z = w i := by
  have hc1 : G.Adj (c i) (c (i + 1)) := c.toHom.map_rel' (fin6_cycle_step i)
  have hc5 : G.Adj (c i) (c (i + 5)) := by
    have h := (c.toHom.map_rel' (fin6_cycle_step (i + 5))).symm
    change G.Adj (c ((i + 5) + 1)) (c (i + 5)) at h
    rwa [fin6_5_add_1 i] at h
  have hne15 : c (i + 1) ≠ c (i + 5) := fun h => by
    have : i + 1 = i + 5 := c.injective h
    exact absurd (add_left_cancel this) (by decide)
  exact deg3_mem_three hdeg hc1 hc5 (hw_adj i) hne15 (hcw _ _) (hcw _ _) hz

private lemma unique_hex_on_base_wedge_nonbip {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw : ∀ i j, c i ≠ w j)
    (hw_adj : ∀ i, G.Adj (c i) (w i))
    (hw_int : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3)
    (hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)
    (hnw14 : ¬ G.Adj (w 1) (w 4))
    (hnw25 : ¬ G.Adj (w 2) (w 5))
    (c' : (cycleGraph 6).Copy G)
    (h5 : c' 5 = c 5) (h0 : c' 0 = c 0) (h1 : c' 1 = c 1) :
    c' = c := by
  have hc'_step : ∀ k : Fin 6, G.Adj (c' k) (c' (k + 1)) :=
    fun k => c'.toHom.map_rel' (fin6_cycle_step k)
  have hadj12 : G.Adj (c 1) (c' 2) := by rw [← h1]; exact hc'_step 1
  have hadj54 : G.Adj (c 5) (c' 4) := by rw [← h5]; exact (hc'_step 4).symm
  have hc'2_cases : c' 2 = c 2 ∨ c' 2 = w 1 := by
    rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 1 hadj12 with h | h | h
    · exact Or.inl h
    · exfalso
      have h15 : (1 : Fin 6) + 5 = 0 := by decide
      rw [h15, ← h0] at h
      exact absurd (c'.injective h) (by decide)
    · exact Or.inr h
  have hc'4_cases : c' 4 = c 4 ∨ c' 4 = w 5 := by
    rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 5 hadj54 with h | h | h
    · exfalso
      have h51 : (5 : Fin 6) + 1 = 0 := by decide
      rw [h51, ← h0] at h
      exact absurd (c'.injective h) (by decide)
    · exact Or.inl h
    · exact Or.inr h
  have hadj23 : G.Adj (c' 3) (c' 2) := (hc'_step 2).symm
  have hadj34 : G.Adj (c' 3) (c' 4) := hc'_step 3
  rcases hc'2_cases with h2 | h2 <;> rcases hc'4_cases with h4 | h4
  · have hc3_eq : c' 3 = c 3 := by
      have hne24 : c 2 ≠ c 4 := fun h => absurd (c.injective h) (by decide)
      exact unique_common_nbr hc4 hne24
        (h2 ▸ hadj23) (h4 ▸ hadj34)
        (c.toHom.map_rel' (fin6_cycle_step 2)).symm (c.toHom.map_rel' (fin6_cycle_step 3))
    ext i
    fin_cases i <;> assumption
  · exfalso
    rw [h2] at hadj23; rw [h4] at hadj34
    rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 2 hadj23.symm with hc3 | hc3 | hc3
    · rw [hc3] at hadj34
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 3 hadj34 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj34
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 1 hadj34 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj34; exact hnw25 hadj34
  · exfalso
    rw [h2] at hadj23; rw [h4] at hadj34
    rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 4 hadj34.symm with hc3 | hc3 | hc3
    · rw [hc3] at hadj23
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 5 hadj23 with hw | hw | hw
      · exact hcw _ _ hw.symm
      · exact hcw _ _ hw.symm
      · exact absurd (w.injective hw) (by decide)
    · rw [hc3] at hadj23
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 3 hadj23 with hw | hw | hw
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
        rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj i hadj23 with h | h | h
        · exact absurd h.symm (hcw _ _)
        · exact absurd h.symm (hcw _ _)
        · exact h
      have hi5 : w 5 = w i := by
        rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj i hadj34 with h | h | h
        · exact absurd h.symm (hcw _ _)
        · exact absurd h.symm (hcw _ _)
        · exact h
      exact absurd (w.injective (hi1.trans hi5.symm)) (by decide)
    · by_cases h_in_w : ∃ j : Fin 6, c' 3 = w j
      · rcases h_in_w with ⟨j, hj⟩
        rw [hj] at hadj23 hadj34
        exact absurd ((hw_int j 1 hadj23).trans (hw_int j 5 hadj34).symm) (by decide)
      · push Not at h_in_c h_in_w
        rcases hw_ext (c' 3) h_in_c h_in_w 1 5 hadj23 hadj34 with h | h <;>
          exact absurd h (by decide)

private lemma no_spoke_chord_nonbip {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (c0 : (cycleGraph 6).Copy G) (w0 : Fin 6 ↪ V)
    (hcw0 : ∀ i j, c0 i ≠ w0 j)
    (hw0_adj : ∀ i, G.Adj (c0 i) (w0 i))
    (hw0_int : ∀ i j : Fin 6, G.Adj (w0 i) (w0 j) → j = i + 3)
    (hw0_one : ∀ i j : Fin 6, G.Adj (w0 i) (w0 (i + 3)) → G.Adj (w0 j) (w0 (j + 3)) →
      j = i ∨ j = i + 3)
    (hw0_ext : ∀ u : V, (∀ i, u ≠ c0 i) → (∀ i, u ≠ w0 i) →
      ∀ i j : Fin 6, G.Adj u (w0 i) → G.Adj u (w0 j) → j = i ∨ j = i + 3)
    (i0 : Fin 6) :
    ¬ G.Adj (w0 i0) (w0 (i0 + 3)) := by
  intro hadj_i0
  have hsh3 : ∀ a b : Fin 6, a + b + 3 = a + 3 + b ∧ (a + 3 + b) = a + b + 3 ∧
      (a - b) + b = a ∧ (0 : Fin 6) + b = b ∧ (3 : Fin 6) + b = b + 3 := by decide
  obtain ⟨c, hc_apply⟩ := shift_copy6 c0 i0
  let w : Fin 6 ↪ V := ⟨fun k => w0 (k + i0), fun a b hab => add_right_cancel (w0.injective hab)⟩
  have hw_apply : ∀ k : Fin 6, w k = w0 (k + i0) := fun _ => rfl
  have hcw : ∀ i j, c i ≠ w j := by
    intro i j; rw [hc_apply, hw_apply]; exact hcw0 (i + i0) (j + i0)
  have hw_adj : ∀ i, G.Adj (c i) (w i) := by
    intro i; rw [hc_apply, hw_apply]; exact hw0_adj (i + i0)
  have hw_int : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 := by
    intro i j h
    exact add_right_cancel ((hw0_int (i + i0) (j + i0) h).trans (hsh3 i i0).1)
  have hw_one : ∀ i j : Fin 6, G.Adj (w i) (w (i + 3)) → G.Adj (w j) (w (j + 3)) →
      j = i ∨ j = i + 3 := by
    intro i j hi hj
    have hi' : G.Adj (w0 (i + i0)) (w0 (i + i0 + 3)) := by
      rwa [hw_apply, hw_apply, (hsh3 i i0).2.1] at hi
    have hj' : G.Adj (w0 (j + i0)) (w0 (j + i0 + 3)) := by
      rwa [hw_apply, hw_apply, (hsh3 j i0).2.1] at hj
    rcases hw0_one (i + i0) (j + i0) hi' hj' with h | h
    · exact Or.inl (add_right_cancel h)
    · exact Or.inr (add_right_cancel (h.trans (hsh3 i i0).1))
  have hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3 := by
    intro u huc huw i j hi hj
    have huc0 : ∀ k, u ≠ c0 k := fun k => by
      have h1 := huc (k - i0)
      rwa [hc_apply, (hsh3 k i0).2.2.1] at h1
    have huw0 : ∀ k, u ≠ w0 k := fun k => by
      have h1 := huw (k - i0)
      rwa [hw_apply, (hsh3 k i0).2.2.1] at h1
    rcases hw0_ext u huc0 huw0 (i + i0) (j + i0) hi hj with h | h
    · exact Or.inl (add_right_cancel h)
    · exact Or.inr (add_right_cancel (h.trans (hsh3 i i0).1))
  have hadj03 : G.Adj (w 0) (w 3) := by
    rw [hw_apply, hw_apply, (hsh3 0 i0).2.2.2.1, (hsh3 3 i0).2.2.2.2]
    exact hadj_i0
  have hnw14 : ¬ G.Adj (w 1) (w 4) := by
    intro h14
    rcases hw_one 0 1 hadj03 h14 with h | h <;> exact absurd h (by decide)
  have hnw25 : ¬ G.Adj (w 2) (w 5) := by
    intro h25
    rcases hw_one 0 2 hadj03 h25 with h | h <;> exact absurd h (by decide)
  have hc_step : ∀ k : Fin 6, G.Adj (c k) (c (k + 1)) :=
    fun k => c.toHom.map_rel' (fin6_cycle_step k)
  have hc_ne : ∀ i j : Fin 6, i ≠ j → c i ≠ c j := fun i j hij h => hij (c.injective h)
  have hw_ne : ∀ i j : Fin 6, i ≠ j → w i ≠ w j := fun i j hij h => hij (w.injective h)
  -- Construct 6-cycle copies c2 = ![c 0, c 1, c 2, c 3, w 3, w 0] and c3 = ![c 0, c 5, c 4, c 3, w 3, w 0]
  let f2 : Fin 6 → V := ![c 0, c 1, c 2, c 3, w 3, w 0]
  have hf2_inj : Function.Injective f2 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f2] at hab <;> try rfl
    all_goals first
      | exact absurd hab (hc_ne _ _ (by decide))
      | exact absurd hab (hw_ne _ _ (by decide))
      | exact absurd hab (hcw _ _)
      | exact absurd hab.symm (hcw _ _)
  have hf2_step : ∀ k : Fin 6, G.Adj (f2 k) (f2 (k + 1)) := by
    intro k
    fin_cases k
    · exact hc_step 0
    · exact hc_step 1
    · exact hc_step 2
    · exact hw_adj 3
    · exact hadj03.symm
    · exact (hw_adj 0).symm
  obtain ⟨c2, hc2_app⟩ := mk_copy6 f2 hf2_inj hf2_step
  let f3 : Fin 6 → V := ![c 0, c 5, c 4, c 3, w 3, w 0]
  have hf3_inj : Function.Injective f3 := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp [f3] at hab <;> try rfl
    all_goals first
      | exact absurd hab (hc_ne _ _ (by decide))
      | exact absurd hab (hw_ne _ _ (by decide))
      | exact absurd hab (hcw _ _)
      | exact absurd hab.symm (hcw _ _)
  have hf3_step : ∀ k : Fin 6, G.Adj (f3 k) (f3 (k + 1)) := by
    intro k
    fin_cases k
    · exact (hc_step 5).symm
    · exact (hc_step 4).symm
    · exact (hc_step 3).symm
    · exact hw_adj 3
    · exact hadj03.symm
    · exact (hw_adj 0).symm
  obtain ⟨c3, hc3_app⟩ := mk_copy6 f3 hf3_inj hf3_step
  -- Any 6-cycle copy c' on (w 0, c 0, c 1) must have c' 2 = c 2
  have h_uniq_c2 : ∀ c' : (cycleGraph 6).Copy G,
      c' 5 = w 0 → c' 0 = c 0 → c' 1 = c 1 → c' 2 = c 2 := by
    intro c' h5 h0 h1
    have hc'_step : ∀ k : Fin 6, G.Adj (c' k) (c' (k + 1)) :=
      fun k => c'.toHom.map_rel' (fin6_cycle_step k)
    by_contra hc'2_ne
    have hc'2_eq : c' 2 = w 1 := by
      have hadj12 : G.Adj (c 1) (c' 2) := by rw [← h1]; exact hc'_step 1
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 1 hadj12 with h | h | h
      · exact absurd h hc'2_ne
      · exfalso
        have h15 : (1 : Fin 6) + 5 = 0 := by decide
        rw [h15, ← h0] at h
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
          rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj k hadj31 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact h
        have hk3 : w 3 = w k := by
          rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj k hadj33 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact h
        exact absurd (w.injective (hk1.trans hk3.symm)) (by decide)
      · by_cases h_in_w : ∃ k : Fin 6, c' 3 = w k
        · rcases h_in_w with ⟨k, hk⟩
          rw [hk] at hadj31 hadj33
          exact absurd ((hw_int k 1 hadj31).trans (hw_int k 3 hadj33).symm) (by decide)
        · push Not at h_in_c h_in_w
          rcases hw_ext (c' 3) h_in_c h_in_w 1 3 hadj31 hadj33 with h | h <;>
            exact absurd h (by decide)
    · have hc'4_not_c : ∀ k : Fin 6, c' 4 ≠ c k := by
        intro k hk
        rw [hk] at hadj_w0_4
        rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj k hadj_w0_4.symm with h | h | h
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
          rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj k hadj31 with h | h | h
          · exact absurd h.symm (hcw _ _)
          · exact absurd h.symm (hcw _ _)
          · exact (w.injective h).symm
        subst hk1
        rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 1 hadj34 with h | h | h
        · exact hc'4_not_c 2 h
        · exact hc'4_not_c 0 h
        · exact hc'4_not_w 1 h
      have hc'3_not_w : ∀ k : Fin 6, c' 3 ≠ w k := by
        intro k hk
        rw [hk] at hadj31
        have hk4_lem : ∀ x : Fin 6, 1 = x + 3 → x = 4 := by decide
        have hk4 : k = 4 := hk4_lem k (hw_int k 1 hadj31)
        subst hk4
        exact hnw14 hadj31.symm
      apply hc8
      refine copy_eight_of_list (w 0) (c' 4) (c' 3) (w 1) (c 1) (c 2) (c 3) (w 3)
        hadj_w0_4 hadj34.symm hadj31 (hw_adj 1).symm (hc_step 1) (hc_step 2) (hw_adj 3)
        hadj03.symm ?_
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨(hc'4_not_w 0).symm, (hc'3_not_w 0).symm, hw_ne 0 1 (by decide),
          (hcw 1 0).symm, (hcw 2 0).symm, (hcw 3 0).symm, hw_ne 0 3 (by decide)⟩,
        ⟨hadj34.ne.symm, hc'4_not_w 1, hc'4_not_c 1, hc'4_not_c 2, hc'4_not_c 3, hc'4_not_w 3⟩,
        ⟨hc'3_not_w 1, hc'3_not_c 1, hc'3_not_c 2, hc'3_not_c 3, hc'3_not_w 3⟩,
        ⟨(hcw 1 1).symm, (hcw 2 1).symm, (hcw 3 1).symm, hw_ne 1 3 (by decide)⟩,
        ⟨hc_ne 1 2 (by decide), hc_ne 1 3 (by decide), hcw 1 3⟩,
        ⟨hc_ne 2 3 (by decide), hcw 2 3⟩,
        hcw 3 3⟩
  -- Every unordered neighbor pair at c 0 lies on a 6-cycle copy, hence by VT at c 1 too
  have h_rev6 : ∀ d : (cycleGraph 6).Copy G,
      ∃ d' : (cycleGraph 6).Copy G, d' 5 = d 1 ∧ d' 0 = d 0 ∧ d' 1 = d 5 := by
    intro d
    let rf : Fin 6 → V := fun i => d (-i)
    have hrf_inj : Function.Injective rf :=
      fun a b h => neg_injective (d.injective h)
    have hrf_step : ∀ k : Fin 6, G.Adj (rf k) (rf (k + 1)) := by
      intro k
      have hadj : (cycleGraph 6).Adj (-k) (-(k + 1)) := by fin_cases k <;> decide
      exact d.toHom.map_rel' hadj
    obtain ⟨d', hd'⟩ := mk_copy6 rf hrf_inj hrf_step
    exact ⟨d', hd' 5, hd' 0, hd' 1⟩
  have hwedge_c0 : ∀ a b : V, G.Adj (c 0) a → G.Adj (c 0) b → a ≠ b →
      ∃ d : (cycleGraph 6).Copy G, d 5 = a ∧ d 0 = c 0 ∧ d 1 = b := by
    intro a b ha hb hab
    rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 0 ha with rfl | rfl | rfl <;>
      rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 0 hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · obtain ⟨d', h5, h0, h1⟩ := h_rev6 c
      exact ⟨d', h5, h0, h1⟩
    · obtain ⟨d', h5, h0, h1⟩ := h_rev6 c2
      exact ⟨d', by simpa [hc2_app, f2] using h5, by simpa [hc2_app, f2] using h0,
        by simpa [hc2_app, f2] using h1⟩
    · exact ⟨c, rfl, rfl, rfl⟩
    · exact absurd rfl hab
    · obtain ⟨d', h5, h0, h1⟩ := h_rev6 c3
      exact ⟨d', by simpa [hc3_app, f3] using h5, by simpa [hc3_app, f3] using h0,
        by simpa [hc3_app, f3] using h1⟩
    · exact ⟨c2, hc2_app 5, hc2_app 0, hc2_app 1⟩
    · exact ⟨c3, hc3_app 5, hc3_app 0, hc3_app 1⟩
    · exact absurd rfl hab
  obtain ⟨g, hg⟩ := hvt (c 0) (c 1)
  have hpre_a : G.Adj (c 0) (g.symm (c 0)) := by
    have : G.Adj (g (c 0)) (c 0) := by rw [hg]; exact (hc_step 0).symm
    exact g.map_rel_iff.mp (by simpa using this)
  have hpre_b : G.Adj (c 0) (g.symm (w 1)) := by
    have : G.Adj (g (c 0)) (w 1) := by rw [hg]; exact hw_adj 1
    exact g.map_rel_iff.mp (by simpa using this)
  have hpre_ne : g.symm (c 0) ≠ g.symm (w 1) :=
    fun h => hcw 0 1 (g.symm.injective h)
  obtain ⟨d₀, hd5, hd0, hd1⟩ := hwedge_c0 _ _ hpre_a hpre_b hpre_ne
  let cstar : (cycleGraph 6).Copy G := g.toCopy.comp d₀
  have hcs5 : cstar 5 = c 0 := by change g (d₀ 5) = c 0; rw [hd5]; simp
  have hcs0 : cstar 0 = c 1 := by change g (d₀ 0) = c 1; rw [hd0, hg]
  have hcs1 : cstar 1 = w 1 := by change g (d₀ 1) = w 1; rw [hd1]; simp
  obtain ⟨cshift, hcsh⟩ := shift_copy6 cstar 5
  have hsh0 : cshift 0 = c 0 := (hcsh 0).trans hcs5
  have hsh1 : cshift 1 = c 1 := (hcsh 1).trans hcs0
  have hsh2 : cshift 2 = w 1 := (hcsh 2).trans hcs1
  have hadj_sh5 : G.Adj (c 0) (cshift 5) := by
    rw [← hsh0]; exact (cshift.toHom.map_rel' (fin6_cycle_step 5)).symm
  rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj 0 hadj_sh5 with h5 | h5 | h5
  · have h01_idx : (0 : Fin 6) + 1 = 1 := by decide
    rw [h01_idx, ← hsh1] at h5
    exact absurd (cshift.injective h5) (by decide)
  · have h05_idx : (0 : Fin 6) + 5 = 5 := by decide
    rw [h05_idx] at h5
    have heq := unique_hex_on_base_wedge_nonbip hdeg hc4 c w hcw hw_adj hw_int hw_ext
      hnw14 hnw25 cshift h5 hsh0 hsh1
    have hc2_eq : cshift 2 = c 2 :=
      congrFun (congrArg (fun x : (cycleGraph 6).Copy G => (x : Fin 6 → V)) heq) 2
    exact hcw 2 1 (hc2_eq.symm.trans hsh2)
  · exact hcw 2 1 ((h_uniq_c2 cshift h5 hsh0 hsh1).symm.trans hsh2)

/-- Complete zero-chord 6-spoke collar and wedge unicity for non-bipartite girth-6 graphs. -/
private lemma hex_collar_and_wedge_unicity {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hvt : ∀ x y, ∃ g : G ≃g G, g x = y)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G) :
    (∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3)) ∧
    (∀ c₁ c₂ : (cycleGraph 6).Copy G, c₁ 5 = c₂ 5 → c₁ 0 = c₂ 0 → c₁ 1 = c₂ 1 → c₁ = c₂) := by
  have hcollar : ∀ c : (cycleGraph 6).Copy G, ∃ w : Fin 6 ↪ V,
      (∀ i j, c i ≠ w j) ∧
      (∀ i, G.Adj (c i) (w i)) ∧
      (∀ i j : Fin 6, ¬ G.Adj (w i) (w j)) ∧
      (∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
        ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) := by
    intro c
    obtain ⟨w, hcw, hw_adj, hw_int, hw_one, hw_ext⟩ :=
      exists_spoke_collar_raw hdeg hc3 hc4 hc5 hc8 c
    have hno3 : ∀ i : Fin 6, ¬ G.Adj (w i) (w (i + 3)) :=
      no_spoke_chord_nonbip hdeg hvt hc4 hc8 c w hcw hw_adj hw_int hw_one hw_ext
    have hno_all : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j) := by
      intro i j hij
      have hj := hw_int i j hij
      subst hj
      exact hno3 i hij
    exact ⟨w, hcw, hw_adj, hno_all, hw_ext⟩
  refine ⟨hcollar, ?_⟩
  intro c₁ c₂ h5 h0 h1
  obtain ⟨w, hcw, hw_adj, hno_all, hw_ext⟩ := hcollar c₂
  have hw_int_vac : ∀ i j : Fin 6, G.Adj (w i) (w j) → j = i + 3 :=
    fun i j h => absurd h (hno_all i j)
  exact unique_hex_on_base_wedge_nonbip hdeg hc4 c₂ w hcw hw_adj hw_int_vac hw_ext
    (hno_all 1 4) (hno_all 2 5) c₁ h5 h0 h1

/-- Order bound `24 ≤ |V|` for cubic `{C4}`-free graphs admitting a zero-chord `6`-spoke collar. -/
private lemma card_ge_24_of_hex_collar {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (heven : Even (Fintype.card V))
    (hnot2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p)
    (c : (cycleGraph 6).Copy G) (w : Fin 6 ↪ V)
    (hcw : ∀ i j, c i ≠ w j)
    (hw_adj : ∀ i, G.Adj (c i) (w i))
    (hw_no : ∀ i j : Fin 6, ¬ G.Adj (w i) (w j))
    (hw_ext : ∀ u : V, (∀ i, u ≠ c i) → (∀ i, u ≠ w i) →
      ∀ i j : Fin 6, G.Adj u (w i) → G.Adj u (w j) → j = i ∨ j = i + 3) :
    24 ≤ Fintype.card V := by
  let Cset : Finset V := Finset.univ.image c
  let Wset : Finset V := Finset.univ.image w
  let U : Finset V := Finset.univ \ (Cset ∪ Wset)
  have hC_card : Cset.card = 6 := by
    have hcinj : Function.Injective (fun i : Fin 6 => c i) := fun x y h => c.injective h
    dsimp only [Cset]
    rw [Finset.card_image_of_injective Finset.univ hcinj, Finset.card_univ, Fintype.card_fin]
  have hW_card : Wset.card = 6 := by
    dsimp only [Wset]
    rw [Finset.card_image_of_injective _ w.injective, Finset.card_univ, Fintype.card_fin]
  have hCW_disj : Disjoint Cset Wset := by
    rw [Finset.disjoint_left]
    intro x hxC hxW
    rcases Finset.mem_image.mp hxC with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxW with ⟨j, _, hj⟩
    exact hcw i j hj.symm
  have hCW_card : (Cset ∪ Wset).card = 12 := by
    rw [Finset.card_union_of_disjoint hCW_disj, hC_card, hW_card]
  have hCW_sub : Cset ∪ Wset ⊆ Finset.univ := Finset.subset_univ _
  have hU_card_eq : Fintype.card V = 12 + U.card := by
    have hc : U.card = Fintype.card V - (Cset ∪ Wset).card := by
      dsimp only [U]
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hCW_sub, Finset.card_univ]
    have hle : (Cset ∪ Wset).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]; exact Finset.card_le_card hCW_sub
    rw [hCW_card] at hc hle
    omega
  -- Every w i has exact neighbor set in Cset ∪ Wset equal to {c i}, hence 2 neighbors in U
  have hw_deg_U : ∀ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card = 2 := by
    intro i
    have hsplit : G.neighborFinset (w i) =
        insert (c i) (U.filter (fun u => G.Adj (w i) u)) := by
      ext z
      simp only [G.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter, U,
        Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Cset, Wset,
        Finset.mem_image]
      constructor
      · intro hadj
        by_cases hzc : z = c i
        · exact Or.inl hzc
        · refine Or.inr ⟨?_, hadj⟩
          rintro (⟨j, hj⟩ | ⟨j, hj⟩)
          · subst hj
            -- G.Adj (c j) (w i) forces w i ∈ {c (j+1), c (j+5), w j} -> j = i
            rcases hex_neighbor_cases_nonbip hdeg c w hcw hw_adj j hadj.symm with h | h | h
            · exact hcw _ _ h.symm
            · exact hcw _ _ h.symm
            · exact hzc (congrArg c (w.injective h.symm))
          · subst hj
            exact hw_no i j hadj
      · rintro (rfl | ⟨_, hadj⟩)
        · exact (hw_adj i).symm
        · exact hadj
    have hci_not : c i ∉ U.filter (fun u => G.Adj (w i) u) := by
      simp only [Finset.mem_filter, U, Finset.mem_sdiff, Finset.mem_union, Cset,
        Finset.mem_image, Finset.mem_univ, true_and]
      intro h
      exact h.1 (Or.inl ⟨i, rfl⟩)
    have hc := congrArg Finset.card hsplit
    rw [card_neighborFinset_eq_degree, hdeg (w i), Finset.card_insert_of_notMem hci_not] at hc
    omega
  -- Double count edges between Fin 6 (via w) and U
  let nw : V → Finset (Fin 6) := fun u => Finset.univ.filter (fun i : Fin 6 => G.Adj u (w i))
  have hsum_12 : ∑ u ∈ U, (nw u).card = 12 := by
    have hswap : ∑ u ∈ U, (nw u).card =
        ∑ i : Fin 6, (U.filter (fun u => G.Adj (w i) u)).card := by
      simp only [nw, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases h : G.Adj u (w i)
      · simp [h, h.symm]
      · have h' : ¬ G.Adj (w i) u := fun hwu => h hwu.symm
        simp [h, h']
    rw [hswap, Finset.sum_congr rfl (fun i _ => hw_deg_U i), Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Every u ∈ U has (nw u).card ≤ 2, and if 2 ≤ (nw u).card then u hits one of 3 antipodal pairs
  have hmem_U : ∀ u ∈ U, (∀ i, u ≠ c i) ∧ (∀ i, u ≠ w i) := by
    intro u hu
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, Cset, Wset,
      Finset.mem_image, not_or, not_exists] at hu
    exact ⟨fun i h => hu.1 i h.symm, fun i h => hu.2 i h.symm⟩
  have hnw_le2 : ∀ u ∈ U, (nw u).card ≤ 2 := by
    intro u hu
    by_cases hne : (nw u).Nonempty
    · rcases hne with ⟨i₀, hi₀⟩
      have hsub : nw u ⊆ {i₀, i₀ + 3} := by
        intro j hj
        have hadj0 : G.Adj u (w i₀) := (Finset.mem_filter.mp hi₀).2
        have hadjj : G.Adj u (w j) := (Finset.mem_filter.mp hj).2
        rcases hw_ext u (hmem_U u hu).1 (hmem_U u hu).2 i₀ j hadj0 hadjj with rfl | rfl <;> simp
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega
  let U₂ : Finset V := U.filter (fun u => 2 ≤ (nw u).card)
  -- Map each u ∈ U₂ to the antipodal class k ∈ Fin 3 such that G.Adj u (w ⟨k, _⟩) ∧ G.Adj u (w ⟨k + 3, _⟩)
  have hU2_pair : ∀ u ∈ U₂, ∃ k : Fin 3,
      G.Adj u (w ⟨k.val, by omega⟩) ∧ G.Adj u (w ⟨k.val + 3, by omega⟩) := by
    intro u hu2
    rcases Finset.mem_filter.mp hu2 with ⟨huU, h2⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (nw u).card)
    have hadja : G.Adj u (w a) := (Finset.mem_filter.mp ha).2
    have hadjb : G.Adj u (w b) := (Finset.mem_filter.mp hb).2
    have hb_eq : b = a + 3 := by
      rcases hw_ext u (hmem_U u huU).1 (hmem_U u huU).2 a b hadja hadjb with rfl | h
      · exact absurd rfl hab
      · exact h
    subst hb_eq
    have hmod3 : ∀ x : Fin 6, ∃ k : Fin 3,
        (x.val = k.val ∧ (x + 3).val = k.val + 3) ∨
        ((x + 3).val = k.val ∧ x.val = k.val + 3) := by decide
    rcases hmod3 a with ⟨k, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩⟩
    · refine ⟨k, ?_, ?_⟩
      · convert hadja using 2; ext; exact hx1.symm
      · convert hadjb using 2; ext; exact hx2.symm
    · refine ⟨k, ?_, ?_⟩
      · convert hadjb using 2; ext; exact hx1.symm
      · convert hadja using 2; ext; exact hx2.symm
  let cls : (u : V) → u ∈ U₂ → Fin 3 := fun u hu => Classical.choose (hU2_pair u hu)
  have hU2_le3 : U₂.card ≤ 3 := by
    have hinj : ∀ u₁ (h₁ : u₁ ∈ U₂) u₂ (h₂ : u₂ ∈ U₂), cls u₁ h₁ = cls u₂ h₂ → u₁ = u₂ := by
      intro u₁ h₁ u₂ h₂ hcls
      let k := cls u₁ h₁
      have hp1 : G.Adj u₁ (w ⟨k.val, by omega⟩) ∧ G.Adj u₁ (w ⟨k.val + 3, by omega⟩) :=
        Classical.choose_spec (hU2_pair u₁ h₁)
      have hp2_raw : G.Adj u₂ (w ⟨(cls u₂ h₂).val, by omega⟩) ∧
          G.Adj u₂ (w ⟨(cls u₂ h₂).val + 3, by omega⟩) :=
        Classical.choose_spec (hU2_pair u₂ h₂)
      have hk_eq : (cls u₂ h₂).val = k.val := congrArg Fin.val hcls.symm
      have hfin1 : (⟨(cls u₂ h₂).val, by omega⟩ : Fin 6) = ⟨k.val, by omega⟩ :=
        Fin.ext hk_eq
      have hfin2 : (⟨(cls u₂ h₂).val + 3, by omega⟩ : Fin 6) = ⟨k.val + 3, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hp2 : G.Adj u₂ (w ⟨k.val, by omega⟩) ∧ G.Adj u₂ (w ⟨k.val + 3, by omega⟩) :=
        ⟨hfin1 ▸ hp2_raw.1, hfin2 ▸ hp2_raw.2⟩
      have hne_w : w ⟨k.val, by omega⟩ ≠ w ⟨k.val + 3, by omega⟩ := by
        intro h
        have hv := congrArg Fin.val (w.injective h)
        dsimp at hv
        omega
      exact unique_common_nbr hc4 hne_w hp1.1 hp1.2 hp2.1 hp2.2
    have hcard_attach : U₂.attach.card ≤ (Finset.univ : Finset (Fin 3)).card :=
      Finset.card_le_card_of_injOn (fun x => cls x.1 x.2)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ hxy => Subtype.ext (hinj x.1 x.2 y.1 y.2 hxy))
    simpa using hcard_attach
  have hsum_ub : ∑ u ∈ U, (nw u).card ≤ U.card + U₂.card := by
    have hsub : U₂ ⊆ U := Finset.filter_subset _ _
    have hsplit_sum : ∑ u ∈ U, (nw u).card =
        (∑ u ∈ U \ U₂, (nw u).card) + (∑ u ∈ U₂, (nw u).card) := by
      rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
    have h1 : ∑ u ∈ U \ U₂, (nw u).card ≤ (U \ U₂).card := by
      calc ∑ u ∈ U \ U₂, (nw u).card ≤ ∑ _u ∈ U \ U₂, 1 := by
            refine Finset.sum_le_sum fun u hu => ?_
            rcases Finset.mem_sdiff.mp hu with ⟨huU, hunot2⟩
            have : ¬ 2 ≤ (nw u).card := fun h => hunot2 (Finset.mem_filter.mpr ⟨huU, h⟩)
            omega
        _ = (U \ U₂).card := by simp
    have h2 : ∑ u ∈ U₂, (nw u).card ≤ 2 * U₂.card := by
      calc ∑ u ∈ U₂, (nw u).card ≤ ∑ _u ∈ U₂, 2 :=
            Finset.sum_le_sum (fun u hu => hnw_le2 u (hsub hu))
        _ = 2 * U₂.card := by simp [Nat.mul_comm]
    have hcs : (U \ U₂).card = U.card - U₂.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    have hU2_le_U : U₂.card ≤ U.card := Finset.card_le_card hsub
    omega
  have hU_ge9 : 9 ≤ U.card := by omega
  have hV_ge21 : 21 ≤ Fintype.card V := by omega
  have hV_ne22 : Fintype.card V ≠ 22 := hnot2p 11 (by decide)
  rcases heven with ⟨m, hm⟩
  omega

end HexagonCollarAndNoChord

/- ### Section 4: Non-Backtracking Moore Bounds for Girth >= 7 and Girth >= 9, and Main Proof -/

section HighGirthMooreBounds

/-- Every periodic locally non-backtracking walk of period `L ≥ 3` contains a simple cycle
of length `d` with `3 ≤ d ≤ L`. -/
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

/-- An open non-backtracking walk `F : ℕ → V` on `[0, a]` with a repeated vertex `F k = F a`
(`k < a`) yields a simple cycle of length `d` with `3 ≤ d ≤ a - k`. -/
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

/-- Cubic Moore ball lower bound: if `G` is cubic and has no `L`-cycle for `3 ≤ L ≤ 2 * D`,
the non-backtracking walks of length `≤ D` from `r₀` map injectively to `V`. -/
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
  -- Step 1: Exact cardinality of P d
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
  -- Step 2: Endpoint map on (Finset.range (D + 1)).sigma P is injective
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
    -- Lift f and g to plain ℕ → V functions F and Gf to eliminate all dependent Fin indices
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
    -- Largest common prefix k ≤ min a b of F and Gf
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
      · -- Both k < a and k < b: splice F[k..a] and reverse Gf[k+1..b]
        have hka_lt : k < a := by omega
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
          intro t
          dsimp only [w]
          rw [Nat.add_mod_right]
        have hw_mod : ∀ t : ℕ, w t = w (t % L) := by
          intro t
          dsimp only [w]
          rw [Nat.mod_mod]
        have hw_val : ∀ r : ℕ, r < L →
            w r = (if r < p₁ then F (k + r) else Gf (b - (r - p₁))) := by
          intro r hrL
          dsimp only [w]
          rw [Nat.mod_eq_of_lt hrL]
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
  -- Step 3: Conclude sum ≤ Fintype.card V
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

private lemma card_ge_24_of_girth7 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h18 : 18 ≤ Fintype.card V)
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (heven : Even (Fintype.card V))
    (hnot2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    24 ≤ Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r₀⟩ := hne
  have hc3_copy : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨c⟩
    have e01 : G.Adj (c 0) (c 1) := c.toHom.map_rel' (by decide)
    have e12 : G.Adj (c 1) (c 2) := c.toHom.map_rel' (by decide)
    have e20 : G.Adj (c 2) (c 0) := c.toHom.map_rel' (by decide)
    exact hc3 (c 0) (c 1) (c 2) e01 e12 e20
  have h22 : 22 ≤ Fintype.card V := by
    have hb := nbt_ball_bound r₀ hdeg 3 (by
      intro L h3 h6
      interval_cases L
      · exact hc3_copy
      · exact hc4
      · exact hc5
      · exact hc6)
    have hsum : (∑ d ∈ Finset.range (3 + 1), if d = 0 then 1 else 3 * 2 ^ (d - 1)) = 22 := by
      decide
    rw [hsum] at hb
    exact hb
  have hne22 : Fintype.card V ≠ 22 := hnot2p 11 (by decide)
  rcases heven with ⟨m, hm⟩
  omega

private lemma card_ge_48_of_girth9 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (h18 : 18 ≤ Fintype.card V)
    (hdeg : ∀ x, G.degree x = 3)
    (hc3 : ∀ a b c, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc7 : ¬ cycleGraph 7 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (heven : Even (Fintype.card V))
    (hnot2p : ∀ p : ℕ, p.Prime → Fintype.card V ≠ 2 * p) :
    48 ≤ Fintype.card V := by
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨r₀⟩ := hne
  have hc3_copy : ¬ cycleGraph 3 ⊑ G := by
    rintro ⟨c⟩
    have e01 : G.Adj (c 0) (c 1) := c.toHom.map_rel' (by decide)
    have e12 : G.Adj (c 1) (c 2) := c.toHom.map_rel' (by decide)
    have e20 : G.Adj (c 2) (c 0) := c.toHom.map_rel' (by decide)
    exact hc3 (c 0) (c 1) (c 2) e01 e12 e20
  have h46 : 46 ≤ Fintype.card V := by
    have hb := nbt_ball_bound r₀ hdeg 4 (by
      intro L h3 h8
      interval_cases L
      · exact hc3_copy
      · exact hc4
      · exact hc5
      · exact hc6
      · exact hc7
      · exact hc8)
    have hsum : (∑ d ∈ Finset.range (4 + 1), if d = 0 then 1 else 3 * 2 ^ (d - 1)) = 46 := by
      decide
    rw [hsum] at hb
    exact hb
  have hne46 : Fintype.card V ≠ 46 := hnot2p 23 (by decide)
  rcases heven with ⟨m, hm⟩
  omega

end HighGirthMooreBounds

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1.H2 := by
  intro hH1 hH2 V G _ _ hconn hnb hdeg hvt hnbip hc3 hc4 hc8 heven h18 hnotpow2 hnot2p hnoinv
  -- Step 1: Unconditional elimination of pentagons (girth 5)
  by_cases hc5 : cycleGraph 5 ⊑ G
  · exact cycle_pow2_of_pentagon hdeg hvt hc3 hc4 hc8 hc5
  -- Step 2: Stratify girth >= 6 into exact girth 6 (H1) and girth >= 7 (H2)
  · by_cases hc6 : cycleGraph 6 ⊑ G
    · obtain ⟨c₀⟩ := id hc6
      have hv_hex : ∀ v : V, ∃ c : (cycleGraph 6).Copy G, c 0 = v := by
        intro v
        obtain ⟨g, hg⟩ := hvt (c₀ 0) v
        exact ⟨g.toCopy.comp c₀, hg⟩
      obtain ⟨hcollar, hwedge_uniq⟩ :=
        hex_collar_and_wedge_unicity hdeg hvt hc3 hc4 hc5 hc8
      obtain ⟨w₀, hcw₀, hw₀_adj, hw₀_no, hw₀_ext⟩ := hcollar c₀
      have h24 : 24 ≤ Fintype.card V :=
        card_ge_24_of_hex_collar hdeg hc4 heven hnot2p c₀ w₀ hcw₀ hw₀_adj hw₀_no hw₀_ext
      exact hH1 V G hconn hnb hdeg hvt hnbip hc3 hc4 hc5 hc6 hc8
        hv_hex hcollar hwedge_uniq heven h24 hnotpow2 hnot2p hnoinv
    · have h24 : 24 ≤ Fintype.card V :=
        card_ge_24_of_girth7 h18 hdeg hc3 hc4 hc5 hc6 heven hnot2p
      have h48_of_nc7 : ¬ cycleGraph 7 ⊑ G → 48 ≤ Fintype.card V := fun hc7 =>
        card_ge_48_of_girth9 h18 hdeg hc3 hc4 hc5 hc6 hc7 hc8 heven hnot2p
      exact hH2 V G hconn hnb hdeg hvt hnbip hc3 hc4 hc5 hc6 hc8
        heven h24 h48_of_nc7 hnotpow2 hnot2p hnoinv

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H2_R1

