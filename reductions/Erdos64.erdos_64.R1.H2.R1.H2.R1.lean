import OMAReductions.R_Erdos64_erdos_64_R1_H2_R1
import Mathlib

/-!
# Critical Bridgeless Non-Cubic Graphs: Unification with C4-Free Double Counting

Step `H2` of `Erdos64.erdos_64.R1.H2.R1` isolates `3`-core-critical, bridgeless (`2`-edge-connected)
non-cubic graphs of minimum degree at least `3` in which vertices of degree above `3` form an
independent set. Earlier work noted that wheel graphs (`W_r`, `r ≥ 4`) belong to this class;
every wheel graph, however, contains `4`-cycles.

In this reduction we establish unconditionally for every graph in `R1.H2.R1.H2`:
1. **Canonicalization to `Fin n`** via `SimpleGraph.Iso.comap` along `(Fintype.equivFin V).symm`,
   converting `Set.ncard` criticality to `Finset` criticality.
2. **Connectedness (`G.Connected`)**: any proper reachable component would induce minimum degree
   at least `3`, contradicting `3`-core criticality.
3. **Cubic domination (`∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3`)**: a vertex without a cubic
   neighbor must itself be cubic (by high-degree independence) and all its neighbors have degree
   at least `4`, so `univ.erase a` would be a nonempty proper subset inducing minimum degree at
   least `3`, contradicting criticality.
4. **Exclusion of `4`-cycles and `8`-cycles**: any `C_4` (`2^2`) or `C_8` (`2^3`) closes the goal
   immediately (ruling out all wheel graphs and forcing `|(N(a) ∩ N(b))| ≤ 1` for `a ≠ b`).
5. **Bipartite double-counting between `V_3` and `V_{≥ 4}`**:
   - **Equality (`2n = 3|V_3|`, `H2`)**: every high-degree vertex has degree `4` and every cubic
     vertex has `2` degree-`4` neighbors, yielding a `4`-regular `C_4`-free subdivision graph on
     `V_{≥ 4}` whose cycles double in `G`. Restricting to a connected component and canonicalizing
     to `Fin m` gives a **connected** `4`-regular `C_4`-free graph with `13 ≤ m` (by the
     second-neighborhood Moore bound).
   - **Strict cubic excess (`2n < 3|V_3|`, `H1`)**: preserves connectedness, `2`-edge-connectivity,
     `Finset` `3`-core criticality, cubic domination, `C_4`-freeness, `C_8`-freeness, and proves
     the sharp lower bound `10 ≤ n` (ruling out `n ≤ 9` via disjoint external neighborhoods around
     a degree-`≥ 4` vertex and a `4`-vertex `δ ≥ 2` `C_4` obstruction).
-/

namespace OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1

open SimpleGraph Finset

/-- Critical `2`-edge-connected `C_4`-free `C_8`-free non-cubic graphs on `Fin n` (`n ≥ 10`)
with strict cubic excess `2n < 3|V_3|` and cubic domination. -/
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected →
    10 ≤ n →
    3 ≤ G.minDegree →
    (∃ v : Fin n, 4 ≤ G.degree v) →
    (∀ ⦃a b : Fin n⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a : Fin n, ∃ b : Fin n, G.Adj a b ∧ G.degree b = 3) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      ∃ v ∈ S, ((G.neighborFinset v) ∩ S).card < 3) →
    (∀ ⦃a b : Fin n⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    (∀ a b : Fin n, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) →
    ¬ cycleGraph 8 ⊑ G →
    2 * n < 3 * (univ.filter (fun x : Fin n => G.degree x = 3)).card →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

/-- Connected `4`-regular `C_4`-free graphs on `Fin m` (`m ≥ 13`). -/
def H2 : Prop :=
  ∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    H.Connected →
    13 ≤ m →
    (∀ u : Fin m, H.degree u = 4) →
    (∀ a b : Fin m, a ≠ b → ((H.neighborFinset a) ∩ H.neighborFinset b).card ≤ 1) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ H

section Helpers

/-- An injection `Fin m → V` preserving cyclic adjacency embeds `cycleGraph m` into `G`. -/
lemma cycleGraph_of_fin_map {V : Type*} (G : SimpleGraph V) {m : ℕ} (hm : 3 ≤ m)
    (g : Fin m → V) (hinj : Function.Injective g)
    (hadj : ∀ i : Fin m, G.Adj (g i) (g ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph m ⊑ G := by
  have : NeZero m := ⟨by omega⟩
  have hpos : 1 < m := by omega
  have hsucc : ∀ a : Fin m,
      (a + 1 : Fin m) = ⟨(a.val + 1) % m, Nat.mod_lt _ (by omega)⟩ := by
    intro a
    ext
    simp [Fin.val_add, Nat.mod_eq_of_lt hpos]
  refine ⟨⟨⟨g, ?_⟩, hinj⟩⟩
  intro i j hij
  have hstep : i - j = 1 ∨ j - i = 1 := by
    simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt hpos] using cycleGraph_adj'.mp hij
  rcases hstep with h1 | h2
  · have heq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h1
    rw [heq, hsucc]
    exact (hadj j).symm
  · have heq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h2
    rw [heq, hsucc]
    exact hadj i

/-- Common-neighbor bound `≤ 1` in any graph without `4`-cycles. -/
lemma common_le_one_of_no_c4 {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj] (hno4 : ¬ cycleGraph 4 ⊑ U)
    {a b : W} (hab : a ≠ b) :
    ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1 := by
  by_contra hgt
  have htwo : 1 < ((U.neighborFinset a) ∩ U.neighborFinset b).card := by omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp htwo
  obtain ⟨hax, hbx⟩ := Finset.mem_inter.mp hx
  obtain ⟨hay, hby⟩ := Finset.mem_inter.mp hy
  rw [U.mem_neighborFinset] at hax hbx hay hby
  let g : Fin 4 → W := ![a, x, b, y]
  have hinj : Function.Injective g := by
    intro i j hij
    have hax_ne : a ≠ x := hax.ne
    have hbx_ne : b ≠ x := hbx.ne
    have hay_ne : a ≠ y := hay.ne
    have hby_ne : b ≠ y := hby.ne
    fin_cases i <;> fin_cases j <;> simp_all [g]
  have hc4 : cycleGraph 4 ⊑ U := by
    apply cycleGraph_of_fin_map U (by decide) g hinj
    intro i
    fin_cases i
    · exact hax
    · exact hbx.symm
    · exact hby
    · exact hay.symm
  exact hno4 hc4

/-- Second-neighborhood Moore bound `13 ≤ |W|` for `4`-regular `C_4`-free graphs. -/
lemma moore_bound_four_reg_c4_free {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj] (x : W)
    (hreg : ∀ u, U.degree u = 4)
    (hc4 : ∀ a b, a ≠ b → ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1) :
    13 ≤ Fintype.card W := by
  let N1 : Finset W := U.neighborFinset x
  have hN1_card : N1.card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
  have hx_not_N1 : x ∉ N1 := U.notMem_neighborFinset_self x
  let B : Finset W := insert x N1
  have hB_card : B.card = 5 := by
    rw [Finset.card_insert_of_notMem hx_not_N1, hN1_card]
  let R : Finset W := univ \ B
  have hcard_split : Fintype.card W = 5 + R.card := by
    have hsub : B ⊆ univ := Finset.subset_univ B
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    change R.card + B.card = (univ : Finset W).card at hsd
    rw [Finset.card_univ, hB_card] at hsd
    omega
  let ext : W → Finset W := fun y => U.neighborFinset y \ B
  have hext_sub : N1.biUnion ext ⊆ R := by
    intro z hz
    obtain ⟨y, _, hzy⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hzy).2⟩
  have hdisj : (N1 : Set W).PairwiseDisjoint ext := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    change Disjoint (ext y₁) (ext y₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hzy₁ : U.Adj y₁ z := (U.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz₁).1
    have hzy₂ : U.Adj y₂ z := (U.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz₂).1
    have hzB : z ∉ B := (Finset.mem_sdiff.mp hz₁).2
    have hxz : x ≠ z := fun h => hzB (h ▸ Finset.mem_insert_self x N1)
    have hmem₁ : y₁ ∈ U.neighborFinset x ∩ U.neighborFinset z :=
      Finset.mem_inter.mpr ⟨hy₁, (U.mem_neighborFinset _ _).mpr hzy₁.symm⟩
    have hmem₂ : y₂ ∈ U.neighborFinset x ∩ U.neighborFinset z :=
      Finset.mem_inter.mpr ⟨hy₂, (U.mem_neighborFinset _ _).mpr hzy₂.symm⟩
    exact hy₁₂ (Finset.card_le_one_iff.mp (hc4 x z hxz) hmem₁ hmem₂)
  have hge2 : ∀ y ∈ N1, 2 ≤ (ext y).card := by
    intro y hy
    have hxy : U.Adj x y := (U.mem_neighborFinset x y).mp hy
    have hx_ny : x ∈ U.neighborFinset y := (U.mem_neighborFinset y x).mpr hxy.symm
    have hinter_B : U.neighborFinset y ∩ B = insert x (N1 ∩ U.neighborFinset y) := by
      ext z
      simp only [B, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzy, rfl | hzN1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzN1, hzy⟩
      · rintro (rfl | ⟨hzN1, hzy⟩)
        · exact ⟨hx_ny, Or.inl rfl⟩
        · exact ⟨hzy, Or.inr hzN1⟩
    have hx_not_inter : x ∉ N1 ∩ U.neighborFinset y := fun h =>
      hx_not_N1 (Finset.mem_inter.mp h).1
    have hsdiff := Finset.card_sdiff_add_card_inter (U.neighborFinset y) B
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg y, hinter_B,
      Finset.card_insert_of_notMem hx_not_inter] at hsdiff
    have hsdiff' : (ext y).card + ((N1 ∩ U.neighborFinset y).card + 1) = 4 := hsdiff
    have hle1 : (N1 ∩ U.neighborFinset y).card ≤ 1 := hc4 x y hxy.ne
    omega
  have hbiUnion_eq : (N1.biUnion ext).card = ∑ y ∈ N1, (ext y).card :=
    Finset.card_biUnion hdisj
  have hR_ge : ∑ y ∈ N1, (ext y).card ≤ R.card := by
    rw [← hbiUnion_eq]
    exact Finset.card_le_card hext_sub
  have hsum : 8 ≤ ∑ y ∈ N1, (ext y).card := by
    have := Finset.sum_le_sum hge2
    simp only [Finset.sum_const, hN1_card, smul_eq_mul] at this
    omega
  omega

/-- No `4`-element vertex set in a `C_4`-free graph can induce minimum degree at least `2`. -/
lemma no_four_set_min_deg_two_of_c4_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hc4 : ∀ a b : Fin n, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    (R : Finset (Fin n)) (hR4 : R.card = 4)
    (hdeg2 : ∀ z ∈ R, 2 ≤ ((G.neighborFinset z) ∩ R).card) : False := by
  obtain ⟨z₁, hz₁R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  obtain ⟨z₂, hz₂_mem, z₃, hz₃_mem, hz₂₃⟩ :=
    Finset.one_lt_card.mp (show 1 < ((G.neighborFinset z₁) ∩ R).card by
      have := hdeg2 z₁ hz₁R; omega)
  obtain ⟨hz₁₂_n, hz₂R⟩ := Finset.mem_inter.mp hz₂_mem
  obtain ⟨hz₁₃_n, hz₃R⟩ := Finset.mem_inter.mp hz₃_mem
  have hz₁₂ : G.Adj z₁ z₂ := (G.mem_neighborFinset _ _).mp hz₁₂_n
  have hz₁₃ : G.Adj z₁ z₃ := (G.mem_neighborFinset _ _).mp hz₁₃_n
  let T : Finset (Fin n) := {z₁, z₂, z₃}
  have hT_card : T.card = 3 := by simp [T, hz₁₂.ne, hz₁₃.ne, hz₂₃]
  have hT_sub : T ⊆ R := by
    intro w hw
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hsdiff1 : (R \ T).card = 1 := by
    have hsd := Finset.card_sdiff_add_card_eq_card hT_sub
    rw [hR4, hT_card] at hsd
    omega
  obtain ⟨z₄, hz₄_sdiff⟩ := Finset.card_eq_one.mp hsdiff1
  have hz₄_in_sdiff : z₄ ∈ R \ T := hz₄_sdiff ▸ Finset.mem_singleton_self z₄
  obtain ⟨hz₄R, hz₄_not_T⟩ := Finset.mem_sdiff.mp hz₄_in_sdiff
  have hz₄_ne₁ : z₄ ≠ z₁ := fun h => hz₄_not_T (by simp [T, h])
  have hz₄_ne₂ : z₄ ≠ z₂ := fun h => hz₄_not_T (by simp [T, h])
  have hz₄_ne₃ : z₄ ≠ z₃ := fun h => hz₄_not_T (by simp [T, h])
  have hR_eq : R = insert z₄ T := by
    apply (Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hz₄R hT_sub) ?_).symm
    rw [Finset.card_insert_of_notMem hz₄_not_T, hT_card, hR4]
  have hz₄_sub : G.neighborFinset z₄ ∩ R ⊆ T := by
    intro w hw
    obtain ⟨hw_n, hwR⟩ := Finset.mem_inter.mp hw
    rw [hR_eq, Finset.mem_insert] at hwR
    rcases hwR with hw4 | hwT
    · subst w
      exact (G.notMem_neighborFinset_self _ hw_n).elim
    · exact hwT
  by_cases h42 : G.Adj z₄ z₂
  · by_cases h43 : G.Adj z₄ z₃
    · have hm₂ : z₂ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₄ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz₁₂,
          (G.mem_neighborFinset _ _).mpr h42⟩
      have hm₃ : z₃ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₄ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz₁₃,
          (G.mem_neighborFinset _ _).mpr h43⟩
      exact hz₂₃ (Finset.card_le_one_iff.mp (hc4 z₁ z₄ hz₄_ne₁.symm) hm₂ hm₃)
    · have hz₄_sub₂ : G.neighborFinset z₄ ∩ R ⊆ {z₁, z₂} := by
        intro w hw
        have hwT := hz₄_sub hw
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT
        rcases hwT with hw1 | hw2 | hw3
        · subst w; simp
        · subst w; simp
        · subst w; exact (h43 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)).elim
      have hz₁_mem₄ : z₁ ∈ G.neighborFinset z₄ ∩ R := by
        by_contra hnot
        have hsub₁ : G.neighborFinset z₄ ∩ R ⊆ {z₂} := by
          intro w hw
          have hw2 := hz₄_sub₂ hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2 ⊢
          rcases hw2 with hw1 | hw2
          · subst w; exact (hnot hw).elim
          · exact hw2
        have hle := (hdeg2 z₄ hz₄R).trans (Finset.card_le_card hsub₁)
        simp at hle
      have h41 : G.Adj z₄ z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz₁_mem₄).1
      have hz₃_sub₂ : G.neighborFinset z₃ ∩ R ⊆ {z₁, z₂} := by
        intro w hw
        obtain ⟨hw_n, hwR⟩ := Finset.mem_inter.mp hw
        have hw_adj : G.Adj z₃ w := (G.mem_neighborFinset _ _).mp hw_n
        rw [hR_eq] at hwR
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
        rcases hwR with hw4 | hw1 | hw2 | hw3
        · subst w; exact (h43 hw_adj.symm).elim
        · exact Or.inl hw1
        · exact Or.inr hw2
        · subst w; exact (hw_adj.ne rfl).elim
      have hz₂_mem₃ : z₂ ∈ G.neighborFinset z₃ ∩ R := by
        by_contra hnot
        have hsub₁ : G.neighborFinset z₃ ∩ R ⊆ {z₁} := by
          intro w hw
          have hw2 := hz₃_sub₂ hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw2 ⊢
          rcases hw2 with hw1 | hw2
          · exact hw1
          · subst w; exact (hnot hw).elim
        have hle := (hdeg2 z₃ hz₃R).trans (Finset.card_le_card hsub₁)
        simp at hle
      have h32 : G.Adj z₃ z₂ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz₂_mem₃).1
      have hm₃ : z₃ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₂ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz₁₃,
          (G.mem_neighborFinset _ _).mpr h32.symm⟩
      have hm₄ : z₄ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₂ :=
        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h41.symm,
          (G.mem_neighborFinset _ _).mpr h42.symm⟩
      exact hz₄_ne₃.symm (Finset.card_le_one_iff.mp (hc4 z₁ z₂ hz₁₂.ne) hm₃ hm₄)
  · have hz₄_sub₂ : G.neighborFinset z₄ ∩ R ⊆ {z₁, z₃} := by
      intro w hw
      have hwT := hz₄_sub hw
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwT ⊢
      rcases hwT with hw1 | hw2 | hw3
      · exact Or.inl hw1
      · subst w; exact (h42 ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hw).1)).elim
      · exact Or.inr hw3
    have hz₁_mem₄ : z₁ ∈ G.neighborFinset z₄ ∩ R := by
      by_contra hnot
      have hsub₁ : G.neighborFinset z₄ ∩ R ⊆ {z₃} := by
        intro w hw
        rcases Finset.mem_insert.mp (hz₄_sub₂ hw) with hw1 | hw3
        · subst w; exact (hnot hw).elim
        · exact hw3
      have hle := (hdeg2 z₄ hz₄R).trans (Finset.card_le_card hsub₁)
      simp at hle
    have hz₃_mem₄ : z₃ ∈ G.neighborFinset z₄ ∩ R := by
      by_contra hnot
      have hsub₁ : G.neighborFinset z₄ ∩ R ⊆ {z₁} := by
        intro w hw
        rcases Finset.mem_insert.mp (hz₄_sub₂ hw) with hw1 | hw3
        · exact Finset.mem_singleton.mpr hw1
        · rw [Finset.mem_singleton.mp hw3] at hw
          exact (hnot hw).elim
      have hle := (hdeg2 z₄ hz₄R).trans (Finset.card_le_card hsub₁)
      simp at hle
    have h41 : G.Adj z₄ z₁ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz₁_mem₄).1
    have h43 : G.Adj z₄ z₃ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz₃_mem₄).1
    have hz₂_sub₂ : G.neighborFinset z₂ ∩ R ⊆ {z₁, z₃} := by
      intro w hw
      obtain ⟨hw_n, hwR⟩ := Finset.mem_inter.mp hw
      have hw_adj : G.Adj z₂ w := (G.mem_neighborFinset _ _).mp hw_n
      rw [hR_eq] at hwR
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hwR ⊢
      rcases hwR with hw4 | hw1 | hw2 | hw3
      · subst w; exact (h42 hw_adj.symm).elim
      · exact Or.inl hw1
      · subst w; exact (hw_adj.ne rfl).elim
      · exact Or.inr hw3
    have hz₃_mem₂ : z₃ ∈ G.neighborFinset z₂ ∩ R := by
      by_contra hnot
      have hsub₁ : G.neighborFinset z₂ ∩ R ⊆ {z₁} := by
        intro w hw
        rcases Finset.mem_insert.mp (hz₂_sub₂ hw) with hw1 | hw3
        · exact Finset.mem_singleton.mpr hw1
        · rw [Finset.mem_singleton.mp hw3] at hw
          exact (hnot hw).elim
      have hle := (hdeg2 z₂ hz₂R).trans (Finset.card_le_card hsub₁)
      simp at hle
    have h23 : G.Adj z₂ z₃ := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hz₃_mem₂).1
    have hm₂ : z₂ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₃ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hz₁₂,
        (G.mem_neighborFinset _ _).mpr h23.symm⟩
    have hm₄ : z₄ ∈ G.neighborFinset z₁ ∩ G.neighborFinset z₃ :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h41.symm,
        (G.mem_neighborFinset _ _).mpr h43.symm⟩
    exact hz₄_ne₂.symm (Finset.card_le_one_iff.mp (hc4 z₁ z₃ hz₁₃.ne) hm₂ hm₄)

/-- Sharp lower bound `10 ≤ n` for `C_4`-free graphs with `δ(G) ≥ 3`, a vertex of degree `≥ 4`,
and high-degree vertices independent. -/
lemma ten_le_of_high_deg_c4_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (u₀ : Fin n) (hu₀ : 4 ≤ G.degree u₀)
    (hedge : ∀ ⦃a b : Fin n⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ∀ a b : Fin n, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1) :
    10 ≤ n := by
  let N1 : Finset (Fin n) := G.neighborFinset u₀
  have hN1_card : N1.card = G.degree u₀ := G.card_neighborFinset_eq_degree u₀
  have hu₀_not_N1 : u₀ ∉ N1 := G.notMem_neighborFinset_self u₀
  let B : Finset (Fin n) := insert u₀ N1
  have hB_card : B.card = 1 + G.degree u₀ := by
    rw [Finset.card_insert_of_notMem hu₀_not_N1, hN1_card]
    omega
  let R : Finset (Fin n) := univ \ B
  have hcard_split : n = 1 + G.degree u₀ + R.card := by
    have hsub : B ⊆ univ := Finset.subset_univ B
    have hsd := Finset.card_sdiff_add_card_eq_card hsub
    change R.card + B.card = (univ : Finset (Fin n)).card at hsd
    rw [Finset.card_univ, Fintype.card_fin, hB_card] at hsd
    omega
  let ext : Fin n → Finset (Fin n) := fun y => G.neighborFinset y \ B
  have hext_sub : N1.biUnion ext ⊆ R := by
    intro z hz
    obtain ⟨y, _, hzy⟩ := Finset.mem_biUnion.mp hz
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, (Finset.mem_sdiff.mp hzy).2⟩
  have hdisj : (N1 : Set (Fin n)).PairwiseDisjoint ext := by
    intro y₁ hy₁ y₂ hy₂ hy₁₂
    change Disjoint (ext y₁) (ext y₂)
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    have hzy₁ : G.Adj y₁ z := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz₁).1
    have hzy₂ : G.Adj y₂ z := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hz₂).1
    have hzB : z ∉ B := (Finset.mem_sdiff.mp hz₁).2
    have hu₀z : u₀ ≠ z := fun h => hzB (h ▸ Finset.mem_insert_self u₀ N1)
    have hmem₁ : y₁ ∈ G.neighborFinset u₀ ∩ G.neighborFinset z :=
      Finset.mem_inter.mpr ⟨hy₁, (G.mem_neighborFinset _ _).mpr hzy₁.symm⟩
    have hmem₂ : y₂ ∈ G.neighborFinset u₀ ∩ G.neighborFinset z :=
      Finset.mem_inter.mpr ⟨hy₂, (G.mem_neighborFinset _ _).mpr hzy₂.symm⟩
    exact hy₁₂ (Finset.card_le_one_iff.mp (hc4 u₀ z hu₀z) hmem₁ hmem₂)
  have hge1 : ∀ y ∈ N1, 1 ≤ (ext y).card := by
    intro y hy
    have hxy : G.Adj u₀ y := (G.mem_neighborFinset u₀ y).mp hy
    have hy3 : G.degree y = 3 := (hedge hxy).resolve_left (by omega)
    have hu₀_ny : u₀ ∈ G.neighborFinset y := (G.mem_neighborFinset y u₀).mpr hxy.symm
    have hinter_B : G.neighborFinset y ∩ B = insert u₀ (N1 ∩ G.neighborFinset y) := by
      ext z
      simp only [B, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzy, rfl | hzN1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzN1, hzy⟩
      · rintro (rfl | ⟨hzN1, hzy⟩)
        · exact ⟨hu₀_ny, Or.inl rfl⟩
        · exact ⟨hzy, Or.inr hzN1⟩
    have hu₀_not_inter : u₀ ∉ N1 ∩ G.neighborFinset y := fun h =>
      hu₀_not_N1 (Finset.mem_inter.mp h).1
    have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset y) B
    rw [G.card_neighborFinset_eq_degree, hy3, hinter_B,
      Finset.card_insert_of_notMem hu₀_not_inter] at hsdiff
    have hsdiff' : (ext y).card + ((N1 ∩ G.neighborFinset y).card + 1) = 3 := hsdiff
    have hle1 : (N1 ∩ G.neighborFinset y).card ≤ 1 := hc4 u₀ y hxy.ne
    omega
  have hbiUnion_eq : (N1.biUnion ext).card = ∑ y ∈ N1, (ext y).card :=
    Finset.card_biUnion hdisj
  have hR_ge : G.degree u₀ ≤ R.card := by
    have hsum : G.degree u₀ ≤ ∑ y ∈ N1, (ext y).card := by
      have hle := Finset.sum_le_sum hge1
      simp only [Finset.sum_const, hN1_card, smul_eq_mul] at hle
      omega
    exact hsum.trans (hbiUnion_eq ▸ Finset.card_le_card hext_sub)
  by_cases hd5 : 5 ≤ G.degree u₀
  · omega
  have hd4 : G.degree u₀ = 4 := by omega
  by_cases hR5 : 5 ≤ R.card
  · omega
  have hR4 : R.card = 4 := by omega
  -- Then `N1.biUnion ext = R`, so every `z ∈ R` has at most one neighbor in `B`.
  have hsum_ge4 : 4 ≤ (N1.biUnion ext).card := by
    rw [hbiUnion_eq]
    have hle := Finset.sum_le_sum hge1
    simp only [Finset.sum_const, hN1_card, hd4, smul_eq_mul] at hle
    omega
  have hdeg2 : ∀ z ∈ R, 2 ≤ ((G.neighborFinset z) ∩ R).card := by
    intro z hzR
    have hz_not_B : z ∉ B := (Finset.mem_sdiff.mp hzR).2
    have hu₀_not_nz : u₀ ∉ G.neighborFinset z := fun h =>
      hz_not_B (Finset.mem_insert_of_mem ((G.mem_neighborFinset u₀ z).mpr
        ((G.mem_neighborFinset z u₀).mp h).symm))
    have hB_le1 : ((G.neighborFinset z) ∩ B).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro y₁ hy₁ y₂ hy₂
      obtain ⟨hy₁_nz, hy₁B⟩ := Finset.mem_inter.mp hy₁
      obtain ⟨hy₂_nz, hy₂B⟩ := Finset.mem_inter.mp hy₂
      have hy₁N : y₁ ∈ N1 := by
        rcases Finset.mem_insert.mp hy₁B with rfl | h
        · exact (hu₀_not_nz hy₁_nz).elim
        · exact h
      have hy₂N : y₂ ∈ N1 := by
        rcases Finset.mem_insert.mp hy₂B with rfl | h
        · exact (hu₀_not_nz hy₂_nz).elim
        · exact h
      have hz_ext₁ : z ∈ ext y₁ := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy₁_nz).symm, hz_not_B⟩
      have hz_ext₂ : z ∈ ext y₂ := Finset.mem_sdiff.mpr
        ⟨(G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hy₂_nz).symm, hz_not_B⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj hy₁N hy₂N hne) hz_ext₁ hz_ext₂
    have heq_sdiff : G.neighborFinset z \ B = G.neighborFinset z ∩ R := by
      ext w
      simp [R]
    have hsdiff := Finset.card_sdiff_add_card_inter (G.neighborFinset z) B
    rw [heq_sdiff, G.card_neighborFinset_eq_degree] at hsdiff
    have hdz : 3 ≤ G.degree z := hmin.trans (G.minDegree_le_degree z)
    omega
  exact (no_four_set_min_deg_two_of_c4_free G hc4 R hR4 hdeg2).elim

/-- Connectedness from `Finset` `3`-core criticality when `3 ≤ G.minDegree`. -/
lemma connected_of_finset_critical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hcrit : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      ∃ v ∈ S, ((G.neighborFinset v) ∩ S).card < 3) :
    G.Connected := by
  have hn_pos : 0 < n := by
    by_contra h0
    have hEmpty : IsEmpty (Fin n) := ⟨fun x => by have := x.isLt; omega⟩
    have hz := G.minDegree_of_subsingleton
    omega
  let x₀ : Fin n := ⟨0, hn_pos⟩
  let S : Finset (Fin n) := univ.filter (fun y => G.Reachable x₀ y)
  have hx₀_S : x₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ x₀, Reachable.refl x₀⟩
  have hS_univ : S = univ := by
    by_contra hne
    obtain ⟨v, hvS, hlt⟩ := hcrit S ⟨x₀, hx₀_S⟩ hne
    have hv_reach : G.Reachable x₀ v := (Finset.mem_filter.mp hvS).2
    have hinter_eq : G.neighborFinset v ∩ S = G.neighborFinset v := by
      apply Finset.inter_eq_left.mpr
      intro w hw
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ w, hv_reach.trans ((G.mem_neighborFinset v w).mp hw).reachable⟩
    rw [hinter_eq, G.card_neighborFinset_eq_degree] at hlt
    have hdv : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
    omega
  have : Nonempty (Fin n) := ⟨x₀⟩
  refine ⟨fun a b => ?_⟩
  have ha : G.Reachable x₀ a := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ a)).2
  have hb : G.Reachable x₀ b := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ b)).2
  exact ha.symm.trans hb

/-- Cubic domination from `Finset` `3`-core criticality and high-degree independence. -/
lemma cubic_dom_of_critical {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (v₀ : Fin n) (hv₀ : 4 ≤ G.degree v₀)
    (hedge : ∀ ⦃a b : Fin n⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcrit : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      ∃ v ∈ S, ((G.neighborFinset v) ∩ S).card < 3)
    (a : Fin n) :
    ∃ b : Fin n, G.Adj a b ∧ G.degree b = 3 := by
  by_contra hno
  have hno' : ∀ b : Fin n, G.Adj a b → G.degree b ≠ 3 := fun b hab hb3 => hno ⟨b, hab, hb3⟩
  have hda : 3 ≤ G.degree a := hmin.trans (G.minDegree_le_degree a)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp
    (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset a).card)
  have hab₀ : G.Adj a b₀ := (G.mem_neighborFinset a b₀).mp hb₀
  have ha3 : G.degree a = 3 := (hedge hab₀).resolve_right (hno' b₀ hab₀)
  let S : Finset (Fin n) := univ.erase a
  have hv₀_ne_a : v₀ ≠ a := fun h => by rw [h] at hv₀; omega
  have hS_ne : S.Nonempty := ⟨v₀, Finset.mem_erase.mpr ⟨hv₀_ne_a, Finset.mem_univ v₀⟩⟩
  have hS_proper : S ≠ univ := by
    intro h
    have haS : a ∈ S := h.symm ▸ Finset.mem_univ a
    exact Finset.notMem_erase a univ haS
  obtain ⟨v, hvS, hlt⟩ := hcrit S hS_ne hS_proper
  have hinter_eq : G.neighborFinset v ∩ S = (G.neighborFinset v).erase a := by
    ext w
    simp [S, and_comm]
  rw [hinter_eq] at hlt
  have hdv : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
  by_cases hva : G.Adj v a
  · have hv_ne3 : G.degree v ≠ 3 := hno' v hva.symm
    have ha_mem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr hva
    rw [Finset.card_erase_of_mem ha_mem, G.card_neighborFinset_eq_degree] at hlt
    omega
  · have ha_not_mem : a ∉ G.neighborFinset v := fun h => hva ((G.mem_neighborFinset v a).mp h)
    rw [Finset.erase_eq_of_notMem ha_not_mem, G.card_neighborFinset_eq_degree] at hlt
    omega

/-- Subdivision cycle doubling: if edges of `H` are realized by internally disjoint `2`-paths in
`G`, any `m`-cycle (`m ≥ 3`) in `H` yields a `2m`-cycle in `G`. -/
lemma lift_double_fin {X Y : Type*} (G : SimpleGraph X) (H : SimpleGraph Y)
    (emb : Y → X) (emb_inj : Function.Injective emb) (mid : Y → Y → X)
    (hmid : ∀ v w, H.Adj v w → G.Adj (emb v) (mid v w) ∧ G.Adj (mid v w) (emb w))
    (hne : ∀ v w z, H.Adj v w → mid v w ≠ emb z)
    (hsame : ∀ v w v' w', H.Adj v w → H.Adj v' w' → mid v w = mid v' w' →
      v' = v ∨ v' = w)
    {m : ℕ} (hm : 3 ≤ m) (hcyc : cycleGraph m ⊑ H) : cycleGraph (2 * m) ⊑ G := by
  obtain ⟨f⟩ := hcyc
  let next : Fin m → Fin m := fun i => ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩
  have hf_adj : ∀ i : Fin m, H.Adj (f i) (f (next i)) := by
    intro i
    have : NeZero m := ⟨by omega⟩
    have hpos : 1 < m := by omega
    have hsucc : (i + 1 : Fin m) = next i := by
      ext
      simp [next, Fin.val_add, Nat.mod_eq_of_lt hpos]
    apply f.toHom.map_adj
    rw [← hsucc]
    exact cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt hpos]))
  let g : Fin (2 * m) → X := fun t =>
    let i : Fin m := ⟨t.val / 2, by omega⟩
    if t.val % 2 = 0 then emb (f i) else mid (f i) (f (next i))
  have hg_inj : Function.Injective g := by
    intro a b hab
    let ia : Fin m := ⟨a.val / 2, by omega⟩
    let ib : Fin m := ⟨b.val / 2, by omega⟩
    by_cases ha0 : a.val % 2 = 0 <;> by_cases hb0 : b.val % 2 = 0
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      have hia : ia = ib := f.injective (emb_inj hab)
      have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hia
      ext; omega
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      exact (hne _ _ _ (hf_adj ib) hab.symm).elim
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      exact (hne _ _ _ (hf_adj ia) hab).elim
    · simp only [g, ha0, hb0, ↓reduceIte] at hab
      rcases hsame _ _ _ _ (hf_adj ia) (hf_adj ib) hab with h1 | h1
      · have hdiv : b.val / 2 = a.val / 2 := congrArg Fin.val (f.injective h1)
        ext; omega
      · rcases hsame _ _ _ _ (hf_adj ib) (hf_adj ia) hab.symm with h2 | h2
        · have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val (f.injective h2)
          ext; omega
        · have heq1 : ib = next ia := f.injective h1
          have heq2 : ia = next ib := f.injective h2
          have hv1 : b.val / 2 = (a.val / 2 + 1) % m := congrArg Fin.val heq1
          have hv2 : a.val / 2 = (b.val / 2 + 1) % m := congrArg Fin.val heq2
          have ha_lt : a.val / 2 < m := by omega
          have hb_lt : b.val / 2 < m := by omega
          by_cases ha_end : a.val / 2 + 1 < m <;> by_cases hb_end : b.val / 2 + 1 < m
          · rw [Nat.mod_eq_of_lt ha_end] at hv1
            rw [Nat.mod_eq_of_lt hb_end] at hv2
            omega
          · rw [Nat.mod_eq_of_lt ha_end] at hv1
            have hb_m : b.val / 2 + 1 = m := by omega
            rw [hb_m, Nat.mod_self] at hv2
            omega
          · have ha_m : a.val / 2 + 1 = m := by omega
            rw [ha_m, Nat.mod_self] at hv1
            rw [Nat.mod_eq_of_lt hb_end] at hv2
            omega
          · omega
  apply cycleGraph_of_fin_map G (by omega) g hg_inj
  intro t
  let t' : Fin (2 * m) := ⟨(t.val + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩
  change G.Adj (g t) (g t')
  by_cases ht0 : t.val % 2 = 0
  · have ht_lt : t.val + 1 < 2 * m := by omega
    have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht_lt
    have ht'0 : ¬ t'.val % 2 = 0 := by omega
    have hdiv : t'.val / 2 = t.val / 2 := by omega
    simp only [g, ht0, ht'0, ↓reduceIte]
    have hidx : (⟨t'.val / 2, by omega⟩ : Fin m) = ⟨t.val / 2, by omega⟩ := Fin.ext hdiv
    rw [hidx]
    exact (hmid _ _ (hf_adj _)).1
  · by_cases ht_end : t.val + 1 = 2 * m
    · have ht'_val : t'.val = 0 := by simp [t', ht_end]
      have ht'0 : t'.val % 2 = 0 := by omega
      have hdiv_end : t.val / 2 + 1 = m := by omega
      simp only [g, ht0, ht'0, ↓reduceIte]
      have hidx : (⟨t'.val / 2, by omega⟩ : Fin m) = next ⟨t.val / 2, by omega⟩ := by
        ext
        simp [next, ht'_val, hdiv_end]
      rw [hidx]
      exact (hmid _ _ (hf_adj _)).2
    · have ht_lt : t.val + 1 < 2 * m := by omega
      have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht_lt
      have ht'0 : t'.val % 2 = 0 := by omega
      have hdiv : t'.val / 2 = t.val / 2 + 1 := by omega
      have hi_lt : t.val / 2 + 1 < m := by omega
      simp only [g, ht0, ht'0, ↓reduceIte]
      have hidx : (⟨t'.val / 2, by omega⟩ : Fin m) = next ⟨t.val / 2, by omega⟩ := by
        ext
        simp [next, hdiv, Nat.mod_eq_of_lt hi_lt]
      rw [hidx]
      exact (hmid _ _ (hf_adj _)).2

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R1_H2_R1.H2 := by
  intro hH1 hH2 V G _ _ hmin hbig hedge hsets hnobridge
  obtain ⟨v_big, hv_big⟩ := hbig
  -- Step 1: Canonicalize `(V, G)` to `(Fin n, G₀)` via `e : V ≃ Fin n`.
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  have : Nonempty (Fin n) := ⟨e v_big⟩
  let G₀ : SimpleGraph (Fin n) := G.comap e.symm
  let : DecidableRel G₀.Adj := Classical.decRel G₀.Adj
  let φ : G₀ ≃g G := SimpleGraph.Iso.comap e.symm G
  have hdeg₀ : ∀ x : Fin n, G₀.degree x = G.degree (e.symm x) := fun x => (φ.degree_eq x).symm
  have hmin₀ : 3 ≤ G₀.minDegree := by
    apply G₀.le_minDegree_of_forall_le_degree
    intro x
    rw [hdeg₀ x]
    exact hmin.trans (G.minDegree_le_degree _)
  have hbig₀ : ∃ v : Fin n, 4 ≤ G₀.degree v := by
    refine ⟨e v_big, ?_⟩
    rw [hdeg₀ (e v_big), e.symm_apply_apply]
    omega
  have hedge₀ : ∀ ⦃a b : Fin n⦄, G₀.Adj a b → G₀.degree a = 3 ∨ G₀.degree b = 3 := by
    intro a b hab
    rw [hdeg₀ a, hdeg₀ b]
    exact hedge hab
  have hcrit₀ : ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ →
      ∃ v ∈ S, ((G₀.neighborFinset v) ∩ S).card < 3 := by
    intro S hSne hSuniv
    let S' : Set V := e.symm '' (S : Set (Fin n))
    obtain ⟨s₀, hs₀⟩ := hSne
    have hS'_ne : S'.Nonempty := ⟨e.symm s₀, ⟨s₀, hs₀, rfl⟩⟩
    have hS'_proper : S' ≠ Set.univ := by
      intro hall
      apply hSuniv
      ext x
      simp only [Finset.mem_univ, iff_true]
      have hx_mem : e.symm x ∈ S' := hall ▸ Set.mem_univ _
      obtain ⟨y, hyS, hy_eq⟩ := hx_mem
      rwa [← e.symm.injective hy_eq]
    obtain ⟨w, ⟨v, hvS, rfl⟩, hncard⟩ := hsets S' hS'_ne hS'_proper
    refine ⟨v, hvS, ?_⟩
    have hcard_eq : ((G₀.neighborFinset v) ∩ S).card =
        (G.neighborSet (e.symm v) ∩ S').ncard := by
      classical
      rw [← Nat.card_coe_set_eq, ← Fintype.card_coe]
      apply Fintype.card_eq_nat_card.trans
      apply Nat.card_congr
      refine
        { toFun := fun z =>
            ⟨e.symm z.1, ?_⟩
          invFun := fun z =>
            ⟨e z.1, ?_⟩
          left_inv := fun z => Subtype.ext (e.apply_symm_apply z.1)
          right_inv := fun z => Subtype.ext (e.symm_apply_apply z.1) }
      · obtain ⟨hzn, hzS⟩ := Finset.mem_inter.mp z.2
        exact ⟨(G₀.mem_neighborFinset v z.1).mp hzn, ⟨z.1, hzS, rfl⟩⟩
      · obtain ⟨hz_adj, ⟨y, hyS, hy_eq⟩⟩ := z.2
        have hey : e z.1 = y := by rw [← hy_eq, e.apply_symm_apply]
        refine Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset v (e z.1)).mpr ?_, hey ▸ hyS⟩
        change G.Adj (e.symm v) (e.symm (e z.1))
        rwa [e.symm_apply_apply]
    omega
  have hnobridge₀ : ∀ ⦃a b : Fin n⦄, G₀.Adj a b → ¬ G₀.IsBridge s(a, b) := by
    classical
    intro a b hab hbr₀
    apply hnobridge hab
    rw [isBridge_iff] at hbr₀ ⊢
    rintro ⟨p⟩
    apply hbr₀
    let ψ : G.deleteEdges {s(e.symm a, e.symm b)} →g G₀.deleteEdges {s(a, b)} :=
      { toFun := e
        map_rel' := by
          intro x y hxy
          rw [deleteEdges_adj, Set.mem_singleton_iff] at hxy ⊢
          refine ⟨?_, ?_⟩
          · change G.Adj (e.symm (e x)) (e.symm (e y))
            rw [e.symm_apply_apply, e.symm_apply_apply]
            exact hxy.1
          · intro hs
            apply hxy.2
            rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Sym2.eq_iff.mpr (Or.inl ⟨by rw [← h1, e.symm_apply_apply],
                by rw [← h2, e.symm_apply_apply]⟩)
            · exact Sym2.eq_iff.mpr (Or.inr ⟨by rw [← h1, e.symm_apply_apply],
                by rw [← h2, e.symm_apply_apply]⟩) }
    have hp' : (G₀.deleteEdges {s(a, b)}).Reachable (e (e.symm a)) (e (e.symm b)) :=
      ⟨p.map ψ⟩
    simpa only [e.apply_symm_apply] using hp'
  -- Transfer helper back from `G₀` to `G`.
  have lift_to_G :
      (∃ (k : ℕ) (v : Fin n) (c : G₀.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    rintro ⟨k, v, c, hk, hc, hlen⟩
    exact ⟨k, φ v, c.map φ.toHom, hk, hc.map φ.injective, by rw [Walk.length_map, hlen]⟩
  apply lift_to_G
  have finish_copy : ∀ k : ℕ, 2 ≤ k → cycleGraph (2 ^ k) ⊑ G₀ →
      ∃ (j : ℕ) (v : Fin n) (c : G₀.Walk v v), 2 ≤ j ∧ c.IsCycle ∧ c.length = 2 ^ j := by
    intro k hk hcopy
    have h4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    obtain ⟨v, c, hc, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2 ^ k)).mp hcopy
    exact ⟨k, v, c, hk, hc, hlen⟩
  -- Step 2: Exclude `C_4` and `C_8`, and deduce connectedness and cubic domination.
  by_cases hc4_ex : cycleGraph 4 ⊑ G₀
  · exact finish_copy 2 le_rfl hc4_ex
  by_cases hc8_ex : cycleGraph 8 ⊑ G₀
  · exact finish_copy 3 (by decide) hc8_ex
  have hc4₀ : ∀ a b : Fin n, a ≠ b → ((G₀.neighborFinset a) ∩ G₀.neighborFinset b).card ≤ 1 :=
    fun a b hab => common_le_one_of_no_c4 G₀ hc4_ex hab
  have hconn₀ : G₀.Connected := connected_of_finset_critical G₀ hmin₀ hcrit₀
  obtain ⟨u_big, hu_big⟩ := hbig₀
  have hdom₀ : ∀ a : Fin n, ∃ b : Fin n, G₀.Adj a b ∧ G₀.degree b = 3 :=
    cubic_dom_of_critical G₀ hmin₀ u_big hu_big hedge₀ hcrit₀
  -- Step 3: Bipartite double-count between `V3` and `V4`.
  let V3 : Finset (Fin n) := univ.filter (fun x : Fin n => G₀.degree x = 3)
  let V4 : Finset (Fin n) := univ.filter (fun x : Fin n => ¬ G₀.degree x = 3)
  by_cases hst : 2 * n < 3 * V3.card
  · have hn10 : 10 ≤ n := ten_le_of_high_deg_c4_free G₀ hmin₀ u_big hu_big hedge₀ hc4₀
    exact hH1 n G₀ hconn₀ hn10 hmin₀ ⟨u_big, hu_big⟩ hedge₀ hdom₀ hcrit₀ hnobridge₀ hc4₀ hc8_ex hst
  -- Step 4: Equality branch (`2 * n = 3 * V3.card`).
  have hdeg_ge : ∀ x : Fin n, 3 ≤ G₀.degree x := fun x => hmin₀.trans (G₀.minDegree_le_degree x)
  have hindep : ∀ u x : Fin n, G₀.Adj u x → G₀.degree u ≠ 3 → G₀.degree x = 3 :=
    fun u x hux hu => (hedge₀ hux).resolve_left hu
  have hcard_part : V3.card + V4.card = n := by
    have hc := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun x : Fin n => G₀.degree x = 3)
    change V3.card + V4.card = (univ : Finset (Fin n)).card at hc
    rwa [Finset.card_univ, Fintype.card_fin] at hc
  have hdeg_V4 : ∀ u ∈ V4, G₀.degree u = (V3.bipartiteAbove G₀.Adj u).card := by
    intro u hu
    rw [← G₀.card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [Finset.mem_bipartiteAbove, G₀.mem_neighborFinset, Finset.mem_filter]
    constructor
    · intro hux
      exact ⟨⟨Finset.mem_univ x, hindep u x hux (Finset.mem_filter.mp hu).2⟩, hux⟩
    · exact fun h => h.2
  have hbelow_le2 : ∀ x ∈ V3, (V4.bipartiteBelow G₀.Adj x).card ≤ 2 := by
    intro x hx
    obtain ⟨b, hxb, hb3⟩ := hdom₀ x
    have hsub : V4.bipartiteBelow G₀.Adj x ⊆ (G₀.neighborFinset x).erase b := by
      intro u hu
      rw [Finset.mem_bipartiteBelow, Finset.mem_filter] at hu
      rw [Finset.mem_erase, G₀.mem_neighborFinset]
      exact ⟨fun h => hu.1.2 (h ▸ hb3), hu.2.symm⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((G₀.mem_neighborFinset x b).mpr hxb),
      G₀.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hx).2] at hle
    omega
  have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := G₀.Adj) (s := V4) (t := V3)
  have hsumA : ∑ u ∈ V4, G₀.degree u = ∑ x ∈ V3, (V4.bipartiteBelow G₀.Adj x).card := by
    rw [← hdc]
    exact Finset.sum_congr rfl hdeg_V4
  have hup : ∑ x ∈ V3, (V4.bipartiteBelow G₀.Adj x).card ≤ 2 * V3.card := by
    calc _ ≤ ∑ _x ∈ V3, 2 := Finset.sum_le_sum hbelow_le2
      _ = 2 * V3.card := by rw [Finset.sum_const, smul_eq_mul]; ring
  have hlow : 4 * V4.card ≤ ∑ u ∈ V4, G₀.degree u := by
    calc 4 * V4.card = ∑ _u ∈ V4, 4 := by rw [Finset.sum_const, smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun u hu => by
        have := hdeg_ge u
        have := (Finset.mem_filter.mp hu).2
        omega)
  have heq4 : ∀ u ∈ V4, G₀.degree u = 4 := by
    intro u hu
    by_contra hne
    have hlt : ∑ v ∈ V4, 4 < ∑ v ∈ V4, G₀.degree v :=
      Finset.sum_lt_sum (fun v hv => by
        have := hdeg_ge v
        have := (Finset.mem_filter.mp hv).2
        omega)
        ⟨u, hu, by
          have := hdeg_ge u
          have := (Finset.mem_filter.mp hu).2
          omega⟩
    rw [Finset.sum_const, smul_eq_mul] at hlt
    omega
  have heq2 : ∀ x ∈ V3, (V4.bipartiteBelow G₀.Adj x).card = 2 := by
    intro x hx
    by_contra hne
    have hlt : ∑ y ∈ V3, (V4.bipartiteBelow G₀.Adj y).card < ∑ _y ∈ V3, 2 :=
      Finset.sum_lt_sum hbelow_le2 ⟨x, hx, by have := hbelow_le2 x hx; omega⟩
    rw [Finset.sum_const, smul_eq_mul] at hlt
    omega
  have htwo_V4 : ∀ x : Fin n, G₀.degree x = 3 →
      ∀ a b c : Fin n, G₀.degree a ≠ 3 → G₀.degree b ≠ 3 → G₀.degree c ≠ 3 →
      G₀.Adj a x → G₀.Adj b x → G₀.Adj c x → a ≠ b → c = a ∨ c = b := by
    intro x hx3 a b c ha hb hc hax hbx hcx hab
    by_contra hcon
    have hca : c ≠ a := fun h => hcon (Or.inl h)
    have hcb : c ≠ b := fun h => hcon (Or.inr h)
    have hmem : ∀ w : Fin n, G₀.degree w ≠ 3 → G₀.Adj w x → w ∈ V4.bipartiteBelow G₀.Adj x := by
      intro w hw hwx
      rw [Finset.mem_bipartiteBelow, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ w, hw⟩, hwx⟩
    have h3 : 2 < (V4.bipartiteBelow G₀.Adj x).card :=
      Finset.two_lt_card.mpr ⟨a, hmem a ha hax, b, hmem b hb hbx, c, hmem c hc hcx,
        hab, hca.symm, hcb.symm⟩
    have := heq2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx3⟩)
    omega
  -- Subdivision `4`-regular graph `H_sub` on `W4 := {u : Fin n // G₀.degree u ≠ 3}`.
  let W4 := {u : Fin n // G₀.degree u ≠ 3}
  let H_sub : SimpleGraph W4 :=
    { Adj := fun u v => u ≠ v ∧ ∃ x : Fin n, G₀.Adj u.1 x ∧ G₀.Adj x v.1
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.choose, h.2.choose_spec.2.symm, h.2.choose_spec.1.symm⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  let : DecidableRel H_sub.Adj := Classical.decRel H_sub.Adj
  let mid : W4 → W4 → Fin n := fun v w => if h : H_sub.Adj v w then h.2.choose else v.1
  have hmid : ∀ v w : W4, H_sub.Adj v w → G₀.Adj v.1 (mid v w) ∧ G₀.Adj (mid v w) w.1 := by
    intro v w h
    dsimp only [mid]
    rw [dif_pos h]
    exact h.2.choose_spec
  have hlift_sub : ∀ r : ℕ, 3 ≤ r → cycleGraph r ⊑ H_sub → cycleGraph (2 * r) ⊑ G₀ := by
    intro r hr hcyc
    refine lift_double_fin G₀ H_sub Subtype.val Subtype.val_injective mid hmid ?_ ?_ hr hcyc
    · intro v w z hvw heq
      have h3 : G₀.degree (mid v w) = 3 := hindep _ _ (hmid v w hvw).1 v.2
      exact z.2 (heq ▸ h3)
    · intro v w v' w' hvw hvw' heq
      have hx3 : G₀.degree (mid v w) = 3 := hindep _ _ (hmid v w hvw).1 v.2
      have hne_vw : v.1 ≠ w.1 := fun h => hvw.1 (Subtype.ext h)
      have hv'x : G₀.Adj v'.1 (mid v w) := heq ▸ (hmid v' w' hvw').1
      exact (htwo_V4 _ hx3 _ _ _ v.2 w.2 v'.2 (hmid v w hvw).1 (hmid v w hvw).2.symm hv'x
        hne_vw).imp Subtype.ext Subtype.ext
  have hdeg_sub : ∀ u : W4, H_sub.degree u = 4 := by
    intro u
    have hu4 : G₀.degree u.1 = 4 := heq4 u.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ u.1, u.2⟩)
    apply le_antisymm
    · rw [← H_sub.card_neighborFinset_eq_degree, ← hu4, ← G₀.card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn (fun v => mid u v)
      · intro v hv
        simp only [Finset.mem_coe, mem_neighborFinset] at hv ⊢
        exact (hmid u v hv).1
      · intro v hv v' hv' heq
        simp only [Finset.mem_coe, mem_neighborFinset] at hv hv'
        dsimp only at heq
        have hx3 : G₀.degree (mid u v) = 3 := hindep _ _ (hmid u v hv).1 u.2
        have hne_uv : u.1 ≠ v.1 := fun h => hv.1 (Subtype.ext h)
        have hv'x : G₀.Adj v'.1 (mid u v) := by rw [heq]; exact (hmid u v' hv').2.symm
        rcases htwo_V4 _ hx3 _ _ _ u.2 v.2 v'.2 (hmid u v hv).1 (hmid u v hv).2.symm hv'x
          hne_uv with h | h
        · exact (hv'.1 (Subtype.ext h).symm).elim
        · exact (Subtype.ext h).symm
    · have hexo : ∀ x : Fin n, ∃ v : W4, ¬ G₀.Adj u.1 x ∨ (v ≠ u ∧ G₀.Adj x v.1) := by
        intro x
        by_cases hux : G₀.Adj u.1 x
        · have hx3 : G₀.degree x = 3 := hindep _ _ hux u.2
          have hc := heq2 x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx3⟩)
          obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp
            (show 1 < (V4.bipartiteBelow G₀.Adj x).card by omega)
          rw [Finset.mem_bipartiteBelow, Finset.mem_filter] at hp hq
          by_cases hpu : p = u.1
          · refine ⟨⟨q, hq.1.2⟩, Or.inr ⟨fun h => hpq ?_, hq.2.symm⟩⟩
            rw [hpu]
            exact (congrArg Subtype.val h).symm
          · exact ⟨⟨p, hp.1.2⟩, Or.inr ⟨fun h => hpu (congrArg Subtype.val h), hp.2.symm⟩⟩
        · exact ⟨u, Or.inl hux⟩
      choose o ho' using hexo
      have ho : ∀ x : Fin n, G₀.Adj u.1 x → o x ≠ u ∧ G₀.Adj x (o x).1 :=
        fun x hx => (ho' x).resolve_left (fun h => h hx)
      rw [← H_sub.card_neighborFinset_eq_degree, ← hu4, ← G₀.card_neighborFinset_eq_degree]
      apply Finset.card_le_card_of_injOn o
      · intro x hx
        simp only [Finset.mem_coe, mem_neighborFinset] at hx ⊢
        exact ⟨(ho x hx).1.symm, x, hx, (ho x hx).2⟩
      · intro x hx x' hx' heq
        simp only [Finset.mem_coe, mem_neighborFinset] at hx hx'
        by_contra hxx'
        have hvu : u.1 ≠ (o x).1 := fun h => (ho x hx).1 (Subtype.ext h).symm
        have hx'o : G₀.Adj (o x).1 x' := by rw [heq]; exact (ho x' hx').2.symm
        have hm₁ : x ∈ G₀.neighborFinset u.1 ∩ G₀.neighborFinset (o x).1 :=
          Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset _ _).mpr hx,
            (G₀.mem_neighborFinset _ _).mpr (ho x hx).2.symm⟩
        have hm₂ : x' ∈ G₀.neighborFinset u.1 ∩ G₀.neighborFinset (o x).1 :=
          Finset.mem_inter.mpr ⟨(G₀.mem_neighborFinset _ _).mpr hx',
            (G₀.mem_neighborFinset _ _).mpr hx'o⟩
        exact hxx' (Finset.card_le_one_iff.mp (hc4₀ u.1 (o x).1 hvu) hm₁ hm₂)
  -- Restrict `H_sub` to the connected component `C_set` of `u_init`.
  let u_init : W4 := ⟨u_big, by omega⟩
  let C_set : Set W4 := {w | H_sub.Reachable u_init w}
  let : Fintype C_set := @Subtype.fintype W4 (fun w => H_sub.Reachable u_init w)
    (Classical.decPred _) inferInstance
  let H_comp : SimpleGraph C_set := H_sub.induce C_set
  let : DecidableRel H_comp.Adj := Classical.decRel H_comp.Adj
  have hwalk_comp : ∀ {a b : W4} (p : H_sub.Walk a b) (ha : a ∈ C_set),
      ∃ hb : b ∈ C_set, H_comp.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p
    induction p with
    | nil => exact fun ha => ⟨ha, Reachable.refl _⟩
    | @cons x y z hxy _ ih =>
      intro hx
      have hy : y ∈ C_set := hx.trans hxy.reachable
      obtain ⟨hz, hrz⟩ := ih hy
      exact ⟨hz, (SimpleGraph.induce_adj.mpr hxy).reachable.trans hrz⟩
  let c_init : C_set := ⟨u_init, Reachable.refl u_init⟩
  have : Nonempty C_set := ⟨c_init⟩
  have hconn_comp : H_comp.Connected := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨pa⟩ := a.2
    obtain ⟨pb⟩ := b.2
    obtain ⟨_, hra⟩ := hwalk_comp pa (Reachable.refl u_init)
    obtain ⟨_, hrb⟩ := hwalk_comp pb (Reachable.refl u_init)
    exact hra.symm.trans hrb
  have hdeg_comp : ∀ w : C_set, H_comp.degree w = 4 := by
    intro w
    rw [← H_comp.card_neighborFinset_eq_degree, ← hdeg_sub w.1,
      ← H_sub.card_neighborFinset_eq_degree]
    apply le_antisymm
    · apply Finset.card_le_card_of_injOn (fun z : C_set => z.1)
      · intro z hz
        simp only [Finset.mem_coe, mem_neighborFinset] at hz ⊢
        exact hz
      · intro z₁ _ z₂ _ heq
        exact Subtype.ext heq
    · apply Finset.card_le_card_of_injOn
        (fun z : W4 => if hz : H_sub.Adj w.1 z then ⟨z, w.2.trans hz.reachable⟩ else c_init)
      · intro z hz
        simp only [Finset.mem_coe, mem_neighborFinset] at hz ⊢
        rw [dif_pos hz]
        exact hz
      · intro z₁ hz₁ z₂ hz₂ heq
        simp only [Finset.mem_coe, mem_neighborFinset] at hz₁ hz₂
        dsimp only at heq
        rw [dif_pos hz₁, dif_pos hz₂] at heq
        exact congrArg Subtype.val heq
  -- Canonicalize `(C_set, H_comp)` to `(Fin m, H_fin)` keeping native `DecidableEq (Fin m)`.
  let m := Fintype.card C_set
  let eC : C_set ≃ Fin m := Fintype.equivFin C_set
  let H_fin : SimpleGraph (Fin m) := H_comp.comap eC.symm
  let : DecidableRel H_fin.Adj := Classical.decRel H_fin.Adj
  let ψC : H_fin ≃g H_comp := SimpleGraph.Iso.comap eC.symm H_comp
  let emb_fin_to_sub : H_fin ↪g H_sub :=
    (SimpleGraph.Embedding.induce C_set).comp ψC.toEmbedding
  have hconn_fin : H_fin.Connected := by
    have : Nonempty (Fin m) := ⟨eC c_init⟩
    refine ⟨fun a b => ?_⟩
    obtain ⟨p⟩ := hconn_comp (eC.symm a) (eC.symm b)
    have hr : H_fin.Reachable (ψC.symm (eC.symm a)) (ψC.symm (eC.symm b)) :=
      ⟨p.map ψC.symm.toHom⟩
    simpa [ψC, SimpleGraph.Iso.comap] using hr
  have hdeg_fin : ∀ x : Fin m, H_fin.degree x = 4 := by
    intro x
    rw [(ψC.degree_eq x).symm]
    exact hdeg_comp _
  have hno4_fin : ¬ cycleGraph 4 ⊑ H_fin := by
    rintro ⟨f4⟩
    have hc4_sub : cycleGraph 4 ⊑ H_sub :=
      ⟨{ toHom := emb_fin_to_sub.toHom.comp f4.toHom
         injective' := emb_fin_to_sub.injective.comp f4.injective }⟩
    exact hc8_ex (hlift_sub 4 (by decide) hc4_sub)
  have hc4_fin : ∀ a b : Fin m, a ≠ b → ((H_fin.neighborFinset a) ∩ H_fin.neighborFinset b).card ≤ 1 :=
    fun a b hab => common_le_one_of_no_c4 H_fin hno4_fin hab
  have hm13 : 13 ≤ m := by
    have h13 := moore_bound_four_reg_c4_free H_fin (eC c_init) hdeg_fin hc4_fin
    simpa only [Fintype.card_fin] using h13
  obtain ⟨k, hk, ⟨fk⟩⟩ := hH2 m H_fin hconn_fin hm13 hdeg_fin hc4_fin
  have hcyc_sub : cycleGraph (2 ^ k) ⊑ H_sub :=
    ⟨{ toHom := emb_fin_to_sub.toHom.comp fk.toHom
       injective' := emb_fin_to_sub.injective.comp fk.injective }⟩
  have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hcG₀ : cycleGraph (2 ^ (k + 1)) ⊑ G₀ := by
    have heq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
    rw [← heq]
    exact hlift_sub (2 ^ k) (by omega) hcyc_sub
  exact finish_copy (k + 1) (by omega) hcG₀

end OMA.R_Erdos64_erdos_64_R1_H2_R1_H2_R1
