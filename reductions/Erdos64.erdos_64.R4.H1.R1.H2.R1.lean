import OMAReductions.R_Erdos64_erdos_64_R4_H1_R1
import Mathlib

/-!
# Structural Reduction of Erdos64.erdos_64.R4.H1.R1.H2 (Non-Cubic Strict-Inequality Branch)

Sub-goal `OMA.R_Erdos64_erdos_64_R4_H1_R1.H2` asks for a power-of-two cycle `cycleGraph (2 ^ k)`
(`k >= 2`) in every connected non-vertex-transitive `{C_4, C_8}`-free graph `G` on `|V| >= 10`
vertices with minimum degree `>= 3`, at least one high-degree vertex (`degree > 3`), independent
high-degree set `H`, a cubic neighbor at every vertex, strict cubic majority `2 * |V| < 3 * |T|`,
and `2 * G.degree v + 1 <= |V|` for every `v` with `3 < G.degree v`.

This reduction establishes five structural theorems in Lean 4 and splits the branch into two
disjoint sub-goals (`H1` for triangle-containing graphs, `H2` for triangle-free graphs):

1. **Exact High-Degree Bowtie / Distance-2 Expansion Formula (`H1` and `H2`)**:
   For every vertex `v` with `3 < G.degree v`, all neighbors of `v` are cubic (`degree = 3`),
   and `C_4`-freeness restricts `G[N(v)]` to a matching (`triNbrs v` has even cardinality).
   Counting the pairwise disjoint external neighbor sets `N(u) \ B_1(v)` (`u ∈ N(v)`) proves
   `3 * G.degree v + 1 <= |V| + (triNbrs v).card`. In particular:
   - Every odd-degree vertex `v` with `3 < G.degree v` satisfies `2 * G.degree v + 2 <= |V|`;
   - Whenever `G` is triangle-free, every high-degree vertex `v` satisfies
     `3 * G.degree v + 1 <= |V|` (hence `13 <= |V|`).
2. **Cubic Stratification & High-Degree Sparsity Bounds (`H1` and `H2`)**:
   Strict cubic majority implies `3 * |H| < |V|`. Moreover, cubic vertices `T_2` having two
   neighbors in `H` inject into `H.powersetCard 2` by `C_4`-freeness (`|T_2| <= C(|H|, 2)`),
   and double-counting `H`--`T` edges yields `(∑ v ∈ H, G.degree v) <= |T| + |T_2|`.
3. **Unconditional Elimination of Orders `|V| = 10` and `|V| = 11` (`12 <= |V|`)**:
   - At `|V| = 10`, handshaking parity and `3 * |H| < 10` force `|H| = 2` (`H = {v_0, v_1}` of
     degree `4`) with full bowtie neighborhoods (`|triNbrs| = 4`). Disjointness of `v_1` from
     `B_2(v_0)` forces `N(v_1) = N_2(v_0)`, and `v_1`'s two bowties cross `v_0`'s two bowties
     to form an `8`-cycle `[v_0, u_1, w_1, w_a, v_1, w_b, w_2, u_2]`.
   - At `|V| = 11`, odd-degree bound (`deg != 5`), handshaking parity, and `|T_2| <= C(3, 2)`
     eliminate `|H| = 3`, forcing `H = {v_0}` (`deg(v_0) = 4`) and `(triNbrs v_0).card ∈ {2, 4}`.
     Both bowtie counts (`m = 1` and `m = 2`) force `C_8` across all residual configurations.
4. **Triangle-Free Elimination of `|V| = 13` (`14 <= |V|` in `H2`)**:
   When `G` is triangle-free, `|V| = 13` forces `deg = 4` on `H` and `|H| ∈ {1, 3}`:
   - For `|H| = 1`, `G[N_2(v_0)]` is a `{C_3, C_4}`-free `2`-regular graph on `8` vertices,
     which must be `C_8` itself;
   - For `|H| = 3`, pairwise distance-2 common neighbors `u_{01}, u_{02}, u_{12}` are distinct
     (by cubic-neighbor hypothesis) and force a `4`-cycle `[u_4, a_4, w_3', b_4]`.
5. **High-Girth Edge-Moore and Ball Bounds in `H2` (`17`, `29`, and `61 <= |V|`)**:
   - Girth `>= 6` (`¬ C_5`): expanding around any edge `v ~ u_1` (`3 < deg(v)`, `deg(u_1) = 3`)
     yields `3 * G.degree v + 5 <= |V|` (hence `17 <= |V|`);
   - Girth `>= 7` (`¬ C_5, ¬ C_6`): radius-3 non-backtracking ball from `v` (`min deg >= 3`)
     yields `7 * G.degree v + 1 <= |V|` (hence `29 <= |V|`);
   - Girth `>= 9` (`¬ C_5, ¬ C_6, ¬ C_7`): radius-4 non-backtracking ball from `v` yields
     `15 * G.degree v + 1 <= |V|` (hence `61 <= |V|`).
-/

namespace OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1

open SimpleGraph Finset Function
open scoped Classical

/-- Triangle-containing connected non-vertex-transitive `{C_4, C_8}`-free non-cubic graphs
with `|V| >= 12`, bowtie `B_2` expansion formula, odd high-degree strengthening, and
cubic stratification bounds. -/
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ x, 3 ≤ G.degree x) →
    (∃ v, 3 < G.degree v) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    (∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card →
    3 * (Finset.univ.filter (fun x => 3 < G.degree x)).card < Fintype.card V →
    (Finset.univ.filter (fun u => G.degree u = 3 ∧
        2 = (G.neighborFinset u ∩ Finset.univ.filter (fun x => 3 < G.degree x)).card)).card ≤
      ((Finset.univ.filter (fun x => 3 < G.degree x)).powersetCard 2).card →
    (∀ v, 3 < G.degree v →
      Even ((G.neighborFinset v).filter
        (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card ∧
      3 * G.degree v + 1 ≤ Fintype.card V +
        ((G.neighborFinset v).filter
          (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card) →
    (∀ v, 3 < G.degree v → Odd (G.degree v) → 2 * G.degree v + 2 ≤ Fintype.card V) →
    (∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) →
    12 ≤ Fintype.card V →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Triangle-free connected non-vertex-transitive `{C_4, C_8}`-free non-cubic graphs with
`|V| >= 14`, `3 * deg(v) + 1 <= |V|`, and girth-6/7/9 order bounds `17`, `29`, and `61 <= |V|`. -/
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    G.Connected →
    (∀ x, 3 ≤ G.degree x) →
    (∃ v, 3 < G.degree v) →
    (¬ ∀ x y, ∃ g : G ≃g G, g x = y) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) →
    (¬ cycleGraph 4 ⊑ G) →
    (¬ cycleGraph 8 ⊑ G) →
    2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card →
    3 * (Finset.univ.filter (fun x => 3 < G.degree x)).card < Fintype.card V →
    (Finset.univ.filter (fun u => G.degree u = 3 ∧
        2 = (G.neighborFinset u ∩ Finset.univ.filter (fun x => 3 < G.degree x)).card)).card ≤
      ((Finset.univ.filter (fun x => 3 < G.degree x)).powersetCard 2).card →
    (∀ v, 3 < G.degree v → 3 * G.degree v + 1 ≤ Fintype.card V) →
    14 ≤ Fintype.card V →
    (¬ cycleGraph 5 ⊑ G → ∀ v, 3 < G.degree v → 3 * G.degree v + 5 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → 17 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G →
      ∀ v, 3 < G.degree v → 7 * G.degree v + 1 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G → 29 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G → ¬ cycleGraph 7 ⊑ G →
      ∀ v, 3 < G.degree v → 15 * G.degree v + 1 ≤ Fintype.card V) →
    (¬ cycleGraph 5 ⊑ G → ¬ cycleGraph 6 ⊑ G → ¬ cycleGraph 7 ⊑ G → 61 ≤ Fintype.card V) →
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

private lemma common_nbr_le1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hc4 : ¬ cycleGraph 4 ⊑ G)
    {u v : V} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra hgt
  have hlt1 : 1 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  obtain ⟨w₁, hw₁, w₂, hw₂, hw_ne⟩ := Finset.one_lt_card.mp hlt1
  have hw₁' := Finset.mem_inter.mp hw₁
  have hw₂' := Finset.mem_inter.mp hw₂
  exact huv (unique_common_nbr hc4 hw_ne
    ((G.mem_neighborFinset u w₁).mp hw₁'.1)
    ((G.mem_neighborFinset u w₂).mp hw₂'.1)
    ((G.mem_neighborFinset v w₁).mp hw₁'.2)
    ((G.mem_neighborFinset v w₂).mp hw₂'.2))

private lemma pick_nd {V : Type*} {n : ℕ} {M : List V} (hlen : M.length = n) (hnd : M.Nodup)
    (I : List (Fin n)) (hI : I.Nodup) :
    (I.map (fun k => M[k.val]'(hlen ▸ k.isLt))).Nodup := by
  refine hI.map (fun a b hab => ?_)
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have heq : (⟨a.val, hlen ▸ a.isLt⟩ : Fin M.length) = ⟨b.val, hlen ▸ b.isLt⟩ := hinj hab
  exact Fin.ext (Fin.mk.inj heq)

private lemma pick_ne {V : Type*} {n : ℕ} {M : List V} (hlen : M.length = n) (hnd : M.Nodup)
    (i j : Fin n) (hij : i ≠ j) :
    M[i.val]'(hlen ▸ i.isLt) ≠ M[j.val]'(hlen ▸ j.isLt) := by
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i.val, hlen ▸ i.isLt⟩ : Fin M.length) = ⟨j.val, hlen ▸ j.isLt⟩ := hinj heq
  exact hij (Fin.ext (Fin.mk.inj hfin))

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

/-- Any finset admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_fpf_involution {α : Type*} [DecidableEq α]
    (S : Finset α) (f : α → α)
    (hf_mem : ∀ x ∈ S, f x ∈ S)
    (hf_ne : ∀ x ∈ S, f x ≠ x)
    (hf_inv : ∀ x ∈ S, f (f x) = x) :
    Even S.card := by
  let M : Finset (Finset α) := S.image (fun x => ({x, f x} : Finset α))
  have hcard2 : ∀ p ∈ M, p.card = 2 := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩
    exact Finset.card_pair (hf_ne x hx).symm
  have hpair_eq : ∀ x ∈ S, ∀ z ∈ ({x, f x} : Finset α),
      ({x, f x} : Finset α) = {z, f z} := by
    intro x hx z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · rfl
    · rw [hf_inv x hx, Finset.pair_comm]
  have hdisj : (M : Set (Finset α)).PairwiseDisjoint id := by
    intro p₁ hp₁ p₂ hp₂ hp_ne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₁) with ⟨x₁, hx₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hp₂) with ⟨x₂, hx₂, rfl⟩
    exact hp_ne ((hpair_eq x₁ hx₁ z hz₁).trans (hpair_eq x₂ hx₂ z hz₂).symm)
  have hbi : M.biUnion id = S := by
    ext z
    simp only [M, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, hz⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx
      · exact hf_mem x hx
    · intro hz
      exact ⟨{z, f z}, ⟨z, hz, rfl⟩, Finset.mem_insert_self _ _⟩
  have hsc : S.card = 2 * M.card := by
    rw [← hbi, Finset.card_biUnion hdisj]
    simp only [id_eq]
    rw [Finset.sum_congr rfl hcard2, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  exact ⟨M.card, by omega⟩

end BasicHelpers

/- ### Section 1: High-Degree Bowtie / Distance-2 Expansion & Cubic Stratification -/

section BowtieAndStratification

private lemma deg3_of_adj_high {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    {v u : V} (hv : 3 < G.degree v) (hvu : G.Adj v u) :
    G.degree u = 3 := by
  rcases hindep hvu with h | h
  · omega
  · exact h

/-- Exact bowtie / `B_2(v)` expansion bound at any high-degree vertex `v` (`3 < G.degree v`). -/
private lemma high_deg_b2_matching_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hv : 3 < G.degree v) :
    Even ((G.neighborFinset v).filter
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card ∧
    3 * G.degree v + 1 ≤ Fintype.card V +
      ((G.neighborFinset v).filter
        (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card := by
  set N1 : Finset V := G.neighborFinset v
  set triNbrs : Finset V := N1.filter (fun u => (G.neighborFinset u ∩ N1).Nonempty)
  have hv_not_N1 : v ∉ N1 := by simp [N1]
  have hN1_deg3 : ∀ u ∈ N1, G.degree u = 3 :=
    fun u hu => deg3_of_adj_high hindep hv ((G.mem_neighborFinset v u).mp hu)
  have hN1_le1 : ∀ u ∈ N1, (G.neighborFinset u ∩ N1).card ≤ 1 := by
    intro u hu
    exact common_nbr_le1 hc4 ((G.mem_neighborFinset v u).mp hu).ne.symm
  -- Fixed-point-free involution on triNbrs
  let partner : V → V := fun u =>
    if h : (G.neighborFinset u ∩ N1).Nonempty then h.choose else u
  have hpartner_spec : ∀ u ∈ triNbrs,
      G.Adj u (partner u) ∧ partner u ∈ N1 ∧ partner u ≠ u := by
    intro u hu
    have hne : (G.neighborFinset u ∩ N1).Nonempty := (Finset.mem_filter.mp hu).2
    have hmem : partner u ∈ G.neighborFinset u ∩ N1 := by
      dsimp only [partner]; rw [dif_pos hne]; exact hne.choose_spec
    rcases Finset.mem_inter.mp hmem with ⟨hu_p, hp_N1⟩
    have hadj : G.Adj u (partner u) := (G.mem_neighborFinset u _).mp hu_p
    exact ⟨hadj, hp_N1, hadj.ne.symm⟩
  have hpartner_mem : ∀ u ∈ triNbrs, partner u ∈ triNbrs := by
    intro u hu
    obtain ⟨hadj, hp_N1, _⟩ := hpartner_spec u hu
    refine Finset.mem_filter.mpr ⟨hp_N1, ⟨u, Finset.mem_inter.mpr ⟨?_, (Finset.mem_filter.mp hu).1⟩⟩⟩
    exact (G.mem_neighborFinset _ u).mpr hadj.symm
  have hpartner_inv : ∀ u ∈ triNbrs, partner (partner u) = u := by
    intro u hu
    obtain ⟨hadj, hp_N1, _⟩ := hpartner_spec u hu
    obtain ⟨hadj2, hp2_N1, _⟩ := hpartner_spec (partner u) (hpartner_mem u hu)
    have hle1 := hN1_le1 (partner u) hp_N1
    have hm1 : partner (partner u) ∈ G.neighborFinset (partner u) ∩ N1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj2, hp2_N1⟩
    have hm2 : u ∈ G.neighborFinset (partner u) ∩ N1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj.symm, (Finset.mem_filter.mp hu).1⟩
    exact Finset.card_le_one.mp hle1 _ hm1 _ hm2
  have heven : Even triNbrs.card :=
    even_card_of_fpf_involution triNbrs partner hpartner_mem
      (fun u hu => (hpartner_spec u hu).2.2) hpartner_inv
  -- External neighbor fibers E u = G.neighborFinset u \ B1
  let B1 : Finset V := insert v N1
  have hB1_card : B1.card = G.degree v + 1 := by
    rw [Finset.card_insert_of_notMem hv_not_N1, G.card_neighborFinset_eq_degree]
  let E : V → Finset V := fun u => G.neighborFinset u \ B1
  have hE_disj : (N1 : Set V).PairwiseDisjoint E := by
    intro u₁ hu₁ u₂ hu₂ hu_ne
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_sdiff.mp hz₁ with ⟨hzu₁, hzB1⟩
    rcases Finset.mem_sdiff.mp hz₂ with ⟨hzu₂, _⟩
    have hvz : v ≠ z := fun h => hzB1 (h ▸ Finset.mem_insert_self v N1)
    exact hvz (unique_common_nbr hc4 hu_ne
      ((G.mem_neighborFinset v u₁).mp (Finset.mem_coe.mp hu₁))
      ((G.mem_neighborFinset v u₂).mp (Finset.mem_coe.mp hu₂))
      ((G.mem_neighborFinset u₁ z).mp hzu₁).symm
      ((G.mem_neighborFinset u₂ z).mp hzu₂).symm)
  have hE_card_sum : ∀ u ∈ N1, (E u).card + (if u ∈ triNbrs then 1 else 0) = 2 := by
    intro u hu
    have hvu : v ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
    have hinter_eq : G.neighborFinset u ∩ B1 = insert v (G.neighborFinset u ∩ N1) := by
      ext z
      simp only [B1, Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨hzu, rfl | hzN⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hzu, hzN⟩
      · rintro (rfl | ⟨hzu, hzN⟩)
        · exact ⟨hvu, Or.inl rfl⟩
        · exact ⟨hzu, Or.inr hzN⟩
    have hv_not_int : v ∉ G.neighborFinset u ∩ N1 :=
      fun h => hv_not_N1 (Finset.mem_inter.mp h).2
    have hcs := Finset.card_sdiff_add_card_inter (G.neighborFinset u) B1
    rw [hinter_eq, Finset.card_insert_of_notMem hv_not_int,
      G.card_neighborFinset_eq_degree u, hN1_deg3 u hu] at hcs
    by_cases hut : u ∈ triNbrs
    · rw [if_pos hut]
      have hge1 : 1 ≤ (G.neighborFinset u ∩ N1).card :=
        Finset.card_pos.mpr (Finset.mem_filter.mp hut).2
      have hle1 := hN1_le1 u hu
      dsimp only [E]; omega
    · rw [if_neg hut]
      have h0 : (G.neighborFinset u ∩ N1).card = 0 := by
        by_contra hne0
        exact hut (Finset.mem_filter.mpr ⟨hu, Finset.card_pos.mp (by omega)⟩)
      dsimp only [E]; omega
  let N2 : Finset V := N1.biUnion E
  have hB1_N2_disj : Disjoint B1 N2 := by
    rw [Finset.disjoint_left]
    intro z hzB1 hzN2
    rcases Finset.mem_biUnion.mp hzN2 with ⟨u, _, hzu⟩
    exact (Finset.mem_sdiff.mp hzu).2 hzB1
  have hN2_add : N2.card + triNbrs.card = 2 * G.degree v := by
    have hN2_eq : N2.card = ∑ u ∈ N1, (E u).card := Finset.card_biUnion hE_disj
    have htri_eq : triNbrs.card = ∑ u ∈ N1, (if u ∈ triNbrs then 1 else 0) := by
      rw [← Finset.card_filter]
      congr 1
      ext u
      simp only [triNbrs, Finset.mem_filter]
      tauto
    rw [hN2_eq, htri_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl hE_card_sum,
      Finset.sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, Nat.mul_comm]
  have htot : (B1 ∪ N2).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hB1_N2_disj, hB1_card] at htot
  exact ⟨heven, by omega⟩

/-- Odd high-degree strengthening: if `3 < G.degree v` and `Odd (G.degree v)`, then
`2 * G.degree v + 2 <= Fintype.card V`. -/
private lemma odd_high_deg_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hv : 3 < G.degree v) (hodd : Odd (G.degree v)) :
    2 * G.degree v + 2 ≤ Fintype.card V := by
  obtain ⟨heven_t, hb2⟩ := high_deg_b2_matching_bound hindep hc4 v hv
  set triNbrs := (G.neighborFinset v).filter
    (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)
  have hle_deg : triNbrs.card ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree v]
    exact Finset.card_filter_le _ _
  rcases heven_t with ⟨m, hm⟩
  rcases hodd with ⟨k, hk⟩
  omega

/-- Triangle-free high-degree bound: `3 * G.degree v + 1 <= Fintype.card V`. -/
private lemma triangle_free_high_deg_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v : V) (hv : 3 < G.degree v) :
    3 * G.degree v + 1 ≤ Fintype.card V := by
  obtain ⟨_, hb2⟩ := high_deg_b2_matching_bound hindep hc4 v hv
  have hempty : ((G.neighborFinset v).filter
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)) = ∅ := by
    ext u
    simp only [Finset.mem_filter, G.mem_neighborFinset, Finset.notMem_empty, iff_false, not_and]
    rintro hvu ⟨w, hw⟩
    rcases Finset.mem_inter.mp hw with ⟨huw, hvw⟩
    exact hc3 v u w hvu ((G.mem_neighborFinset u w).mp huw)
      ((G.mem_neighborFinset v w).mp hvw).symm
  rw [hempty, Finset.card_empty] at hb2
  omega

/-- Cubic stratification bounds: `3 * |H| < |V|`, `|T_2| <= C(|H|, 2)`, and
`∑ v ∈ H, deg(v) <= |T| + |T_2|`. -/
private lemma cubic_stratification_bounds {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcub_nb : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hmaj : 2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card) :
    let T := Finset.univ.filter (fun x => G.degree x = 3)
    let H := Finset.univ.filter (fun x => 3 < G.degree x)
    let T2 := Finset.univ.filter (fun u => G.degree u = 3 ∧
      2 = (G.neighborFinset u ∩ H).card)
    Fintype.card V = T.card + H.card ∧
    3 * H.card < Fintype.card V ∧
    T2.card ≤ (H.powersetCard 2).card ∧
    (∑ v ∈ H, G.degree v) ≤ T.card + T2.card := by
  intro T H T2
  have hTH_disj : Disjoint T H := by
    rw [Finset.disjoint_left]
    intro x hxT hxH
    have h1 := (Finset.mem_filter.mp hxT).2
    have h2 := (Finset.mem_filter.mp hxH).2
    omega
  have hTH_union : T ∪ H = Finset.univ := by
    ext x
    simp only [T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hmin x
    omega
  have hcard_split : Fintype.card V = T.card + H.card := by
    rw [← Finset.card_univ, ← hTH_union, Finset.card_union_of_disjoint hTH_disj]
  have hmaj_T : 2 * Fintype.card V < 3 * T.card := hmaj
  have h3H : 3 * H.card < Fintype.card V := by omega
  have hT2_le : T2.card ≤ (H.powersetCard 2).card := by
    refine Finset.card_le_card_of_injOn (fun u => G.neighborFinset u ∩ H) ?_ ?_
    · intro u hu
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2 with ⟨_, hcard2⟩
      exact Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hcard2.symm⟩)
    · intro u₁ hu₁ u₂ hu₂ heq
      dsimp only at heq
      rcases (Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)).2 with ⟨_, hc1⟩
      obtain ⟨h₁, hh₁, h₂, hh₂, hh_ne⟩ := Finset.one_lt_card.mp (by omega : 1 < (G.neighborFinset u₁ ∩ H).card)
      have hh₁_2 : h₁ ∈ G.neighborFinset u₂ ∩ H := by rwa [← heq]
      have hh₂_2 : h₂ ∈ G.neighborFinset u₂ ∩ H := by rwa [← heq]
      exact unique_common_nbr hc4 hh_ne
        ((G.mem_neighborFinset u₁ h₁).mp (Finset.mem_inter.mp hh₁).1)
        ((G.mem_neighborFinset u₁ h₂).mp (Finset.mem_inter.mp hh₂).1)
        ((G.mem_neighborFinset u₂ h₁).mp (Finset.mem_inter.mp hh₁_2).1)
        ((G.mem_neighborFinset u₂ h₂).mp (Finset.mem_inter.mp hh₂_2).1)
  -- Double-count edges between H and T
  have hH_nbr_sub : ∀ v ∈ H, G.neighborFinset v ⊆ T := by
    intro v hv u hu
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,
      deg3_of_adj_high hindep (Finset.mem_filter.mp hv).2 ((G.mem_neighborFinset v u).mp hu)⟩
  have hT_inter_le2 : ∀ u ∈ T, (G.neighborFinset u ∩ H).card ≤ 2 := by
    intro u hu
    obtain ⟨b, hub, hb3⟩ := hcub_nb u
    have hsub : G.neighborFinset u ∩ H ⊆ (G.neighborFinset u).erase b := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨huz, hzH⟩
      refine Finset.mem_erase.mpr ⟨?_, huz⟩
      intro hzb
      subst hzb
      have := (Finset.mem_filter.mp hzH).2
      omega
    have hcard_er : ((G.neighborFinset u).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u b).mpr hub),
        G.card_neighborFinset_eq_degree u, (Finset.mem_filter.mp hu).2]
    exact (Finset.card_le_card hsub).trans (by omega)
  have hsum_HT : (∑ v ∈ H, G.degree v) = ∑ u ∈ T, (G.neighborFinset u ∩ H).card := by
    have h1 : (∑ v ∈ H, G.degree v) = ∑ v ∈ H, (T.filter (G.Adj v)).card := by
      refine Finset.sum_congr rfl (fun v hv => ?_)
      have heq : T.filter (G.Adj v) = G.neighborFinset v := by
        ext u
        simp only [Finset.mem_filter, G.mem_neighborFinset]
        exact ⟨fun h => h.2, fun h => ⟨hH_nbr_sub v hv ((G.mem_neighborFinset v u).mpr h), h⟩⟩
      rw [heq, G.card_neighborFinset_eq_degree]
    have h2 : ∀ u ∈ T, (G.neighborFinset u ∩ H).card = (H.filter (G.Adj u)).card := by
      intro u _
      congr 1; ext v
      simp only [Finset.mem_inter, G.mem_neighborFinset, Finset.mem_filter]
      exact and_comm
    rw [h1, Finset.sum_congr rfl h2]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => ?_))
    by_cases h : G.Adj v u
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have hsum_ub : (∑ u ∈ T, (G.neighborFinset u ∩ H).card) ≤ T.card + T2.card := by
    have hpt : ∀ u ∈ T, (G.neighborFinset u ∩ H).card ≤ 1 + (if u ∈ T2 then 1 else 0) := by
      intro u hu
      have hle2 := hT_inter_le2 u hu
      by_cases hu2 : u ∈ T2
      · rw [if_pos hu2]; omega
      · rw [if_neg hu2]
        have hne2 : (G.neighborFinset u ∩ H).card ≠ 2 := by
          intro hc2
          exact hu2 (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2, hc2.symm⟩)
        omega
    have hT2_sub : T2 ⊆ T := fun u hu =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hu).2.1⟩
    have hT2_sum : (∑ u ∈ T, if u ∈ T2 then 1 else 0) = T2.card := by
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hT2_sub]
    calc (∑ u ∈ T, (G.neighborFinset u ∩ H).card)
        ≤ ∑ u ∈ T, (1 + if u ∈ T2 then 1 else 0) := Finset.sum_le_sum hpt
      _ = (∑ _u ∈ T, 1) + (∑ u ∈ T, if u ∈ T2 then 1 else 0) := Finset.sum_add_distrib
      _ = T.card + T2.card := by rw [Finset.sum_const, smul_eq_mul, mul_one, hT2_sum]
  exact ⟨hcard_split, h3H, hT2_le, hsum_HT.trans_le hsum_ub⟩

/-- Handshaking parity when every high-degree vertex has degree `4`: `Even |T|`. -/
private lemma even_T_of_deg4_on_H {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hdeg4 : ∀ v, 3 < G.degree v → G.degree v = 4) :
    Even (Finset.univ.filter (fun x => G.degree x = 3)).card := by
  set T := Finset.univ.filter (fun x => G.degree x = 3)
  set H := Finset.univ.filter (fun x => 3 < G.degree x)
  have hTH_disj : Disjoint T H := by
    rw [Finset.disjoint_left]
    intro x hxT hxH
    have h1 := (Finset.mem_filter.mp hxT).2
    have h2 := (Finset.mem_filter.mp hxH).2
    omega
  have hTH_union : T ∪ H = Finset.univ := by
    ext x
    simp only [T, H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have := hmin x
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  rw [← hTH_union, Finset.sum_union hTH_disj] at hsum
  have hT_sum : (∑ x ∈ T, G.degree x) = 3 * T.card := by
    calc (∑ x ∈ T, G.degree x) = ∑ _x ∈ T, 3 :=
          Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)
      _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  have hH_sum : (∑ x ∈ H, G.degree x) = 4 * H.card := by
    calc (∑ x ∈ H, G.degree x) = ∑ _x ∈ H, 4 :=
          Finset.sum_congr rfl (fun x hx => hdeg4 x (Finset.mem_filter.mp hx).2)
      _ = 4 * H.card := by rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  rw [hT_sum, hH_sum] at hsum
  exact ⟨G.edgeFinset.card - T.card - 2 * H.card, by omega⟩

end BowtieAndStratification

/- ### Section 2: Unconditional Elimination of `|V| = 10` and `|V| = 11` (`12 <= |V|`) -/

section SmallOrders10And11

/-- Canonical `9`-vertex `B_2(v₀)` decomposition when `deg(v₀) = 4` and `(triNbrs v₀).card = 4`. -/
private lemma deg4_two_bowties_decomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v₀ : V) (hv0 : G.degree v₀ = 4)
    (htri4 : ((G.neighborFinset v₀).filter
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v₀).Nonempty)).card = 4) :
    ∃ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄ : V,
      ([v₀, u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄] : List V).Nodup ∧
      G.neighborFinset v₀ = {u₁, u₂, u₃, u₄} ∧
      G.neighborFinset u₁ = {v₀, u₂, w₁} ∧
      G.neighborFinset u₂ = {v₀, u₁, w₂} ∧
      G.neighborFinset u₃ = {v₀, u₄, w₃} ∧
      G.neighborFinset u₄ = {v₀, u₃, w₄} := by
  set N1 := G.neighborFinset v₀
  set triNbrs := N1.filter (fun u => (G.neighborFinset u ∩ N1).Nonempty)
  have hN1_card : N1.card = 4 := (G.card_neighborFinset_eq_degree v₀).trans hv0
  have htri_eq : triNbrs = N1 :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  have hN1_deg3 : ∀ u ∈ N1, G.degree u = 3 :=
    fun u hu => deg3_of_adj_high hindep (by omega) ((G.mem_neighborFinset v₀ u).mp hu)
  obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by omega : 0 < N1.card)
  have hu₁_tri : u₁ ∈ triNbrs := htri_eq ▸ hu₁
  obtain ⟨u₂, hu₂_int⟩ := (Finset.mem_filter.mp hu₁_tri).2
  rcases Finset.mem_inter.mp hu₂_int with ⟨hu₁₂_m, hu₂⟩
  have hu₁₂_adj : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp hu₁₂_m
  have hu₁₂_ne : u₁ ≠ u₂ := hu₁₂_adj.ne
  have hpair12_sub : ({u₁, u₂} : Finset V) ⊆ N1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsdiff_card : (N1 \ {u₁, u₂}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hpair12_sub, hN1_card, Finset.card_pair hu₁₂_ne]
  obtain ⟨u₃, u₄, hu₃₄_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
  have hu₃_s : u₃ ∈ N1 \ {u₁, u₂} := hsdiff_eq ▸ Finset.mem_insert_self _ _
  have hu₄_s : u₄ ∈ N1 \ {u₁, u₂} :=
    hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hu₃ : u₃ ∈ N1 := (Finset.mem_sdiff.mp hu₃_s).1
  have hu₄ : u₄ ∈ N1 := (Finset.mem_sdiff.mp hu₄_s).1
  have hu₃_not12 : u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
    have h := (Finset.mem_sdiff.mp hu₃_s).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hu₄_not12 : u₄ ≠ u₁ ∧ u₄ ≠ u₂ := by
    have h := (Finset.mem_sdiff.mp hu₄_s).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hN1_eq : N1 = {u₁, u₂, u₃, u₄} := by
    ext z
    constructor
    · intro hz
      by_cases hz12 : z ∈ ({u₁, u₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz12
        rcases hz12 with h | h <;> simp [h]
      · have hzs : z ∈ N1 \ {u₁, u₂} := Finset.mem_sdiff.mpr ⟨hz, hz12⟩
        rw [hsdiff_eq] at hzs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
        rcases hzs with h | h <;> simp [h]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  -- Prove G.Adj u₃ u₄ and no cross-edges between {u₁, u₂} and {u₃, u₄}
  have hno_u1_34 : ∀ z, z = u₃ ∨ z = u₄ → ¬ G.Adj u₁ z := by
    intro z hz hadj
    have hle1 := common_nbr_le1 hc4 ((G.mem_neighborFinset v₀ u₁).mp hu₁).ne.symm
    have hm2 : u₂ ∈ G.neighborFinset u₁ ∩ N1 := Finset.mem_inter.mpr ⟨hu₁₂_m, hu₂⟩
    have hm_z : z ∈ G.neighborFinset u₁ ∩ N1 := by
      refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₁ z).mpr hadj, ?_⟩
      rcases hz with rfl | rfl <;> assumption
    have heq := Finset.card_le_one.mp hle1 _ hm_z _ hm2
    rcases hz with rfl | rfl
    · exact hu₃_not12.2 heq
    · exact hu₄_not12.2 heq
  have hno_u2_34 : ∀ z, z = u₃ ∨ z = u₄ → ¬ G.Adj u₂ z := by
    intro z hz hadj
    have hle1 := common_nbr_le1 hc4 ((G.mem_neighborFinset v₀ u₂).mp hu₂).ne.symm
    have hm1 : u₁ ∈ G.neighborFinset u₂ ∩ N1 :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hu₁₂_adj.symm, hu₁⟩
    have hm_z : z ∈ G.neighborFinset u₂ ∩ N1 := by
      refine Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ z).mpr hadj, ?_⟩
      rcases hz with rfl | rfl <;> assumption
    have heq := Finset.card_le_one.mp hle1 _ hm_z _ hm1
    rcases hz with rfl | rfl
    · exact hu₃_not12.1 heq
    · exact hu₄_not12.1 heq
  have hu₃₄_adj : G.Adj u₃ u₄ := by
    have hu₃_tri : u₃ ∈ triNbrs := htri_eq ▸ hu₃
    obtain ⟨z, hz_int⟩ := (Finset.mem_filter.mp hu₃_tri).2
    rcases Finset.mem_inter.mp hz_int with ⟨hu₃z_m, hzN1⟩
    have hu₃z : G.Adj u₃ z := (G.mem_neighborFinset u₃ z).mp hu₃z_m
    rw [hN1_eq] at hzN1
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzN1
    rcases hzN1 with hz | hz | hz | hz <;> subst z
    · exact absurd hu₃z.symm (hno_u1_34 u₃ (Or.inl rfl))
    · exact absurd hu₃z.symm (hno_u2_34 u₃ (Or.inl rfl))
    · exact absurd hu₃z (G.loopless.irrefl u₃)
    · exact hu₃z
  -- Helper extracting the unique external neighbor w of u with internal partner up
  have hex_w : ∀ u up : V, u ∈ N1 → up ∈ N1 → G.Adj u up →
      ∃ w : V, G.neighborFinset u = {v₀, up, w} ∧ w ∉ insert v₀ N1 := by
    intro u up hu hup hu_up
    have hv0u : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
    have hv0up : G.Adj v₀ up := (G.mem_neighborFinset v₀ up).mp hup
    have hsub : ({v₀, up} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hv0u.symm
      · exact hu_up
    have hcs : (G.neighborFinset u \ {v₀, up}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree u, hN1_deg3 u hu,
        Finset.card_pair hv0up.ne]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcs
    have hw_mem : w ∈ G.neighborFinset u \ {v₀, up} := hw_eq ▸ Finset.mem_singleton_self w
    rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_nu, hw_not2⟩
    have hNu_eq : G.neighborFinset u = {v₀, up, w} := by
      ext z
      constructor
      · intro hz
        by_cases hz2 : z ∈ ({v₀, up} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with h | h <;> simp [h]
        · have hzs : z ∈ G.neighborFinset u \ {v₀, up} := Finset.mem_sdiff.mpr ⟨hz, hz2⟩
          rw [hw_eq, Finset.mem_singleton] at hzs
          simp [hzs]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsub (Finset.mem_insert_self _ _)
        · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact hw_nu
    have hw_not_B1 : w ∉ insert v₀ N1 := by
      intro hwB1
      rcases Finset.mem_insert.mp hwB1 with rfl | hwN1
      · exact hw_not2 (Finset.mem_insert_self _ _)
      · have hle1 := common_nbr_le1 hc4 hv0u.ne.symm
        have hm1 : up ∈ G.neighborFinset u ∩ N1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u up).mpr hu_up, hup⟩
        have hm2 : w ∈ G.neighborFinset u ∩ N1 := Finset.mem_inter.mpr ⟨hw_nu, hwN1⟩
        have hw_up : w = up := Finset.card_le_one.mp hle1 _ hm2 _ hm1
        exact hw_not2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hw_up))
    exact ⟨w, hNu_eq, hw_not_B1⟩
  obtain ⟨w₁, hNu₁, hw₁_out⟩ := hex_w u₁ u₂ hu₁ hu₂ hu₁₂_adj
  obtain ⟨w₂, hNu₂, hw₂_out⟩ := hex_w u₂ u₁ hu₂ hu₁ hu₁₂_adj.symm
  obtain ⟨w₃, hNu₃, hw₃_out⟩ := hex_w u₃ u₄ hu₃ hu₄ hu₃₄_adj
  obtain ⟨w₄, hNu₄, hw₄_out⟩ := hex_w u₄ u₃ hu₄ hu₃ hu₃₄_adj.symm
  have hw_ne_of_u_ne : ∀ a b wa wb : V, a ∈ N1 → b ∈ N1 → a ≠ b →
      G.Adj a wa → G.Adj b wb → wa ∉ insert v₀ N1 → wa ≠ wb := by
    intro a b wa wb ha hb hab hawa hbwb hwa_out heq
    subst heq
    have hv0_eq : v₀ = wa := unique_common_nbr hc4 hab
      ((G.mem_neighborFinset v₀ a).mp ha) ((G.mem_neighborFinset v₀ b).mp hb)
      hawa.symm hbwb.symm
    exact hwa_out (hv0_eq ▸ Finset.mem_insert_self v₀ N1)
  have hu₁_w₁ : G.Adj u₁ w₁ := (G.mem_neighborFinset u₁ w₁).mp (by rw [hNu₁]; simp)
  have hu₂_w₂ : G.Adj u₂ w₂ := (G.mem_neighborFinset u₂ w₂).mp (by rw [hNu₂]; simp)
  have hu₃_w₃ : G.Adj u₃ w₃ := (G.mem_neighborFinset u₃ w₃).mp (by rw [hNu₃]; simp)
  have hu₄_w₄ : G.Adj u₄ w₄ := (G.mem_neighborFinset u₄ w₄).mp (by rw [hNu₄]; simp)
  have hv0_ne : ∀ u ∈ N1, v₀ ≠ u := fun u hu => ((G.mem_neighborFinset v₀ u).mp hu).ne
  have hout_ne : ∀ w : V, w ∉ insert v₀ N1 →
      v₀ ≠ w ∧ u₁ ≠ w ∧ u₂ ≠ w ∧ u₃ ≠ w ∧ u₄ ≠ w := by
    intro w hw
    refine ⟨fun h => hw (h ▸ Finset.mem_insert_self _ _),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₁),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₂),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₃),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₄)⟩
  refine ⟨u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄, ?_, hN1_eq, hNu₁, hNu₂, hNu₃, hNu₄⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hv0_ne u₁ hu₁, hv0_ne u₂ hu₂, hv0_ne u₃ hu₃, hv0_ne u₄ hu₄,
      (hout_ne w₁ hw₁_out).1, (hout_ne w₂ hw₂_out).1,
      (hout_ne w₃ hw₃_out).1, (hout_ne w₄ hw₄_out).1⟩,
    ⟨hu₁₂_ne, hu₃_not12.1.symm, hu₄_not12.1.symm,
      (hout_ne w₁ hw₁_out).2.1, (hout_ne w₂ hw₂_out).2.1,
      (hout_ne w₃ hw₃_out).2.1, (hout_ne w₄ hw₄_out).2.1⟩,
    ⟨hu₃_not12.2.symm, hu₄_not12.2.symm,
      (hout_ne w₁ hw₁_out).2.2.1, (hout_ne w₂ hw₂_out).2.2.1,
      (hout_ne w₃ hw₃_out).2.2.1, (hout_ne w₄ hw₄_out).2.2.1⟩,
    ⟨hu₃₄_ne, (hout_ne w₁ hw₁_out).2.2.2.1, (hout_ne w₂ hw₂_out).2.2.2.1,
      (hout_ne w₃ hw₃_out).2.2.2.1, (hout_ne w₄ hw₄_out).2.2.2.1⟩,
    ⟨(hout_ne w₁ hw₁_out).2.2.2.2, (hout_ne w₂ hw₂_out).2.2.2.2,
      (hout_ne w₃ hw₃_out).2.2.2.2, (hout_ne w₄ hw₄_out).2.2.2.2⟩,
    ⟨hw_ne_of_u_ne u₁ u₂ w₁ w₂ hu₁ hu₂ hu₁₂_ne hu₁_w₁ hu₂_w₂ hw₁_out,
      hw_ne_of_u_ne u₁ u₃ w₁ w₃ hu₁ hu₃ hu₃_not12.1.symm hu₁_w₁ hu₃_w₃ hw₁_out,
      hw_ne_of_u_ne u₁ u₄ w₁ w₄ hu₁ hu₄ hu₄_not12.1.symm hu₁_w₁ hu₄_w₄ hw₁_out⟩,
    ⟨hw_ne_of_u_ne u₂ u₃ w₂ w₃ hu₂ hu₃ hu₃_not12.2.symm hu₂_w₂ hu₃_w₃ hw₂_out,
      hw_ne_of_u_ne u₂ u₄ w₂ w₄ hu₂ hu₄ hu₄_not12.2.symm hu₂_w₂ hu₄_w₄ hw₂_out⟩,
    hw_ne_of_u_ne u₃ u₄ w₃ w₄ hu₃ hu₄ hu₃₄_ne hu₃_w₃ hu₄_w₄ hw₃_out⟩

/-- Canonical `11`-vertex `B_2(v₀)` decomposition when `deg(v₀) = 4` and `(triNbrs v₀).card = 2`. -/
private lemma deg4_one_bowtie_decomp {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (v₀ : V) (hv0 : G.degree v₀ = 4)
    (htri2 : ((G.neighborFinset v₀).filter
      (fun u => (G.neighborFinset u ∩ G.neighborFinset v₀).Nonempty)).card = 2) :
    ∃ u₁ u₂ u₃ u₄ w₁ w₂ a₁ a₂ b₁ b₂ : V,
      ([v₀, u₁, u₂, u₃, u₄, w₁, w₂, a₁, a₂, b₁, b₂] : List V).Nodup ∧
      G.neighborFinset v₀ = {u₁, u₂, u₃, u₄} ∧
      G.neighborFinset u₁ = {v₀, u₂, w₁} ∧
      G.neighborFinset u₂ = {v₀, u₁, w₂} ∧
      G.neighborFinset u₃ = {v₀, a₁, a₂} ∧
      G.neighborFinset u₄ = {v₀, b₁, b₂} := by
  set N1 := G.neighborFinset v₀
  set triNbrs := N1.filter (fun u => (G.neighborFinset u ∩ N1).Nonempty)
  have hN1_card : N1.card = 4 := (G.card_neighborFinset_eq_degree v₀).trans hv0
  have hN1_deg3 : ∀ u ∈ N1, G.degree u = 3 :=
    fun u hu => deg3_of_adj_high hindep (by omega) ((G.mem_neighborFinset v₀ u).mp hu)
  obtain ⟨u₁, hu₁_tri⟩ := Finset.card_pos.mp (by omega : 0 < triNbrs.card)
  have hu₁ : u₁ ∈ N1 := (Finset.mem_filter.mp hu₁_tri).1
  obtain ⟨u₂, hu₂_int⟩ := (Finset.mem_filter.mp hu₁_tri).2
  rcases Finset.mem_inter.mp hu₂_int with ⟨hu₁₂_m, hu₂⟩
  have hu₁₂_adj : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp hu₁₂_m
  have hu₁₂_ne : u₁ ≠ u₂ := hu₁₂_adj.ne
  have hu₂_tri : u₂ ∈ triNbrs := Finset.mem_filter.mpr
    ⟨hu₂, ⟨u₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u₂ u₁).mpr hu₁₂_adj.symm, hu₁⟩⟩⟩
  have htri_eq : triNbrs = {u₁, u₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    · rw [htri2, Finset.card_pair hu₁₂_ne]
  have hpair12_sub : ({u₁, u₂} : Finset V) ⊆ N1 := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsdiff_card : (N1 \ {u₁, u₂}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hpair12_sub, hN1_card, Finset.card_pair hu₁₂_ne]
  obtain ⟨u₃, u₄, hu₃₄_ne, hsdiff_eq⟩ := Finset.card_eq_two.mp hsdiff_card
  have hu₃_s : u₃ ∈ N1 \ {u₁, u₂} := hsdiff_eq ▸ Finset.mem_insert_self _ _
  have hu₄_s : u₄ ∈ N1 \ {u₁, u₂} :=
    hsdiff_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hu₃ : u₃ ∈ N1 := (Finset.mem_sdiff.mp hu₃_s).1
  have hu₄ : u₄ ∈ N1 := (Finset.mem_sdiff.mp hu₄_s).1
  have hu₃_not12 : u₃ ≠ u₁ ∧ u₃ ≠ u₂ := by
    have h := (Finset.mem_sdiff.mp hu₃_s).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hu₄_not12 : u₄ ≠ u₁ ∧ u₄ ≠ u₂ := by
    have h := (Finset.mem_sdiff.mp hu₄_s).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hu₃_not_tri : u₃ ∉ triNbrs := by
    rw [htri_eq]; simp [hu₃_not12.1, hu₃_not12.2]
  have hu₄_not_tri : u₄ ∉ triNbrs := by
    rw [htri_eq]; simp [hu₄_not12.1, hu₄_not12.2]
  have hN1_eq : N1 = {u₁, u₂, u₃, u₄} := by
    ext z
    constructor
    · intro hz
      by_cases hz12 : z ∈ ({u₁, u₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz12
        rcases hz12 with h | h <;> simp [h]
      · have hzs : z ∈ N1 \ {u₁, u₂} := Finset.mem_sdiff.mpr ⟨hz, hz12⟩
        rw [hsdiff_eq] at hzs
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzs
        rcases hzs with h | h <;> simp [h]
    · intro hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> assumption
  -- Extract w₁ for u₁ and w₂ for u₂
  have hex_w : ∀ u up : V, u ∈ N1 → up ∈ N1 → G.Adj u up →
      ∃ w : V, G.neighborFinset u = {v₀, up, w} ∧ w ∉ insert v₀ N1 := by
    intro u up hu hup hu_up
    have hv0u : G.Adj v₀ u := (G.mem_neighborFinset v₀ u).mp hu
    have hv0up : G.Adj v₀ up := (G.mem_neighborFinset v₀ up).mp hup
    have hsub : ({v₀, up} : Finset V) ⊆ G.neighborFinset u := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [G.mem_neighborFinset]
      rcases hz with rfl | rfl
      · exact hv0u.symm
      · exact hu_up
    have hcs : (G.neighborFinset u \ {v₀, up}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree u, hN1_deg3 u hu,
        Finset.card_pair hv0up.ne]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hcs
    have hw_mem : w ∈ G.neighborFinset u \ {v₀, up} := hw_eq ▸ Finset.mem_singleton_self w
    rcases Finset.mem_sdiff.mp hw_mem with ⟨hw_nu, hw_not2⟩
    have hNu_eq : G.neighborFinset u = {v₀, up, w} := by
      ext z
      constructor
      · intro hz
        by_cases hz2 : z ∈ ({v₀, up} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz2
          rcases hz2 with h | h <;> simp [h]
        · have hzs : z ∈ G.neighborFinset u \ {v₀, up} := Finset.mem_sdiff.mpr ⟨hz, hz2⟩
          rw [hw_eq, Finset.mem_singleton] at hzs
          simp [hzs]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hsub (Finset.mem_insert_self _ _)
        · exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        · exact hw_nu
    have hw_not_B1 : w ∉ insert v₀ N1 := by
      intro hwB1
      rcases Finset.mem_insert.mp hwB1 with rfl | hwN1
      · exact hw_not2 (Finset.mem_insert_self _ _)
      · have hle1 := common_nbr_le1 hc4 hv0u.ne.symm
        have hm1 : up ∈ G.neighborFinset u ∩ N1 :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u up).mpr hu_up, hup⟩
        have hm2 : w ∈ G.neighborFinset u ∩ N1 := Finset.mem_inter.mpr ⟨hw_nu, hwN1⟩
        have hw_up : w = up := Finset.card_le_one.mp hle1 _ hm2 _ hm1
        exact hw_not2 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hw_up))
    exact ⟨w, hNu_eq, hw_not_B1⟩
  -- Extract two external neighbors for u ∉ triNbrs
  have hex_two : ∀ u : V, u ∈ N1 → u ∉ triNbrs →
      ∃ c₁ c₂ : V, c₁ ≠ c₂ ∧ G.neighborFinset u = {v₀, c₁, c₂} ∧
        c₁ ∉ insert v₀ N1 ∧ c₂ ∉ insert v₀ N1 := by
    intro u hu hu_ntri
    have hv0u : v₀ ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v₀).mpr ((G.mem_neighborFinset v₀ u).mp hu).symm
    have hcard_er : ((G.neighborFinset u).erase v₀).card = 2 := by
      rw [Finset.card_erase_of_mem hv0u, G.card_neighborFinset_eq_degree u, hN1_deg3 u hu]
    obtain ⟨c₁, c₂, hc_ne, her_eq⟩ := Finset.card_eq_two.mp hcard_er
    have hc₁_er : c₁ ∈ (G.neighborFinset u).erase v₀ := her_eq ▸ Finset.mem_insert_self _ _
    have hc₂_er : c₂ ∈ (G.neighborFinset u).erase v₀ :=
      her_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hNu_eq : G.neighborFinset u = {v₀, c₁, c₂} := by
      ext z
      constructor
      · intro hz
        by_cases hzv : z = v₀
        · simp [hzv]
        · have hze : z ∈ (G.neighborFinset u).erase v₀ := Finset.mem_erase.mpr ⟨hzv, hz⟩
          rw [her_eq] at hze
          simp only [Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with h | h <;> simp [h]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hv0u
        · exact Finset.mem_of_mem_erase hc₁_er
        · exact Finset.mem_of_mem_erase hc₂_er
    have hnot_B1 : ∀ c ∈ (G.neighborFinset u).erase v₀, c ∉ insert v₀ N1 := by
      intro c hc hcB1
      rcases Finset.mem_insert.mp hcB1 with rfl | hcN1
      · exact (Finset.mem_erase.mp hc).1 rfl
      · exact hu_ntri (Finset.mem_filter.mpr
          ⟨hu, ⟨c, Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hc, hcN1⟩⟩⟩)
    exact ⟨c₁, c₂, hc_ne, hNu_eq, hnot_B1 c₁ hc₁_er, hnot_B1 c₂ hc₂_er⟩
  obtain ⟨w₁, hNu₁, hw₁_out⟩ := hex_w u₁ u₂ hu₁ hu₂ hu₁₂_adj
  obtain ⟨w₂, hNu₂, hw₂_out⟩ := hex_w u₂ u₁ hu₂ hu₁ hu₁₂_adj.symm
  obtain ⟨a₁, a₂, ha_ne, hNu₃, ha₁_out, ha₂_out⟩ := hex_two u₃ hu₃ hu₃_not_tri
  obtain ⟨b₁, b₂, hb_ne, hNu₄, hb₁_out, hb₂_out⟩ := hex_two u₄ hu₄ hu₄_not_tri
  have hw_ne_of_u_ne : ∀ x y wx wy : V, x ∈ N1 → y ∈ N1 → x ≠ y →
      G.Adj x wx → G.Adj y wy → wx ∉ insert v₀ N1 → wx ≠ wy := by
    intro x y wx wy hx hy hxy hxwx hywy hwx_out heq
    subst heq
    have hv0_eq : v₀ = wx := unique_common_nbr hc4 hxy
      ((G.mem_neighborFinset v₀ x).mp hx) ((G.mem_neighborFinset v₀ y).mp hy)
      hxwx.symm hywy.symm
    exact hwx_out (hv0_eq ▸ Finset.mem_insert_self v₀ N1)
  have hu₁_w₁ : G.Adj u₁ w₁ := (G.mem_neighborFinset u₁ w₁).mp (by rw [hNu₁]; simp)
  have hu₂_w₂ : G.Adj u₂ w₂ := (G.mem_neighborFinset u₂ w₂).mp (by rw [hNu₂]; simp)
  have hu₃_a₁ : G.Adj u₃ a₁ := (G.mem_neighborFinset u₃ a₁).mp (by rw [hNu₃]; simp)
  have hu₃_a₂ : G.Adj u₃ a₂ := (G.mem_neighborFinset u₃ a₂).mp (by rw [hNu₃]; simp)
  have hu₄_b₁ : G.Adj u₄ b₁ := (G.mem_neighborFinset u₄ b₁).mp (by rw [hNu₄]; simp)
  have hu₄_b₂ : G.Adj u₄ b₂ := (G.mem_neighborFinset u₄ b₂).mp (by rw [hNu₄]; simp)
  have hv0_ne : ∀ u ∈ N1, v₀ ≠ u := fun u hu => ((G.mem_neighborFinset v₀ u).mp hu).ne
  have hout_ne : ∀ w : V, w ∉ insert v₀ N1 →
      v₀ ≠ w ∧ u₁ ≠ w ∧ u₂ ≠ w ∧ u₃ ≠ w ∧ u₄ ≠ w := by
    intro w hw
    refine ⟨fun h => hw (h ▸ Finset.mem_insert_self _ _),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₁),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₂),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₃),
      fun h => hw (h ▸ Finset.mem_insert_of_mem hu₄)⟩
  refine ⟨u₁, u₂, u₃, u₄, w₁, w₂, a₁, a₂, b₁, b₂, ?_, hN1_eq, hNu₁, hNu₂, hNu₃, hNu₄⟩
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hv0_ne u₁ hu₁, hv0_ne u₂ hu₂, hv0_ne u₃ hu₃, hv0_ne u₄ hu₄,
      (hout_ne w₁ hw₁_out).1, (hout_ne w₂ hw₂_out).1,
      (hout_ne a₁ ha₁_out).1, (hout_ne a₂ ha₂_out).1,
      (hout_ne b₁ hb₁_out).1, (hout_ne b₂ hb₂_out).1⟩,
    ⟨hu₁₂_ne, hu₃_not12.1.symm, hu₄_not12.1.symm,
      (hout_ne w₁ hw₁_out).2.1, (hout_ne w₂ hw₂_out).2.1,
      (hout_ne a₁ ha₁_out).2.1, (hout_ne a₂ ha₂_out).2.1,
      (hout_ne b₁ hb₁_out).2.1, (hout_ne b₂ hb₂_out).2.1⟩,
    ⟨hu₃_not12.2.symm, hu₄_not12.2.symm,
      (hout_ne w₁ hw₁_out).2.2.1, (hout_ne w₂ hw₂_out).2.2.1,
      (hout_ne a₁ ha₁_out).2.2.1, (hout_ne a₂ ha₂_out).2.2.1,
      (hout_ne b₁ hb₁_out).2.2.1, (hout_ne b₂ hb₂_out).2.2.1⟩,
    ⟨hu₃₄_ne, (hout_ne w₁ hw₁_out).2.2.2.1, (hout_ne w₂ hw₂_out).2.2.2.1,
      (hout_ne a₁ ha₁_out).2.2.2.1, (hout_ne a₂ ha₂_out).2.2.2.1,
      (hout_ne b₁ hb₁_out).2.2.2.1, (hout_ne b₂ hb₂_out).2.2.2.1⟩,
    ⟨(hout_ne w₁ hw₁_out).2.2.2.2, (hout_ne w₂ hw₂_out).2.2.2.2,
      (hout_ne a₁ ha₁_out).2.2.2.2, (hout_ne a₂ ha₂_out).2.2.2.2,
      (hout_ne b₁ hb₁_out).2.2.2.2, (hout_ne b₂ hb₂_out).2.2.2.2⟩,
    ⟨hw_ne_of_u_ne u₁ u₂ w₁ w₂ hu₁ hu₂ hu₁₂_ne hu₁_w₁ hu₂_w₂ hw₁_out,
      hw_ne_of_u_ne u₁ u₃ w₁ a₁ hu₁ hu₃ hu₃_not12.1.symm hu₁_w₁ hu₃_a₁ hw₁_out,
      hw_ne_of_u_ne u₁ u₃ w₁ a₂ hu₁ hu₃ hu₃_not12.1.symm hu₁_w₁ hu₃_a₂ hw₁_out,
      hw_ne_of_u_ne u₁ u₄ w₁ b₁ hu₁ hu₄ hu₄_not12.1.symm hu₁_w₁ hu₄_b₁ hw₁_out,
      hw_ne_of_u_ne u₁ u₄ w₁ b₂ hu₁ hu₄ hu₄_not12.1.symm hu₁_w₁ hu₄_b₂ hw₁_out⟩,
    ⟨hw_ne_of_u_ne u₂ u₃ w₂ a₁ hu₂ hu₃ hu₃_not12.2.symm hu₂_w₂ hu₃_a₁ hw₂_out,
      hw_ne_of_u_ne u₂ u₃ w₂ a₂ hu₂ hu₃ hu₃_not12.2.symm hu₂_w₂ hu₃_a₂ hw₂_out,
      hw_ne_of_u_ne u₂ u₄ w₂ b₁ hu₂ hu₄ hu₄_not12.2.symm hu₂_w₂ hu₄_b₁ hw₂_out,
      hw_ne_of_u_ne u₂ u₄ w₂ b₂ hu₂ hu₄ hu₄_not12.2.symm hu₂_w₂ hu₄_b₂ hw₂_out⟩,
    ⟨ha_ne, hw_ne_of_u_ne u₃ u₄ a₁ b₁ hu₃ hu₄ hu₃₄_ne hu₃_a₁ hu₄_b₁ ha₁_out,
      hw_ne_of_u_ne u₃ u₄ a₁ b₂ hu₃ hu₄ hu₃₄_ne hu₃_a₁ hu₄_b₂ ha₁_out⟩,
    ⟨hw_ne_of_u_ne u₃ u₄ a₂ b₁ hu₃ hu₄ hu₃₄_ne hu₃_a₂ hu₄_b₁ ha₂_out,
      hw_ne_of_u_ne u₃ u₄ a₂ b₂ hu₃ hu₄ hu₃₄_ne hu₃_a₂ hu₄_b₂ ha₂_out⟩,
    hb_ne⟩

/-- Unconditional elimination of `|V| = 10`. -/
private lemma card_ne_10 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hex : ∃ v, 3 < G.degree v)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcub_nb : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hmaj : 2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card)
    (h2d1 : ∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) :
    Fintype.card V ≠ 10 := by
  intro hcard10
  have hdeg4 : ∀ v, 3 < G.degree v → G.degree v = 4 := by
    intro v hv; have := h2d1 v hv; omega
  obtain ⟨hsplit, h3H, _, _⟩ := cubic_stratification_bounds hmin hindep hcub_nb hc4 hmaj
  set T := Finset.univ.filter (fun x => G.degree x = 3)
  set H := Finset.univ.filter (fun x => 3 < G.degree x)
  have heven_T : Even T.card := even_T_of_deg4_on_H hmin hdeg4
  obtain ⟨v_ex, hv_ex⟩ := hex
  have hH_pos : 0 < H.card := Finset.card_pos.mpr ⟨v_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ex⟩⟩
  have hH_card2 : H.card = 2 := by
    rcases heven_T with ⟨k, hk⟩
    omega
  obtain ⟨v₀, v₁, hv01_ne, hH_eq⟩ := Finset.card_eq_two.mp hH_card2
  have hv₀_mem : v₀ ∈ H := hH_eq ▸ Finset.mem_insert_self v₀ {v₁}
  have hv₁_mem : v₁ ∈ H := hH_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
  have hv₀_gt : 3 < G.degree v₀ := (Finset.mem_filter.mp hv₀_mem).2
  have hv₁_gt : 3 < G.degree v₁ := (Finset.mem_filter.mp hv₁_mem).2
  have hv₀_4 : G.degree v₀ = 4 := hdeg4 v₀ hv₀_gt
  have hv₁_4 : G.degree v₁ = 4 := hdeg4 v₁ hv₁_gt
  have htri_full : ∀ v, G.degree v = 4 →
      ((G.neighborFinset v).filter
        (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card = 4 := by
    intro v hv4
    obtain ⟨⟨m, hm⟩, hb2⟩ := high_deg_b2_matching_bound hindep hc4 v (by omega)
    have hle : ((G.neighborFinset v).filter
        (fun u => (G.neighborFinset u ∩ G.neighborFinset v).Nonempty)).card ≤ 4 := by
      calc _ ≤ (G.neighborFinset v).card := Finset.card_filter_le _ _
        _ = 4 := (G.card_neighborFinset_eq_degree v).trans hv4
    omega
  obtain ⟨u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄, hnd9, hNv₀, hNu₁, hNu₂, hNu₃, hNu₄⟩ :=
    deg4_two_bowties_decomp hindep hc4 v₀ hv₀_4 (htri_full v₀ hv₀_4)
  -- Show v₁ is outside all 9 vertices of B_2(v₀)
  have hv1_not_v0 : v₁ ≠ v₀ := hv01_ne.symm
  have hv1_not_N1 : ¬ G.Adj v₀ v₁ := by
    intro hadj
    rcases hindep hadj with h | h <;> omega
  have hv1_not_u : v₁ ≠ u₁ ∧ v₁ ≠ u₂ ∧ v₁ ≠ u₃ ∧ v₁ ≠ u₄ := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · intro h; apply hv1_not_N1; rw [← G.mem_neighborFinset, hNv₀, h]; simp
  have hv1_not_w : ∀ u up w : V, G.neighborFinset u = {v₀, up, w} →
      G.Adj v₀ u → G.Adj v₀ up → v₁ ≠ w := by
    intro u up w hNu hv0u hv0up hvw
    subst hvw
    have htri_v1 := htri_full v₁ hv₁_4
    have hNv1_card : (G.neighborFinset v₁).card = 4 :=
      (G.card_neighborFinset_eq_degree v₁).trans hv₁_4
    have htri_eq1 : (G.neighborFinset v₁).filter
        (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) = G.neighborFinset v₁ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hu_in_Nv1 : u ∈ G.neighborFinset v₁ := by
      rw [G.mem_neighborFinset]
      exact ((G.mem_neighborFinset u v₁).mp (by rw [hNu]; simp)).symm
    have hu_tri1 : u ∈ (G.neighborFinset v₁).filter
        (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) := by
      rwa [htri_eq1]
    obtain ⟨z, hz_int⟩ := (Finset.mem_filter.mp hu_tri1).2
    rcases Finset.mem_inter.mp hz_int with ⟨huz, hzv1⟩
    rw [hNu] at huz
    simp only [Finset.mem_insert, Finset.mem_singleton] at huz
    rcases huz with hz | hz | hz <;> subst z
    · exact hv1_not_N1 ((G.mem_neighborFinset v₁ v₀).mp hzv1).symm
    · have huv1 : G.Adj u v₁ := ((G.mem_neighborFinset v₁ u).mp hu_in_Nv1).symm
      have hupv1 : G.Adj up v₁ := ((G.mem_neighborFinset v₁ up).mp hzv1).symm
      have hup_ne_u : u ≠ up := by
        intro heq; subst heq
        have : G.Adj u u := (G.mem_neighborFinset u u).mp (by rw [hNu]; simp)
        exact G.loopless.irrefl u this
      have hv0_eq_v1 : v₀ = v₁ :=
        unique_common_nbr hc4 hup_ne_u hv0u hv0up huv1.symm hupv1.symm
      exact hv1_not_v0 hv0_eq_v1.symm
    · exact G.loopless.irrefl v₁ ((G.mem_neighborFinset v₁ v₁).mp hzv1)
  have hv0_u1 : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp (by rw [hNv₀]; simp)
  have hv0_u2 : G.Adj v₀ u₂ := (G.mem_neighborFinset v₀ u₂).mp (by rw [hNv₀]; simp)
  have hv0_u3 : G.Adj v₀ u₃ := (G.mem_neighborFinset v₀ u₃).mp (by rw [hNv₀]; simp)
  have hv0_u4 : G.Adj v₀ u₄ := (G.mem_neighborFinset v₀ u₄).mp (by rw [hNv₀]; simp)
  have hv1_ne_w1 : v₁ ≠ w₁ := hv1_not_w u₁ u₂ w₁ hNu₁ hv0_u1 hv0_u2
  have hv1_ne_w2 : v₁ ≠ w₂ := hv1_not_w u₂ u₁ w₂ hNu₂ hv0_u2 hv0_u1
  have hv1_ne_w3 : v₁ ≠ w₃ := hv1_not_w u₃ u₄ w₃ hNu₃ hv0_u3 hv0_u4
  have hv1_ne_w4 : v₁ ≠ w₄ := hv1_not_w u₄ u₃ w₄ hNu₄ hv0_u4 hv0_u3
  let M10 : List V := [v₁, v₀, u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄]
  have hnd10 : M10.Nodup := by
    dsimp only [M10]
    rw [List.nodup_cons]
    refine ⟨?_, hnd9⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨hv1_not_v0, hv1_not_u.1, hv1_not_u.2.1, hv1_not_u.2.2.1, hv1_not_u.2.2.2,
      hv1_ne_w1, hv1_ne_w2, hv1_ne_w3, hv1_ne_w4⟩
  have hpick_nd : ∀ (I : List (Fin 10)), I.Nodup →
      (I.map (fun k => M10[k.val]'(by simp [M10]))).Nodup :=
    pick_nd (by simp [M10]) hnd10
  have hpick_ne : ∀ (i j : Fin 10), i ≠ j →
      M10[i.val]'(by simp [M10]) ≠ M10[j.val]'(by simp [M10]) :=
    pick_ne (by simp [M10]) hnd10
  have hU10_univ : M10.toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard10, List.toFinset_card_of_nodup hnd10]
    simp [M10]
  have hNv₁_sub : G.neighborFinset v₁ ⊆ {w₁, w₂, w₃, w₄} := by
    intro z hz
    have hv1z : G.Adj v₁ z := (G.mem_neighborFinset v₁ z).mp hz
    have hzU : z ∈ M10.toFinset := hU10_univ ▸ Finset.mem_univ z
    simp only [M10, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
    rcases hzU with hz | hz | hz | hz | hz | hz | hz | hz | hz | hz <;> subst z
    · exact absurd hv1z (G.loopless.irrefl v₁)
    · exact absurd hv1z.symm hv1_not_N1
    · have hm := (G.mem_neighborFinset u₁ v₁).mpr hv1z.symm
      rw [hNu₁] at hm; simp [hv1_not_v0, hv1_not_u.2.1, hv1_ne_w1] at hm
    · have hm := (G.mem_neighborFinset u₂ v₁).mpr hv1z.symm
      rw [hNu₂] at hm; simp [hv1_not_v0, hv1_not_u.1, hv1_ne_w2] at hm
    · have hm := (G.mem_neighborFinset u₃ v₁).mpr hv1z.symm
      rw [hNu₃] at hm; simp [hv1_not_v0, hv1_not_u.2.2.2, hv1_ne_w3] at hm
    · have hm := (G.mem_neighborFinset u₄ v₁).mpr hv1z.symm
      rw [hNu₄] at hm; simp [hv1_not_v0, hv1_not_u.2.2.1, hv1_ne_w4] at hm
    · simp
    · simp
    · simp
    · simp
  have hW_card : ({w₁, w₂, w₃, w₄} : Finset V).card = 4 := by
    have hndW : ([w₁, w₂, w₃, w₄] : List V).Nodup := by
      simpa [M10] using hpick_nd [6, 7, 8, 9] (by decide)
    have htf : ([w₁, w₂, w₃, w₄] : List V).toFinset = {w₁, w₂, w₃, w₄} := by
      ext z; simp
    rw [← htf, List.toFinset_card_of_nodup hndW]; rfl
  have hNv₁_eq : G.neighborFinset v₁ = {w₁, w₂, w₃, w₄} := by
    apply Finset.eq_of_subset_of_card_le hNv₁_sub
    rw [G.card_neighborFinset_eq_degree v₁, hv₁_4, hW_card]
  have htri_eq1 : (G.neighborFinset v₁).filter
      (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) = {w₁, w₂, w₃, w₄} := by
    have h1 := htri_full v₁ hv₁_4
    have h2 : (G.neighborFinset v₁).filter
        (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) = G.neighborFinset v₁ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [G.card_neighborFinset_eq_degree v₁, hv₁_4, h1])
    exact h2.trans hNv₁_eq
  have hu₁₂ : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp (by rw [hNu₁]; simp)
  have hu₁_w₁ : G.Adj u₁ w₁ := (G.mem_neighborFinset u₁ w₁).mp (by rw [hNu₁]; simp)
  have hu₂_w₂ : G.Adj u₂ w₂ := (G.mem_neighborFinset u₂ w₂).mp (by rw [hNu₂]; simp)
  have hnot_w12 : ¬ G.Adj w₁ w₂ := by
    intro hw12
    rcases no_c4 hc4 hu₁₂ hu₂_w₂ hw12.symm hu₁_w₁.symm with h | h
    · exact hpick_ne 2 7 (by decide) h
    · exact hpick_ne 3 6 (by decide) h
  have hw₁_tri : w₁ ∈ (G.neighborFinset v₁).filter
      (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) := by
    rw [htri_eq1]; simp
  have hw₂_tri : w₂ ∈ (G.neighborFinset v₁).filter
      (fun x => (G.neighborFinset x ∩ G.neighborFinset v₁).Nonempty) := by
    rw [htri_eq1]; simp
  obtain ⟨z₁, hz₁_int⟩ := (Finset.mem_filter.mp hw₁_tri).2
  obtain ⟨z₂, hz₂_int⟩ := (Finset.mem_filter.mp hw₂_tri).2
  rcases Finset.mem_inter.mp hz₁_int with ⟨hw₁z₁_m, hz₁_W⟩
  rcases Finset.mem_inter.mp hz₂_int with ⟨hw₂z₂_m, hz₂_W⟩
  have hw₁z₁ : G.Adj w₁ z₁ := (G.mem_neighborFinset w₁ z₁).mp hw₁z₁_m
  have hw₂z₂ : G.Adj w₂ z₂ := (G.mem_neighborFinset w₂ z₂).mp hw₂z₂_m
  rw [hNv₁_eq] at hz₁_W hz₂_W
  have hz₁_34 : z₁ = w₃ ∨ z₁ = w₄ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_W
    rcases hz₁_W with hz | hz | hz | hz
    · exact absurd (hz ▸ hw₁z₁) (G.loopless.irrefl w₁)
    · exact absurd (hz ▸ hw₁z₁) hnot_w12
    · exact Or.inl hz
    · exact Or.inr hz
  have hz₂_34 : z₂ = w₃ ∨ z₂ = w₄ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂_W
    rcases hz₂_W with hz | hz | hz | hz
    · exact absurd (hz ▸ hw₂z₂).symm hnot_w12
    · exact absurd (hz ▸ hw₂z₂) (G.loopless.irrefl w₂)
    · exact Or.inl hz
    · exact Or.inr hz
  have hv₁_w₁ : G.Adj v₁ w₁ := (G.mem_neighborFinset v₁ w₁).mp (by rw [hNv₁_eq]; simp)
  have hv₁_w₂ : G.Adj v₁ w₂ := (G.mem_neighborFinset v₁ w₂).mp (by rw [hNv₁_eq]; simp)
  have hv₁_w₃ : G.Adj v₁ w₃ := (G.mem_neighborFinset v₁ w₃).mp (by rw [hNv₁_eq]; simp)
  have hv₁_w₄ : G.Adj v₁ w₄ := (G.mem_neighborFinset v₁ w₄).mp (by rw [hNv₁_eq]; simp)
  have hz₁₂_ne : z₁ ≠ z₂ := by
    intro heq; subst heq
    have hv₁_z₁ : G.Adj v₁ z₁ := by rcases hz₁_34 with rfl | rfl <;> assumption
    rcases no_c4 hc4 hv₁_w₁ hw₁z₁ hw₂z₂.symm hv₁_w₂.symm with h | h
    · exact hv₁_z₁.ne h
    · exact hpick_ne 6 7 (by decide) h
  rcases hz₁_34 with hz₁_eq | hz₁_eq <;> subst z₁
  · have hz₂_eq : z₂ = w₄ := by rcases hz₂_34 with h | h; exact absurd h.symm hz₁₂_ne; exact h
    subst z₂
    exact hc8 (copy_eight_of_list v₀ u₁ w₁ w₃ v₁ w₄ w₂ u₂
      hv0_u1 hu₁_w₁ hw₁z₁ hv₁_w₃.symm hv₁_w₄ hw₂z₂.symm hu₂_w₂.symm hv0_u2.symm
      (by simpa [M10] using hpick_nd [1, 2, 6, 8, 0, 9, 7, 3] (by decide)))
  · have hz₂_eq : z₂ = w₃ := by rcases hz₂_34 with h | h; exact h; exact absurd h.symm hz₁₂_ne
    subst z₂
    exact hc8 (copy_eight_of_list v₀ u₁ w₁ w₄ v₁ w₃ w₂ u₂
      hv0_u1 hu₁_w₁ hw₁z₁ hv₁_w₄.symm hv₁_w₃ hw₂z₂.symm hu₂_w₂.symm hv0_u2.symm
      (by simpa [M10] using hpick_nd [1, 2, 6, 9, 0, 8, 7, 3] (by decide)))

/-- Helper for `(|V| = 11, m = 2)` when `A₁ ∩ A₂ = {w_a}` (symmetric across the `4` choices of `w_a`). -/
private lemma eight_cycle_of_m2_inter1 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hcard11 : Fintype.card V = 11)
    (r₁ r₂ v₀ ua ub uc ud wa wb wc wd : V)
    (hnd : ([r₁, r₂, v₀, ua, ub, uc, ud, wa, wb, wc, wd] : List V).Nodup)
    (hdeg_w : ∀ x, x ∈ ({wa, wb, wc, wd} : Finset V) → G.degree x = 3)
    (hNv₀ : G.neighborFinset v₀ = {ua, ub, uc, ud})
    (hNua : G.neighborFinset ua = {v₀, ub, wa})
    (hNub : G.neighborFinset ub = {v₀, ua, wb})
    (hNuc : G.neighborFinset uc = {v₀, ud, wc})
    (hNud : G.neighborFinset ud = {v₀, uc, wd})
    (hr₁₂ : G.Adj r₁ r₂)
    (A₁ A₂ : Finset V)
    (hA₁_def : A₁ = (G.neighborFinset r₁).erase r₂)
    (hA₂_def : A₂ = (G.neighborFinset r₂).erase r₁)
    (hA₁_sub : A₁ ⊆ {wa, wb, wc, wd})
    (hA₂_sub : A₂ ⊆ {wa, wb, wc, wd})
    (hA₁_card : A₁.card = 2)
    (hA₂_card : A₂.card = 2)
    (hinter : A₁ ∩ A₂ = {wa}) :
    False := by
  let M : List V := [r₁, r₂, v₀, ua, ub, uc, ud, wa, wb, wc, wd]
  have hpick_nd : ∀ (I : List (Fin 11)), I.Nodup →
      (I.map (fun k => M[k.val]'(by simp [M]))).Nodup :=
    pick_nd (by simp [M]) hnd
  have hpick_ne : ∀ (i j : Fin 11), i ≠ j →
      M[i.val]'(by simp [M]) ≠ M[j.val]'(by simp [M]) :=
    pick_ne (by simp [M]) hnd
  have hM_univ : M.toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard11, List.toFinset_card_of_nodup hnd]
    rfl
  have hwa_A₁ : wa ∈ A₁ :=
    (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self wa)).1
  have hwa_A₂ : wa ∈ A₂ :=
    (Finset.mem_inter.mp (hinter ▸ Finset.mem_singleton_self wa)).2
  have hcard_er1 : (A₁.erase wa).card = 1 := by
    rw [Finset.card_erase_of_mem hwa_A₁, hA₁_card]
  have hcard_er2 : (A₂.erase wa).card = 1 := by
    rw [Finset.card_erase_of_mem hwa_A₂, hA₂_card]
  obtain ⟨y₁, hy₁_eq⟩ := Finset.card_eq_one.mp hcard_er1
  obtain ⟨y₂, hy₂_eq⟩ := Finset.card_eq_one.mp hcard_er2
  have hy₁_er : y₁ ∈ A₁.erase wa := hy₁_eq ▸ Finset.mem_singleton_self y₁
  have hy₂_er : y₂ ∈ A₂.erase wa := hy₂_eq ▸ Finset.mem_singleton_self y₂
  have hy₁_A₁ : y₁ ∈ A₁ := Finset.mem_of_mem_erase hy₁_er
  have hy₂_A₂ : y₂ ∈ A₂ := Finset.mem_of_mem_erase hy₂_er
  have hy₁_ne_wa : y₁ ≠ wa := (Finset.mem_erase.mp hy₁_er).1
  have hy₂_ne_wa : y₂ ≠ wa := (Finset.mem_erase.mp hy₂_er).1
  have hy₁₂_ne : y₁ ≠ y₂ := by
    intro heq; subst heq
    have hm : y₁ ∈ A₁ ∩ A₂ := Finset.mem_inter.mpr ⟨hy₁_A₁, hy₂_A₂⟩
    rw [hinter, Finset.mem_singleton] at hm
    exact hy₁_ne_wa hm
  have hy₁_3 : y₁ ∈ ({wb, wc, wd} : Finset V) := by
    have hm := hA₁_sub hy₁_A₁
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h
    · exact absurd h hy₁_ne_wa
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hy₂_3 : y₂ ∈ ({wb, wc, wd} : Finset V) := by
    have hm := hA₂_sub hy₂_A₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    rcases hm with h | h | h | h
    · exact absurd h hy₂_ne_wa
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  let W3 : Finset V := {wb, wc, wd}
  have hW3_card : W3.card = 3 := by
    have hnd3 : ([wb, wc, wd] : List V).Nodup := by
      simpa [M] using hpick_nd [8, 9, 10] (by decide)
    have htf : ([wb, wc, wd] : List V).toFinset = W3 := by ext x; simp [W3]
    rw [← htf, List.toFinset_card_of_nodup hnd3]; rfl
  have hy_sub3 : ({y₁, y₂} : Finset V) ⊆ W3 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hcs3 : (W3 \ {y₁, y₂}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hy_sub3, hW3_card, Finset.card_pair hy₁₂_ne]
  obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hcs3
  have hz_s : z ∈ W3 \ {y₁, y₂} := hz_eq ▸ Finset.mem_singleton_self z
  have hz_W3 : z ∈ W3 := (Finset.mem_sdiff.mp hz_s).1
  have hz_ne_y : z ≠ y₁ ∧ z ≠ y₂ := by
    have h := (Finset.mem_sdiff.mp hz_s).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h; exact h
  have hW3_eq_zy : W3 = {z, y₁, y₂} := by
    ext x
    constructor
    · intro hx
      by_cases hxy : x ∈ ({y₁, y₂} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxy ⊢; tauto
      · have hxs : x ∈ W3 \ {y₁, y₂} := Finset.mem_sdiff.mpr ⟨hx, hxy⟩
        rw [hz_eq, Finset.mem_singleton] at hxs
        simp [hxs]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hz_W3
      · exact hy₁_3
      · exact hy₂_3
  have hz_ne_wa : z ≠ wa := by
    have hz_c := hz_W3
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_c
    rcases hz_c with hz | hz | hz <;> subst z
    · exact hpick_ne 8 7 (by decide)
    · exact hpick_ne 9 7 (by decide)
    · exact hpick_ne 10 7 (by decide)
  have hr₁_wa : G.Adj r₁ wa :=
    (G.mem_neighborFinset r₁ wa).mp (Finset.mem_of_mem_erase (hA₁_def ▸ hwa_A₁))
  have hr₂_wa : G.Adj r₂ wa :=
    (G.mem_neighborFinset r₂ wa).mp (Finset.mem_of_mem_erase (hA₂_def ▸ hwa_A₂))
  have hr₁_y₁ : G.Adj r₁ y₁ :=
    (G.mem_neighborFinset r₁ y₁).mp (Finset.mem_of_mem_erase (hA₁_def ▸ hy₁_A₁))
  have hr₂_y₂ : G.Adj r₂ y₂ :=
    (G.mem_neighborFinset r₂ y₂).mp (Finset.mem_of_mem_erase (hA₂_def ▸ hy₂_A₂))
  have hv0_ua : G.Adj v₀ ua := (G.mem_neighborFinset v₀ ua).mp (by rw [hNv₀]; simp)
  have hv0_ub : G.Adj v₀ ub := (G.mem_neighborFinset v₀ ub).mp (by rw [hNv₀]; simp)
  have hua_wa : G.Adj ua wa := (G.mem_neighborFinset ua wa).mp (by rw [hNua]; simp)
  have hub_wb : G.Adj ub wb := (G.mem_neighborFinset ub wb).mp (by rw [hNub]; simp)
  have huc_wc : G.Adj uc wc := (G.mem_neighborFinset uc wc).mp (by rw [hNuc]; simp)
  have hud_wd : G.Adj ud wd := (G.mem_neighborFinset ud wd).mp (by rw [hNud]; simp)
  have hNwa_eq : G.neighborFinset wa = {ua, r₁, r₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [G.mem_neighborFinset]
      rcases hx with rfl | rfl | rfl
      · exact hua_wa.symm
      · exact hr₁_wa.symm
      · exact hr₂_wa.symm
    · have hnd_uar : ([ua, r₁, r₂] : List V).Nodup := by
        simpa [M] using hpick_nd [3, 0, 1] (by decide)
      have htf : ([ua, r₁, r₂] : List V).toFinset = {ua, r₁, r₂} := by ext x; simp
      rw [G.card_neighborFinset_eq_degree wa, hdeg_w wa (by simp),
        ← htf, List.toFinset_card_of_nodup hnd_uar]
      rfl
  have hnot_waz : ¬ G.Adj wa z := by
    intro hadj
    have hm : z ∈ G.neighborFinset wa := (G.mem_neighborFinset wa z).mpr hadj
    rw [hNwa_eq] at hm
    have hz_c := hz_W3
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_c hm
    rcases hz_c with hz | hz | hz <;> subst z
    · rcases hm with h | h | h
      · exact hpick_ne 8 3 (by decide) h
      · exact hpick_ne 8 0 (by decide) h
      · exact hpick_ne 8 1 (by decide) h
    · rcases hm with h | h | h
      · exact hpick_ne 9 3 (by decide) h
      · exact hpick_ne 9 0 (by decide) h
      · exact hpick_ne 9 1 (by decide) h
    · rcases hm with h | h | h
      · exact hpick_ne 10 3 (by decide) h
      · exact hpick_ne 10 0 (by decide) h
      · exact hpick_ne 10 1 (by decide) h
  have hA₁_eq : A₁ = {wa, y₁} := by
    ext x
    constructor
    · intro hx
      by_cases hxw : x = wa
      · simp [hxw]
      · have hxe : x ∈ A₁.erase wa := Finset.mem_erase.mpr ⟨hxw, hx⟩
        rw [hy₁_eq, Finset.mem_singleton] at hxe; simp [hxe]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have hA₂_eq : A₂ = {wa, y₂} := by
    ext x
    constructor
    · intro hx
      by_cases hxw : x = wa
      · simp [hxw]
      · have hxe : x ∈ A₂.erase wa := Finset.mem_erase.mpr ⟨hxw, hx⟩
        rw [hy₂_eq, Finset.mem_singleton] at hxe; simp [hxe]
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
  have hz_ne_r1 : z ≠ r₁ := by
    have hz_c := hz_W3
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_c
    rcases hz_c with hz | hz | hz <;> subst z
    · exact hpick_ne 8 0 (by decide)
    · exact hpick_ne 9 0 (by decide)
    · exact hpick_ne 10 0 (by decide)
  have hz_ne_r2 : z ≠ r₂ := by
    have hz_c := hz_W3
    simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_c
    rcases hz_c with hz | hz | hz <;> subst z
    · exact hpick_ne 8 1 (by decide)
    · exact hpick_ne 9 1 (by decide)
    · exact hpick_ne 10 1 (by decide)
  have hnot_r1z : ¬ G.Adj r₁ z := by
    intro hadj
    have hm : z ∈ A₁ := by
      rw [hA₁_def]; exact Finset.mem_erase.mpr ⟨hz_ne_r2, (G.mem_neighborFinset r₁ z).mpr hadj⟩
    rw [hA₁_eq] at hm
    simp [hz_ne_wa, hz_ne_y.1] at hm
  have hnot_r2z : ¬ G.Adj r₂ z := by
    intro hadj
    have hm : z ∈ A₂ := by
      rw [hA₂_def]; exact Finset.mem_erase.mpr ⟨hz_ne_r1, (G.mem_neighborFinset r₂ z).mpr hadj⟩
    rw [hA₂_eq] at hm
    simp [hz_ne_wa, hz_ne_y.2] at hm
  -- Helper proving G.Adj z y₁ ∧ G.Adj z y₂ once z's unique N1-parent uz is identified
  have hz_adj_y : ∀ uz : V, G.Adj uz z →
      (∀ u ∈ ({v₀, ua, ub, uc, ud} : Finset V), G.Adj u z → u = uz) →
      G.Adj z y₁ ∧ G.Adj z y₂ := by
    intro uz huzz huz_only
    have huz_in : uz ∈ G.neighborFinset z := (G.mem_neighborFinset z uz).mpr huzz.symm
    have hsub_y : (G.neighborFinset z).erase uz ⊆ {y₁, y₂} := by
      intro x hx
      rcases Finset.mem_erase.mp hx with ⟨hx_ne_uz, hzx_m⟩
      have hzx : G.Adj z x := (G.mem_neighborFinset z x).mp hzx_m
      have hxU : x ∈ M.toFinset := hM_univ ▸ Finset.mem_univ x
      simp only [M, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hxU
      rcases hxU with hx0 | hx0 | hx0 | hx0 | hx0 | hx0 | hx0 | hx0 | hx0 | hx0 | hx0
      · exact absurd (hx0 ▸ hzx).symm hnot_r1z
      · exact absurd (hx0 ▸ hzx).symm hnot_r2z
      · exact absurd (huz_only x (by simp [hx0]) hzx.symm) hx_ne_uz
      · exact absurd (huz_only x (by simp [hx0]) hzx.symm) hx_ne_uz
      · exact absurd (huz_only x (by simp [hx0]) hzx.symm) hx_ne_uz
      · exact absurd (huz_only x (by simp [hx0]) hzx.symm) hx_ne_uz
      · exact absurd (huz_only x (by simp [hx0]) hzx.symm) hx_ne_uz
      · exact absurd (hx0 ▸ hzx).symm hnot_waz
      · have hxW3 : x ∈ W3 := by simp [W3, hx0]
        rw [hW3_eq_zy] at hxW3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW3
        rcases hxW3 with hxz | hxy1 | hxy2
        · exact absurd (hxz ▸ hzx) (G.loopless.irrefl z)
        · simp [hxy1]
        · simp [hxy2]
      · have hxW3 : x ∈ W3 := by simp [W3, hx0]
        rw [hW3_eq_zy] at hxW3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW3
        rcases hxW3 with hxz | hxy1 | hxy2
        · exact absurd (hxz ▸ hzx) (G.loopless.irrefl z)
        · simp [hxy1]
        · simp [hxy2]
      · have hxW3 : x ∈ W3 := by simp [W3, hx0]
        rw [hW3_eq_zy] at hxW3
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxW3
        rcases hxW3 with hxz | hxy1 | hxy2
        · exact absurd (hxz ▸ hzx) (G.loopless.irrefl z)
        · simp [hxy1]
        · simp [hxy2]
    have hz_deg3 : G.degree z = 3 := by
      apply hdeg_w z
      simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_W3 ⊢
      tauto
    have heq_y : (G.neighborFinset z).erase uz = {y₁, y₂} := by
      apply Finset.eq_of_subset_of_card_le hsub_y
      rw [Finset.card_erase_of_mem huz_in, G.card_neighborFinset_eq_degree z, hz_deg3,
        Finset.card_pair hy₁₂_ne]
    have hm1 : y₁ ∈ (G.neighborFinset z).erase uz := by rw [heq_y]; simp
    have hm2 : y₂ ∈ (G.neighborFinset z).erase uz := by rw [heq_y]; simp
    exact ⟨(G.mem_neighborFinset z y₁).mp (Finset.mem_of_mem_erase hm1),
      (G.mem_neighborFinset z y₂).mp (Finset.mem_of_mem_erase hm2)⟩
  -- Split on which of {wb, wc, wd} z is
  have hz_cases := hz_W3
  simp only [W3, Finset.mem_insert, Finset.mem_singleton] at hz_cases
  rcases hz_cases with hzw | hzw | hzw <;> subst z
  · -- z = wb
    have hwb_only : ∀ u ∈ ({v₀, ua, ub, uc, ud} : Finset V), G.Adj u wb → u = ub := by
      intro u hu hadj
      have hm : wb ∈ G.neighborFinset u := (G.mem_neighborFinset u wb).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu <;> subst u
      · rw [hNv₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact absurd h (hpick_ne 8 3 (by decide))
        · exact absurd h (hpick_ne 8 4 (by decide))
        · exact absurd h (hpick_ne 8 5 (by decide))
        · exact absurd h (hpick_ne 8 6 (by decide))
      · rw [hNua] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 8 2 (by decide))
        · exact absurd h (hpick_ne 8 4 (by decide))
        · exact absurd h (hpick_ne 8 7 (by decide))
      · rfl
      · rw [hNuc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 8 2 (by decide))
        · exact absurd h (hpick_ne 8 6 (by decide))
        · exact absurd h (hpick_ne 8 9 (by decide))
      · rw [hNud] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 8 2 (by decide))
        · exact absurd h (hpick_ne 8 5 (by decide))
        · exact absurd h (hpick_ne 8 10 (by decide))
    obtain ⟨hwb_y1, _⟩ := hz_adj_y ub hub_wb hwb_only
    have hy1_cd : y₁ = wc ∨ y₁ = wd := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁_3
      rcases hy₁_3 with h | h | h
      · exact absurd h.symm hz_ne_y.1
      · exact Or.inl h
      · exact Or.inr h
    rcases hy1_cd with hy1 | hy1 <;> subst y₁
    · exact hc8 (copy_eight_of_list v₀ ub wb wc r₁ r₂ wa ua
        hv0_ub hub_wb hwb_y1 hr₁_y₁.symm hr₁₂ hr₂_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 9, 0, 1, 7, 3] (by decide)))
    · exact hc8 (copy_eight_of_list v₀ ub wb wd r₁ r₂ wa ua
        hv0_ub hub_wb hwb_y1 hr₁_y₁.symm hr₁₂ hr₂_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 10, 0, 1, 7, 3] (by decide)))
  · -- z = wc
    have hwc_only : ∀ u ∈ ({v₀, ua, ub, uc, ud} : Finset V), G.Adj u wc → u = uc := by
      intro u hu hadj
      have hm : wc ∈ G.neighborFinset u := (G.mem_neighborFinset u wc).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu <;> subst u
      · rw [hNv₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact absurd h (hpick_ne 9 3 (by decide))
        · exact absurd h (hpick_ne 9 4 (by decide))
        · exact absurd h (hpick_ne 9 5 (by decide))
        · exact absurd h (hpick_ne 9 6 (by decide))
      · rw [hNua] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 9 2 (by decide))
        · exact absurd h (hpick_ne 9 4 (by decide))
        · exact absurd h (hpick_ne 9 7 (by decide))
      · rw [hNub] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 9 2 (by decide))
        · exact absurd h (hpick_ne 9 3 (by decide))
        · exact absurd h (hpick_ne 9 8 (by decide))
      · rfl
      · rw [hNud] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 9 2 (by decide))
        · exact absurd h (hpick_ne 9 5 (by decide))
        · exact absurd h (hpick_ne 9 10 (by decide))
    obtain ⟨hwc_y1, hwc_y2⟩ := hz_adj_y uc huc_wc hwc_only
    have hwb_in_zy : wb ∈ ({wc, y₁, y₂} : Finset V) := hW3_eq_zy ▸ (by simp [W3])
    have hwd_in_zy : wd ∈ ({wc, y₁, y₂} : Finset V) := hW3_eq_zy ▸ (by simp [W3])
    have hwb_y : wb = y₁ ∨ wb = y₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwb_in_zy
      rcases hwb_in_zy with h | h | h
      · exact absurd h (hpick_ne 8 9 (by decide))
      · exact Or.inl h
      · exact Or.inr h
    have hwd_y : wd = y₁ ∨ wd = y₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwd_in_zy
      rcases hwd_in_zy with h | h | h
      · exact absurd h (hpick_ne 10 9 (by decide))
      · exact Or.inl h
      · exact Or.inr h
    have hwc_wb : G.Adj wc wb := by rcases hwb_y with h | h <;> (rw [h]; assumption)
    have hwc_wd : G.Adj wc wd := by rcases hwd_y with h | h <;> (rw [h]; assumption)
    rcases hwd_y with hwd1 | hwd2
    · exact hc8 (copy_eight_of_list v₀ ub wb wc wd r₁ wa ua
        hv0_ub hub_wb hwc_wb.symm hwc_wd (hwd1 ▸ hr₁_y₁).symm hr₁_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 9, 10, 0, 7, 3] (by decide)))
    · exact hc8 (copy_eight_of_list v₀ ub wb wc wd r₂ wa ua
        hv0_ub hub_wb hwc_wb.symm hwc_wd (hwd2 ▸ hr₂_y₂).symm hr₂_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 9, 10, 1, 7, 3] (by decide)))
  · -- z = wd
    have hwd_only : ∀ u ∈ ({v₀, ua, ub, uc, ud} : Finset V), G.Adj u wd → u = ud := by
      intro u hu hadj
      have hm : wd ∈ G.neighborFinset u := (G.mem_neighborFinset u wd).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu | hu <;> subst u
      · rw [hNv₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact absurd h (hpick_ne 10 3 (by decide))
        · exact absurd h (hpick_ne 10 4 (by decide))
        · exact absurd h (hpick_ne 10 5 (by decide))
        · exact absurd h (hpick_ne 10 6 (by decide))
      · rw [hNua] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 10 2 (by decide))
        · exact absurd h (hpick_ne 10 4 (by decide))
        · exact absurd h (hpick_ne 10 7 (by decide))
      · rw [hNub] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 10 2 (by decide))
        · exact absurd h (hpick_ne 10 3 (by decide))
        · exact absurd h (hpick_ne 10 8 (by decide))
      · rw [hNuc] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 10 2 (by decide))
        · exact absurd h (hpick_ne 10 6 (by decide))
        · exact absurd h (hpick_ne 10 9 (by decide))
      · rfl
    obtain ⟨hwd_y1, hwd_y2⟩ := hz_adj_y ud hud_wd hwd_only
    have hwb_in_zy : wb ∈ ({wd, y₁, y₂} : Finset V) := hW3_eq_zy ▸ (by simp [W3])
    have hwc_in_zy : wc ∈ ({wd, y₁, y₂} : Finset V) := hW3_eq_zy ▸ (by simp [W3])
    have hwb_y : wb = y₁ ∨ wb = y₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwb_in_zy
      rcases hwb_in_zy with h | h | h
      · exact absurd h (hpick_ne 8 10 (by decide))
      · exact Or.inl h
      · exact Or.inr h
    have hwc_y : wc = y₁ ∨ wc = y₂ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hwc_in_zy
      rcases hwc_in_zy with h | h | h
      · exact absurd h (hpick_ne 9 10 (by decide))
      · exact Or.inl h
      · exact Or.inr h
    have hwd_wb : G.Adj wd wb := by rcases hwb_y with h | h <;> (rw [h]; assumption)
    have hwd_wc : G.Adj wd wc := by rcases hwc_y with h | h <;> (rw [h]; assumption)
    rcases hwc_y with hwc1 | hwc2
    · exact hc8 (copy_eight_of_list v₀ ub wb wd wc r₁ wa ua
        hv0_ub hub_wb hwd_wb.symm hwd_wc (hwc1 ▸ hr₁_y₁).symm hr₁_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 10, 9, 0, 7, 3] (by decide)))
    · exact hc8 (copy_eight_of_list v₀ ub wb wd wc r₂ wa ua
        hv0_ub hub_wb hwd_wb.symm hwd_wc (hwc2 ▸ hr₂_y₂).symm hr₂_wa hua_wa.symm hv0_ua.symm
        (by simpa [M] using hpick_nd [2, 4, 8, 10, 9, 1, 7, 3] (by decide)))

/-- Unconditional elimination of `|V| = 11`. -/
private lemma card_ne_11 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hex : ∃ v, 3 < G.degree v)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcub_nb : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hmaj : 2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card)
    (h2d1 : ∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V) :
    Fintype.card V ≠ 11 := by
  intro hcard11
  have hdeg4 : ∀ v, 3 < G.degree v → G.degree v = 4 := by
    intro v hv
    have hle5 : G.degree v ≤ 5 := by have := h2d1 v hv; omega
    by_cases hv5 : G.degree v = 5
    · have h12 := odd_high_deg_bound hindep hc4 v hv ⟨2, by omega⟩
      omega
    · omega
  obtain ⟨hsplit, h3H, hT2_le, hsum_HT⟩ := cubic_stratification_bounds hmin hindep hcub_nb hc4 hmaj
  set T := Finset.univ.filter (fun x => G.degree x = 3)
  set H := Finset.univ.filter (fun x => 3 < G.degree x)
  set T2 := Finset.univ.filter (fun u => G.degree u = 3 ∧ 2 = (G.neighborFinset u ∩ H).card)
  have heven_T : Even T.card := even_T_of_deg4_on_H hmin hdeg4
  obtain ⟨v_ex, hv_ex⟩ := hex
  have hH_pos : 0 < H.card := Finset.card_pos.mpr ⟨v_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ex⟩⟩
  have hH_1_or_3 : H.card = 1 ∨ H.card = 3 := by
    rcases heven_T with ⟨k, hk⟩
    omega
  have hH_card1 : H.card = 1 := by
    rcases hH_1_or_3 with h1 | h3
    · exact h1
    · exfalso
      have hT8 : T.card = 8 := by omega
      have hpow3 : (H.powersetCard 2).card = 3 := by
        rw [Finset.card_powersetCard, h3]; rfl
      have hsum12 : (∑ v ∈ H, G.degree v) = 12 := by
        calc (∑ v ∈ H, G.degree v) = ∑ _v ∈ H, 4 :=
              Finset.sum_congr rfl (fun v hv => hdeg4 v (Finset.mem_filter.mp hv).2)
          _ = 12 := by rw [Finset.sum_const, smul_eq_mul, h3]
      omega
  obtain ⟨v₀, hH_eq⟩ := Finset.card_eq_one.mp hH_card1
  have hv₀_mem : v₀ ∈ H := hH_eq ▸ Finset.mem_singleton_self v₀
  have hv₀_gt : 3 < G.degree v₀ := (Finset.mem_filter.mp hv₀_mem).2
  have hv₀_4 : G.degree v₀ = 4 := hdeg4 v₀ hv₀_gt
  have hdeg3_ne : ∀ x : V, x ≠ v₀ → G.degree x = 3 := by
    intro x hx
    have hge3 := hmin x
    by_contra hne3
    have hxH : x ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩
    rw [hH_eq, Finset.mem_singleton] at hxH
    exact hx hxH
  obtain ⟨⟨m_tri, hm_tri⟩, hb2⟩ := high_deg_b2_matching_bound hindep hc4 v₀ hv₀_gt
  set triNbrs := (G.neighborFinset v₀).filter
    (fun u => (G.neighborFinset u ∩ G.neighborFinset v₀).Nonempty)
  have htri_le4 : triNbrs.card ≤ 4 := by
    calc triNbrs.card ≤ (G.neighborFinset v₀).card := Finset.card_filter_le _ _
      _ = 4 := (G.card_neighborFinset_eq_degree v₀).trans hv₀_4
  have htri_2_or_4 : triNbrs.card = 2 ∨ triNbrs.card = 4 := by omega
  rcases htri_2_or_4 with htri2 | htri4
  · -- Case m = 1: triNbrs.card = 2
    obtain ⟨u₁, u₂, u₃, u₄, w₁, w₂, a₁, a₂, b₁, b₂, hnd11,
      hNv₀, hNu₁, hNu₂, hNu₃, hNu₄⟩ := deg4_one_bowtie_decomp hindep hc4 v₀ hv₀_4 htri2
    let M11 : List V := [v₀, u₁, u₂, u₃, u₄, w₁, w₂, a₁, a₂, b₁, b₂]
    have hpick_nd : ∀ (I : List (Fin 11)), I.Nodup →
        (I.map (fun k => M11[k.val]'(by simp [M11]))).Nodup :=
      pick_nd (by simp [M11]) hnd11
    have hpick_ne : ∀ (i j : Fin 11), i ≠ j →
        M11[i.val]'(by simp [M11]) ≠ M11[j.val]'(by simp [M11]) :=
      pick_ne (by simp [M11]) hnd11
    have hM11_univ : M11.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard11, List.toFinset_card_of_nodup hnd11]
      rfl
    have hv0_u1 : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp (by rw [hNv₀]; simp)
    have hv0_u2 : G.Adj v₀ u₂ := (G.mem_neighborFinset v₀ u₂).mp (by rw [hNv₀]; simp)
    have hu₁₂ : G.Adj u₁ u₂ := (G.mem_neighborFinset u₁ u₂).mp (by rw [hNu₁]; simp)
    have hu₁_w₁ : G.Adj u₁ w₁ := (G.mem_neighborFinset u₁ w₁).mp (by rw [hNu₁]; simp)
    have hu₂_w₂ : G.Adj u₂ w₂ := (G.mem_neighborFinset u₂ w₂).mp (by rw [hNu₂]; simp)
    have hu₃_a₁ : G.Adj u₃ a₁ := (G.mem_neighborFinset u₃ a₁).mp (by rw [hNu₃]; simp)
    have hu₃_a₂ : G.Adj u₃ a₂ := (G.mem_neighborFinset u₃ a₂).mp (by rw [hNu₃]; simp)
    have hu₄_b₁ : G.Adj u₄ b₁ := (G.mem_neighborFinset u₄ b₁).mp (by rw [hNu₄]; simp)
    have hu₄_b₂ : G.Adj u₄ b₂ := (G.mem_neighborFinset u₄ b₂).mp (by rw [hNu₄]; simp)
    have hnot_w12 : ¬ G.Adj w₁ w₂ := by
      intro hw12
      rcases no_c4 hc4 hu₁₂ hu₂_w₂ hw12.symm hu₁_w₁.symm with h | h
      · exact hpick_ne 1 6 (by decide) h
      · exact hpick_ne 2 5 (by decide) h
    -- Helper: for wi ∈ {w₁, w₂} paired with ui, wi has 1 neighbor in {a₁, a₂} and 1 in {b₁, b₂}
    have hwi_ab : ∀ wi ui : V, wi ≠ v₀ → u₃ ≠ wi → u₄ ≠ wi → G.Adj ui wi →
        (∀ x ∈ ({v₀, u₁, u₂, u₃, u₄} : Finset V), G.Adj x wi → x = ui) →
        (∀ x ∈ ({w₁, w₂} : Finset V), ¬ G.Adj wi x) →
        ∃ ia ∈ ({a₁, a₂} : Finset V), ∃ ib ∈ ({b₁, b₂} : Finset V),
          G.Adj wi ia ∧ G.Adj wi ib := by
      intro wi ui hwi_ne_v0 hu3_ne_wi hu4_ne_wi hui_wi hui_only hwi_not_w
      have hui_in : ui ∈ G.neighborFinset wi := (G.mem_neighborFinset wi ui).mpr hui_wi.symm
      have hsub_ab : (G.neighborFinset wi).erase ui ⊆ {a₁, a₂, b₁, b₂} := by
        intro z hz
        rcases Finset.mem_erase.mp hz with ⟨hz_ne_ui, hwiz_m⟩
        have hwiz : G.Adj wi z := (G.mem_neighborFinset wi z).mp hwiz_m
        have hzU : z ∈ M11.toFinset := hM11_univ ▸ Finset.mem_univ z
        simp only [M11, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
        rcases hzU with hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0
        · exact absurd (hui_only z (by simp [hz0]) hwiz.symm) hz_ne_ui
        · exact absurd (hui_only z (by simp [hz0]) hwiz.symm) hz_ne_ui
        · exact absurd (hui_only z (by simp [hz0]) hwiz.symm) hz_ne_ui
        · exact absurd (hui_only z (by simp [hz0]) hwiz.symm) hz_ne_ui
        · exact absurd (hui_only z (by simp [hz0]) hwiz.symm) hz_ne_ui
        · exact absurd hwiz (hwi_not_w z (by simp [hz0]))
        · exact absurd hwiz (hwi_not_w z (by simp [hz0]))
        · simp [hz0]
        · simp [hz0]
        · simp [hz0]
        · simp [hz0]
      have hcard_er : ((G.neighborFinset wi).erase ui).card = 2 := by
        rw [Finset.card_erase_of_mem hui_in, G.card_neighborFinset_eq_degree wi,
          hdeg3_ne wi hwi_ne_v0]
      obtain ⟨x, hx, y, hy, hxy_ne⟩ :=
        Finset.one_lt_card.mp (by omega : 1 < ((G.neighborFinset wi).erase ui).card)
      have hwx : G.Adj wi x := (G.mem_neighborFinset wi x).mp (Finset.mem_of_mem_erase hx)
      have hwy : G.Adj wi y := (G.mem_neighborFinset wi y).mp (Finset.mem_of_mem_erase hy)
      have hx_ab := hsub_ab hx
      have hy_ab := hsub_ab hy
      have hnot_both_a : ¬ (x ∈ ({a₁, a₂} : Finset V) ∧ y ∈ ({a₁, a₂} : Finset V)) := by
        rintro ⟨hxa, hya⟩
        have hu3x : G.Adj u₃ x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxa
          rcases hxa with h | h <;> (rw [h]; assumption)
        have hu3y : G.Adj u₃ y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hya
          rcases hya with h | h <;> (rw [h]; assumption)
        rcases no_c4 hc4 hu3x hwx.symm hwy hu3y.symm with hu3w | hxy
        · exact hu3_ne_wi hu3w
        · exact hxy_ne hxy
      have hnot_both_b : ¬ (x ∈ ({b₁, b₂} : Finset V) ∧ y ∈ ({b₁, b₂} : Finset V)) := by
        rintro ⟨hxb, hyb⟩
        have hu4x : G.Adj u₄ x := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxb
          rcases hxb with h | h <;> (rw [h]; assumption)
        have hu4y : G.Adj u₄ y := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hyb
          rcases hyb with h | h <;> (rw [h]; assumption)
        rcases no_c4 hc4 hu4x hwx.symm hwy hu4y.symm with hu4w | hxy
        · exact hu4_ne_wi hu4w
        · exact hxy_ne hxy
      have hx_split : x ∈ ({a₁, a₂} : Finset V) ∨ x ∈ ({b₁, b₂} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_ab
        rcases hx_ab with h | h | h | h
        · exact Or.inl (by simp [h])
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
        · exact Or.inr (by simp [h])
      have hy_split : y ∈ ({a₁, a₂} : Finset V) ∨ y ∈ ({b₁, b₂} : Finset V) := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy_ab
        rcases hy_ab with h | h | h | h
        · exact Or.inl (by simp [h])
        · exact Or.inl (by simp [h])
        · exact Or.inr (by simp [h])
        · exact Or.inr (by simp [h])
      rcases hx_split with hxa | hxb
      · rcases hy_split with hya | hyb
        · exact absurd ⟨hxa, hya⟩ hnot_both_a
        · exact ⟨x, hxa, y, hyb, hwx, hwy⟩
      · rcases hy_split with hya | hyb
        · exact ⟨y, hya, x, hxb, hwy, hwx⟩
        · exact absurd ⟨hxb, hyb⟩ hnot_both_b
    have hw1_only : ∀ x ∈ ({v₀, u₁, u₂, u₃, u₄} : Finset V), G.Adj x w₁ → x = u₁ := by
      intro x hx hadj
      have hm : w₁ ∈ G.neighborFinset x := (G.mem_neighborFinset x w₁).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx <;> subst x
      · rw [hNv₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact absurd h (hpick_ne 5 1 (by decide))
        · exact absurd h (hpick_ne 5 2 (by decide))
        · exact absurd h (hpick_ne 5 3 (by decide))
        · exact absurd h (hpick_ne 5 4 (by decide))
      · rfl
      · rw [hNu₂] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 5 0 (by decide))
        · exact absurd h (hpick_ne 5 1 (by decide))
        · exact absurd h (hpick_ne 5 6 (by decide))
      · rw [hNu₃] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 5 0 (by decide))
        · exact absurd h (hpick_ne 5 7 (by decide))
        · exact absurd h (hpick_ne 5 8 (by decide))
      · rw [hNu₄] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 5 0 (by decide))
        · exact absurd h (hpick_ne 5 9 (by decide))
        · exact absurd h (hpick_ne 5 10 (by decide))
    have hw2_only : ∀ x ∈ ({v₀, u₁, u₂, u₃, u₄} : Finset V), G.Adj x w₂ → x = u₂ := by
      intro x hx hadj
      have hm : w₂ ∈ G.neighborFinset x := (G.mem_neighborFinset x w₂).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx | hx <;> subst x
      · rw [hNv₀] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h | h
        · exact absurd h (hpick_ne 6 1 (by decide))
        · exact absurd h (hpick_ne 6 2 (by decide))
        · exact absurd h (hpick_ne 6 3 (by decide))
        · exact absurd h (hpick_ne 6 4 (by decide))
      · rw [hNu₁] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 6 0 (by decide))
        · exact absurd h (hpick_ne 6 2 (by decide))
        · exact absurd h (hpick_ne 6 5 (by decide))
      · rfl
      · rw [hNu₃] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 6 0 (by decide))
        · exact absurd h (hpick_ne 6 7 (by decide))
        · exact absurd h (hpick_ne 6 8 (by decide))
      · rw [hNu₄] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact absurd h (hpick_ne 6 0 (by decide))
        · exact absurd h (hpick_ne 6 9 (by decide))
        · exact absurd h (hpick_ne 6 10 (by decide))
    obtain ⟨ia, hia, ib, hib, hw1_ia, hw1_ib⟩ := hwi_ab w₁ u₁
      (hpick_ne 5 0 (by decide)) (hpick_ne 3 5 (by decide)) (hpick_ne 4 5 (by decide))
      hu₁_w₁ hw1_only (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> subst x
        · exact G.loopless.irrefl w₁
        · exact hnot_w12)
    obtain ⟨ja, hja, jb, hjb, hw2_ja, hw2_jb⟩ := hwi_ab w₂ u₂
      (hpick_ne 6 0 (by decide)) (hpick_ne 3 6 (by decide)) (hpick_ne 4 6 (by decide))
      hu₂_w₂ hw2_only (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx <;> subst x
        · exact fun h => hnot_w12 h.symm
        · exact G.loopless.irrefl w₂)
    by_cases ha_eq : ia = ja
    · subst ja
      have hb_ne : ib ≠ jb := by
        intro hb_eq; subst jb
        have hia_ne_ib : ia ≠ ib := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hia hib
          rcases hia with ha | ha <;> rcases hib with hb | hb <;> rw [ha, hb]
          · exact hpick_ne 7 9 (by decide)
          · exact hpick_ne 7 10 (by decide)
          · exact hpick_ne 8 9 (by decide)
          · exact hpick_ne 8 10 (by decide)
        rcases no_c4 hc4 hw1_ia hw2_ja.symm hw2_jb hw1_ib.symm with hw12_eq | hab_eq
        · exact hpick_ne 5 6 (by decide) hw12_eq
        · exact hia_ne_ib hab_eq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hib hjb
      rcases hib with hb1 | hb2 <;> rcases hjb with hjb1 | hjb2 <;> (subst ib; subst jb)
      · exact hb_ne rfl
      · exact hc8 (copy_eight_of_list v₀ u₁ w₁ b₁ u₄ b₂ w₂ u₂
          hv0_u1 hu₁_w₁ hw1_ib hu₄_b₁.symm hu₄_b₂ hw2_jb.symm hu₂_w₂.symm hv0_u2.symm
          (by simpa [M11] using hpick_nd [0, 1, 5, 9, 4, 10, 6, 2] (by decide)))
      · exact hc8 (copy_eight_of_list v₀ u₁ w₁ b₂ u₄ b₁ w₂ u₂
          hv0_u1 hu₁_w₁ hw1_ib hu₄_b₂.symm hu₄_b₁ hw2_jb.symm hu₂_w₂.symm hv0_u2.symm
          (by simpa [M11] using hpick_nd [0, 1, 5, 10, 4, 9, 6, 2] (by decide)))
      · exact hb_ne rfl
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hia hja
      rcases hia with ha1 | ha2 <;> rcases hja with hja1 | hja2 <;> (subst ia; subst ja)
      · exact ha_eq rfl
      · exact hc8 (copy_eight_of_list v₀ u₁ w₁ a₁ u₃ a₂ w₂ u₂
          hv0_u1 hu₁_w₁ hw1_ia hu₃_a₁.symm hu₃_a₂ hw2_ja.symm hu₂_w₂.symm hv0_u2.symm
          (by simpa [M11] using hpick_nd [0, 1, 5, 7, 3, 8, 6, 2] (by decide)))
      · exact hc8 (copy_eight_of_list v₀ u₁ w₁ a₂ u₃ a₁ w₂ u₂
          hv0_u1 hu₁_w₁ hw1_ia hu₃_a₂.symm hu₃_a₁ hw2_ja.symm hu₂_w₂.symm hv0_u2.symm
          (by simpa [M11] using hpick_nd [0, 1, 5, 8, 3, 7, 6, 2] (by decide)))
      · exact ha_eq rfl
  · -- Case m = 2: triNbrs.card = 4
    obtain ⟨u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄, hnd9, hNv₀, hNu₁, hNu₂, hNu₃, hNu₄⟩ :=
      deg4_two_bowties_decomp hindep hc4 v₀ hv₀_4 htri4
    let M9 : List V := [v₀, u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄]
    have hM9_card : M9.toFinset.card = 9 := by
      rw [List.toFinset_card_of_nodup hnd9]; rfl
    have hrem_card : (Finset.univ \ M9.toFinset).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard11, hM9_card]
    obtain ⟨r₁, r₂, hr₁₂_ne, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hr₁_not9 : r₁ ∉ M9 := by
      have hm : r₁ ∈ Finset.univ \ M9.toFinset := hrem_eq ▸ Finset.mem_insert_self _ _
      exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
    have hr₂_not9 : r₂ ∉ M9 := by
      have hm : r₂ ∈ Finset.univ \ M9.toFinset :=
        hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact List.mem_toFinset.not.mp (Finset.mem_sdiff.mp hm).2
    let M11 : List V := [r₁, r₂, v₀, u₁, u₂, u₃, u₄, w₁, w₂, w₃, w₄]
    have hnd11 : M11.Nodup := by
      change (r₁ :: r₂ :: M9).Nodup
      rw [List.nodup_cons, List.nodup_cons]
      exact ⟨List.not_mem_cons_of_ne_of_not_mem hr₁₂_ne hr₁_not9, hr₂_not9, hnd9⟩
    have hpick_nd : ∀ (I : List (Fin 11)), I.Nodup →
        (I.map (fun k => M11[k.val]'(by simp [M11]))).Nodup :=
      pick_nd (by simp [M11]) hnd11
    have hpick_ne : ∀ (i j : Fin 11), i ≠ j →
        M11[i.val]'(by simp [M11]) ≠ M11[j.val]'(by simp [M11]) :=
      pick_ne (by simp [M11]) hnd11
    have hM11_univ : M11.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard11, List.toFinset_card_of_nodup hnd11]
      rfl
    let W : Finset V := {w₁, w₂, w₃, w₄}
    have hW_card : W.card = 4 := by
      have hndW : ([w₁, w₂, w₃, w₄] : List V).Nodup := by
        simpa [M11] using hpick_nd [7, 8, 9, 10] (by decide)
      have htf : ([w₁, w₂, w₃, w₄] : List V).toFinset = W := by ext z; simp [W]
      rw [← htf, List.toFinset_card_of_nodup hndW]; rfl
    -- Neither r₁ nor r₂ has any neighbor in {v₀, u₁, u₂, u₃, u₄}
    have hr_sub : ∀ r : V, r = r₁ ∨ r = r₂ →
        G.neighborFinset r ⊆ insert r₁ (insert r₂ W) := by
      intro r hr z hz
      have hrz : G.Adj r z := (G.mem_neighborFinset r z).mp hz
      have hr_ne_B1 : r ≠ v₀ ∧ r ≠ u₁ ∧ r ≠ u₂ ∧ r ≠ u₃ ∧ r ≠ u₄ ∧
          r ≠ w₁ ∧ r ≠ w₂ ∧ r ≠ w₃ ∧ r ≠ w₄ := by
        rcases hr with rfl | rfl
        · exact ⟨hpick_ne 0 2 (by decide), hpick_ne 0 3 (by decide), hpick_ne 0 4 (by decide),
            hpick_ne 0 5 (by decide), hpick_ne 0 6 (by decide), hpick_ne 0 7 (by decide),
            hpick_ne 0 8 (by decide), hpick_ne 0 9 (by decide), hpick_ne 0 10 (by decide)⟩
        · exact ⟨hpick_ne 1 2 (by decide), hpick_ne 1 3 (by decide), hpick_ne 1 4 (by decide),
            hpick_ne 1 5 (by decide), hpick_ne 1 6 (by decide), hpick_ne 1 7 (by decide),
            hpick_ne 1 8 (by decide), hpick_ne 1 9 (by decide), hpick_ne 1 10 (by decide)⟩
      have hzU : z ∈ M11.toFinset := hM11_univ ▸ Finset.mem_univ z
      simp only [M11, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
      rcases hzU with hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0 | hz0
      · simp [hz0]
      · simp [hz0]
      · have hm := (G.mem_neighborFinset v₀ r).mpr (hz0 ▸ hrz).symm
        rw [hNv₀] at hm; simp [hr_ne_B1.2.1, hr_ne_B1.2.2.1, hr_ne_B1.2.2.2.1, hr_ne_B1.2.2.2.2.1] at hm
      · have hm := (G.mem_neighborFinset u₁ r).mpr (hz0 ▸ hrz).symm
        rw [hNu₁] at hm; simp [hr_ne_B1.1, hr_ne_B1.2.2.1, hr_ne_B1.2.2.2.2.2.1] at hm
      · have hm := (G.mem_neighborFinset u₂ r).mpr (hz0 ▸ hrz).symm
        rw [hNu₂] at hm; simp [hr_ne_B1.1, hr_ne_B1.2.1, hr_ne_B1.2.2.2.2.2.2.1] at hm
      · have hm := (G.mem_neighborFinset u₃ r).mpr (hz0 ▸ hrz).symm
        rw [hNu₃] at hm; simp [hr_ne_B1.1, hr_ne_B1.2.2.2.2.1, hr_ne_B1.2.2.2.2.2.2.2.1] at hm
      · have hm := (G.mem_neighborFinset u₄ r).mpr (hz0 ▸ hrz).symm
        rw [hNu₄] at hm; simp [hr_ne_B1.1, hr_ne_B1.2.2.2.1, hr_ne_B1.2.2.2.2.2.2.2.2] at hm
      · simp [W, hz0]
      · simp [W, hz0]
      · simp [W, hz0]
      · simp [W, hz0]
    -- Prove G.Adj r₁ r₂
    have hr₁_deg3 : G.degree r₁ = 3 := hdeg3_ne r₁ (hpick_ne 0 2 (by decide))
    have hr₂_deg3 : G.degree r₂ = 3 := hdeg3_ne r₂ (hpick_ne 1 2 (by decide))
    have hr₁₂ : G.Adj r₁ r₂ := by
      by_contra hnot_r12
      have hsub1 : G.neighborFinset r₁ ⊆ W := by
        intro z hz
        have hm := hr_sub r₁ (Or.inl rfl) hz
        simp only [Finset.mem_insert] at hm
        rcases hm with hz1 | hz2 | hzW
        · exact absurd ((G.mem_neighborFinset r₁ z).mp hz) (hz1 ▸ G.loopless.irrefl r₁)
        · exact absurd ((G.mem_neighborFinset r₁ z).mp hz) (hz2 ▸ hnot_r12)
        · exact hzW
      have hsub2 : G.neighborFinset r₂ ⊆ W := by
        intro z hz
        have hm := hr_sub r₂ (Or.inr rfl) hz
        simp only [Finset.mem_insert] at hm
        rcases hm with hz1 | hz2 | hzW
        · exact absurd ((G.mem_neighborFinset r₂ z).mp hz).symm (hz1 ▸ hnot_r12)
        · exact absurd ((G.mem_neighborFinset r₂ z).mp hz) (hz2 ▸ G.loopless.irrefl r₂)
        · exact hzW
      have hu_le : (G.neighborFinset r₁ ∪ G.neighborFinset r₂).card ≤ 4 :=
        hW_card ▸ Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hci := Finset.card_union_add_card_inter (G.neighborFinset r₁) (G.neighborFinset r₂)
      rw [G.card_neighborFinset_eq_degree r₁, hr₁_deg3,
        G.card_neighborFinset_eq_degree r₂, hr₂_deg3] at hci
      have hle1 := common_nbr_le1 hc4 hr₁₂_ne
      omega
    set A₁ : Finset V := (G.neighborFinset r₁).erase r₂
    set A₂ : Finset V := (G.neighborFinset r₂).erase r₁
    have hA₁_sub : A₁ ⊆ W := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hz_ne2, hz1⟩
      have hm := hr_sub r₁ (Or.inl rfl) hz1
      simp only [Finset.mem_insert] at hm
      rcases hm with hz1' | hz2' | hzW
      · exact absurd ((G.mem_neighborFinset r₁ z).mp hz1) (hz1' ▸ G.loopless.irrefl r₁)
      · exact absurd hz2' hz_ne2
      · exact hzW
    have hA₂_sub : A₂ ⊆ W := by
      intro z hz
      rcases Finset.mem_erase.mp hz with ⟨hz_ne1, hz2⟩
      have hm := hr_sub r₂ (Or.inr rfl) hz2
      simp only [Finset.mem_insert] at hm
      rcases hm with hz1' | hz2' | hzW
      · exact absurd hz1' hz_ne1
      · exact absurd ((G.mem_neighborFinset r₂ z).mp hz2) (hz2' ▸ G.loopless.irrefl r₂)
      · exact hzW
    have hA₁_card : A₁.card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset r₁ r₂).mpr hr₁₂),
        G.card_neighborFinset_eq_degree r₁, hr₁_deg3]
    have hA₂_card : A₂.card = 2 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset r₂ r₁).mpr hr₁₂.symm),
        G.card_neighborFinset_eq_degree r₂, hr₂_deg3]
    have hA_inter_le1 : (A₁ ∩ A₂).card ≤ 1 := by
      refine (Finset.card_le_card ?_).trans (common_nbr_le1 hc4 hr₁₂_ne)
      exact Finset.inter_subset_inter (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hdeg_W : ∀ x, x ∈ W → G.degree x = 3 := by
      intro x hx
      apply hdeg3_ne x
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx | hx | hx <;> rw [hx]
      · exact hpick_ne 7 2 (by decide)
      · exact hpick_ne 8 2 (by decide)
      · exact hpick_ne 9 2 (by decide)
      · exact hpick_ne 10 2 (by decide)
    by_cases hinter_pos : (A₁ ∩ A₂).Nonempty
    · -- Subcase B1: (A₁ ∩ A₂).card = 1
      have hinter_card1 : (A₁ ∩ A₂).card = 1 := by
        have := Finset.card_pos.mpr hinter_pos; omega
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hinter_card1
      have hx_W : x ∈ W := hA₁_sub (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).1
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hx_W
      rcases hx_W with hx | hx | hx | hx <;> subst x
      · exact eight_cycle_of_m2_inter1 hc8 hcard11 r₁ r₂ v₀ u₁ u₂ u₃ u₄ w₁ w₂ w₃ w₄
          hnd11 hdeg_W hNv₀ hNu₁ hNu₂ hNu₃ hNu₄ hr₁₂ A₁ A₂ rfl rfl
          hA₁_sub hA₂_sub hA₁_card hA₂_card hx_eq
      · exact eight_cycle_of_m2_inter1 hc8 hcard11 r₁ r₂ v₀ u₂ u₁ u₃ u₄ w₂ w₁ w₃ w₄
          (by simpa [M11] using hpick_nd [0, 1, 2, 4, 3, 5, 6, 8, 7, 9, 10] (by decide))
          (fun z hz => hdeg_W z (by simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with h | h | h | h <;> simp [h]))
          (by rw [hNv₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h], fun h => by rcases h with h | h | h | h <;> simp [h]⟩)
          hNu₂ hNu₁ hNu₃ hNu₄ hr₁₂ A₁ A₂ rfl rfl
          (fun z hz => by have hh := hA₁_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          (fun z hz => by have hh := hA₂_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          hA₁_card hA₂_card hx_eq
      · exact eight_cycle_of_m2_inter1 hc8 hcard11 r₁ r₂ v₀ u₃ u₄ u₁ u₂ w₃ w₄ w₁ w₂
          (by simpa [M11] using hpick_nd [0, 1, 2, 5, 6, 3, 4, 9, 10, 7, 8] (by decide))
          (fun z hz => hdeg_W z (by simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with h | h | h | h <;> simp [h]))
          (by rw [hNv₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h], fun h => by rcases h with h | h | h | h <;> simp [h]⟩)
          hNu₃ hNu₄ hNu₁ hNu₂ hr₁₂ A₁ A₂ rfl rfl
          (fun z hz => by have hh := hA₁_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          (fun z hz => by have hh := hA₂_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          hA₁_card hA₂_card hx_eq
      · exact eight_cycle_of_m2_inter1 hc8 hcard11 r₁ r₂ v₀ u₄ u₃ u₁ u₂ w₄ w₃ w₁ w₂
          (by simpa [M11] using hpick_nd [0, 1, 2, 6, 5, 3, 4, 10, 9, 7, 8] (by decide))
          (fun z hz => hdeg_W z (by simp only [W, Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with h | h | h | h <;> simp [h]))
          (by rw [hNv₀]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h], fun h => by rcases h with h | h | h | h <;> simp [h]⟩)
          hNu₄ hNu₃ hNu₁ hNu₂ hr₁₂ A₁ A₂ rfl rfl
          (fun z hz => by have hh := hA₁_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          (fun z hz => by have hh := hA₂_sub hz; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hh ⊢; rcases hh with h | h | h | h <;> simp [h])
          hA₁_card hA₂_card hx_eq
    · -- Subcase B2: Disjoint A₁ A₂, so A₁ ∪ A₂ = W (10-line proof without G[W] edges!)
      have hdisj_A : Disjoint A₁ A₂ :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hinter_pos)
      have hA_union : A₁ ∪ A₂ = W := by
        apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA₁_sub hA₂_sub)
        rw [Finset.card_union_of_disjoint hdisj_A, hA₁_card, hA₂_card, hW_card]
      have hv0_u1 : G.Adj v₀ u₁ := (G.mem_neighborFinset v₀ u₁).mp (by rw [hNv₀]; simp)
      have hv0_u3 : G.Adj v₀ u₃ := (G.mem_neighborFinset v₀ u₃).mp (by rw [hNv₀]; simp)
      have hv0_u4 : G.Adj v₀ u₄ := (G.mem_neighborFinset v₀ u₄).mp (by rw [hNv₀]; simp)
      have hu₁_w₁ : G.Adj u₁ w₁ := (G.mem_neighborFinset u₁ w₁).mp (by rw [hNu₁]; simp)
      have hu₃₄ : G.Adj u₃ u₄ := (G.mem_neighborFinset u₃ u₄).mp (by rw [hNu₃]; simp)
      have hu₃_w₃ : G.Adj u₃ w₃ := (G.mem_neighborFinset u₃ w₃).mp (by rw [hNu₃]; simp)
      have hu₄_w₄ : G.Adj u₄ w₄ := (G.mem_neighborFinset u₄ w₄).mp (by rw [hNu₄]; simp)
      -- Helper symmetric in (r₁, A₁) ↔ (r₂, A₂) when w₁ ∈ Ap
      have hsub_b2 : ∀ (rp rq : V) (Ap Aq : Finset V),
          G.Adj rp rq →
          (∀ z ∈ Ap, G.Adj rp z) → (∀ z ∈ Aq, G.Adj rq z) →
          Disjoint Ap Aq → Aq ⊆ W → Aq.card = 2 → w₁ ∈ Ap →
          (rp = r₁ ∧ rq = r₂ ∨ rp = r₂ ∧ rq = r₁) → False := by
        intro rp rq Ap Aq hrpq hp_adj hq_adj hdisj_pq hAq_W hAq2 hw₁_Ap hr_pair
        have hw₁_not_Aq : w₁ ∉ Aq := Finset.disjoint_left.mp hdisj_pq hw₁_Ap
        have hex34 : w₃ ∈ Aq ∨ w₄ ∈ Aq := by
          by_contra hnot34
          push Not at hnot34
          have hAq_sub_w2 : Aq ⊆ {w₂} := by
            intro z hz
            have hzW := hAq_W hz
            simp only [W, Finset.mem_insert, Finset.mem_singleton] at hzW ⊢
            rcases hzW with h | h | h | h
            · exact absurd (h ▸ hz) hw₁_not_Aq
            · exact h
            · exact absurd (h ▸ hz) hnot34.1
            · exact absurd (h ▸ hz) hnot34.2
          have hle1 := (Finset.card_le_card hAq_sub_w2).trans (by simp : ({w₂} : Finset V).card ≤ 1)
          omega
        rcases hex34 with hw₃_Aq | hw₄_Aq
        · rcases hr_pair with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst rp <;> subst rq
          · exact hc8 (copy_eight_of_list v₀ u₁ w₁ r₁ r₂ w₃ u₃ u₄
              hv0_u1 hu₁_w₁ (hp_adj w₁ hw₁_Ap).symm hrpq (hq_adj w₃ hw₃_Aq)
              hu₃_w₃.symm hu₃₄ hv0_u4.symm
              (by simpa [M11] using hpick_nd [2, 3, 7, 0, 1, 9, 5, 6] (by decide)))
          · exact hc8 (copy_eight_of_list v₀ u₁ w₁ r₂ r₁ w₃ u₃ u₄
              hv0_u1 hu₁_w₁ (hp_adj w₁ hw₁_Ap).symm hrpq (hq_adj w₃ hw₃_Aq)
              hu₃_w₃.symm hu₃₄ hv0_u4.symm
              (by simpa [M11] using hpick_nd [2, 3, 7, 1, 0, 9, 5, 6] (by decide)))
        · rcases hr_pair with ⟨hp, hq⟩ | ⟨hp, hq⟩ <;> subst rp <;> subst rq
          · exact hc8 (copy_eight_of_list v₀ u₁ w₁ r₁ r₂ w₄ u₄ u₃
              hv0_u1 hu₁_w₁ (hp_adj w₁ hw₁_Ap).symm hrpq (hq_adj w₄ hw₄_Aq)
              hu₄_w₄.symm hu₃₄.symm hv0_u3.symm
              (by simpa [M11] using hpick_nd [2, 3, 7, 0, 1, 10, 6, 5] (by decide)))
          · exact hc8 (copy_eight_of_list v₀ u₁ w₁ r₂ r₁ w₄ u₄ u₃
              hv0_u1 hu₁_w₁ (hp_adj w₁ hw₁_Ap).symm hrpq (hq_adj w₄ hw₄_Aq)
              hu₄_w₄.symm hu₃₄.symm hv0_u3.symm
              (by simpa [M11] using hpick_nd [2, 3, 7, 1, 0, 10, 6, 5] (by decide)))
      have hw₁_in_union : w₁ ∈ A₁ ∪ A₂ := hA_union.symm ▸ (by simp [W])
      have hA1_adj : ∀ z ∈ A₁, G.Adj r₁ z :=
        fun z hz => (G.mem_neighborFinset r₁ z).mp (Finset.mem_of_mem_erase hz)
      have hA2_adj : ∀ z ∈ A₂, G.Adj r₂ z :=
        fun z hz => (G.mem_neighborFinset r₂ z).mp (Finset.mem_of_mem_erase hz)
      rcases Finset.mem_union.mp hw₁_in_union with hw₁_A₁ | hw₁_A₂
      · exact hsub_b2 r₁ r₂ A₁ A₂ hr₁₂ hA1_adj hA2_adj hdisj_A hA₂_sub hA₂_card hw₁_A₁ (Or.inl ⟨rfl, rfl⟩)
      · exact hsub_b2 r₂ r₁ A₂ A₁ hr₁₂.symm hA2_adj hA1_adj hdisj_A.symm hA₁_sub hA₁_card hw₁_A₂ (Or.inr ⟨rfl, rfl⟩)

/-- Unconditional order bound `12 <= Fintype.card V` for `R4.H1.R1.H2`. -/
private lemma card_ge_12_unconditional {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hex : ∃ v, 3 < G.degree v)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcub_nb : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hmaj : 2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card)
    (h2d1 : ∀ v, 3 < G.degree v → 2 * G.degree v + 1 ≤ Fintype.card V)
    (h10 : 10 ≤ Fintype.card V) :
    12 ≤ Fintype.card V := by
  have hne10 := card_ne_10 hmin hex hindep hcub_nb hc4 hc8 hmaj h2d1
  have hne11 := card_ne_11 hmin hex hindep hcub_nb hc4 hc8 hmaj h2d1
  omega

end SmallOrders10And11

/- ### Section 3: Triangle-Free Elimination of Order 13 (`14 <= Fintype.card V`) -/

section TriangleFreeOrder14

/-- In a `{C_3, C_4}`-free `2`-regular induced subgraph on `8` vertices, walking around a
component forces a `C_3`, `C_6`/`C_7` degree contradiction, or `C_8`. -/
private lemma no_two_reg_eight_girth5 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (S : Finset V) (hS_card : S.card = 8)
    (hreg2 : ∀ x ∈ S, (S.filter (G.Adj x)).card = 2) :
    False := by
  let nb : V → Finset V := fun x => S.filter (G.Adj x)
  have hnb_card : ∀ x ∈ S, (nb x).card = 2 := hreg2
  have hnb_mem : ∀ x y : V, y ∈ nb x ↔ y ∈ S ∧ G.Adj x y := by
    intro x y; exact Finset.mem_filter
  have hnb_symm : ∀ x ∈ S, ∀ y, y ∈ nb x → x ∈ nb y := by
    intro x hx y hy
    exact (hnb_mem y x).mpr ⟨hx, ((hnb_mem x y).mp hy).2.symm⟩
  -- Helper: pick the unique second neighbor in `nb x` after `p ∈ nb x`
  have hstep : ∀ x ∈ S, ∀ p ∈ nb x, ∃ q : V, q ≠ p ∧ nb x = {p, q} ∧ q ∈ S ∧ G.Adj x q := by
    intro x hx p hp
    have hcard_er : ((nb x).erase p).card = 1 := by
      rw [Finset.card_erase_of_mem hp, hnb_card x hx]
    obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_er
    have hq_er : q ∈ (nb x).erase p := hq_eq ▸ Finset.mem_singleton_self q
    rcases Finset.mem_erase.mp hq_er with ⟨hq_ne_p, hq_nb⟩
    rcases (hnb_mem x q).mp hq_nb with ⟨hq_S, hxq⟩
    have hnb_eq : nb x = {p, q} := by
      ext z
      constructor
      · intro hz
        by_cases hzp : z = p
        · simp [hzp]
        · have hze : z ∈ (nb x).erase p := Finset.mem_erase.mpr ⟨hzp, hz⟩
          rw [hq_eq, Finset.mem_singleton] at hze
          simp [hze]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> (rw [hz]; assumption)
    exact ⟨q, hq_ne_p, hnb_eq, hq_S, hxq⟩
  -- Helper: any proper `nb`-closed subset `C ⊆ S` with `5 <= C.card <= 7` is impossible
  have hno_closed : ∀ C : Finset V, C ⊆ S → 5 ≤ C.card → C.card ≤ 7 →
      (∀ c ∈ C, nb c ⊆ C) → False := by
    intro C hCS hC5 hC7 hclosed
    let R := S \ C
    have hR_card : R.card = 8 - C.card := by
      rw [Finset.card_sdiff_of_subset hCS, hS_card]
    have hnb_R : ∀ z ∈ R, nb z ⊆ R.erase z := by
      intro z hz w hw
      rcases Finset.mem_sdiff.mp hz with ⟨hzS, hz_notC⟩
      rcases (hnb_mem z w).mp hw with ⟨hwS, hzw⟩
      rw [Finset.mem_erase, Finset.mem_sdiff]
      refine ⟨hzw.ne.symm, hwS, ?_⟩
      intro hwC
      exact hz_notC (hclosed w hwC (hnb_symm z hzS w hw))
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hz₀_S : z₀ ∈ S := (Finset.mem_sdiff.mp hz₀).1
    have hcard_le_er : 2 ≤ (R.erase z₀).card := by
      rw [← hnb_card z₀ hz₀_S]
      exact Finset.card_le_card (hnb_R z₀ hz₀)
    have her_card : (R.erase z₀).card = R.card - 1 := Finset.card_erase_of_mem hz₀
    have hC5_eq : C.card = 5 := by omega
    have hR3 : R.card = 3 := by omega
    have her2 : (R.erase z₀).card = 2 := by omega
    have hnb_z0_eq : nb z₀ = R.erase z₀ :=
      Finset.eq_of_subset_of_card_le (hnb_R z₀ hz₀) (by rw [hnb_card z₀ hz₀_S, her2])
    obtain ⟨z₁, z₂, hz12_ne, her_eq⟩ := Finset.card_eq_two.mp her2
    have hz₁_nb : z₁ ∈ nb z₀ := by rw [hnb_z0_eq, her_eq]; simp
    have hz₂_nb : z₂ ∈ nb z₀ := by rw [hnb_z0_eq, her_eq]; simp
    have hz₁_R : z₁ ∈ R := Finset.mem_of_mem_erase (by rw [her_eq]; simp)
    have hz₁_S : z₁ ∈ S := (Finset.mem_sdiff.mp hz₁_R).1
    have hz₀₁ : G.Adj z₀ z₁ := ((hnb_mem z₀ z₁).mp hz₁_nb).2
    have hz₀₂ : G.Adj z₀ z₂ := ((hnb_mem z₀ z₂).mp hz₂_nb).2
    have hz₀_in_nb1 : z₀ ∈ nb z₁ := hnb_symm z₀ hz₀_S z₁ hz₁_nb
    obtain ⟨w, hw_ne_z0, hnb1_eq, _, hz₁w⟩ := hstep z₁ hz₁_S z₀ hz₀_in_nb1
    have hw_in_er1 : w ∈ R.erase z₁ := hnb_R z₁ hz₁_R (by rw [hnb1_eq]; simp)
    rcases Finset.mem_erase.mp hw_in_er1 with ⟨hw_ne_z1, hw_R⟩
    have hw_er0 : w ∈ R.erase z₀ := Finset.mem_erase.mpr ⟨hw_ne_z0, hw_R⟩
    rw [her_eq, Finset.mem_insert, Finset.mem_singleton] at hw_er0
    rcases hw_er0 with hw1 | hw2
    · exact hw_ne_z1 hw1
    · rw [hw2] at hz₁w
      exact hc3 z₀ z₁ z₂ hz₀₁ hz₁w hz₀₂.symm
  -- Start walking in S
  obtain ⟨x₀, hx₀_S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x₁, y₁, hx₁y₁_ne, hnb_x0⟩ := Finset.card_eq_two.mp (hnb_card x₀ hx₀_S)
  have hx₁_nb0 : x₁ ∈ nb x₀ := by rw [hnb_x0]; simp
  have hy₁_nb0 : y₁ ∈ nb x₀ := by rw [hnb_x0]; simp
  rcases (hnb_mem x₀ x₁).mp hx₁_nb0 with ⟨hx₁_S, hx₀₁⟩
  rcases (hnb_mem x₀ y₁).mp hy₁_nb0 with ⟨hy₁_S, hx₀y₁⟩
  obtain ⟨x₂, hx₂_ne_x0, hnb_x1, hx₂_S, hx₁₂⟩ :=
    hstep x₁ hx₁_S x₀ (hnb_symm x₀ hx₀_S x₁ hx₁_nb0)
  have hx₂_ne_y1 : x₂ ≠ y₁ := fun h => hc3 x₀ x₁ y₁ hx₀₁ (h ▸ hx₁₂) hx₀y₁.symm
  obtain ⟨x₃, hx₃_ne_x1, hnb_x2, hx₃_S, hx₂₃⟩ :=
    hstep x₂ hx₂_S x₁ (hnb_symm x₁ hx₁_S x₂ (by rw [hnb_x1]; simp))
  have hx₃_ne_x0 : x₃ ≠ x₀ := fun h => hc3 x₀ x₁ x₂ hx₀₁ hx₁₂ (h ▸ hx₂₃)
  have hx₃_ne_y1 : x₃ ≠ y₁ := by
    intro h
    rcases no_c4 hc4 hx₀₁ hx₁₂ (h ▸ hx₂₃) hx₀y₁.symm with h1 | h2
    · exact hx₂_ne_x0 h1.symm
    · exact hx₁y₁_ne h2
  obtain ⟨x₄, hx₄_ne_x2, hnb_x3, hx₄_S, hx₃₄⟩ :=
    hstep x₃ hx₃_S x₂ (hnb_symm x₂ hx₂_S x₃ (by rw [hnb_x2]; simp))
  have hx₄_ne_x1 : x₄ ≠ x₁ := fun h => hc3 x₁ x₂ x₃ hx₁₂ hx₂₃ (h ▸ hx₃₄)
  have hx₄_ne_x0 : x₄ ≠ x₀ := by
    intro h
    rcases no_c4 hc4 hx₀₁ hx₁₂ hx₂₃ (h ▸ hx₃₄) with h1 | h2
    · exact hx₂_ne_x0 h1.symm
    · exact hx₃_ne_x1 h2.symm
  by_cases hx₄_y1 : x₄ = y₁
  · -- 5-cycle {x₀, x₁, x₂, x₃, y₁}
    subst x₄
    have hnb_y1 : nb y₁ = {x₀, x₃} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> subst z
        · exact hnb_symm x₀ hx₀_S y₁ hy₁_nb0
        · exact hnb_symm x₃ hx₃_S y₁ (by rw [hnb_x3]; simp)
      · rw [hnb_card y₁ hy₁_S, Finset.card_pair hx₃_ne_x0.symm]
    let L5 : List V := [x₀, x₁, x₂, x₃, y₁]
    have hnd5 : L5.Nodup := by
      simp only [L5, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hx₀₁.ne, hx₂_ne_x0.symm, hx₃_ne_x0.symm, hx₀y₁.ne⟩,
        ⟨hx₁₂.ne, hx₃_ne_x1.symm, hx₁y₁_ne⟩,
        ⟨hx₂₃.ne, hx₂_ne_y1⟩, hx₃_ne_y1⟩
    have hC5_card : L5.toFinset.card = 5 := by
      rw [List.toFinset_card_of_nodup hnd5]; rfl
    have hC5_sub : L5.toFinset ⊆ S := by
      intro z hz
      simp only [L5, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with hz | hz | hz | hz | hz <;> (rw [hz]; assumption)
    refine hno_closed L5.toFinset hC5_sub (by omega) (by omega) ?_
    intro c hc z hz
    simp only [L5, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
    rcases hc with hc | hc | hc | hc | hc <;> subst c
    · rw [hnb_x0] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz]
    · rw [hnb_x1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz]
    · rw [hnb_x2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz]
    · rw [hnb_x3] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz]
    · rw [hnb_y1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> simp [hz]
  · -- x₄ ≠ y₁: step to x₅
    obtain ⟨x₅, hx₅_ne_x3, hnb_x4, hx₅_S, hx₄₅⟩ :=
      hstep x₄ hx₄_S x₃ (hnb_symm x₃ hx₃_S x₄ (by rw [hnb_x3]; simp))
    have hx₅_ne_x0 : x₅ ≠ x₀ := by
      intro h
      have hx4_nb0 : x₄ ∈ nb x₀ := hnb_symm x₄ hx₄_S x₀ (by rw [← h, hnb_x4]; simp)
      rw [hnb_x0, Finset.mem_insert, Finset.mem_singleton] at hx4_nb0
      rcases hx4_nb0 with h1 | h2
      · exact hx₄_ne_x1 h1
      · exact hx₄_y1 h2
    have hx₅_ne_x1 : x₅ ≠ x₁ := by
      intro h
      rcases no_c4 hc4 hx₁₂ hx₂₃ hx₃₄ (h ▸ hx₄₅) with h1 | h2
      · exact hx₃_ne_x1 h1.symm
      · exact hx₄_ne_x2 h2.symm
    have hx₅_ne_x2 : x₅ ≠ x₂ := fun h => hc3 x₂ x₃ x₄ hx₂₃ hx₃₄ (h ▸ hx₄₅)
    by_cases hx₅_y1 : x₅ = y₁
    · -- 6-cycle {x₀, x₁, x₂, x₃, x₄, y₁}
      subst x₅
      have hnb_y1 : nb y₁ = {x₀, x₄} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> subst z
          · exact hnb_symm x₀ hx₀_S y₁ hy₁_nb0
          · exact hnb_symm x₄ hx₄_S y₁ (by rw [hnb_x4]; simp)
        · rw [hnb_card y₁ hy₁_S, Finset.card_pair hx₄_ne_x0.symm]
      let L6 : List V := [x₀, x₁, x₂, x₃, x₄, y₁]
      have hnd6 : L6.Nodup := by
        simp only [L6, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hx₀₁.ne, hx₂_ne_x0.symm, hx₃_ne_x0.symm, hx₄_ne_x0.symm, hx₀y₁.ne⟩,
          ⟨hx₁₂.ne, hx₃_ne_x1.symm, hx₄_ne_x1.symm, hx₁y₁_ne⟩,
          ⟨hx₂₃.ne, hx₄_ne_x2.symm, hx₂_ne_y1⟩,
          ⟨hx₃₄.ne, hx₃_ne_y1⟩, hx₄_y1⟩
      have hC6_card : L6.toFinset.card = 6 := by
        rw [List.toFinset_card_of_nodup hnd6]; rfl
      have hC6_sub : L6.toFinset ⊆ S := by
        intro z hz
        simp only [L6, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with hz | hz | hz | hz | hz | hz <;> (rw [hz]; assumption)
      refine hno_closed L6.toFinset hC6_sub (by omega) (by omega) ?_
      intro c hc z hz
      simp only [L6, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
      rcases hc with hc | hc | hc | hc | hc | hc <;> subst c
      · rw [hnb_x0] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
      · rw [hnb_x1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
      · rw [hnb_x2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
      · rw [hnb_x3] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
      · rw [hnb_x4] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
      · rw [hnb_y1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> simp [hz]
    · -- x₅ ≠ y₁: step to x₆
      obtain ⟨x₆, hx₆_ne_x4, hnb_x5, hx₆_S, hx₅₆⟩ :=
        hstep x₅ hx₅_S x₄ (hnb_symm x₄ hx₄_S x₅ (by rw [hnb_x4]; simp))
      have hx₆_ne_x0 : x₆ ≠ x₀ := by
        intro h
        have hx5_nb0 : x₅ ∈ nb x₀ := hnb_symm x₅ hx₅_S x₀ (by rw [← h, hnb_x5]; simp)
        rw [hnb_x0, Finset.mem_insert, Finset.mem_singleton] at hx5_nb0
        rcases hx5_nb0 with h1 | h2
        · exact hx₅_ne_x1 h1
        · exact hx₅_y1 h2
      have hx₆_ne_x1 : x₆ ≠ x₁ := by
        intro h
        have hx5_nb1 : x₅ ∈ nb x₁ := hnb_symm x₅ hx₅_S x₁ (by rw [← h, hnb_x5]; simp)
        rw [hnb_x1, Finset.mem_insert, Finset.mem_singleton] at hx5_nb1
        rcases hx5_nb1 with h1 | h2
        · exact hx₅_ne_x0 h1
        · exact hx₅_ne_x2 h2
      have hx₆_ne_x2 : x₆ ≠ x₂ := by
        intro h
        rcases no_c4 hc4 hx₂₃ hx₃₄ hx₄₅ (h ▸ hx₅₆) with h1 | h2
        · exact hx₄_ne_x2 h1.symm
        · exact hx₅_ne_x3 h2.symm
      have hx₆_ne_x3 : x₆ ≠ x₃ := fun h => hc3 x₃ x₄ x₅ hx₃₄ hx₄₅ (h ▸ hx₅₆)
      by_cases hx₆_y1 : x₆ = y₁
      · -- 7-cycle {x₀, x₁, x₂, x₃, x₄, x₅, y₁}
        subst x₆
        have hnb_y1 : nb y₁ = {x₀, x₅} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with hz | hz <;> subst z
            · exact hnb_symm x₀ hx₀_S y₁ hy₁_nb0
            · exact hnb_symm x₅ hx₅_S y₁ (by rw [hnb_x5]; simp)
          · rw [hnb_card y₁ hy₁_S, Finset.card_pair hx₅_ne_x0.symm]
        let L7 : List V := [x₀, x₁, x₂, x₃, x₄, x₅, y₁]
        have hnd7 : L7.Nodup := by
          simp only [L7, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hx₀₁.ne, hx₂_ne_x0.symm, hx₃_ne_x0.symm, hx₄_ne_x0.symm, hx₅_ne_x0.symm, hx₀y₁.ne⟩,
            ⟨hx₁₂.ne, hx₃_ne_x1.symm, hx₄_ne_x1.symm, hx₅_ne_x1.symm, hx₁y₁_ne⟩,
            ⟨hx₂₃.ne, hx₄_ne_x2.symm, hx₅_ne_x2.symm, hx₂_ne_y1⟩,
            ⟨hx₃₄.ne, hx₅_ne_x3.symm, hx₃_ne_y1⟩,
            ⟨hx₄₅.ne, hx₄_y1⟩, hx₅_y1⟩
        have hC7_card : L7.toFinset.card = 7 := by
          rw [List.toFinset_card_of_nodup hnd7]; rfl
        have hC7_sub : L7.toFinset ⊆ S := by
          intro z hz
          simp only [L7, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with hz | hz | hz | hz | hz | hz | hz <;> (rw [hz]; assumption)
        refine hno_closed L7.toFinset hC7_sub (by omega) (by omega) ?_
        intro c hc z hz
        simp only [L7, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        rcases hc with hc | hc | hc | hc | hc | hc | hc <;> subst c
        · rw [hnb_x0] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_x1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_x2] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_x3] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_x4] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_x5] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
        · rw [hnb_y1] at hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with hz | hz <;> simp [hz]
      · -- x₆ ≠ y₁: all 8 vertices of S are [x₀, x₁, x₂, x₃, x₄, x₅, x₆, y₁]
        let L8 : List V := [x₀, x₁, x₂, x₃, x₄, x₅, x₆, y₁]
        have hnd8 : L8.Nodup := by
          simp only [L8, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            not_false_eq_true, List.nodup_nil, and_true]
          exact ⟨⟨hx₀₁.ne, hx₂_ne_x0.symm, hx₃_ne_x0.symm, hx₄_ne_x0.symm, hx₅_ne_x0.symm,
              hx₆_ne_x0.symm, hx₀y₁.ne⟩,
            ⟨hx₁₂.ne, hx₃_ne_x1.symm, hx₄_ne_x1.symm, hx₅_ne_x1.symm, hx₆_ne_x1.symm, hx₁y₁_ne⟩,
            ⟨hx₂₃.ne, hx₄_ne_x2.symm, hx₅_ne_x2.symm, hx₆_ne_x2.symm, hx₂_ne_y1⟩,
            ⟨hx₃₄.ne, hx₅_ne_x3.symm, hx₆_ne_x3.symm, hx₃_ne_y1⟩,
            ⟨hx₄₅.ne, hx₆_ne_x4.symm, hx₄_y1⟩,
            ⟨hx₅₆.ne, hx₅_y1⟩, hx₆_y1⟩
        have hS_eq : L8.toFinset = S := by
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            simp only [L8, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with hz | hz | hz | hz | hz | hz | hz | hz <;> (rw [hz]; assumption)
          · rw [hS_card, List.toFinset_card_of_nodup hnd8]; rfl
        obtain ⟨x₇, hx₇_ne_x5, hnb_x6, hx₇_S, hx₆₇⟩ :=
          hstep x₆ hx₆_S x₅ (hnb_symm x₅ hx₅_S x₆ (by rw [hnb_x5]; simp))
        have hx₇_L8 : x₇ ∈ L8.toFinset := hS_eq.symm ▸ hx₇_S
        simp only [L8, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx₇_L8
        rcases hx₇_L8 with h | h | h | h | h | h | h | h
        · have hx6_nb0 : x₆ ∈ nb x₀ := hnb_symm x₆ hx₆_S x₀ (by rw [← h, hnb_x6]; simp)
          rw [hnb_x0, Finset.mem_insert, Finset.mem_singleton] at hx6_nb0
          rcases hx6_nb0 with h1 | h2
          · exact hx₆_ne_x1 h1
          · exact hx₆_y1 h2
        · have hx6_nb1 : x₆ ∈ nb x₁ := hnb_symm x₆ hx₆_S x₁ (by rw [← h, hnb_x6]; simp)
          rw [hnb_x1, Finset.mem_insert, Finset.mem_singleton] at hx6_nb1
          rcases hx6_nb1 with h1 | h2
          · exact hx₆_ne_x0 h1
          · exact hx₆_ne_x2 h2
        · have hx6_nb2 : x₆ ∈ nb x₂ := hnb_symm x₆ hx₆_S x₂ (by rw [← h, hnb_x6]; simp)
          rw [hnb_x2, Finset.mem_insert, Finset.mem_singleton] at hx6_nb2
          rcases hx6_nb2 with h1 | h2
          · exact hx₆_ne_x1 h1
          · exact hx₆_ne_x3 h2
        · have hx6_nb3 : x₆ ∈ nb x₃ := hnb_symm x₆ hx₆_S x₃ (by rw [← h, hnb_x6]; simp)
          rw [hnb_x3, Finset.mem_insert, Finset.mem_singleton] at hx6_nb3
          rcases hx6_nb3 with h1 | h2
          · exact hx₆_ne_x2 h1
          · exact hx₆_ne_x4 h2
        · have hx6_nb4 : x₆ ∈ nb x₄ := hnb_symm x₆ hx₆_S x₄ (by rw [← h, hnb_x6]; simp)
          rw [hnb_x4, Finset.mem_insert, Finset.mem_singleton] at hx6_nb4
          rcases hx6_nb4 with h1 | h2
          · exact hx₆_ne_x3 h1
          · exact hx₅₆.ne.symm h2
        · exact hx₇_ne_x5 h
        · exact G.loopless.irrefl x₆ (h ▸ hx₆₇)
        · rw [h] at hx₆₇
          exact hc8 (copy_eight_of_list x₀ x₁ x₂ x₃ x₄ x₅ x₆ y₁
            hx₀₁ hx₁₂ hx₂₃ hx₃₄ hx₄₅ hx₅₆ hx₆₇ hx₀y₁.symm hnd8)

/-- Distance-2 neighborhood decomposition around a degree-`4` vertex `v₀` in a `{C_3, C_4}`-free
graph on `13` vertices: `V = {v₀} ⊔ N_1(v₀) ⊔ N_2(v₀)` (`1 + 4 + 8 = 13`), with every `z ∈ N_2(v₀)`
having a unique neighbor in `N_1(v₀)`. -/
private lemma deg4_triangle_free_decomp13 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hcard13 : Fintype.card V = 13)
    (v₀ : V) (hv₀_4 : G.degree v₀ = 4) :
    let N1 := G.neighborFinset v₀
    let E := fun u => (G.neighborFinset u).erase v₀
    let N2 := N1.biUnion E
    N1.card = 4 ∧
    (∀ u ∈ N1, G.degree u = 3) ∧
    (∀ u ∈ N1, (E u).card = 2) ∧
    (∀ u₁ ∈ N1, ∀ u₂ ∈ N1, u₁ ≠ u₂ → Disjoint (E u₁) (E u₂)) ∧
    Disjoint (insert v₀ N1) N2 ∧
    N2.card = 8 ∧
    insert v₀ N1 ∪ N2 = Finset.univ ∧
    (∀ z ∈ N2, ∃ u ∈ N1, z ∈ E u ∧ ∀ u' ∈ N1, G.Adj u' z → u' = u) := by
  intro N1 E N2
  have hN1_card : N1.card = 4 := by
    dsimp only [N1]; rw [G.card_neighborFinset_eq_degree, hv₀_4]
  have hN1_deg3 : ∀ u ∈ N1, G.degree u = 3 := by
    intro u hu
    rcases hindep ((G.mem_neighborFinset v₀ u).mp hu) with h1 | h2
    · omega
    · exact h2
  have hE_card : ∀ u ∈ N1, (E u).card = 2 := by
    intro u hu
    have hv0_u : v₀ ∈ G.neighborFinset u :=
      (G.mem_neighborFinset u v₀).mpr ((G.mem_neighborFinset v₀ u).mp hu).symm
    dsimp only [E]
    rw [Finset.card_erase_of_mem hv0_u, G.card_neighborFinset_eq_degree u, hN1_deg3 u hu]
  have hE_disj : ∀ u₁ ∈ N1, ∀ u₂ ∈ N1, u₁ ≠ u₂ → Disjoint (E u₁) (E u₂) := by
    intro u₁ hu₁ u₂ hu₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_erase.mp hz₁ with ⟨hz_ne_v0, hu₁z_m⟩
    have hu₂z_m := Finset.mem_of_mem_erase hz₂
    rcases no_c4 hc4 ((G.mem_neighborFinset v₀ u₁).mp hu₁)
        ((G.mem_neighborFinset u₁ z).mp hu₁z_m)
        ((G.mem_neighborFinset u₂ z).mp hu₂z_m).symm
        ((G.mem_neighborFinset v₀ u₂).mp hu₂).symm with h1 | h2
    · exact hz_ne_v0 h1.symm
    · exact hne h2
  have hdisj_B1_N2 : Disjoint (insert v₀ N1) N2 := by
    rw [Finset.disjoint_left]
    intro z hzB1 hzN2
    obtain ⟨u, huN1, hzu⟩ := Finset.mem_biUnion.mp hzN2
    rcases Finset.mem_erase.mp hzu with ⟨hz_ne_v0, huz_m⟩
    rcases Finset.mem_insert.mp hzB1 with hzv | hzN1
    · exact hz_ne_v0 hzv
    · exact hc3 v₀ u z ((G.mem_neighborFinset v₀ u).mp huN1)
        ((G.mem_neighborFinset u z).mp huz_m)
        ((G.mem_neighborFinset v₀ z).mp hzN1).symm
  have hN2_card : N2.card = 8 := by
    dsimp only [N2]
    rw [Finset.card_biUnion (fun u₁ hu₁ u₂ hu₂ hne => hE_disj u₁ hu₁ u₂ hu₂ hne),
      Finset.sum_congr rfl hE_card, Finset.sum_const, smul_eq_mul, hN1_card]
  have hv0_not_N1 : v₀ ∉ N1 := by simp [N1]
  have hB1_card : (insert v₀ N1).card = 5 := by
    rw [Finset.card_insert_of_notMem hv0_not_N1, hN1_card]
  have huniv : insert v₀ N1 ∪ N2 = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard13, Finset.card_union_of_disjoint hdisj_B1_N2,
      hB1_card, hN2_card]
  have huniq : ∀ z ∈ N2, ∃ u ∈ N1, z ∈ E u ∧ ∀ u' ∈ N1, G.Adj u' z → u' = u := by
    intro z hzN2
    obtain ⟨u, huN1, hzu⟩ := Finset.mem_biUnion.mp hzN2
    have hz_ne_v0 : z ≠ v₀ := (Finset.mem_erase.mp hzu).1
    refine ⟨u, huN1, hzu, ?_⟩
    intro u' hu'N1 hu'z
    by_contra hne
    have hzu' : z ∈ E u' := Finset.mem_erase.mpr ⟨hz_ne_v0, (G.mem_neighborFinset u' z).mpr hu'z⟩
    exact Finset.disjoint_left.mp (hE_disj u' hu'N1 u huN1 hne) hzu' hzu
  exact ⟨hN1_card, hN1_deg3, hE_card, hE_disj, hdisj_B1_N2, hN2_card, huniv, huniq⟩

/-- Auxiliary contradiction for the `|H| = 3`, `|V| = 13` triangle-free configuration once
`E(u₄) = {p₄, q₄}` has `G.Adj v₁ p₄`. -/
private lemma h3_order13_contradiction {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hcard13 : Fintype.card V = 13)
    (v₀ u₀₁ u₀₂ u₃ u₄ v₁ x₁ v₂ x₂ u₁₂ w₃ p₄ q₄ : V)
    (hnd13 : ([v₀, u₀₁, u₀₂, u₃, u₄, v₁, x₁, v₂, x₂, u₁₂, w₃, p₄, q₄] : List V).Nodup)
    (hv₁_4 : G.degree v₁ = 4)
    (hv₂_4 : G.degree v₂ = 4)
    (hu₁₂_3 : G.degree u₁₂ = 3)
    (hp₄_3 : G.degree p₄ = 3)
    (hq₄_3 : G.degree q₄ = 3)
    (hNv₀ : G.neighborFinset v₀ = {u₀₁, u₀₂, u₃, u₄})
    (hNu₀₁ : G.neighborFinset u₀₁ = {v₀, v₁, x₁})
    (hNu₀₂ : G.neighborFinset u₀₂ = {v₀, v₂, x₂})
    (hNu₃ : G.neighborFinset u₃ = {v₀, u₁₂, w₃})
    (hNu₄ : G.neighborFinset u₄ = {v₀, p₄, q₄})
    (hv₁_u₁₂ : G.Adj v₁ u₁₂)
    (hv₂_u₁₂ : G.Adj v₂ u₁₂)
    (hv₁_x₂ : G.Adj v₁ x₂)
    (hv₁_p₄ : G.Adj v₁ p₄) :
    False := by
  let M13 : List V := [v₀, u₀₁, u₀₂, u₃, u₄, v₁, x₁, v₂, x₂, u₁₂, w₃, p₄, q₄]
  have hpick_nd : ∀ (I : List (Fin 13)), I.Nodup →
      (I.map (fun k => M13[k.val]'(by simp [M13]))).Nodup :=
    pick_nd (by simp [M13]) hnd13
  have hpick_ne : ∀ (i j : Fin 13), i ≠ j →
      M13[i.val]'(by simp [M13]) ≠ M13[j.val]'(by simp [M13]) :=
    pick_ne (by simp [M13]) hnd13
  have hM13_univ : M13.toFinset = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [Finset.card_univ, hcard13, List.toFinset_card_of_nodup hnd13]
    rfl
  have hu₀₁_v₁ : G.Adj u₀₁ v₁ := (G.mem_neighborFinset u₀₁ v₁).mp (by rw [hNu₀₁]; simp)
  have hu₀₁_x₁ : G.Adj u₀₁ x₁ := (G.mem_neighborFinset u₀₁ x₁).mp (by rw [hNu₀₁]; simp)
  have hu₀₂_v₂ : G.Adj u₀₂ v₂ := (G.mem_neighborFinset u₀₂ v₂).mp (by rw [hNu₀₂]; simp)
  have hu₀₂_x₂ : G.Adj u₀₂ x₂ := (G.mem_neighborFinset u₀₂ x₂).mp (by rw [hNu₀₂]; simp)
  have hu₃_u₁₂ : G.Adj u₃ u₁₂ := (G.mem_neighborFinset u₃ u₁₂).mp (by rw [hNu₃]; simp)
  have hu₃_w₃ : G.Adj u₃ w₃ := (G.mem_neighborFinset u₃ w₃).mp (by rw [hNu₃]; simp)
  have hu₄_p₄ : G.Adj u₄ p₄ := (G.mem_neighborFinset u₄ p₄).mp (by rw [hNu₄]; simp)
  have hu₄_q₄ : G.Adj u₄ q₄ := (G.mem_neighborFinset u₄ q₄).mp (by rw [hNu₄]; simp)
  -- Exact neighborhood of v₁: {u₀₁, u₁₂, x₂, p₄}
  have hNv₁ : G.neighborFinset v₁ = {u₀₁, u₁₂, x₂, p₄} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz <;> subst z
      · exact (G.mem_neighborFinset v₁ u₀₁).mpr hu₀₁_v₁.symm
      · exact (G.mem_neighborFinset v₁ u₁₂).mpr hv₁_u₁₂
      · exact (G.mem_neighborFinset v₁ x₂).mpr hv₁_x₂
      · exact (G.mem_neighborFinset v₁ p₄).mpr hv₁_p₄
    · have hnd4 : ([u₀₁, u₁₂, x₂, p₄] : List V).Nodup := by
        simpa [M13] using hpick_nd [1, 9, 8, 11] (by decide)
      have htf4 : ([u₀₁, u₁₂, x₂, p₄] : List V).toFinset = {u₀₁, u₁₂, x₂, p₄} := by
        ext z; simp
      rw [G.card_neighborFinset_eq_degree v₁, hv₁_4, ← htf4, List.toFinset_card_of_nodup hnd4]
      rfl
  -- Exact neighborhood of u₁₂: {u₃, v₁, v₂}
  have hNu₁₂ : G.neighborFinset u₁₂ = {u₃, v₁, v₂} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz <;> subst z
      · exact (G.mem_neighborFinset u₁₂ u₃).mpr hu₃_u₁₂.symm
      · exact (G.mem_neighborFinset u₁₂ v₁).mpr hv₁_u₁₂.symm
      · exact (G.mem_neighborFinset u₁₂ v₂).mpr hv₂_u₁₂.symm
    · have hnd3 : ([u₃, v₁, v₂] : List V).Nodup := by
        simpa [M13] using hpick_nd [3, 5, 7] (by decide)
      have htf3 : ([u₃, v₁, v₂] : List V).toFinset = {u₃, v₁, v₂} := by ext z; simp
      rw [G.card_neighborFinset_eq_degree u₁₂, hu₁₂_3, ← htf3, List.toFinset_card_of_nodup hnd3]
      rfl
  -- Determine G.neighborFinset v₂ \ {u₀₂, u₁₂} ⊆ {x₁, q₄}
  let R₂ : Finset V := G.neighborFinset v₂ \ {u₀₂, u₁₂}
  have hsub_v2 : ({u₀₂, u₁₂} : Finset V) ⊆ G.neighborFinset v₂ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z
    · exact (G.mem_neighborFinset v₂ u₀₂).mpr hu₀₂_v₂.symm
    · exact (G.mem_neighborFinset v₂ u₁₂).mpr hv₂_u₁₂
  have hR₂_card : R₂.card = 2 := by
    have hu₀₂_ne_u₁₂ : u₀₂ ≠ u₁₂ := hpick_ne 2 9 (by decide)
    dsimp only [R₂]
    rw [Finset.card_sdiff_of_subset hsub_v2, G.card_neighborFinset_eq_degree v₂, hv₂_4,
      Finset.card_pair hu₀₂_ne_u₁₂]
  have hR₂_sub : R₂ ⊆ {x₁, q₄} := by
    intro z hz
    rcases Finset.mem_sdiff.mp hz with ⟨hz_nv2, hz_not2⟩
    have hv₂z : G.Adj v₂ z := (G.mem_neighborFinset v₂ z).mp hz_nv2
    have hzU : z ∈ M13.toFinset := hM13_univ ▸ Finset.mem_univ z
    simp only [M13, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
    rcases hzU with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exfalso
      have hv0_v2 : v₂ ∈ G.neighborFinset v₀ := (G.mem_neighborFinset v₀ v₂).mpr (h ▸ hv₂z).symm
      rw [hNv₀] at hv0_v2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_v2
      rcases hv0_v2 with hh | hh | hh | hh
      · exact hpick_ne 7 1 (by decide) hh
      · exact hpick_ne 7 2 (by decide) hh
      · exact hpick_ne 7 3 (by decide) hh
      · exact hpick_ne 7 4 (by decide) hh
    · exfalso
      have hv2_u01 : v₂ ∈ G.neighborFinset u₀₁ := (G.mem_neighborFinset u₀₁ v₂).mpr (h ▸ hv₂z).symm
      rw [hNu₀₁] at hv2_u01
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_u01
      rcases hv2_u01 with hh | hh | hh
      · exact hpick_ne 7 0 (by decide) hh
      · exact hpick_ne 7 5 (by decide) hh
      · exact hpick_ne 7 6 (by decide) hh
    · exact absurd (by simp [h] : z ∈ ({u₀₂, u₁₂} : Finset V)) hz_not2
    · exfalso
      have hv2_u3 : v₂ ∈ G.neighborFinset u₃ := (G.mem_neighborFinset u₃ v₂).mpr (h ▸ hv₂z).symm
      rw [hNu₃] at hv2_u3
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_u3
      rcases hv2_u3 with hh | hh | hh
      · exact hpick_ne 7 0 (by decide) hh
      · exact hpick_ne 7 9 (by decide) hh
      · exact hpick_ne 7 10 (by decide) hh
    · exfalso
      have hv2_u4 : v₂ ∈ G.neighborFinset u₄ := (G.mem_neighborFinset u₄ v₂).mpr (h ▸ hv₂z).symm
      rw [hNu₄] at hv2_u4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_u4
      rcases hv2_u4 with hh | hh | hh
      · exact hpick_ne 7 0 (by decide) hh
      · exact hpick_ne 7 11 (by decide) hh
      · exact hpick_ne 7 12 (by decide) hh
    · exfalso
      have hv2_v1 : v₂ ∈ G.neighborFinset v₁ := (G.mem_neighborFinset v₁ v₂).mpr (h ▸ hv₂z).symm
      rw [hNv₁] at hv2_v1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv2_v1
      rcases hv2_v1 with hh | hh | hh | hh
      · exact hpick_ne 7 1 (by decide) hh
      · exact hpick_ne 7 9 (by decide) hh
      · exact hpick_ne 7 8 (by decide) hh
      · exact hpick_ne 7 11 (by decide) hh
    · simp [h]
    · exact absurd (h ▸ hv₂z) (G.loopless.irrefl v₂)
    · exact absurd hu₀₂_x₂.symm (hc3 u₀₂ v₂ x₂ hu₀₂_v₂ (h ▸ hv₂z))
    · exact absurd (by simp [h] : z ∈ ({u₀₂, u₁₂} : Finset V)) hz_not2
    · exfalso
      rcases no_c4 hc4 hu₃_u₁₂ hv₂_u₁₂.symm (h ▸ hv₂z) hu₃_w₃.symm with h1 | h2
      · exact hpick_ne 3 7 (by decide) h1
      · exact hpick_ne 9 10 (by decide) h2
    · exfalso
      rcases no_c4 hc4 hv₁_u₁₂ hv₂_u₁₂.symm (h ▸ hv₂z) hv₁_p₄.symm with h1 | h2
      · exact hpick_ne 5 7 (by decide) h1
      · exact hpick_ne 9 11 (by decide) h2
    · simp [h]
  have hR₂_eq : R₂ = {x₁, q₄} := by
    apply Finset.eq_of_subset_of_card_le hR₂_sub
    rw [hR₂_card]
    exact Finset.card_insert_le x₁ {q₄}
  have hv₂_x₁ : G.Adj v₂ x₁ :=
    (G.mem_neighborFinset v₂ x₁).mp (Finset.mem_sdiff.mp (show x₁ ∈ R₂ by rw [hR₂_eq]; simp)).1
  have hv₂_q₄ : G.Adj v₂ q₄ :=
    (G.mem_neighborFinset v₂ q₄).mp (Finset.mem_sdiff.mp (show q₄ ∈ R₂ by rw [hR₂_eq]; simp)).1
  have hNv₂ : G.neighborFinset v₂ = {u₀₂, u₁₂, x₁, q₄} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz | hz <;> subst z
      · exact (G.mem_neighborFinset v₂ u₀₂).mpr hu₀₂_v₂.symm
      · exact (G.mem_neighborFinset v₂ u₁₂).mpr hv₂_u₁₂
      · exact (G.mem_neighborFinset v₂ x₁).mpr hv₂_x₁
      · exact (G.mem_neighborFinset v₂ q₄).mpr hv₂_q₄
    · have hnd4 : ([u₀₂, u₁₂, x₁, q₄] : List V).Nodup := by
        simpa [M13] using hpick_nd [2, 9, 6, 12] (by decide)
      have htf4 : ([u₀₂, u₁₂, x₁, q₄] : List V).toFinset = {u₀₂, u₁₂, x₁, q₄} := by
        ext z; simp
      rw [G.card_neighborFinset_eq_degree v₂, hv₂_4, ← htf4, List.toFinset_card_of_nodup hnd4]
      rfl
  -- Helper: if G.Adj a b, then a ∈ G.neighborFinset b
  have hmem_nb : ∀ a b : V, G.Adj a b → a ∈ G.neighborFinset b :=
    fun a b hab => (G.mem_neighborFinset b a).mpr hab.symm
  -- Find the 3rd neighbor zp of p₄: must be w₃
  have hsub_p4 : ({u₄, v₁} : Finset V) ⊆ G.neighborFinset p₄ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z
    · exact (G.mem_neighborFinset p₄ u₄).mpr hu₄_p₄.symm
    · exact (G.mem_neighborFinset p₄ v₁).mpr hv₁_p₄.symm
  have hcard_p4 : (G.neighborFinset p₄ \ {u₄, v₁}).card = 1 := by
    have hu₄_ne_v₁ : u₄ ≠ v₁ := hpick_ne 4 5 (by decide)
    rw [Finset.card_sdiff_of_subset hsub_p4, G.card_neighborFinset_eq_degree p₄, hp₄_3,
      Finset.card_pair hu₄_ne_v₁]
  obtain ⟨zp, hzp_eq⟩ := Finset.card_eq_one.mp hcard_p4
  have hzp_s : zp ∈ G.neighborFinset p₄ \ {u₄, v₁} := hzp_eq ▸ Finset.mem_singleton_self zp
  rcases Finset.mem_sdiff.mp hzp_s with ⟨hzp_np4, hzp_not2⟩
  have hp₄_zp : G.Adj p₄ zp := (G.mem_neighborFinset p₄ zp).mp hzp_np4
  have hp₄_w₃ : G.Adj p₄ w₃ := by
    have hzU : zp ∈ M13.toFinset := hM13_univ ▸ Finset.mem_univ zp
    simp only [M13, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
    rcases hzU with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exfalso
      have hm := hmem_nb p₄ v₀ (h ▸ hp₄_zp); rw [hNv₀] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh | hh
      · exact hpick_ne 11 1 (by decide) hh
      · exact hpick_ne 11 2 (by decide) hh
      · exact hpick_ne 11 3 (by decide) hh
      · exact hpick_ne 11 4 (by decide) hh
    · exfalso
      have hm := hmem_nb p₄ u₀₁ (h ▸ hp₄_zp); rw [hNu₀₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 11 0 (by decide) hh
      · exact hpick_ne 11 5 (by decide) hh
      · exact hpick_ne 11 6 (by decide) hh
    · exfalso
      have hm := hmem_nb p₄ u₀₂ (h ▸ hp₄_zp); rw [hNu₀₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 11 0 (by decide) hh
      · exact hpick_ne 11 7 (by decide) hh
      · exact hpick_ne 11 8 (by decide) hh
    · exfalso
      have hm := hmem_nb p₄ u₃ (h ▸ hp₄_zp); rw [hNu₃] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 11 0 (by decide) hh
      · exact hpick_ne 11 9 (by decide) hh
      · exact hpick_ne 11 10 (by decide) hh
    · exact absurd (by simp [h] : zp ∈ ({u₄, v₁} : Finset V)) hzp_not2
    · exact absurd (by simp [h] : zp ∈ ({u₄, v₁} : Finset V)) hzp_not2
    · exfalso
      rcases no_c4 hc4 hu₀₁_v₁ hv₁_p₄ (h ▸ hp₄_zp) hu₀₁_x₁.symm with h1 | h2
      · exact hpick_ne 1 11 (by decide) h1
      · exact hpick_ne 5 6 (by decide) h2
    · exfalso
      have hm := hmem_nb p₄ v₂ (h ▸ hp₄_zp); rw [hNv₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh | hh
      · exact hpick_ne 11 2 (by decide) hh
      · exact hpick_ne 11 9 (by decide) hh
      · exact hpick_ne 11 6 (by decide) hh
      · exact hpick_ne 11 12 (by decide) hh
    · exact absurd hv₁_x₂.symm (hc3 v₁ p₄ x₂ hv₁_p₄ (h ▸ hp₄_zp))
    · exfalso
      have hm := hmem_nb p₄ u₁₂ (h ▸ hp₄_zp); rw [hNu₁₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 11 3 (by decide) hh
      · exact hpick_ne 11 5 (by decide) hh
      · exact hpick_ne 11 7 (by decide) hh
    · exact h ▸ hp₄_zp
    · exact absurd (h ▸ hp₄_zp) (G.loopless.irrefl p₄)
    · exact absurd hu₄_q₄.symm (hc3 u₄ p₄ q₄ hu₄_p₄ (h ▸ hp₄_zp))
  -- Find the 3rd neighbor zq of q₄: must also be w₃
  have hsub_q4 : ({u₄, v₂} : Finset V) ⊆ G.neighborFinset q₄ := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hz | hz <;> subst z
    · exact (G.mem_neighborFinset q₄ u₄).mpr hu₄_q₄.symm
    · exact (G.mem_neighborFinset q₄ v₂).mpr hv₂_q₄.symm
  have hcard_q4 : (G.neighborFinset q₄ \ {u₄, v₂}).card = 1 := by
    have hu₄_ne_v₂ : u₄ ≠ v₂ := hpick_ne 4 7 (by decide)
    rw [Finset.card_sdiff_of_subset hsub_q4, G.card_neighborFinset_eq_degree q₄, hq₄_3,
      Finset.card_pair hu₄_ne_v₂]
  obtain ⟨zq, hzq_eq⟩ := Finset.card_eq_one.mp hcard_q4
  have hzq_s : zq ∈ G.neighborFinset q₄ \ {u₄, v₂} := hzq_eq ▸ Finset.mem_singleton_self zq
  rcases Finset.mem_sdiff.mp hzq_s with ⟨hzq_nq4, hzq_not2⟩
  have hq₄_zq : G.Adj q₄ zq := (G.mem_neighborFinset q₄ zq).mp hzq_nq4
  have hq₄_w₃ : G.Adj q₄ w₃ := by
    have hzU : zq ∈ M13.toFinset := hM13_univ ▸ Finset.mem_univ zq
    simp only [M13, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
    rcases hzU with h | h | h | h | h | h | h | h | h | h | h | h | h
    · exfalso
      have hm := hmem_nb q₄ v₀ (h ▸ hq₄_zq); rw [hNv₀] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh | hh
      · exact hpick_ne 12 1 (by decide) hh
      · exact hpick_ne 12 2 (by decide) hh
      · exact hpick_ne 12 3 (by decide) hh
      · exact hpick_ne 12 4 (by decide) hh
    · exfalso
      have hm := hmem_nb q₄ u₀₁ (h ▸ hq₄_zq); rw [hNu₀₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 12 0 (by decide) hh
      · exact hpick_ne 12 5 (by decide) hh
      · exact hpick_ne 12 6 (by decide) hh
    · exfalso
      have hm := hmem_nb q₄ u₀₂ (h ▸ hq₄_zq); rw [hNu₀₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 12 0 (by decide) hh
      · exact hpick_ne 12 7 (by decide) hh
      · exact hpick_ne 12 8 (by decide) hh
    · exfalso
      have hm := hmem_nb q₄ u₃ (h ▸ hq₄_zq); rw [hNu₃] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 12 0 (by decide) hh
      · exact hpick_ne 12 9 (by decide) hh
      · exact hpick_ne 12 10 (by decide) hh
    · exact absurd (by simp [h] : zq ∈ ({u₄, v₂} : Finset V)) hzq_not2
    · exfalso
      have hm := hmem_nb q₄ v₁ (h ▸ hq₄_zq); rw [hNv₁] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh | hh
      · exact hpick_ne 12 1 (by decide) hh
      · exact hpick_ne 12 9 (by decide) hh
      · exact hpick_ne 12 8 (by decide) hh
      · exact hpick_ne 12 11 (by decide) hh
    · exact absurd hv₂_x₁.symm (hc3 v₂ q₄ x₁ hv₂_q₄ (h ▸ hq₄_zq))
    · exact absurd (by simp [h] : zq ∈ ({u₄, v₂} : Finset V)) hzq_not2
    · exfalso
      rcases no_c4 hc4 hu₀₂_v₂ hv₂_q₄ (h ▸ hq₄_zq) hu₀₂_x₂.symm with h1 | h2
      · exact hpick_ne 2 12 (by decide) h1
      · exact hpick_ne 7 8 (by decide) h2
    · exfalso
      have hm := hmem_nb q₄ u₁₂ (h ▸ hq₄_zq); rw [hNu₁₂] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hh | hh | hh
      · exact hpick_ne 12 3 (by decide) hh
      · exact hpick_ne 12 5 (by decide) hh
      · exact hpick_ne 12 7 (by decide) hh
    · exact h ▸ hq₄_zq
    · exact absurd hu₄_p₄.symm (hc3 u₄ q₄ p₄ hu₄_q₄ (h ▸ hq₄_zq))
    · exact absurd (h ▸ hq₄_zq) (G.loopless.irrefl q₄)
  -- Now [u₄, p₄, w₃, q₄] is a 4-cycle!
  rcases no_c4 hc4 hu₄_p₄ hp₄_w₃ hq₄_w₃.symm hu₄_q₄.symm with h1 | h2
  · exact hpick_ne 4 10 (by decide) h1
  · exact hpick_ne 11 12 (by decide) h2

/-- Triangle-free order bound `14 <= Fintype.card V` for `R4.H1.R1.H2`. -/
private lemma card_ge_14_of_triangle_free {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hex : ∃ v, 3 < G.degree v)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hcub_nb : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (hmaj : 2 * Fintype.card V < 3 * (Finset.univ.filter (fun x => G.degree x = 3)).card) :
    14 ≤ Fintype.card V := by
  obtain ⟨v_ex, hv_ex⟩ := hex
  have h13_le : 13 ≤ Fintype.card V := by
    have hb := triangle_free_high_deg_bound hindep hc3 hc4 v_ex hv_ex
    omega
  by_contra hlt14
  have hcard13 : Fintype.card V = 13 := by omega
  set T : Finset V := Finset.univ.filter (fun x => G.degree x = 3)
  set H : Finset V := Finset.univ.filter (fun x => 3 < G.degree x)
  obtain ⟨hpart, h3H, _, _⟩ := cubic_stratification_bounds hmin hindep hcub_nb hc4 hmaj
  have hH_pos : 0 < H.card := Finset.card_pos.mpr ⟨v_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_ex⟩⟩
  have hdeg4_H : ∀ v ∈ H, G.degree v = 4 := by
    intro v hv
    have hv3 : 3 < G.degree v := (Finset.mem_filter.mp hv).2
    have hb := triangle_free_high_deg_bound hindep hc3 hc4 v hv3
    omega
  obtain ⟨t, ht_even⟩ := even_T_of_deg4_on_H hmin
    (fun v hv => hdeg4_H v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
  change Fintype.card V = T.card + H.card at hpart
  change 3 * H.card < Fintype.card V at h3H
  change T.card = t + t at ht_even
  have hH_1_or_3 : H.card = 1 ∨ H.card = 3 := by omega
  rcases hH_1_or_3 with hH1 | hH3
  · -- Case |H| = 1: H = {v₀}, N₂(v₀) is 8-vertex 2-regular {C₃, C₄}-free
    obtain ⟨v₀, hv₀_H_eq⟩ := Finset.card_eq_one.mp hH1
    have hv₀_H : v₀ ∈ H := hv₀_H_eq ▸ Finset.mem_singleton_self v₀
    have hv₀_4 : G.degree v₀ = 4 := hdeg4_H v₀ hv₀_H
    have hdeg3_ne : ∀ x : V, x ≠ v₀ → G.degree x = 3 := by
      intro x hx
      have hx_not_H : x ∉ H := by rw [hv₀_H_eq, Finset.mem_singleton]; exact hx
      have hle : G.degree x ≤ 3 := by
        by_contra hgt; exact hx_not_H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have := hmin x; omega
    obtain ⟨_, _, _, _, hdisj_B1_N2, hN2_card, huniv, huniq⟩ :=
      deg4_triangle_free_decomp13 hindep hc3 hc4 hcard13 v₀ hv₀_4
    set N1 : Finset V := G.neighborFinset v₀
    set E : V → Finset V := fun u => (G.neighborFinset u).erase v₀
    set N2 : Finset V := N1.biUnion E
    refine no_two_reg_eight_girth5 hc3 hc4 hc8 N2 hN2_card ?_
    intro x hxN2
    obtain ⟨ux, hux_N1, hxu_E, hux_uniq⟩ := huniq x hxN2
    have hx_not_B1 : x ∉ insert v₀ N1 := Finset.disjoint_right.mp hdisj_B1_N2 hxN2
    have hx_ne_v0 : x ≠ v₀ := fun h => hx_not_B1 (h ▸ Finset.mem_insert_self v₀ N1)
    have hx_not_N1 : x ∉ N1 := fun h => hx_not_B1 (Finset.mem_insert_of_mem h)
    have hux_x : G.Adj ux x := (G.mem_neighborFinset ux x).mp (Finset.mem_of_mem_erase hxu_E)
    have hux_in_Nx : ux ∈ G.neighborFinset x := (G.mem_neighborFinset x ux).mpr hux_x.symm
    have hfilt_eq : N2.filter (G.Adj x) = (G.neighborFinset x).erase ux := by
      ext y
      rw [Finset.mem_filter, Finset.mem_erase, G.mem_neighborFinset]
      constructor
      · rintro ⟨hyN2, hxy⟩
        refine ⟨?_, hxy⟩
        intro hy_eq
        exact Finset.disjoint_left.mp hdisj_B1_N2
          (Finset.mem_insert_of_mem (hy_eq ▸ hux_N1)) hyN2
      · rintro ⟨hy_ne_ux, hxy⟩
        refine ⟨?_, hxy⟩
        have hyU : y ∈ insert v₀ N1 ∪ N2 := huniv ▸ Finset.mem_univ y
        rcases Finset.mem_union.mp hyU with hyB1 | hyN2
        · rcases Finset.mem_insert.mp hyB1 with hyv0 | hyN1
          · exact absurd ((G.mem_neighborFinset v₀ x).mpr (hyv0 ▸ hxy).symm) hx_not_N1
          · exact absurd (hux_uniq y hyN1 hxy.symm) hy_ne_ux
        · exact hyN2
    rw [hfilt_eq, Finset.card_erase_of_mem hux_in_Nx,
      G.card_neighborFinset_eq_degree x, hdeg3_ne x hx_ne_v0]
  · -- Case |H| = 3: H = {v₀, v₁, v₂}
    obtain ⟨v₀, v₁, v₂, hv₀₁, hv₀₂, hv₁₂, hH_eq⟩ := Finset.card_eq_three.mp hH3
    have hv₀_H : v₀ ∈ H := by rw [hH_eq]; simp
    have hv₁_H : v₁ ∈ H := by rw [hH_eq]; simp
    have hv₂_H : v₂ ∈ H := by rw [hH_eq]; simp
    have hv₀_4 : G.degree v₀ = 4 := hdeg4_H v₀ hv₀_H
    have hv₁_4 : G.degree v₁ = 4 := hdeg4_H v₁ hv₁_H
    have hv₂_4 : G.degree v₂ = 4 := hdeg4_H v₂ hv₂_H
    have hdeg3_notH : ∀ x : V, x ∉ H → G.degree x = 3 := by
      intro x hx
      have hle : G.degree x ≤ 3 := by
        by_contra hgt; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      have := hmin x; omega
    have hH_indep : ∀ a ∈ H, ∀ b ∈ H, ¬ G.Adj a b := by
      intro a ha b hb hab
      have ha4 := hdeg4_H a ha
      have hb4 := hdeg4_H b hb
      rcases hindep hab with h1 | h2 <;> omega
    -- Decompose around v₀
    obtain ⟨hN1_card, hN1_deg3, hE_card, hE_disj, hdisj_B1_N2, _, huniv0, huniq0⟩ :=
      deg4_triangle_free_decomp13 hindep hc3 hc4 hcard13 v₀ hv₀_4
    set N1 : Finset V := G.neighborFinset v₀
    set E : V → Finset V := fun u => (G.neighborFinset u).erase v₀
    set N2 : Finset V := N1.biUnion E
    -- Helper: recover full G.neighborFinset u = {v₀, a, b} from E u = {a, b}
    have hNu_from_E : ∀ u ∈ N1, ∀ a b : V, E u = {a, b} → G.neighborFinset u = {v₀, a, b} := by
      intro u hu a b hEu
      ext z
      constructor
      · intro hz
        by_cases hzv : z = v₀
        · simp [hzv]
        · have hze : z ∈ E u := Finset.mem_erase.mpr ⟨hzv, hz⟩
          rw [hEu, Finset.mem_insert, Finset.mem_singleton] at hze
          rcases hze with h | h <;> simp [h]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact (G.mem_neighborFinset u v₀).mpr ((G.mem_neighborFinset v₀ u).mp hu).symm
        · exact Finset.mem_of_mem_erase (show a ∈ E u by rw [hEu]; simp)
        · exact Finset.mem_of_mem_erase (show b ∈ E u by rw [hEu]; simp)
    -- v₁, v₂ ∈ N2
    have hv₁_N2 : v₁ ∈ N2 := by
      have hv1U : v₁ ∈ insert v₀ N1 ∪ N2 := huniv0 ▸ Finset.mem_univ v₁
      rcases Finset.mem_union.mp hv1U with hB1 | hN2
      · rcases Finset.mem_insert.mp hB1 with heq | hN1
        · exact absurd heq.symm hv₀₁
        · exact absurd ((G.mem_neighborFinset v₀ v₁).mp hN1) (hH_indep v₀ hv₀_H v₁ hv₁_H)
      · exact hN2
    have hv₂_N2 : v₂ ∈ N2 := by
      have hv2U : v₂ ∈ insert v₀ N1 ∪ N2 := huniv0 ▸ Finset.mem_univ v₂
      rcases Finset.mem_union.mp hv2U with hB1 | hN2
      · rcases Finset.mem_insert.mp hB1 with heq | hN1
        · exact absurd heq.symm hv₀₂
        · exact absurd ((G.mem_neighborFinset v₀ v₂).mp hN1) (hH_indep v₀ hv₀_H v₂ hv₂_H)
      · exact hN2
    obtain ⟨u₀₁, hu₀₁_N1, hv₁_Eu01, hu₀₁_uniq⟩ := huniq0 v₁ hv₁_N2
    obtain ⟨u₀₂, hu₀₂_N1, hv₂_Eu02, hu₀₂_uniq⟩ := huniq0 v₂ hv₂_N2
    -- Prove u₀₁ ≠ u₀₂ using hcub_nb u₀₁
    have hu₀₁_ne_u₀₂ : u₀₁ ≠ u₀₂ := by
      intro heq
      have hH_sub_u01 : H ⊆ G.neighborFinset u₀₁ := by
        rw [hH_eq]
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz <;> subst z
        · exact (G.mem_neighborFinset u₀₁ v₀).mpr ((G.mem_neighborFinset v₀ u₀₁).mp hu₀₁_N1).symm
        · exact Finset.mem_of_mem_erase hv₁_Eu01
        · exact Finset.mem_of_mem_erase (heq ▸ hv₂_Eu02)
      have hNu01_eq_H : G.neighborFinset u₀₁ = H := by
        symm
        apply Finset.eq_of_subset_of_card_le hH_sub_u01
        rw [G.card_neighborFinset_eq_degree u₀₁, hN1_deg3 u₀₁ hu₀₁_N1, hH3]
      obtain ⟨w, hu01_w, hw3⟩ := hcub_nb u₀₁
      have hw_H : w ∈ H := hNu01_eq_H ▸ (G.mem_neighborFinset u₀₁ w).mpr hu01_w
      have hw4 := hdeg4_H w hw_H
      omega
    -- Decompose around v₁ to find u₁₂ ∈ N(v₁) ∩ N(v₂)
    obtain ⟨_, _, _, _, _, _, huniv1, huniq1⟩ :=
      deg4_triangle_free_decomp13 hindep hc3 hc4 hcard13 v₁ hv₁_4
    have hv₂_N2_v1 : v₂ ∈ (G.neighborFinset v₁).biUnion (fun u => (G.neighborFinset u).erase v₁) := by
      have hv2U : v₂ ∈ insert v₁ (G.neighborFinset v₁) ∪
          (G.neighborFinset v₁).biUnion (fun u => (G.neighborFinset u).erase v₁) :=
        huniv1 ▸ Finset.mem_univ v₂
      rcases Finset.mem_union.mp hv2U with hB1 | hN2
      · rcases Finset.mem_insert.mp hB1 with heq | hN1
        · exact absurd heq.symm hv₁₂
        · exact absurd ((G.mem_neighborFinset v₁ v₂).mp hN1) (hH_indep v₁ hv₁_H v₂ hv₂_H)
      · exact hN2
    obtain ⟨u₁₂, hu₁₂_Nv1, hv₂_Eu12, _⟩ := huniq1 v₂ hv₂_N2_v1
    have hv₁_u₁₂ : G.Adj v₁ u₁₂ := (G.mem_neighborFinset v₁ u₁₂).mp hu₁₂_Nv1
    have hv₂_u₁₂ : G.Adj v₂ u₁₂ :=
      ((G.mem_neighborFinset u₁₂ v₂).mp (Finset.mem_of_mem_erase hv₂_Eu12)).symm
    -- Prove u₁₂ ∈ N2(v₀)
    have hu₁₂_N2 : u₁₂ ∈ N2 := by
      have huU : u₁₂ ∈ insert v₀ N1 ∪ N2 := huniv0 ▸ Finset.mem_univ u₁₂
      rcases Finset.mem_union.mp huU with hB1 | hN2
      · rcases Finset.mem_insert.mp hB1 with heq | hN1
        · exact absurd (heq ▸ hv₁_u₁₂) (hH_indep v₁ hv₁_H v₀ hv₀_H)
        · have h1 : u₁₂ = u₀₁ := hu₀₁_uniq u₁₂ hN1 hv₁_u₁₂.symm
          have h2 : u₁₂ = u₀₂ := hu₀₂_uniq u₁₂ hN1 hv₂_u₁₂.symm
          exact absurd (h1.symm.trans h2) hu₀₁_ne_u₀₂
      · exact hN2
    obtain ⟨u₃, hu₃_N1, hu₁₂_Eu3, _⟩ := huniq0 u₁₂ hu₁₂_N2
    have hu₃_u₁₂ : G.Adj u₃ u₁₂ := (G.mem_neighborFinset u₃ u₁₂).mp (Finset.mem_of_mem_erase hu₁₂_Eu3)
    have hu₀₁_v₁ : G.Adj u₀₁ v₁ := (G.mem_neighborFinset u₀₁ v₁).mp (Finset.mem_of_mem_erase hv₁_Eu01)
    have hu₀₂_v₂ : G.Adj u₀₂ v₂ := (G.mem_neighborFinset u₀₂ v₂).mp (Finset.mem_of_mem_erase hv₂_Eu02)
    have hu₃_ne_u01 : u₃ ≠ u₀₁ := fun h => hc3 u₀₁ v₁ u₁₂ hu₀₁_v₁ hv₁_u₁₂ (h ▸ hu₃_u₁₂).symm
    have hu₃_ne_u02 : u₃ ≠ u₀₂ := fun h => hc3 u₀₂ v₂ u₁₂ hu₀₂_v₂ hv₂_u₁₂ (h ▸ hu₃_u₁₂).symm
    -- Extract u₄ from N1 \ {u₀₁, u₀₂, u₃}
    have hsub3_N1 : ({u₀₁, u₀₂, u₃} : Finset V) ⊆ N1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz <;> (rw [hz]; assumption)
    have hcard3 : ({u₀₁, u₀₂, u₃} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hu₀₁_ne_u₀₂, hu₃_ne_u01.symm]),
        Finset.card_pair hu₃_ne_u02.symm]
    have hsdiff_u4 : (N1 \ {u₀₁, u₀₂, u₃}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub3_N1, hN1_card, hcard3]
    obtain ⟨u₄, hu₄_eq⟩ := Finset.card_eq_one.mp hsdiff_u4
    have hu₄_s : u₄ ∈ N1 \ {u₀₁, u₀₂, u₃} := hu₄_eq ▸ Finset.mem_singleton_self u₄
    rcases Finset.mem_sdiff.mp hu₄_s with ⟨hu₄_N1, hu₄_not3⟩
    have hu₄_ne : u₄ ≠ u₀₁ ∧ u₄ ≠ u₀₂ ∧ u₄ ≠ u₃ := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu₄_not3
      exact hu₄_not3
    have hNv₀_eq : G.neighborFinset v₀ = {u₀₁, u₀₂, u₃, u₄} := by
      change N1 = {u₀₁, u₀₂, u₃, u₄}
      ext z
      constructor
      · intro hz
        by_cases hz3 : z ∈ ({u₀₁, u₀₂, u₃} : Finset V)
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz3
          rcases hz3 with h | h | h <;> simp [h]
        · have hzs : z ∈ N1 \ {u₀₁, u₀₂, u₃} := Finset.mem_sdiff.mpr ⟨hz, hz3⟩
          rw [hu₄_eq, Finset.mem_singleton] at hzs
          simp [hzs]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz | hz | hz <;> (rw [hz]; assumption)
    -- Extract second elements of E u₀₁, E u₀₂, E u₃, and both elements of E u₄
    have hex_other : ∀ u ∈ N1, ∀ a ∈ E u, ∃ b : V, b ≠ a ∧ E u = {a, b} := by
      intro u hu a ha
      have hce : ((E u).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem ha, hE_card u hu]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hce
      have hb_er : b ∈ (E u).erase a := hb_eq ▸ Finset.mem_singleton_self b
      rcases Finset.mem_erase.mp hb_er with ⟨hb_ne_a, hb_E⟩
      refine ⟨b, hb_ne_a, ?_⟩
      ext z
      constructor
      · intro hz
        by_cases hza : z = a
        · simp [hza]
        · have hze : z ∈ (E u).erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
          rw [hb_eq, Finset.mem_singleton] at hze
          simp [hze]
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hz | hz <;> (rw [hz]; assumption)
    obtain ⟨x₁, hx₁_ne_v1, hEu01⟩ := hex_other u₀₁ hu₀₁_N1 v₁ hv₁_Eu01
    obtain ⟨x₂, hx₂_ne_v2, hEu02⟩ := hex_other u₀₂ hu₀₂_N1 v₂ hv₂_Eu02
    obtain ⟨w₃, hw₃_ne_u12, hEu3⟩ := hex_other u₃ hu₃_N1 u₁₂ hu₁₂_Eu3
    obtain ⟨a₄, b₄, ha₄b₄_ne, hEu4⟩ := Finset.card_eq_two.mp (hE_card u₄ hu₄_N1)
    have hNu₀₁ := hNu_from_E u₀₁ hu₀₁_N1 v₁ x₁ hEu01
    have hNu₀₂ := hNu_from_E u₀₂ hu₀₂_N1 v₂ x₂ hEu02
    have hNu₃ := hNu_from_E u₃ hu₃_N1 u₁₂ w₃ hEu3
    have hNu₄ := hNu_from_E u₄ hu₄_N1 a₄ b₄ hEu4
    -- Build Nodup of all 13 vertices from pairwise disjointness of {v₀}, N1, E u₀₁..E u₄
    have hnot_B1_of_E : ∀ u ∈ N1, ∀ z ∈ E u, z ∉ insert v₀ N1 := by
      intro u hu z hz
      exact Finset.disjoint_right.mp hdisj_B1_N2 (Finset.mem_biUnion.mpr ⟨u, hu, hz⟩)
    have hne_E : ∀ u ∈ N1, ∀ u' ∈ N1, u ≠ u' → ∀ z ∈ E u, ∀ z' ∈ E u', z ≠ z' := by
      intro u hu u' hu' hne z hz z' hz' heq
      exact Finset.disjoint_left.mp (hE_disj u hu u' hu' hne) hz (heq ▸ hz')
    have hv₁_E : v₁ ∈ E u₀₁ := hv₁_Eu01
    have hx₁_E : x₁ ∈ E u₀₁ := by rw [hEu01]; simp
    have hv₂_E : v₂ ∈ E u₀₂ := hv₂_Eu02
    have hx₂_E : x₂ ∈ E u₀₂ := by rw [hEu02]; simp
    have hu₁₂_E : u₁₂ ∈ E u₃ := hu₁₂_Eu3
    have hw₃_E : w₃ ∈ E u₃ := by rw [hEu3]; simp
    have ha₄_E : a₄ ∈ E u₄ := by rw [hEu4]; simp
    have hb₄_E : b₄ ∈ E u₄ := by rw [hEu4]; simp
    have hB1_ne : ∀ b ∈ insert v₀ N1, ∀ u ∈ N1, ∀ z ∈ E u, b ≠ z := by
      intro b hb u hu z hz heq
      exact hnot_B1_of_E u hu z hz (heq ▸ hb)
    have hv0_B1 : v₀ ∈ insert v₀ N1 := Finset.mem_insert_self _ _
    have hu01_B1 : u₀₁ ∈ insert v₀ N1 := Finset.mem_insert_of_mem hu₀₁_N1
    have hu02_B1 : u₀₂ ∈ insert v₀ N1 := Finset.mem_insert_of_mem hu₀₂_N1
    have hu3_B1 : u₃ ∈ insert v₀ N1 := Finset.mem_insert_of_mem hu₃_N1
    have hu4_B1 : u₄ ∈ insert v₀ N1 := Finset.mem_insert_of_mem hu₄_N1
    have hv0_not_N1 : v₀ ∉ N1 := by simp [N1]
    let M13 : List V := [v₀, u₀₁, u₀₂, u₃, u₄, v₁, x₁, v₂, x₂, u₁₂, w₃, a₄, b₄]
    have hnd13 : M13.Nodup := by
      simp only [M13, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ha₄b₄_ne⟩
      · exact ⟨fun h => hv0_not_N1 (h ▸ hu₀₁_N1), fun h => hv0_not_N1 (h ▸ hu₀₂_N1),
          fun h => hv0_not_N1 (h ▸ hu₃_N1), fun h => hv0_not_N1 (h ▸ hu₄_N1),
          hB1_ne v₀ hv0_B1 u₀₁ hu₀₁_N1 v₁ hv₁_E, hB1_ne v₀ hv0_B1 u₀₁ hu₀₁_N1 x₁ hx₁_E,
          hB1_ne v₀ hv0_B1 u₀₂ hu₀₂_N1 v₂ hv₂_E, hB1_ne v₀ hv0_B1 u₀₂ hu₀₂_N1 x₂ hx₂_E,
          hB1_ne v₀ hv0_B1 u₃ hu₃_N1 u₁₂ hu₁₂_E, hB1_ne v₀ hv0_B1 u₃ hu₃_N1 w₃ hw₃_E,
          hB1_ne v₀ hv0_B1 u₄ hu₄_N1 a₄ ha₄_E, hB1_ne v₀ hv0_B1 u₄ hu₄_N1 b₄ hb₄_E⟩
      · exact ⟨hu₀₁_ne_u₀₂, hu₃_ne_u01.symm, hu₄_ne.1.symm,
          hB1_ne u₀₁ hu01_B1 u₀₁ hu₀₁_N1 v₁ hv₁_E, hB1_ne u₀₁ hu01_B1 u₀₁ hu₀₁_N1 x₁ hx₁_E,
          hB1_ne u₀₁ hu01_B1 u₀₂ hu₀₂_N1 v₂ hv₂_E, hB1_ne u₀₁ hu01_B1 u₀₂ hu₀₂_N1 x₂ hx₂_E,
          hB1_ne u₀₁ hu01_B1 u₃ hu₃_N1 u₁₂ hu₁₂_E, hB1_ne u₀₁ hu01_B1 u₃ hu₃_N1 w₃ hw₃_E,
          hB1_ne u₀₁ hu01_B1 u₄ hu₄_N1 a₄ ha₄_E, hB1_ne u₀₁ hu01_B1 u₄ hu₄_N1 b₄ hb₄_E⟩
      · exact ⟨hu₃_ne_u02.symm, hu₄_ne.2.1.symm,
          hB1_ne u₀₂ hu02_B1 u₀₁ hu₀₁_N1 v₁ hv₁_E, hB1_ne u₀₂ hu02_B1 u₀₁ hu₀₁_N1 x₁ hx₁_E,
          hB1_ne u₀₂ hu02_B1 u₀₂ hu₀₂_N1 v₂ hv₂_E, hB1_ne u₀₂ hu02_B1 u₀₂ hu₀₂_N1 x₂ hx₂_E,
          hB1_ne u₀₂ hu02_B1 u₃ hu₃_N1 u₁₂ hu₁₂_E, hB1_ne u₀₂ hu02_B1 u₃ hu₃_N1 w₃ hw₃_E,
          hB1_ne u₀₂ hu02_B1 u₄ hu₄_N1 a₄ ha₄_E, hB1_ne u₀₂ hu02_B1 u₄ hu₄_N1 b₄ hb₄_E⟩
      · exact ⟨hu₄_ne.2.2.symm,
          hB1_ne u₃ hu3_B1 u₀₁ hu₀₁_N1 v₁ hv₁_E, hB1_ne u₃ hu3_B1 u₀₁ hu₀₁_N1 x₁ hx₁_E,
          hB1_ne u₃ hu3_B1 u₀₂ hu₀₂_N1 v₂ hv₂_E, hB1_ne u₃ hu3_B1 u₀₂ hu₀₂_N1 x₂ hx₂_E,
          hB1_ne u₃ hu3_B1 u₃ hu₃_N1 u₁₂ hu₁₂_E, hB1_ne u₃ hu3_B1 u₃ hu₃_N1 w₃ hw₃_E,
          hB1_ne u₃ hu3_B1 u₄ hu₄_N1 a₄ ha₄_E, hB1_ne u₃ hu3_B1 u₄ hu₄_N1 b₄ hb₄_E⟩
      · exact ⟨hB1_ne u₄ hu4_B1 u₀₁ hu₀₁_N1 v₁ hv₁_E, hB1_ne u₄ hu4_B1 u₀₁ hu₀₁_N1 x₁ hx₁_E,
          hB1_ne u₄ hu4_B1 u₀₂ hu₀₂_N1 v₂ hv₂_E, hB1_ne u₄ hu4_B1 u₀₂ hu₀₂_N1 x₂ hx₂_E,
          hB1_ne u₄ hu4_B1 u₃ hu₃_N1 u₁₂ hu₁₂_E, hB1_ne u₄ hu4_B1 u₃ hu₃_N1 w₃ hw₃_E,
          hB1_ne u₄ hu4_B1 u₄ hu₄_N1 a₄ ha₄_E, hB1_ne u₄ hu4_B1 u₄ hu₄_N1 b₄ hb₄_E⟩
      · exact ⟨hx₁_ne_v1.symm,
          hne_E u₀₁ hu₀₁_N1 u₀₂ hu₀₂_N1 hu₀₁_ne_u₀₂ v₁ hv₁_E v₂ hv₂_E,
          hne_E u₀₁ hu₀₁_N1 u₀₂ hu₀₂_N1 hu₀₁_ne_u₀₂ v₁ hv₁_E x₂ hx₂_E,
          hne_E u₀₁ hu₀₁_N1 u₃ hu₃_N1 hu₃_ne_u01.symm v₁ hv₁_E u₁₂ hu₁₂_E,
          hne_E u₀₁ hu₀₁_N1 u₃ hu₃_N1 hu₃_ne_u01.symm v₁ hv₁_E w₃ hw₃_E,
          hne_E u₀₁ hu₀₁_N1 u₄ hu₄_N1 hu₄_ne.1.symm v₁ hv₁_E a₄ ha₄_E,
          hne_E u₀₁ hu₀₁_N1 u₄ hu₄_N1 hu₄_ne.1.symm v₁ hv₁_E b₄ hb₄_E⟩
      · exact ⟨hne_E u₀₁ hu₀₁_N1 u₀₂ hu₀₂_N1 hu₀₁_ne_u₀₂ x₁ hx₁_E v₂ hv₂_E,
          hne_E u₀₁ hu₀₁_N1 u₀₂ hu₀₂_N1 hu₀₁_ne_u₀₂ x₁ hx₁_E x₂ hx₂_E,
          hne_E u₀₁ hu₀₁_N1 u₃ hu₃_N1 hu₃_ne_u01.symm x₁ hx₁_E u₁₂ hu₁₂_E,
          hne_E u₀₁ hu₀₁_N1 u₃ hu₃_N1 hu₃_ne_u01.symm x₁ hx₁_E w₃ hw₃_E,
          hne_E u₀₁ hu₀₁_N1 u₄ hu₄_N1 hu₄_ne.1.symm x₁ hx₁_E a₄ ha₄_E,
          hne_E u₀₁ hu₀₁_N1 u₄ hu₄_N1 hu₄_ne.1.symm x₁ hx₁_E b₄ hb₄_E⟩
      · exact ⟨hx₂_ne_v2.symm,
          hne_E u₀₂ hu₀₂_N1 u₃ hu₃_N1 hu₃_ne_u02.symm v₂ hv₂_E u₁₂ hu₁₂_E,
          hne_E u₀₂ hu₀₂_N1 u₃ hu₃_N1 hu₃_ne_u02.symm v₂ hv₂_E w₃ hw₃_E,
          hne_E u₀₂ hu₀₂_N1 u₄ hu₄_N1 hu₄_ne.2.1.symm v₂ hv₂_E a₄ ha₄_E,
          hne_E u₀₂ hu₀₂_N1 u₄ hu₄_N1 hu₄_ne.2.1.symm v₂ hv₂_E b₄ hb₄_E⟩
      · exact ⟨hne_E u₀₂ hu₀₂_N1 u₃ hu₃_N1 hu₃_ne_u02.symm x₂ hx₂_E u₁₂ hu₁₂_E,
          hne_E u₀₂ hu₀₂_N1 u₃ hu₃_N1 hu₃_ne_u02.symm x₂ hx₂_E w₃ hw₃_E,
          hne_E u₀₂ hu₀₂_N1 u₄ hu₄_N1 hu₄_ne.2.1.symm x₂ hx₂_E a₄ ha₄_E,
          hne_E u₀₂ hu₀₂_N1 u₄ hu₄_N1 hu₄_ne.2.1.symm x₂ hx₂_E b₄ hb₄_E⟩
      · exact ⟨hw₃_ne_u12.symm,
          hne_E u₃ hu₃_N1 u₄ hu₄_N1 hu₄_ne.2.2.symm u₁₂ hu₁₂_E a₄ ha₄_E,
          hne_E u₃ hu₃_N1 u₄ hu₄_N1 hu₄_ne.2.2.symm u₁₂ hu₁₂_E b₄ hb₄_E⟩
      · exact ⟨hne_E u₃ hu₃_N1 u₄ hu₄_N1 hu₄_ne.2.2.symm w₃ hw₃_E a₄ ha₄_E,
          hne_E u₃ hu₃_N1 u₄ hu₄_N1 hu₄_ne.2.2.symm w₃ hw₃_E b₄ hb₄_E⟩
    have hpick_nd : ∀ (I : List (Fin 13)), I.Nodup →
        (I.map (fun k => M13[k.val]'(by simp [M13]))).Nodup :=
      pick_nd (by simp [M13]) hnd13
    have hpick_ne : ∀ (i j : Fin 13), i ≠ j →
        M13[i.val]'(by simp [M13]) ≠ M13[j.val]'(by simp [M13]) :=
      pick_ne (by simp [M13]) hnd13
    have hM13_univ : M13.toFinset = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      rw [Finset.card_univ, hcard13, List.toFinset_card_of_nodup hnd13]
      rfl
    have hu₁₂_3 : G.degree u₁₂ = 3 := hdeg3_notH u₁₂ (by
      rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨hpick_ne 9 0 (by decide), hpick_ne 9 5 (by decide), hpick_ne 9 7 (by decide)⟩)
    have ha₄_3 : G.degree a₄ = 3 := hdeg3_notH a₄ (by
      rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨hpick_ne 11 0 (by decide), hpick_ne 11 5 (by decide), hpick_ne 11 7 (by decide)⟩)
    have hb₄_3 : G.degree b₄ = 3 := hdeg3_notH b₄ (by
      rw [hH_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, not_or, not_or]
      exact ⟨hpick_ne 12 0 (by decide), hpick_ne 12 5 (by decide), hpick_ne 12 7 (by decide)⟩)
    -- Analyze R₁ := G.neighborFinset v₁ \ {u₀₁, u₁₂}
    let R₁ : Finset V := G.neighborFinset v₁ \ {u₀₁, u₁₂}
    have hsub_v1 : ({u₀₁, u₁₂} : Finset V) ⊆ G.neighborFinset v₁ := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> subst z
      · exact (G.mem_neighborFinset v₁ u₀₁).mpr hu₀₁_v₁.symm
      · exact hu₁₂_Nv1
    have hR₁_card : R₁.card = 2 := by
      have hu₀₁_ne_u₁₂ : u₀₁ ≠ u₁₂ := hpick_ne 1 9 (by decide)
      dsimp only [R₁]
      rw [Finset.card_sdiff_of_subset hsub_v1, G.card_neighborFinset_eq_degree v₁, hv₁_4,
        Finset.card_pair hu₀₁_ne_u₁₂]
    have hu₀₁_x₁ : G.Adj u₀₁ x₁ := (G.mem_neighborFinset u₀₁ x₁).mp (by rw [hNu₀₁]; simp)
    have hu₃_w₃ : G.Adj u₃ w₃ := (G.mem_neighborFinset u₃ w₃).mp (by rw [hNu₃]; simp)
    have hu₄_a₄ : G.Adj u₄ a₄ := (G.mem_neighborFinset u₄ a₄).mp (by rw [hNu₄]; simp)
    have hu₄_b₄ : G.Adj u₄ b₄ := (G.mem_neighborFinset u₄ b₄).mp (by rw [hNu₄]; simp)
    have hR₁_sub : R₁ ⊆ {x₂, a₄, b₄} := by
      intro z hz
      rcases Finset.mem_sdiff.mp hz with ⟨hz_nv1, hz_not2⟩
      have hv₁z : G.Adj v₁ z := (G.mem_neighborFinset v₁ z).mp hz_nv1
      have hzU : z ∈ M13.toFinset := hM13_univ ▸ Finset.mem_univ z
      simp only [M13, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hzU
      rcases hzU with h | h | h | h | h | h | h | h | h | h | h | h | h
      · exact absurd (h ▸ hv₁z) (hH_indep v₁ hv₁_H v₀ hv₀_H)
      · exact absurd (by simp [h] : z ∈ ({u₀₁, u₁₂} : Finset V)) hz_not2
      · exact absurd (hu₀₁_uniq u₀₂ hu₀₂_N1 (h ▸ hv₁z).symm) hu₀₁_ne_u₀₂.symm
      · exact absurd (hu₀₁_uniq u₃ hu₃_N1 (h ▸ hv₁z).symm) hu₃_ne_u01
      · exact absurd (hu₀₁_uniq u₄ hu₄_N1 (h ▸ hv₁z).symm) hu₄_ne.1
      · exact absurd (h ▸ hv₁z) (G.loopless.irrefl v₁)
      · exact absurd hu₀₁_x₁.symm (hc3 u₀₁ v₁ x₁ hu₀₁_v₁ (h ▸ hv₁z))
      · exact absurd (h ▸ hv₁z) (hH_indep v₁ hv₁_H v₂ hv₂_H)
      · simp [h]
      · exact absurd (by simp [h] : z ∈ ({u₀₁, u₁₂} : Finset V)) hz_not2
      · exfalso
        rcases no_c4 hc4 hu₃_u₁₂ hv₁_u₁₂.symm (h ▸ hv₁z) hu₃_w₃.symm with h1 | h2
        · exact hpick_ne 3 5 (by decide) h1
        · exact hpick_ne 9 10 (by decide) h2
      · simp [h]
      · simp [h]
    have hnot_both_ab4 : ¬ (a₄ ∈ R₁ ∧ b₄ ∈ R₁) := by
      rintro ⟨haR, hbR⟩
      have hv₁_a₄ : G.Adj v₁ a₄ := (G.mem_neighborFinset v₁ a₄).mp (Finset.mem_sdiff.mp haR).1
      have hv₁_b₄ : G.Adj v₁ b₄ := (G.mem_neighborFinset v₁ b₄).mp (Finset.mem_sdiff.mp hbR).1
      rcases no_c4 hc4 hu₄_a₄ hv₁_a₄.symm hv₁_b₄ hu₄_b₄.symm with h1 | h2
      · exact hpick_ne 4 5 (by decide) h1
      · exact hpick_ne 11 12 (by decide) h2
    have hx₂_R₁ : x₂ ∈ R₁ := by
      by_contra hx₂_not
      have hsub_ab : R₁ ⊆ {a₄, b₄} := by
        intro z hz
        have hz3 := hR₁_sub hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 ⊢
        rcases hz3 with h | h | h
        · exact absurd (h ▸ hz) hx₂_not
        · exact Or.inl h
        · exact Or.inr h
      have hR₁_eq_ab : R₁ = {a₄, b₄} := by
        apply Finset.eq_of_subset_of_card_le hsub_ab
        rw [hR₁_card]
        exact Finset.card_insert_le a₄ {b₄}
      exact hnot_both_ab4 ⟨by rw [hR₁_eq_ab]; simp, by rw [hR₁_eq_ab]; simp⟩
    have hv₁_x₂ : G.Adj v₁ x₂ := (G.mem_neighborFinset v₁ x₂).mp (Finset.mem_sdiff.mp hx₂_R₁).1
    have hcard_er_x2 : (R₁.erase x₂).card = 1 := by
      rw [Finset.card_erase_of_mem hx₂_R₁, hR₁_card]
    obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard_er_x2
    have hp_er : p ∈ R₁.erase x₂ := hp_eq ▸ Finset.mem_singleton_self p
    rcases Finset.mem_erase.mp hp_er with ⟨hp_ne_x2, hp_R1⟩
    have hv₁_p : G.Adj v₁ p := (G.mem_neighborFinset v₁ p).mp (Finset.mem_sdiff.mp hp_R1).1
    have hp_ab : p = a₄ ∨ p = b₄ := by
      have hp3 := hR₁_sub hp_R1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp3
      rcases hp3 with h | h | h
      · exact absurd h hp_ne_x2
      · exact Or.inl h
      · exact Or.inr h
    rcases hp_ab with hpa | hpb
    · exact h3_order13_contradiction hc3 hc4 hcard13
        v₀ u₀₁ u₀₂ u₃ u₄ v₁ x₁ v₂ x₂ u₁₂ w₃ a₄ b₄ hnd13
        hv₁_4 hv₂_4 hu₁₂_3 ha₄_3 hb₄_3
        hNv₀_eq hNu₀₁ hNu₀₂ hNu₃ hNu₄ hv₁_u₁₂ hv₂_u₁₂ hv₁_x₂ (hpa ▸ hv₁_p)
    · have hnd13_swap : ([v₀, u₀₁, u₀₂, u₃, u₄, v₁, x₁, v₂, x₂, u₁₂, w₃, b₄, a₄] : List V).Nodup := by
        simpa [M13] using hpick_nd [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 11] (by decide)
      have hNu₄_swap : G.neighborFinset u₄ = {v₀, b₄, a₄} := by
        rw [hNu₄]; ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h <;> simp [h],
          fun h => by rcases h with h | h | h <;> simp [h]⟩
      exact h3_order13_contradiction hc3 hc4 hcard13
        v₀ u₀₁ u₀₂ u₃ u₄ v₁ x₁ v₂ x₂ u₁₂ w₃ b₄ a₄ hnd13_swap
        hv₁_4 hv₂_4 hu₁₂_3 hb₄_3 ha₄_3
        hNv₀_eq hNu₀₁ hNu₀₂ hNu₃ hNu₄_swap hv₁_u₁₂ hv₂_u₁₂ hv₁_x₂ (hpb ▸ hv₁_p)

end TriangleFreeOrder14

/- ### Section 4: High-Girth Edge-Moore and Non-Backtracking Ball Bounds -/

section HighGirthBounds

/-- Edge-Moore expansion around `v ~ u₁` (`3 < G.degree v`, `G.degree u₁ = 3`) in a `{C_3, C_4, C_5}`-free
graph with minimum degree `>= 3` proves `3 * G.degree v + 5 <= Fintype.card V`. -/
private lemma girth6_edge_moore_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hindep : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (v : V) (hv : 3 < G.degree v) :
    3 * G.degree v + 5 ≤ Fintype.card V := by
  have hNv_pos : 0 < (G.neighborFinset v).card := by
    rw [G.card_neighborFinset_eq_degree]; omega
  obtain ⟨u₁, hu₁_Nv⟩ := Finset.card_pos.mp hNv_pos
  have hvu₁ : G.Adj v u₁ := (G.mem_neighborFinset v u₁).mp hu₁_Nv
  have hu₁_3 : G.degree u₁ = 3 := by
    rcases hindep hvu₁ with h1 | h2
    · omega
    · exact h2
  let S₀ : Finset V := {v, u₁}
  let A : Finset V := (G.neighborFinset v).erase u₁
  let B : Finset V := (G.neighborFinset u₁).erase v
  let EA : V → Finset V := fun a => (G.neighborFinset a).erase v
  let EB : V → Finset V := fun b => (G.neighborFinset b).erase u₁
  let A₂ : Finset V := A.biUnion EA
  let B₂ : Finset V := B.biUnion EB
  have hS₀_card : S₀.card = 2 := Finset.card_pair hvu₁.ne
  have hA_card : A.card = G.degree v - 1 := by
    dsimp only [A]
    rw [Finset.card_erase_of_mem hu₁_Nv, G.card_neighborFinset_eq_degree]
  have hv_in_Nu1 : v ∈ G.neighborFinset u₁ := (G.mem_neighborFinset u₁ v).mpr hvu₁.symm
  have hB_card : B.card = 2 := by
    dsimp only [B]
    rw [Finset.card_erase_of_mem hv_in_Nu1, G.card_neighborFinset_eq_degree u₁, hu₁_3]
  have hA_deg3 : ∀ a ∈ A, G.degree a = 3 := by
    intro a ha
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_of_mem_erase ha)
    rcases hindep hva with h1 | h2
    · omega
    · exact h2
  have hEA_card : ∀ a ∈ A, (EA a).card = 2 := by
    intro a ha
    have hv_in_Na : v ∈ G.neighborFinset a :=
      (G.mem_neighborFinset a v).mpr ((G.mem_neighborFinset v a).mp (Finset.mem_of_mem_erase ha)).symm
    dsimp only [EA]
    rw [Finset.card_erase_of_mem hv_in_Na, G.card_neighborFinset_eq_degree a, hA_deg3 a ha]
  have hEA_disj : ∀ a₁ ∈ A, ∀ a₂ ∈ A, a₁ ≠ a₂ → Disjoint (EA a₁) (EA a₂) := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_erase.mp hz₁ with ⟨hz_ne_v, ha₁z_m⟩
    have ha₂z_m := Finset.mem_of_mem_erase hz₂
    rcases no_c4 hc4
        ((G.mem_neighborFinset v a₁).mp (Finset.mem_of_mem_erase ha₁))
        ((G.mem_neighborFinset a₁ z).mp ha₁z_m)
        ((G.mem_neighborFinset a₂ z).mp ha₂z_m).symm
        ((G.mem_neighborFinset v a₂).mp (Finset.mem_of_mem_erase ha₂)).symm with h1 | h2
    · exact hz_ne_v h1.symm
    · exact hne h2
  have hA₂_card : A₂.card = 2 * (G.degree v - 1) := by
    dsimp only [A₂]
    rw [Finset.card_biUnion (fun a₁ ha₁ a₂ ha₂ hne => hEA_disj a₁ ha₁ a₂ ha₂ hne),
      Finset.sum_congr rfl hEA_card, Finset.sum_const, smul_eq_mul, hA_card, Nat.mul_comm]
  have hEB_card : ∀ b ∈ B, 2 ≤ (EB b).card := by
    intro b hb
    have hu1_in_Nb : u₁ ∈ G.neighborFinset b :=
      (G.mem_neighborFinset b u₁).mpr ((G.mem_neighborFinset u₁ b).mp (Finset.mem_of_mem_erase hb)).symm
    dsimp only [EB]
    rw [Finset.card_erase_of_mem hu1_in_Nb, G.card_neighborFinset_eq_degree b]
    have := hmin b; omega
  have hEB_disj : ∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ≠ b₂ → Disjoint (EB b₁) (EB b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_erase.mp hz₁ with ⟨hz_ne_u1, hb₁z_m⟩
    have hb₂z_m := Finset.mem_of_mem_erase hz₂
    rcases no_c4 hc4
        ((G.mem_neighborFinset u₁ b₁).mp (Finset.mem_of_mem_erase hb₁))
        ((G.mem_neighborFinset b₁ z).mp hb₁z_m)
        ((G.mem_neighborFinset b₂ z).mp hb₂z_m).symm
        ((G.mem_neighborFinset u₁ b₂).mp (Finset.mem_of_mem_erase hb₂)).symm with h1 | h2
    · exact hz_ne_u1 h1.symm
    · exact hne h2
  have hB₂_card : 4 ≤ B₂.card := by
    dsimp only [B₂]
    rw [Finset.card_biUnion (fun b₁ hb₁ b₂ hb₂ hne => hEB_disj b₁ hb₁ b₂ hb₂ hne)]
    calc 4 = ∑ _ ∈ B, 2 := by rw [Finset.sum_const, smul_eq_mul, hB_card]
      _ ≤ ∑ b ∈ B, (EB b).card := Finset.sum_le_sum hEB_card
  -- Pairwise disjointness among S₀, A, B, A₂, B₂
  have hdisj_S0_A : Disjoint S₀ A := by
    rw [Finset.disjoint_left]
    intro z hzS hzA
    rcases Finset.mem_erase.mp hzA with ⟨hz_ne_u1, hzv_m⟩
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with h1 | h2
    · exact G.loopless.irrefl v ((G.mem_neighborFinset v v).mp (h1 ▸ hzv_m))
    · exact hz_ne_u1 h2
  have hdisj_S0_B : Disjoint S₀ B := by
    rw [Finset.disjoint_left]
    intro z hzS hzB
    rcases Finset.mem_erase.mp hzB with ⟨hz_ne_v, hzu1_m⟩
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with h1 | h2
    · exact hz_ne_v h1
    · exact G.loopless.irrefl u₁ ((G.mem_neighborFinset u₁ u₁).mp (h2 ▸ hzu1_m))
  have hdisj_A_B : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro z hzA hzB
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_of_mem_erase hzA)
    have hu₁z : G.Adj u₁ z := (G.mem_neighborFinset u₁ z).mp (Finset.mem_of_mem_erase hzB)
    exact hc3 v u₁ z hvu₁ hu₁z hvz.symm
  have hdisj_S0_A2 : Disjoint S₀ A₂ := by
    rw [Finset.disjoint_left]
    intro z hzS hzA2
    obtain ⟨a, haA, hza⟩ := Finset.mem_biUnion.mp hzA2
    rcases Finset.mem_erase.mp hza with ⟨hz_ne_v, haz_m⟩
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_of_mem_erase haA)
    have haz : G.Adj a z := (G.mem_neighborFinset a z).mp haz_m
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with h1 | h2
    · exact hz_ne_v h1
    · exact hc3 v a u₁ hva (h2 ▸ haz) hvu₁.symm
  have hdisj_A_A2 : Disjoint A A₂ := by
    rw [Finset.disjoint_left]
    intro z hzA hzA2
    obtain ⟨a, haA, hza⟩ := Finset.mem_biUnion.mp hzA2
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp (Finset.mem_of_mem_erase haA)
    have haz : G.Adj a z := (G.mem_neighborFinset a z).mp (Finset.mem_of_mem_erase hza)
    have hvz : G.Adj v z := (G.mem_neighborFinset v z).mp (Finset.mem_of_mem_erase hzA)
    exact hc3 v a z hva haz hvz.symm
  have hdisj_B_A2 : Disjoint B A₂ := by
    rw [Finset.disjoint_left]
    intro b hbB hbA2
    obtain ⟨a, haA, hba⟩ := Finset.mem_biUnion.mp hbA2
    rcases Finset.mem_erase.mp haA with ⟨ha_ne_u1, hva_m⟩
    rcases Finset.mem_erase.mp hbB with ⟨hb_ne_v, hu1b_m⟩
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp hva_m
    have hab : G.Adj a b := (G.mem_neighborFinset a b).mp (Finset.mem_of_mem_erase hba)
    have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp hu1b_m
    rcases no_c4 hc4 hva hab hu₁b.symm hvu₁.symm with h1 | h2
    · exact hb_ne_v h1.symm
    · exact ha_ne_u1 h2
  have hdisj_S0_B2 : Disjoint S₀ B₂ := by
    rw [Finset.disjoint_left]
    intro z hzS hzB2
    obtain ⟨b, hbB, hzb⟩ := Finset.mem_biUnion.mp hzB2
    rcases Finset.mem_erase.mp hzb with ⟨hz_ne_u1, hbz_m⟩
    have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp (Finset.mem_of_mem_erase hbB)
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hbz_m
    simp only [S₀, Finset.mem_insert, Finset.mem_singleton] at hzS
    rcases hzS with h1 | h2
    · exact hc3 v u₁ b hvu₁ hu₁b (h1 ▸ hbz)
    · exact hz_ne_u1 h2
  have hdisj_A_B2 : Disjoint A B₂ := by
    rw [Finset.disjoint_left]
    intro a haA haB2
    obtain ⟨b, hbB, hab_e⟩ := Finset.mem_biUnion.mp haB2
    rcases Finset.mem_erase.mp haA with ⟨ha_ne_u1, hva_m⟩
    rcases Finset.mem_erase.mp hbB with ⟨hb_ne_v, hu1b_m⟩
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp hva_m
    have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp hu1b_m
    have hba : G.Adj b a := (G.mem_neighborFinset b a).mp (Finset.mem_of_mem_erase hab_e)
    rcases no_c4 hc4 hva hba.symm hu₁b.symm hvu₁.symm with h1 | h2
    · exact hb_ne_v h1.symm
    · exact ha_ne_u1 h2
  have hdisj_B_B2 : Disjoint B B₂ := by
    rw [Finset.disjoint_left]
    intro z hzB hzB2
    obtain ⟨b, hbB, hzb⟩ := Finset.mem_biUnion.mp hzB2
    have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp (Finset.mem_of_mem_erase hbB)
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp (Finset.mem_of_mem_erase hzb)
    have hu₁z : G.Adj u₁ z := (G.mem_neighborFinset u₁ z).mp (Finset.mem_of_mem_erase hzB)
    exact hc3 u₁ b z hu₁b hbz hu₁z.symm
  have hdisj_A2_B2 : Disjoint A₂ B₂ := by
    rw [Finset.disjoint_left]
    intro z hzA2 hzB2
    obtain ⟨a, haA, hza⟩ := Finset.mem_biUnion.mp hzA2
    obtain ⟨b, hbB, hzb⟩ := Finset.mem_biUnion.mp hzB2
    rcases Finset.mem_erase.mp haA with ⟨ha_ne_u1, hva_m⟩
    rcases Finset.mem_erase.mp hbB with ⟨hb_ne_v, hu1b_m⟩
    rcases Finset.mem_erase.mp hza with ⟨hz_ne_v, haz_m⟩
    rcases Finset.mem_erase.mp hzb with ⟨hz_ne_u1, hbz_m⟩
    have hva : G.Adj v a := (G.mem_neighborFinset v a).mp hva_m
    have haz : G.Adj a z := (G.mem_neighborFinset a z).mp haz_m
    have hbz : G.Adj b z := (G.mem_neighborFinset b z).mp hbz_m
    have hu₁b : G.Adj u₁ b := (G.mem_neighborFinset u₁ b).mp hu1b_m
    have ha_ne_b : a ≠ b := fun h => Finset.disjoint_left.mp hdisj_A_B haA (h ▸ hbB)
    have hnd5 : ([v, a, z, b, u₁] : List V).Nodup := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hva.ne, hz_ne_v.symm, hb_ne_v.symm, hvu₁.ne⟩,
        ⟨haz.ne, ha_ne_b, ha_ne_u1⟩,
        ⟨hbz.ne.symm, hz_ne_u1⟩, hu₁b.ne.symm⟩
    exact hc5 (copy_five_of_list v a z b u₁ hva haz hbz.symm hu₁b.symm hvu₁.symm hnd5)
  -- Sum the 5 disjoint layers inside Finset.univ
  have hd1 : Disjoint (S₀ ∪ A) B := Finset.disjoint_union_left.mpr ⟨hdisj_S0_B, hdisj_A_B⟩
  have hd2 : Disjoint (S₀ ∪ A ∪ B) A₂ :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨hdisj_S0_A2, hdisj_A_A2⟩, hdisj_B_A2⟩
  have hd3 : Disjoint (S₀ ∪ A ∪ B ∪ A₂) B₂ :=
    Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hdisj_S0_B2, hdisj_A_B2⟩, hdisj_B_B2⟩,
       hdisj_A2_B2⟩
  have htot_le : (S₀ ∪ A ∪ B ∪ A₂ ∪ B₂).card ≤ Fintype.card V := by
    rw [← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_union_of_disjoint hd3,
    Finset.card_union_of_disjoint hd2,
    Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hdisj_S0_A,
    hS₀_card, hA_card, hB_card, hA₂_card] at htot_le
  omega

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

/-- Minimum-degree-`3` Moore ball lower bound from root `r₀`: when `G` has minimum degree `>= 3`
and no `L`-cycle for `3 <= L <= 2 * D`, non-backtracking walks of length `<= D` from `r₀` map
injectively into `V`, yielding `1 + deg(r₀) * ∑_{k=0}^{D-1} 2^k <= |V|`. -/
private lemma min_deg3_nbt_ball_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (r₀ : V)
    (hmin : ∀ x, 3 ≤ G.degree x)
    (D : ℕ)
    (hno_cyc : ∀ L : ℕ, 3 ≤ L → L ≤ 2 * D → ¬ cycleGraph L ⊑ G) :
    (∑ d ∈ Finset.range (D + 1), if d = 0 then 1 else G.degree r₀ * 2 ^ (d - 1)) ≤ Fintype.card V := by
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
  have hP1_card : (P 1).card = G.degree r₀ := by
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
    rw [hbij, card_neighborFinset_eq_degree]
  have hP_step : ∀ d : ℕ, 2 * (P (d + 1)).card ≤ (P (d + 2)).card := by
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
    have hF_card : ∀ f ∈ P (d + 1), 2 ≤ (F f).card := by
      intro f hf
      rcases (Finset.mem_filter.mp hf).2 with ⟨_, hadj_f, _⟩
      have hmem : f ⟨d, by omega⟩ ∈ G.neighborFinset (f ⟨d + 1, by omega⟩) := by
        rw [G.mem_neighborFinset]
        exact (hadj_f d (by omega)).symm
      dsimp only [F]
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
      have := hmin (f ⟨d + 1, by omega⟩); omega
    rw [hbij, Finset.card_sigma]
    calc 2 * (P (d + 1)).card = ∑ _ ∈ P (d + 1), 2 := by
          rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ f ∈ P (d + 1), (F f).card := Finset.sum_le_sum hF_card
  have hP_card_ge : ∀ d : ℕ, (if d = 0 then 1 else G.degree r₀ * 2 ^ (d - 1)) ≤ (P d).card := by
    intro d
    induction d with
    | zero => exact le_of_eq hP0_card.symm
    | succ d ih =>
      cases d with
      | zero => simpa using le_of_eq hP1_card.symm
      | succ k =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel] at ih ⊢
        calc G.degree r₀ * 2 ^ (k + 1)
            = 2 * (G.degree r₀ * 2 ^ k) := by ring
          _ ≤ 2 * (P (k + 1)).card := Nat.mul_le_mul_left 2 ih
          _ ≤ (P (k + 2)).card := hP_step k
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
              · by_cases hc3_r : r < p₁
                · rw [if_pos hc3_r, if_neg hc1,
                    show k + r = a - 1 by omega,
                    show b - (r + 2 - p₁) = b - 1 by omega]
                  exact hfam1_ne_gbm1
                · rw [if_neg hc3_r, if_neg hc1,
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
  calc (∑ d ∈ Finset.range (D + 1), if d = 0 then 1 else G.degree r₀ * 2 ^ (d - 1))
      ≤ ∑ d ∈ Finset.range (D + 1), (P d).card := Finset.sum_le_sum (fun d _ => hP_card_ge d)
    _ = Ball.card := (Finset.card_sigma _ _).symm
    _ ≤ Fintype.card V := hcard_le

private lemma not_cycle3_of_hc3 {V : Type*} {G : SimpleGraph V}
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a) :
    ¬ cycleGraph 3 ⊑ G := by
  rintro ⟨f⟩
  exact hc3 (f 0) (f 1) (f 2)
    (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 0 1))
    (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 1 2))
    (f.toHom.map_adj (by decide : (cycleGraph 3).Adj 2 0))

private lemma girth7_ball_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (v : V) :
    7 * G.degree v + 1 ≤ Fintype.card V := by
  have hc3_not := not_cycle3_of_hc3 hc3
  have hball := min_deg3_nbt_ball_bound v hmin 3 (by
    intro L hL3 hL6
    interval_cases L
    · exact hc3_not
    · exact hc4
    · exact hc5
    · exact hc6)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero] at hball
  norm_num at hball
  omega

private lemma girth9_ball_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hmin : ∀ x, 3 ≤ G.degree x)
    (hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a)
    (hc4 : ¬ cycleGraph 4 ⊑ G)
    (hc5 : ¬ cycleGraph 5 ⊑ G)
    (hc6 : ¬ cycleGraph 6 ⊑ G)
    (hc7 : ¬ cycleGraph 7 ⊑ G)
    (hc8 : ¬ cycleGraph 8 ⊑ G)
    (v : V) :
    15 * G.degree v + 1 ≤ Fintype.card V := by
  have hc3_not := not_cycle3_of_hc3 hc3
  have hball := min_deg3_nbt_ball_bound v hmin 4 (by
    intro L hL3 hL8
    interval_cases L
    · exact hc3_not
    · exact hc4
    · exact hc5
    · exact hc6
    · exact hc7
    · exact hc8)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero] at hball
  norm_num at hball
  omega

end HighGirthBounds

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H1_R1.H2 := by
  intro hH1 hH2 V G _ _ hconn hmin hex hnvt hindep hcub_nb hc4 hc8 hmaj h2d1 h10
  obtain ⟨_, h3H, hT2_le, _⟩ := cubic_stratification_bounds hmin hindep hcub_nb hc4 hmaj
  by_cases htri : ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
  · exact hH1 V G hconn hmin hex hnvt hindep hcub_nb hc4 hc8 htri hmaj h3H hT2_le
      (fun v hv => high_deg_b2_matching_bound hindep hc4 v hv)
      (fun v hv hodd => odd_high_deg_bound hindep hc4 v hv hodd)
      h2d1
      (card_ge_12_unconditional hmin hex hindep hcub_nb hc4 hc8 hmaj h2d1 h10)
  · have hc3 : ∀ a b c : V, G.Adj a b → G.Adj b c → ¬ G.Adj c a := by
      intro a b c hab hbc hca
      exact htri ⟨a, b, c, hab, hbc, hca⟩
    obtain ⟨v_ex, hv_ex⟩ := hex
    exact hH2 V G hconn hmin ⟨v_ex, hv_ex⟩ hnvt hindep hcub_nb hc3 hc4 hc8 hmaj h3H hT2_le
      (fun v hv => triangle_free_high_deg_bound hindep hc3 hc4 v hv)
      (card_ge_14_of_triangle_free hmin ⟨v_ex, hv_ex⟩ hindep hcub_nb hc3 hc4 hc8 hmaj)
      (fun hc5 v hv => girth6_edge_moore_bound hmin hindep hc3 hc4 hc5 v hv)
      (fun hc5 => by
        have hb := girth6_edge_moore_bound hmin hindep hc3 hc4 hc5 v_ex hv_ex
        omega)
      (fun hc5 hc6 v _ => girth7_ball_bound hmin hc3 hc4 hc5 hc6 v)
      (fun hc5 hc6 => by
        have hb := girth7_ball_bound hmin hc3 hc4 hc5 hc6 v_ex
        omega)
      (fun hc5 hc6 hc7 v _ => girth9_ball_bound hmin hc3 hc4 hc5 hc6 hc7 hc8 v)
      (fun hc5 hc6 hc7 => by
        have hb := girth9_ball_bound hmin hc3 hc4 hc5 hc6 hc7 hc8 v_ex
        omega)



end OMA.R_Erdos64_erdos_64_R4_H1_R1_H2_R1



