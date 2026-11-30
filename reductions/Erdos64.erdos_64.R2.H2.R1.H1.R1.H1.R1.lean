import OMAReductions.R_Erdos64_erdos_64_R2_H2_R1_H1_R1
import Mathlib

/-!
# Eulerian-oriented 4-regular C4-free triangle-quotient reduction of Erdos64.erdos_64.R2.H2.R1.H1.R1.H1

Every extremal `{3, 4}`-biregular critical graph `G` on `Fin n` satisfying `R2.H2.R1.H1.R1.H1`
decomposes canonically into `m = n / 3` vertex-disjoint triangles indexed by the degree-`4`
vertex set `W = {v : Fin n // G.degree v = 4}`:

1. **Unique triangle and arc bijection**: each cubic vertex `x` has a unique cubic neighbor `y`,
   a unique common degree-`4` triangle apex `src(x) : W`, and a unique external degree-`4`
   neighbor `dst(x) : W` (`dst(x) ≠ src(x)`). By `|(N(u) ∩ N(w))| ≤ 1`, `V_3` corresponds to an
   irreflexive, asymmetric `(2, 2)`-regular directed relation `D` on `W`, whose underlying
   undirected graph `U` is connected and `4`-regular.
2. **Universal cycle doubling (`r ↦ 2r`)**: every simple `r`-cycle (`r ≥ 3`) in `U` subdivides
   through its `r` unique cubic interface vertices into a simple `2r`-cycle in `G`. Since `G` has
   no `8`-cycle, `U` is `C_4`-free (`|(N_U(a) ∩ N_U(b))| ≤ 1`), and any `2^k`-cycle (`k ≥ 2`) in
   `U` lifts to a `2^(k+1)`-cycle in `G`.
3. **Directed interval lifting (`[2r, 3r]`) and forbidden local patterns**: every directed simple
   `r`-cycle (`r ≥ 3`) in `D` realizes every simple cycle length `M ∈ [2r, 3r]` in `G` by
   independently choosing `2`-edge shortcuts or `3`-edge base detours in each traversed triangle.
   In particular, `D` has no directed `3`-cycles (`8 ∈ [6, 9]`), and `(U, D)` has no `2`-source
   `5`-cycles (`5 + 3 = 8`).
4. **Sharp second-neighborhood Moore bounds**: since `U` is `4`-regular and `C_4`-free,
   `|W| ≥ 17` (`n ≥ 51`) when `U` is triangle-free (`H1`) and `|W| ≥ 13` (`n ≥ 39`) when `U`
   contains a triangle (`H2`).
-/

namespace OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1

open SimpleGraph Finset

/-- Girth-at-least-5 `4`-regular quotient branch (`|W| ≥ 17`, corresponding to `n ≥ 51`):
`U` is connected, `4`-regular, triangle-free, and `C_4`-free, oriented by an irreflexive
asymmetric `(2, 2)`-Eulerian digraph `D` without `2`-source pentagons. Either `U` contains a
dyadic cycle or `D` contains a directed simple `r`-cycle whose interval `[2r, 3r]` hits `2^k`. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W) [DecidableRel U.Adj]
    (D : W → W → Prop) [DecidableRel D],
    U.Connected →
    17 ≤ Fintype.card W →
    (∀ u, U.degree u = 4) →
    (∀ u w, U.Adj u w ↔ D u w ∨ D w u) →
    (∀ u, ¬ D u u) →
    (∀ u w, D u w → ¬ D w u) →
    (∀ u, (univ.filter (fun w => D u w)).card = 2) →
    (∀ w, (univ.filter (fun u => D u w)).card = 2) →
    (∀ a b c, U.Adj a b → U.Adj b c → ¬ U.Adj c a) →
    (∀ a b, a ≠ b → ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1) →
    (∀ u₀ u₁ u₂ u₃ u₄ : W,
      ([u₀, u₁, u₂, u₃, u₄] : List W).Nodup →
      ¬ (D u₀ u₁ ∧ D u₀ u₄ ∧ D u₂ u₁ ∧ D u₂ u₃ ∧ (D u₃ u₄ ∨ D u₄ u₃))) →
    ∃ k : ℕ, 2 ≤ k ∧
      ((cycleGraph (2 ^ k) ⊑ U) ∨
        ∃ (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ W),
          (∀ i : Fin r, D (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
          2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r)

/-- Triangle-containing `4`-regular `C_4`-free quotient branch (`|W| ≥ 13`, corresponding to
`n ≥ 39`): `U` is connected, `4`-regular, `C_4`-free, and contains at least one triangle, while
every triangle is transitively oriented under the `(2, 2)`-Eulerian orientation `D` (`D` has no
directed `3`-cycles and no `2`-source pentagons). -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (U : SimpleGraph W) [DecidableRel U.Adj]
    (D : W → W → Prop) [DecidableRel D],
    U.Connected →
    13 ≤ Fintype.card W →
    (∀ u, U.degree u = 4) →
    (∀ u w, U.Adj u w ↔ D u w ∨ D w u) →
    (∀ u, ¬ D u u) →
    (∀ u w, D u w → ¬ D w u) →
    (∀ u, (univ.filter (fun w => D u w)).card = 2) →
    (∀ w, (univ.filter (fun u => D u w)).card = 2) →
    (∃ a b c, U.Adj a b ∧ U.Adj b c ∧ U.Adj c a) →
    (∀ u₀ u₁ u₂, D u₀ u₁ → D u₁ u₂ → ¬ D u₂ u₀) →
    (∀ a b, a ≠ b → ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1) →
    (∀ u₀ u₁ u₂ u₃ u₄ : W,
      ([u₀, u₁, u₂, u₃, u₄] : List W).Nodup →
      ¬ (D u₀ u₁ ∧ D u₀ u₄ ∧ D u₂ u₁ ∧ D u₂ u₃ ∧ (D u₃ u₄ ∨ D u₄ u₃))) →
    ∃ k : ℕ, 2 ≤ k ∧
      ((cycleGraph (2 ^ k) ⊑ U) ∨
        ∃ (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ W),
          (∀ i : Fin r, D (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
          2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r)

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

/-- Second-neighborhood Moore bound for `4`-regular `C_4`-free graphs:
`|W| ≥ 13` in general, and `|W| ≥ 17` when `U` is also triangle-free. -/
lemma moore_bound_four_reg_c4_free {W : Type*} [Fintype W] [DecidableEq W]
    (U : SimpleGraph W) [DecidableRel U.Adj] (x : W)
    (hreg : ∀ u, U.degree u = 4)
    (hc4 : ∀ a b, a ≠ b → ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1) :
    13 ≤ Fintype.card W ∧
      ((∀ a b c, U.Adj a b → U.Adj b c → ¬ U.Adj c a) → 17 ≤ Fintype.card W) := by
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
  have hext_card : ∀ y ∈ N1,
      (ext y).card + 1 + (N1 ∩ U.neighborFinset y).card = 4 := by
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
    omega
  have hbiUnion_eq : (N1.biUnion ext).card = ∑ y ∈ N1, (ext y).card :=
    Finset.card_biUnion hdisj
  have hR_ge : ∑ y ∈ N1, (ext y).card ≤ R.card := by
    rw [← hbiUnion_eq]
    exact Finset.card_le_card hext_sub
  constructor
  · have hge2 : ∀ y ∈ N1, 2 ≤ (ext y).card := by
      intro y hy
      have hxy_ne : x ≠ y := ((U.mem_neighborFinset x y).mp hy).ne
      have hle1 : (N1 ∩ U.neighborFinset y).card ≤ 1 := hc4 x y hxy_ne
      have hc := hext_card y hy
      omega
    have hsum : 8 ≤ ∑ y ∈ N1, (ext y).card := by
      have := Finset.sum_le_sum hge2
      simp only [Finset.sum_const, hN1_card, smul_eq_mul] at this
      omega
    omega
  · intro htri
    have hge3 : ∀ y ∈ N1, 3 ≤ (ext y).card := by
      intro y hy
      have hxy : U.Adj x y := (U.mem_neighborFinset x y).mp hy
      have hempty : N1 ∩ U.neighborFinset y = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro z hz
        obtain ⟨hzx, hzy⟩ := Finset.mem_inter.mp hz
        exact htri x y z hxy ((U.mem_neighborFinset y z).mp hzy)
          ((U.mem_neighborFinset x z).mp hzx).symm
      have hc := hext_card y hy
      rw [hempty, Finset.card_empty] at hc
      omega
    have hsum : 12 ≤ ∑ y ∈ N1, (ext y).card := by
      have := Finset.sum_le_sum hge3
      simp only [Finset.sum_const, hN1_card, smul_eq_mul] at this
      omega
    omega

/-- Uniqueness of the cubic mate of any degree-`3` vertex in `G`. -/
lemma cubic_mate_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmatch : ∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1)
    {x y z : Fin n} (hx : G.degree x = 3)
    (hxy : G.Adj x y) (hy : G.degree y = 3)
    (hxz : G.Adj x z) (hz : G.degree z = 3) : y = z := by
  apply Finset.card_le_one_iff.mp (hmatch x hx).le
  · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y).mpr hxy, hy⟩
  · exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hz⟩

/-- Uniqueness of the degree-`4` triangle apex of any degree-`3` vertex in `G`. -/
lemma cubic_apex_unique {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hmatch : ∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1)
    (hcommon : ∀ a b, a ≠ b → ((G.neighborFinset a) ∩ G.neighborFinset b).card ≤ 1)
    {x y₁ y₂ v₁ v₂ : Fin n} (hx : G.degree x = 3)
    (hy₁ : G.degree y₁ = 3) (hxy₁ : G.Adj x y₁) (hv₁x : G.Adj v₁ x) (hv₁y₁ : G.Adj v₁ y₁)
    (hy₂ : G.degree y₂ = 3) (hxy₂ : G.Adj x y₂) (hv₂x : G.Adj v₂ x) (hv₂y₂ : G.Adj v₂ y₂) :
    v₁ = v₂ := by
  have hy : y₁ = y₂ := cubic_mate_unique hmatch hx hxy₁ hy₁ hxy₂ hy₂
  subst hy
  by_contra hne
  have hmem₁ : x ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hv₁x, (G.mem_neighborFinset _ _).mpr hv₂x⟩
  have hmem₂ : y₁ ∈ G.neighborFinset v₁ ∩ G.neighborFinset v₂ :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hv₁y₁, (G.mem_neighborFinset _ _).mpr hv₂y₂⟩
  exact hxy₁.ne (Finset.card_le_one_iff.mp (hcommon v₁ v₂ hne) hmem₁ hmem₂)

/-- Every degree-`3` vertex has a unique external neighbor outside its triangle, and that neighbor
has degree `4`. -/
lemma cubic_ext_exists {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hdeg : ∀ x, G.degree x = 3 ∨ G.degree x = 4)
    (hmatch : ∀ y, G.degree y = 3 → ((G.neighborFinset y).filter (fun z => G.degree z = 3)).card = 1)
    {x y v : Fin n} (hx : G.degree x = 3) (hy : G.degree y = 3) (hv : G.degree v = 4)
    (hxy : G.Adj x y) (hvx : G.Adj v x) :
    ∃ w : Fin n, G.degree w = 4 ∧ w ≠ v ∧ G.Adj x w ∧
      ∀ z, G.Adj x z ↔ z = y ∨ z = v ∨ z = w := by
  let pair : Finset (Fin n) := {y, v}
  have hy_ne_v : y ≠ v := fun h => by subst h; omega
  have hpair_card : pair.card = 2 := by simp [pair, hy_ne_v]
  have hpair_sub : pair ⊆ G.neighborFinset x := by
    intro z hz
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with hzy | hzv
    · exact hzy ▸ (G.mem_neighborFinset x y).mpr hxy
    · exact hzv ▸ (G.mem_neighborFinset x v).mpr hvx.symm
  have hnot_sub : ¬ G.neighborFinset x ⊆ pair := by
    intro hsub
    have hle := Finset.card_le_card hsub
    rw [G.card_neighborFinset_eq_degree, hx, hpair_card] at hle
    omega
  obtain ⟨w, hwN, hw_not_pair⟩ := Finset.not_subset.mp hnot_sub
  have hxw : G.Adj x w := (G.mem_neighborFinset x w).mp hwN
  have hw_ne_y : w ≠ y := fun h => hw_not_pair (by simp [pair, h])
  have hw_ne_v : w ≠ v := fun h => hw_not_pair (by simp [pair, h])
  have hw_deg4 : G.degree w = 4 := by
    rcases hdeg w with hw3 | hw4
    · exact (hw_ne_y (cubic_mate_unique hmatch hx hxw hw3 hxy hy)).elim
    · exact hw4
  have heq : insert w pair = G.neighborFinset x := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hwN hpair_sub)
    rw [Finset.card_insert_of_notMem hw_not_pair, hpair_card, G.card_neighborFinset_eq_degree, hx]
  refine ⟨w, hw_deg4, hw_ne_v, hxw, ?_⟩
  intro z
  rw [← G.mem_neighborFinset, ← heq]
  simp only [pair, Finset.mem_insert, Finset.mem_singleton]
  tauto

lemma vec3_inj {α : Type*} {a b c : α} (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    Function.Injective (![a, b, c] : Fin 3 → α) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp at hij ⊢
  all_goals
    first
    | rfl
    | exact (hab hij).elim
    | exact (hab hij.symm).elim
    | exact (hbc hij).elim
    | exact (hbc hij.symm).elim
    | exact (hca hij).elim
    | exact (hca hij.symm).elim

lemma vec5_inj_of_nodup {α : Type*} {u₀ u₁ u₂ u₃ u₄ : α}
    (hnod : ([u₀, u₁, u₂, u₃, u₄] : List α).Nodup) :
    Function.Injective (![u₀, u₁, u₂, u₃, u₄] : Fin 5 → α) := by
  have hget := List.nodup_iff_injective_get.mp hnod
  have heq : (![u₀, u₁, u₂, u₃, u₄] : Fin 5 → α) =
      fun i : Fin 5 => ([u₀, u₁, u₂, u₃, u₄] : List α).get ⟨i.val, i.isLt⟩ := by
    funext i
    fin_cases i <;> rfl
  rw [heq]
  intro i j hij
  have h := hget hij
  exact Fin.ext (Fin.mk.inj h)

lemma vec8_inj_of_apex {α β : Type*} (apex : α → β) {u₀ u₁ u₂ u₃ u₄ : β}
    (hnod : ([u₀, u₁, u₂, u₃, u₄] : List β).Nodup)
    {x₀₄ x₀₁ v₁ x₂₁ x₂₃ v₃ x₃₄ v₄ : α}
    (h0 : apex x₀₄ = u₀) (h1 : apex x₀₁ = u₀) (h2 : apex v₁ = u₁)
    (h3 : apex x₂₁ = u₂) (h4 : apex x₂₃ = u₂) (h5 : apex v₃ = u₃)
    (h6 : apex x₃₄ = u₃) (h7 : apex v₄ = u₄)
    (hx0 : x₀₄ ≠ x₀₁) (hx2 : x₂₁ ≠ x₂₃) (hv3 : v₃ ≠ x₃₄) :
    Function.Injective (![x₀₄, x₀₁, v₁, x₂₁, x₂₃, v₃, x₃₄, v₄] : Fin 8 → α) := by
  have hu_inj := vec5_inj_of_nodup hnod
  let g : Fin 8 → α := ![x₀₄, x₀₁, v₁, x₂₁, x₂₃, v₃, x₃₄, v₄]
  let tag : Fin 8 → Fin 5 := ![0, 0, 1, 2, 2, 3, 3, 4]
  have htag : ∀ i : Fin 8, apex (g i) = (![u₀, u₁, u₂, u₃, u₄] : Fin 5 → β) (tag i) := by
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
  intro i j hij
  have htag_eq : tag i = tag j := hu_inj (by rw [← htag i, ← htag j]; exact congrArg apex hij)
  fin_cases i <;> fin_cases j <;>
    dsimp [tag, g] at htag_eq hij ⊢
  all_goals
    first
    | rfl
    | exact (hx0 hij).elim
    | exact (hx0 hij.symm).elim
    | exact (hx2 hij).elim
    | exact (hx2 hij.symm).elim
    | exact (hv3 hij).elim
    | exact (hv3 hij.symm).elim
    | nomatch htag_eq

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1.H1 := by
  intro hH1 hH2 n G decG hconn hn15 _ hcount hdeg hedge hmatch hapex hcommon hno8 _ _ huniq_tri
  classical
  let W := {v : Fin n // G.degree v = 4}
  let apex : Fin n → W := fun x =>
    if hx4 : G.degree x = 4 then ⟨x, hx4⟩
    else
      have hx3 : G.degree x = 3 := (hdeg x).resolve_right hx4
      ⟨(hapex x hx3).choose_spec.choose, (hapex x hx3).choose_spec.choose_spec.2.1⟩
  have hapex_deg4 : ∀ u : W, apex u.val = u := by
    intro u
    ext
    simp [apex, u.2]
  have hapex_cubic : ∀ {x y v : Fin n} (hx : G.degree x = 3) (hy : G.degree y = 3)
      (hv : G.degree v = 4), G.Adj x y → G.Adj v x → G.Adj v y → apex x = ⟨v, hv⟩ := by
    intro x y v hx hy hv hxy hvx hvy
    have hx4 : ¬ G.degree x = 4 := by omega
    apply Subtype.ext
    simp only [apex, dif_neg hx4]
    have hs := (hapex x hx).choose_spec.choose_spec
    exact cubic_apex_unique hmatch hcommon hx hs.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 hy hxy hvx hvy
  let D : W → W → Prop := fun u w =>
    u ≠ w ∧ ∃ x : Fin n, G.degree x = 3 ∧ apex x = u ∧ G.Adj x w.val
  have hD_irrefl : ∀ u : W, ¬ D u u := fun u h => h.1 rfl
  have hD_adj_src : ∀ {x : Fin n}, G.degree x = 3 → G.Adj (apex x).val x := by
    intro x hx3
    have hx4 : ¬ G.degree x = 4 := by omega
    have hs := (hapex x hx3).choose_spec.choose_spec
    have heq : (apex x).val = (hapex x hx3).choose_spec.choose := by simp [apex, dif_neg hx4]
    rw [heq]
    exact hs.2.2.2.1
  have hD_mate : ∀ {x : Fin n}, G.degree x = 3 →
      ∃ y : Fin n, G.degree y = 3 ∧ G.Adj x y ∧ apex y = apex x ∧ G.Adj (apex x).val y := by
    intro x hx3
    have hx4 : ¬ G.degree x = 4 := by omega
    let y := (hapex x hx3).choose
    have hs := (hapex x hx3).choose_spec.choose_spec
    have heq : (apex x).val = (hapex x hx3).choose_spec.choose := by simp [apex, dif_neg hx4]
    have hy_apex : apex y = apex x := by
      apply hapex_cubic hs.1 hx3 (apex x).2 hs.2.2.1.symm
      · rw [heq]; exact hs.2.2.2.2
      · rw [heq]; exact hs.2.2.2.1
    refine ⟨y, hs.1, hs.2.2.1, hy_apex, ?_⟩
    rw [heq]
    exact hs.2.2.2.2
  have hD_witness_unique : ∀ {u w : W} (huw : u ≠ w) {x₁ x₂ : Fin n},
      G.Adj u.val x₁ → G.Adj w.val x₁ → G.Adj u.val x₂ → G.Adj w.val x₂ → x₁ = x₂ := by
    intro u w huw x₁ x₂ hu₁ hw₁ hu₂ hw₂
    have hne : u.val ≠ w.val := fun h => huw (Subtype.ext h)
    apply Finset.card_le_one_iff.mp (hcommon u.val w.val hne)
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu₁, (G.mem_neighborFinset _ _).mpr hw₁⟩
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hu₂, (G.mem_neighborFinset _ _).mpr hw₂⟩
  have hD_asymm : ∀ u w : W, D u w → ¬ D w u := by
    rintro u w ⟨huw, x₁, hx₁3, hap₁, hxw₁⟩ ⟨_, x₂, hx₂3, hap₂, hxu₂⟩
    have hu₁ : G.Adj u.val x₁ := hap₁ ▸ hD_adj_src hx₁3
    have hw₂ : G.Adj w.val x₂ := hap₂ ▸ hD_adj_src hx₂3
    have hx_eq : x₁ = x₂ := hD_witness_unique huw hu₁ hxw₁.symm hxu₂.symm hw₂
    exact huw (hap₁.symm.trans (hx_eq ▸ hap₂))
  have hD_out : ∀ u : W, (univ.filter (fun w => D u w)).card = 2 := by
    intro u
    obtain ⟨a, b, hua, hub, hab, huniq⟩ := huniq_tri u.val u.2
    have ha3 : G.degree a = 3 := (hedge hua).resolve_left (by omega)
    have hb3 : G.degree b = 3 := (hedge hub).resolve_left (by omega)
    have hap_a : apex a = u := hapex_cubic ha3 hb3 u.2 hab hua hub
    have hap_b : apex b = u := hapex_cubic hb3 ha3 u.2 hab.symm hub hua
    obtain ⟨wa, hwa4, hwa_ne, hawa, ha_nb⟩ := cubic_ext_exists hdeg hmatch ha3 hb3 u.2 hab hua
    obtain ⟨wb, hwb4, hwb_ne, hbwb, hb_nb⟩ := cubic_ext_exists hdeg hmatch hb3 ha3 u.2 hab.symm hub
    let wa' : W := ⟨wa, hwa4⟩
    let wb' : W := ⟨wb, hwb4⟩
    have hua_ne : u ≠ wa' := fun h => hwa_ne (congrArg Subtype.val h).symm
    have hub_ne : u ≠ wb' := fun h => hwb_ne (congrArg Subtype.val h).symm
    have hw_ne : wa' ≠ wb' := by
      intro heq
      have hwb_eq : wb = wa := congrArg Subtype.val heq.symm
      rw [hwb_eq] at hbwb
      exact hab.ne (hD_witness_unique hua_ne hua hawa.symm hub hbwb.symm)
    have hfilter_eq : univ.filter (fun w => D u w) = {wa', wb'} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huw, x, hx3, hapx, hxw⟩
        obtain ⟨y, _, hxy, _, huy⟩ := hD_mate hx3
        have hux : G.Adj u.val x := hapx ▸ hD_adj_src hx3
        have huy' : G.Adj u.val y := hapx ▸ huy
        rcases huniq x y hux huy' hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rcases (ha_nb w.val).mp hxw with h1 | h2 | h3
          · have := w.2; subst h1; omega
          · exact (huw (Subtype.ext h2.symm)).elim
          · exact Or.inl (Subtype.ext h3)
        · rcases (hb_nb w.val).mp hxw with h1 | h2 | h3
          · have := w.2; subst h1; omega
          · exact (huw (Subtype.ext h2.symm)).elim
          · exact Or.inr (Subtype.ext h3)
      · rintro (rfl | rfl)
        · exact ⟨hua_ne, a, ha3, hap_a, hawa⟩
        · exact ⟨hub_ne, b, hb3, hap_b, hbwb⟩
    rw [hfilter_eq, Finset.card_pair hw_ne]
  have hD_in : ∀ w : W, (univ.filter (fun u => D u w)).card = 2 := by
    intro w
    obtain ⟨a, b, hwa, hwb, hab, huniq⟩ := huniq_tri w.val w.2
    have ha3 : G.degree a = 3 := (hedge hwa).resolve_left (by omega)
    have hb3 : G.degree b = 3 := (hedge hwb).resolve_left (by omega)
    have hap_a : apex a = w := hapex_cubic ha3 hb3 w.2 hab hwa hwb
    have hap_b : apex b = w := hapex_cubic hb3 ha3 w.2 hab.symm hwb hwa
    let pair : Finset (Fin n) := {a, b}
    have hpair_card : pair.card = 2 := Finset.card_pair hab.ne
    have hpair_sub : pair ⊆ G.neighborFinset w.val := by
      intro z hz
      simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hwa
      · exact (G.mem_neighborFinset _ _).mpr hwb
    let rem : Finset (Fin n) := G.neighborFinset w.val \ pair
    have hrem_card : rem.card = 2 := by
      have hsd := Finset.card_sdiff_add_card_eq_card hpair_sub
      change rem.card + pair.card = (G.neighborFinset w.val).card at hsd
      rw [G.card_neighborFinset_eq_degree, w.2, hpair_card] at hsd
      omega
    obtain ⟨c, d, hcd, hrem_eq⟩ := Finset.card_eq_two.mp hrem_card
    have hc_mem : c ∈ rem := hrem_eq ▸ Finset.mem_insert_self c {d}
    have hd_mem : d ∈ rem := hrem_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
    have hwc : G.Adj w.val c := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hc_mem).1
    have hwd : G.Adj w.val d := (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp hd_mem).1
    have hc_not_pair : c ∉ pair := (Finset.mem_sdiff.mp hc_mem).2
    have hd_not_pair : d ∉ pair := (Finset.mem_sdiff.mp hd_mem).2
    have hc3 : G.degree c = 3 := (hedge hwc).resolve_left (by omega)
    have hd3 : G.degree d = 3 := (hedge hwd).resolve_left (by omega)
    have hap_c_ne : apex c ≠ w := by
      intro heq
      obtain ⟨yc, _, hcyc, _, hwyc⟩ := hD_mate hc3
      have hwyc' : G.Adj w.val yc := heq ▸ hwyc
      rcases huniq c yc hwc hwyc' hcyc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [pair] at hc_not_pair
    have hap_d_ne : apex d ≠ w := by
      intro heq
      obtain ⟨yd, _, hdyd, _, hwyd⟩ := hD_mate hd3
      have hwyd' : G.Adj w.val yd := heq ▸ hwyd
      rcases huniq d yd hwd hwyd' hdyd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp [pair] at hd_not_pair
    have hap_cd_ne : apex c ≠ apex d := by
      intro heq
      have huc : G.Adj (apex c).val c := hD_adj_src hc3
      have hud : G.Adj (apex c).val d := heq ▸ hD_adj_src hd3
      exact hcd (hD_witness_unique hap_c_ne huc hwc hud hwd)
    have hfilter_eq : univ.filter (fun u => D u w) = {apex c, apex d} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨huw, x, hx3, hapx, hxw⟩
        have hxN : x ∈ G.neighborFinset w.val := (G.mem_neighborFinset _ _).mpr hxw.symm
        have hx_not_pair : x ∉ pair := by
          intro hxp
          simp only [pair, Finset.mem_insert, Finset.mem_singleton] at hxp
          rcases hxp with rfl | rfl
          · exact huw (hapx.symm.trans hap_a)
          · exact huw (hapx.symm.trans hap_b)
        have hx_rem : x ∈ rem := Finset.mem_sdiff.mpr ⟨hxN, hx_not_pair⟩
        rw [hrem_eq] at hx_rem
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_rem
        rcases hx_rem with rfl | rfl
        · exact Or.inl hapx.symm
        · exact Or.inr hapx.symm
      · rintro (rfl | rfl)
        · exact ⟨hap_c_ne, c, hc3, rfl, hwc.symm⟩
        · exact ⟨hap_d_ne, d, hd3, rfl, hwd.symm⟩
    rw [hfilter_eq, Finset.card_pair hap_cd_ne]
  let U : SimpleGraph W := SimpleGraph.fromRel D
  have hU_adj : ∀ u w : W, U.Adj u w ↔ D u w ∨ D w u := by
    intro u w
    simp only [U, SimpleGraph.fromRel_adj]
    constructor
    · exact fun h => h.2
    · rintro (h | h)
      · exact ⟨h.1, Or.inl h⟩
      · exact ⟨h.1.symm, Or.inr h⟩
  have hU_deg : ∀ u : W, U.degree u = 4 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hnb_eq : U.neighborFinset u =
        (univ.filter (fun w => D u w)) ∪ (univ.filter (fun w => D w u)) := by
      ext w
      simp [U.mem_neighborFinset, hU_adj]
    have hdisj : Disjoint (univ.filter (fun w => D u w)) (univ.filter (fun w => D w u)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      exact hD_asymm u w (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
    rw [hnb_eq, Finset.card_union_of_disjoint hdisj, hD_out u, hD_in u]
  have hapex_step : ∀ {x y : Fin n}, G.Adj x y → apex x = apex y ∨ U.Adj (apex x) (apex y) := by
    intro x y hxy
    rcases hdeg x with hx3 | hx4 <;> rcases hdeg y with hy3 | hy4
    · obtain ⟨ym, hym3, hxym, hap_ym, _⟩ := hD_mate hx3
      have hy_eq : y = ym := cubic_mate_unique hmatch hx3 hxy hy3 hxym hym3
      exact Or.inl (hy_eq ▸ hap_ym.symm)
    · by_cases heq : apex x = ⟨y, hy4⟩
      · rw [show apex y = ⟨y, hy4⟩ from hapex_deg4 ⟨y, hy4⟩]
        exact Or.inl heq
      · rw [show apex y = ⟨y, hy4⟩ from hapex_deg4 ⟨y, hy4⟩]
        exact Or.inr ((hU_adj _ _).mpr (Or.inl ⟨heq, x, hx3, rfl, hxy⟩))
    · by_cases heq : apex y = ⟨x, hx4⟩
      · rw [show apex x = ⟨x, hx4⟩ from hapex_deg4 ⟨x, hx4⟩]
        exact Or.inl heq.symm
      · rw [show apex x = ⟨x, hx4⟩ from hapex_deg4 ⟨x, hx4⟩]
        exact Or.inr ((hU_adj _ _).mpr (Or.inr ⟨heq, y, hy3, rfl, hxy.symm⟩))
    · exact ((hedge hxy).elim (fun h => by omega) (fun h => by omega))
  have hwalk_reach : ∀ {x y : Fin n}, G.Walk x y → U.Reachable (apex x) (apex y) := by
    intro x y p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons a b c hab _ ih =>
      rcases hapex_step hab with heq | hadj
      · exact heq ▸ ih
      · exact hadj.reachable.trans ih
  have hcard_W : 3 * Fintype.card W = n := by
    let V3 := univ.filter (fun x : Fin n => G.degree x = 3)
    let V4 := univ.filter (fun x : Fin n => G.degree x = 4)
    have hunion : V3 ∪ V4 = univ := by
      ext x
      simp only [V3, V4, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_of_true (hdeg x) trivial
    have hdisj : Disjoint V3 V4 := by
      rw [Finset.disjoint_left]
      intro x hx3 hx4
      have h1 := (Finset.mem_filter.mp hx3).2
      have h2 := (Finset.mem_filter.mp hx4).2
      omega
    have hsum : V3.card + V4.card = n := by
      have hu := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin] at hu
      omega
    have hcount' : 2 * n = 3 * V3.card := by convert hcount
    have hW_eq : Fintype.card W = V4.card := by convert Fintype.card_subtype _
    omega
  obtain ⟨u_base⟩ : Nonempty W := by
    have hpos : 0 < Fintype.card W := by omega
    exact Fintype.card_pos_iff.mp hpos
  have : Nonempty W := ⟨u_base⟩
  have hU_conn : U.Connected := by
    refine ⟨fun u w => ?_⟩
    obtain ⟨p⟩ := hconn u.val w.val
    simpa only [hapex_deg4] using hwalk_reach p
  -- Every cubic vertex has at most two degree-4 neighbors: its apex and its external neighbor.
  have cubic_deg4_neighbors : ∀ {z u w : Fin n}, G.degree z = 3 →
      G.degree u = 4 → G.degree w = 4 → u ≠ w → G.Adj z u → G.Adj z w →
      ∀ v : Fin n, G.degree v = 4 → G.Adj z v → v = u ∨ v = w := by
    intro z u w hz3 hu4 hw4 huw hzu hzw v hv4 hzv
    obtain ⟨ym, hym3, hzym, _, _⟩ := hD_mate hz3
    let tri : Finset (Fin n) := {ym, u, w}
    have hym_ne_u : ym ≠ u := fun h => by subst h; omega
    have hym_ne_w : ym ≠ w := fun h => by subst h; omega
    have htri_card : tri.card = 3 := by simp [tri, hym_ne_u, hym_ne_w, huw]
    have htri_sub : tri ⊆ G.neighborFinset z := by
      intro q hq
      simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      · exact (G.mem_neighborFinset _ _).mpr hzym
      · exact (G.mem_neighborFinset _ _).mpr hzu
      · exact (G.mem_neighborFinset _ _).mpr hzw
    have htri_eq : tri = G.neighborFinset z := by
      apply Finset.eq_of_subset_of_card_le htri_sub
      rw [G.card_neighborFinset_eq_degree, hz3, htri_card]
    have hv_mem : v ∈ tri := htri_eq ▸ (G.mem_neighborFinset _ _).mpr hzv
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hv_mem
    rcases hv_mem with rfl | rfl | rfl
    · omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- Universal cycle doubling: `cycleGraph r ⊑ U → cycleGraph (2 * r) ⊑ G` for `r ≥ 3`.
  have lift_double : ∀ {r : ℕ}, 3 ≤ r → cycleGraph r ⊑ U → cycleGraph (2 * r) ⊑ G := by
    intro r hr ⟨f⟩
    let next : Fin r → Fin r := fun i => ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hf_adj : ∀ i : Fin r, U.Adj (f i) (f (next i)) := by
      intro i
      have : NeZero r := ⟨by omega⟩
      have hpos : 1 < r := by omega
      have hsucc : (i + 1 : Fin r) = next i := by
        ext
        simp [next, Fin.val_add, Nat.mod_eq_of_lt hpos]
      apply f.toHom.map_adj
      rw [← hsucc]
      exact cycleGraph_adj'.mpr (Or.inr (by simp [Nat.mod_eq_of_lt hpos]))
    have hmid_ex : ∀ i : Fin r,
        ∃ z : Fin n, G.degree z = 3 ∧ G.Adj (f i).val z ∧ G.Adj z (f (next i)).val := by
      intro i
      rcases (hU_adj _ _).mp (hf_adj i) with ⟨_, z, hz3, hapz, hzw⟩ | ⟨_, z, hz3, hapz, hzu⟩
      · exact ⟨z, hz3, hapz ▸ hD_adj_src hz3, hzw⟩
      · exact ⟨z, hz3, hzu.symm, (hapz ▸ hD_adj_src hz3).symm⟩
    choose mid hmid3 hmid_l hmid_r using hmid_ex
    have hmid_inj : Function.Injective mid := by
      intro i j hij
      have hne_i : (f i).val ≠ (f (next i)).val :=
        fun h => (hf_adj i).ne (Subtype.ext h)
      have h1 := cubic_deg4_neighbors (hmid3 i) (f i).2 (f (next i)).2 hne_i
        (hmid_l i).symm (hmid_r i) (f j).val (f j).2 (hij ▸ (hmid_l j).symm)
      have h2 := cubic_deg4_neighbors (hmid3 i) (f i).2 (f (next i)).2 hne_i
        (hmid_l i).symm (hmid_r i) (f (next j)).val (f (next j)).2 (hij ▸ (hmid_r j))
      have hji : j = i ∨ j = next i :=
        h1.imp (fun h => f.injective (Subtype.ext h)) (fun h => f.injective (Subtype.ext h))
      have hnji : next j = i ∨ next j = next i :=
        h2.imp (fun h => f.injective (Subtype.ext h)) (fun h => f.injective (Subtype.ext h))
      rcases hji with rfl | h_j_eq_ni
      · rfl
      · rcases hnji with h_nj_eq_i | h_nj_eq_ni
        · exfalso
          have hv1 : j.val = (i.val + 1) % r := congrArg Fin.val h_j_eq_ni
          have hv2 : (j.val + 1) % r = i.val := congrArg Fin.val h_nj_eq_i
          by_cases hi1 : i.val + 1 < r
          · rw [Nat.mod_eq_of_lt hi1] at hv1
            by_cases hj1 : j.val + 1 < r
            · rw [Nat.mod_eq_of_lt hj1] at hv2; omega
            · have : j.val + 1 = r := by omega
              rw [this, Nat.mod_self] at hv2; omega
          · have : i.val + 1 = r := by omega
            rw [this, Nat.mod_self] at hv1
            have hj1 : j.val + 1 < r := by omega
            rw [Nat.mod_eq_of_lt hj1] at hv2; omega
        · exfalso
          exact (hf_adj j).ne (h_j_eq_ni.trans h_nj_eq_ni.symm ▸ rfl)
    let g : Fin (2 * r) → Fin n := fun k =>
      if k.val % 2 = 0 then (f ⟨k.val / 2, by omega⟩).val
      else mid ⟨k.val / 2, by omega⟩
    have hg_inj : Function.Injective g := by
      intro a b hab
      by_cases ha : a.val % 2 = 0 <;> by_cases hb : b.val % 2 = 0 <;> simp only [g, ha, hb, ↓reduceIte] at hab
      · have hidx := f.injective (Subtype.ext hab)
        have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hidx
        ext; omega
      · exfalso
        have hd1 : G.degree (f ⟨a.val / 2, by omega⟩).val = 4 := (f _).2
        have hd2 : G.degree (mid ⟨b.val / 2, by omega⟩) = 3 := hmid3 _
        rw [hab] at hd1; omega
      · exfalso
        have hd1 : G.degree (mid ⟨a.val / 2, by omega⟩) = 3 := hmid3 _
        have hd2 : G.degree (f ⟨b.val / 2, by omega⟩).val = 4 := (f _).2
        rw [hab] at hd1; omega
      · have hidx := hmid_inj hab
        have hdiv : a.val / 2 = b.val / 2 := congrArg Fin.val hidx
        ext; omega
    apply cycleGraph_of_fin_map G (by omega) g hg_inj
    intro k
    by_cases hk : k.val % 2 = 0
    · have hlt : k.val + 1 < 2 * r := by omega
      have hmod : (k.val + 1) % (2 * r) = k.val + 1 := Nat.mod_eq_of_lt hlt
      have hpar : ¬ (k.val + 1) % 2 = 0 := by omega
      have hdiv : (k.val + 1) / 2 = k.val / 2 := by omega
      simp only [g, hk, hmod, hpar, ↓reduceIte]
      convert hmid_l ⟨k.val / 2, by omega⟩ using 2
      ext; exact hdiv
    · by_cases hlt : k.val + 1 < 2 * r
      · have hmod : (k.val + 1) % (2 * r) = k.val + 1 := Nat.mod_eq_of_lt hlt
        have hpar : (k.val + 1) % 2 = 0 := by omega
        have hdiv : (k.val + 1) / 2 = k.val / 2 + 1 := by omega
        have hlt_r : k.val / 2 + 1 < r := by omega
        simp only [g, hk, hmod, hpar, ↓reduceIte]
        convert hmid_r ⟨k.val / 2, by omega⟩ using 2
        ext
        simp [next, hdiv, Nat.mod_eq_of_lt hlt_r]
      · have heq_end : k.val + 1 = 2 * r := by omega
        have hmod : (k.val + 1) % (2 * r) = 0 := by rw [heq_end, Nat.mod_self]
        have hdiv_end : k.val / 2 + 1 = r := by omega
        simp only [g, hk, hmod, Nat.zero_mod, ↓reduceIte]
        convert hmid_r ⟨k.val / 2, by omega⟩ using 2
        ext
        simp [next, hdiv_end]
  have hU_no4 : ¬ cycleGraph 4 ⊑ U := fun hc4 => hno8 (lift_double (by decide) hc4)
  have hU_c4 : ∀ a b : W, a ≠ b → ((U.neighborFinset a) ∩ U.neighborFinset b).card ≤ 1 :=
    fun a b hab => common_le_one_of_no_c4 U hU_no4 hab
  -- Directed interval lifting: any directed simple `r`-cycle (`r ≥ 3`) realizes all `M ∈ [2r, 3r]`.
  have lift_dir_interval : ∀ {r M : ℕ} (hr : 3 ≤ r) (f : Fin r ↪ W),
      (∀ i : Fin r, D (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) →
      2 * r ≤ M → M ≤ 3 * r → cycleGraph M ⊑ G := by
    intro r M hr f hf hM_lo hM_hi
    let next : Fin r → Fin r := fun i => ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩
    have hstep_ex : ∀ i : Fin r,
        ∃ x y : Fin n, G.degree x = 3 ∧ G.degree y = 3 ∧ apex x = f i ∧ apex y = f i ∧
          G.Adj (f i).val y ∧ G.Adj y x ∧ G.Adj (f i).val x ∧ G.Adj x (f (next i)).val := by
      intro i
      obtain ⟨_, x, hx3, hapx, hxn⟩ := hf i
      obtain ⟨y, hy3, hxy, hapy, huy⟩ := hD_mate hx3
      refine ⟨x, y, hx3, hy3, hapx, hapy.trans hapx, ?_, hxy.symm, ?_, hxn⟩
      · exact hapx ▸ huy
      · exact hapx ▸ hD_adj_src hx3
    choose xf yf hxf3 hyf3 hap_xf hap_yf hux_y hyx hux_x hxf_next using hstep_ex
    let d : ℕ := M - 2 * r
    have hd_le : d ≤ r := by omega
    have hM_eq : M = 3 * d + 2 * (r - d) := by omega
    have hM_ge6 : 6 ≤ M := by omega
    let blk : Fin M → Fin r := fun t =>
      if h : t.val < 3 * d then ⟨t.val / 3, by omega⟩
      else ⟨d + (t.val - 3 * d) / 2, by omega⟩
    let g : Fin M → Fin n := fun t =>
      if h : t.val < 3 * d then
        let i : Fin r := ⟨t.val / 3, by omega⟩
        if t.val % 3 = 0 then (f i).val
        else if t.val % 3 = 1 then yf i
        else xf i
      else
        let i : Fin r := ⟨d + (t.val - 3 * d) / 2, by omega⟩
        if (t.val - 3 * d) % 2 = 0 then (f i).val
        else xf i
    have hapex_g : ∀ t : Fin M, apex (g t) = f (blk t) := by
      intro t
      by_cases ht : t.val < 3 * d
      · simp only [g, blk, ht, ↓reduceDIte]
        split_ifs with h0 h1
        · exact hapex_deg4 _
        · exact hap_yf _
        · exact hap_xf _
      · simp only [g, blk, ht, ↓reduceDIte]
        split_ifs with h0
        · exact hapex_deg4 _
        · exact hap_xf _
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ heq
      have hblk : blk t₁ = blk t₂ := by
        apply f.injective
        rw [← hapex_g t₁, ← hapex_g t₂, heq]
      have hblk_val : (blk t₁).val = (blk t₂).val := congrArg Fin.val hblk
      by_cases ht₁ : t₁.val < 3 * d <;> by_cases ht₂ : t₂.val < 3 * d
      · simp only [blk, ht₁, ht₂, ↓reduceDIte] at hblk_val
        let i : Fin r := ⟨t₁.val / 3, by omega⟩
        have hi₁ : (⟨t₁.val / 3, by omega⟩ : Fin r) = i := rfl
        have hi₂ : (⟨t₂.val / 3, by omega⟩ : Fin r) = i := Fin.ext hblk_val.symm
        dsimp only [g] at heq
        rw [dif_pos ht₁, dif_pos ht₂, hi₁, hi₂] at heq
        have hxy_ne : yf i ≠ xf i := (hyx i).ne
        have hd_f : G.degree (f i).val = 4 := (f i).2
        have hd_y : G.degree (yf i) = 3 := hyf3 i
        have hd_x : G.degree (xf i) = 3 := hxf3 i
        split_ifs at heq
        all_goals
          first
          | (ext; omega)
          | (rw [heq] at hd_f; omega)
          | (rw [← heq] at hd_f; omega)
      · simp only [blk, ht₁, ht₂, ↓reduceDIte] at hblk_val
        omega
      · simp only [blk, ht₁, ht₂, ↓reduceDIte] at hblk_val
        omega
      · simp only [blk, ht₁, ht₂, ↓reduceDIte] at hblk_val
        let i : Fin r := ⟨d + (t₁.val - 3 * d) / 2, by omega⟩
        have hi₁ : (⟨d + (t₁.val - 3 * d) / 2, by omega⟩ : Fin r) = i := rfl
        have hi₂ : (⟨d + (t₂.val - 3 * d) / 2, by omega⟩ : Fin r) = i := Fin.ext hblk_val.symm
        dsimp only [g] at heq
        rw [dif_neg ht₁, dif_neg ht₂, hi₁, hi₂] at heq
        have hd_f : G.degree (f i).val = 4 := (f i).2
        have hd_x : G.degree (xf i) = 3 := hxf3 i
        split_ifs at heq
        all_goals
          first
          | (ext; omega)
          | (rw [heq] at hd_f; omega)
          | (rw [← heq] at hd_f; omega)
    apply cycleGraph_of_fin_map G (by omega) g hg_inj
    intro t
    let t' : Fin M := ⟨(t.val + 1) % M, Nat.mod_lt _ (by omega)⟩
    change G.Adj (g t) (g t')
    by_cases ht : t.val < 3 * d
    · let i : Fin r := ⟨t.val / 3, by omega⟩
      by_cases hrem0 : t.val % 3 = 0
      · have ht'_lt : t.val + 1 < M := by omega
        have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht'_lt
        have ht'3 : t'.val < 3 * d := by omega
        have hdiv : t'.val / 3 = t.val / 3 := by omega
        have hrem'1 : t'.val % 3 = 1 := by omega
        simp only [g, ht, ht'3, ↓reduceDIte, hrem0, hrem'1, ↓reduceIte]
        have hidx : (⟨t'.val / 3, by omega⟩ : Fin r) = i := Fin.ext hdiv
        rw [hidx]; exact hux_y i
      · by_cases hrem1 : t.val % 3 = 1
        · have ht'_lt : t.val + 1 < M := by omega
          have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht'_lt
          have ht'3 : t'.val < 3 * d := by omega
          have hdiv : t'.val / 3 = t.val / 3 := by omega
          have hrem'0 : ¬ t'.val % 3 = 0 := by omega
          have hrem'1 : ¬ t'.val % 3 = 1 := by omega
          simp only [g, ht, ht'3, ↓reduceDIte, hrem1, hrem'0, hrem'1, ↓reduceIte]
          have hidx : (⟨t'.val / 3, by omega⟩ : Fin r) = i := Fin.ext hdiv
          rw [hidx]; exact hyx i
        · have hrem2 : t.val % 3 = 2 := by omega
          by_cases ht_end : t.val + 1 = M
          · have ht'_val : t'.val = 0 := by simp [t', ht_end]
            have ht'3 : t'.val < 3 * d := by omega
            have hi_end : t.val / 3 + 1 = r := by omega
            have hg_l : g t = xf i := by simp only [g, ht, ↓reduceDIte, hrem0, hrem1, ↓reduceIte]; rfl
            have hg_r : g t' = (f ⟨0, by omega⟩).val := by
              dsimp only [g]
              rw [dif_pos ht'3]
              simp only [ht'_val, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
            have hidx : (⟨0, by omega⟩ : Fin r) = next i := by
              ext; simp [next, i, hi_end]
            rw [hg_l, hg_r, hidx]; exact hxf_next i
          · have ht'_lt : t.val + 1 < M := by omega
            have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht'_lt
            have hi_lt : t.val / 3 + 1 < r := by omega
            have hg_l : g t = xf i := by simp only [g, ht, ↓reduceDIte, hrem0, hrem1, ↓reduceIte]; rfl
            by_cases ht'3 : t'.val < 3 * d
            · have hdiv : t'.val / 3 = t.val / 3 + 1 := by omega
              have hrem'0 : t'.val % 3 = 0 := by omega
              have hg_r : g t' = (f ⟨t'.val / 3, by omega⟩).val := by
                simp only [g, ht'3, ↓reduceDIte, hrem'0, ↓reduceIte]
              have hidx : (⟨t'.val / 3, by omega⟩ : Fin r) = next i := by
                ext; simp [next, i, hdiv, Nat.mod_eq_of_lt hi_lt]
              rw [hg_l, hg_r, hidx]; exact hxf_next i
            · have heq3d : t'.val = 3 * d := by omega
              have hd_eq : d = t.val / 3 + 1 := by omega
              have hg_r : g t' = (f ⟨d, by omega⟩).val := by
                dsimp only [g]
                rw [dif_neg ht'3]
                simp only [heq3d, Nat.sub_self, Nat.zero_mod, Nat.zero_div, Nat.add_zero, ↓reduceIte]
              have hidx : (⟨d, by omega⟩ : Fin r) = next i := by
                ext; simp [next, i, hd_eq, Nat.mod_eq_of_lt hi_lt]
              rw [hg_l, hg_r, hidx]; exact hxf_next i
    · let i : Fin r := ⟨d + (t.val - 3 * d) / 2, by omega⟩
      by_cases hrem0 : (t.val - 3 * d) % 2 = 0
      · have ht'_lt : t.val + 1 < M := by omega
        have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht'_lt
        have ht'3 : ¬ t'.val < 3 * d := by omega
        have hdiv : (t'.val - 3 * d) / 2 = (t.val - 3 * d) / 2 := by omega
        have hrem'0 : ¬ (t'.val - 3 * d) % 2 = 0 := by omega
        have hg_l : g t = (f i).val := by simp only [g, ht, ↓reduceDIte, hrem0, ↓reduceIte]; rfl
        have hg_r : g t' = xf ⟨d + (t'.val - 3 * d) / 2, by omega⟩ := by
          simp only [g, ht'3, ↓reduceDIte, hrem'0, ↓reduceIte]
        have hidx : (⟨d + (t'.val - 3 * d) / 2, by omega⟩ : Fin r) = i := by
          ext; simp [i, hdiv]
        rw [hg_l, hg_r, hidx]; exact hux_x i
      · have hg_l : g t = xf i := by simp only [g, ht, ↓reduceDIte, hrem0, ↓reduceIte]; rfl
        by_cases ht_end : t.val + 1 = M
        · have ht'_val : t'.val = 0 := by simp [t', ht_end]
          have hi_end : d + (t.val - 3 * d) / 2 + 1 = r := by omega
          have hnext0 : next i = ⟨0, by omega⟩ := by
            ext; simp [next, i, Nat.add_assoc]
            rw [show d + ((t.val - 3 * d) / 2 + 1) = r by omega, Nat.mod_self]
          by_cases hd0 : 0 < 3 * d
          · have ht'3 : t'.val < 3 * d := by omega
            have hg_r : g t' = (f ⟨0, by omega⟩).val := by
              dsimp only [g]
              rw [dif_pos ht'3]
              simp only [ht'_val, Nat.zero_mod, Nat.zero_div, ↓reduceIte]
            rw [hg_l, hg_r, ← hnext0]; exact hxf_next i
          · have hd_zero : d = 0 := by omega
            have ht'3 : ¬ t'.val < 3 * d := by omega
            have hg_r : g t' = (f ⟨0, by omega⟩).val := by
              dsimp only [g]
              rw [dif_neg ht'3]
              simp only [ht'_val, hd_zero, Nat.mul_zero, Nat.sub_zero,
                Nat.zero_mod, Nat.zero_div, Nat.zero_add, ↓reduceIte]
            rw [hg_l, hg_r, ← hnext0]; exact hxf_next i
        · have ht'_lt : t.val + 1 < M := by omega
          have ht'_val : t'.val = t.val + 1 := Nat.mod_eq_of_lt ht'_lt
          have ht'3 : ¬ t'.val < 3 * d := by omega
          have hdiv : (t'.val - 3 * d) / 2 = (t.val - 3 * d) / 2 + 1 := by omega
          have hrem'0 : (t'.val - 3 * d) % 2 = 0 := by omega
          have hi_lt : d + (t.val - 3 * d) / 2 + 1 < r := by omega
          have hg_r : g t' = (f ⟨d + (t'.val - 3 * d) / 2, by omega⟩).val := by
            simp only [g, ht'3, ↓reduceDIte, hrem'0, ↓reduceIte]
          have hidx : (⟨d + (t'.val - 3 * d) / 2, by omega⟩ : Fin r) = next i := by
            ext
            change d + (t'.val - 3 * d) / 2 = (d + (t.val - 3 * d) / 2 + 1) % r
            rw [Nat.mod_eq_of_lt hi_lt]
            omega
          rw [hg_l, hg_r, hidx]; exact hxf_next i
  -- `D` has no directed triangles (`8 ∈ [6, 9]`).
  have hD_no_dir_tri : ∀ u₀ u₁ u₂ : W, D u₀ u₁ → D u₁ u₂ → ¬ D u₂ u₀ := by
    intro u₀ u₁ u₂ h01 h12 h20
    have hf_inj := vec3_inj h01.1 h12.1 h20.1
    have hc8 : cycleGraph 8 ⊑ G := by
      apply lift_dir_interval (r := 3) (M := 8) (by decide) ⟨![u₀, u₁, u₂], hf_inj⟩ _ (by decide) (by decide)
      intro i
      fin_cases i
      · exact h01
      · exact h12
      · exact h20
    exact hno8 hc8
  -- Two distinct outgoing arcs from `u` use two distinct adjacent cubic feet of `u`.
  have two_out_feet : ∀ {u w₁ w₂ : W}, w₁ ≠ w₂ → D u w₁ → D u w₂ →
      ∃ x₁ x₂ : Fin n, G.degree x₁ = 3 ∧ G.degree x₂ = 3 ∧ x₁ ≠ x₂ ∧
        apex x₁ = u ∧ apex x₂ = u ∧ G.Adj x₁ x₂ ∧ G.Adj x₁ w₁.val ∧ G.Adj x₂ w₂.val := by
    rintro u w₁ w₂ hw₁₂ ⟨huw₁, x₁, hx₁3, hap₁, hxw₁⟩ ⟨huw₂, x₂, hx₂3, hap₂, hxw₂⟩
    have hx_ne : x₁ ≠ x₂ := by
      intro heq
      rw [← heq] at hxw₂
      have hux₁ : G.Adj x₁ u.val := (hap₁ ▸ hD_adj_src hx₁3).symm
      have huw₁_val : u.val ≠ w₁.val := fun h => huw₁ (Subtype.ext h)
      have h2 := cubic_deg4_neighbors hx₁3 u.2 w₁.2 huw₁_val hux₁ hxw₁ w₂.val w₂.2 hxw₂
      rcases h2 with h_eq_u | h_eq_w₁
      · exact huw₂ (Subtype.ext h_eq_u.symm)
      · exact hw₁₂ (Subtype.ext h_eq_w₁.symm)
    obtain ⟨a, b, hua, hub, hab, huniq⟩ := huniq_tri u.val u.2
    obtain ⟨y₁, _, hx₁y₁, _, huy₁⟩ := hD_mate hx₁3
    obtain ⟨y₂, _, hx₂y₂, _, huy₂⟩ := hD_mate hx₂3
    have hux₁ : G.Adj u.val x₁ := hap₁ ▸ hD_adj_src hx₁3
    have huy₁' : G.Adj u.val y₁ := hap₁ ▸ huy₁
    have hux₂ : G.Adj u.val x₂ := hap₂ ▸ hD_adj_src hx₂3
    have huy₂' : G.Adj u.val y₂ := hap₂ ▸ huy₂
    have hx_adj : G.Adj x₁ x₂ := by
      rcases huniq x₁ y₁ hux₁ huy₁' hx₁y₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases huniq x₂ y₂ hux₂ huy₂' hx₂y₂ with ⟨hx2a, _⟩ | ⟨hx2b, _⟩
      · exact (hx_ne hx2a.symm).elim
      · exact hx2b ▸ hab
      · exact hx2a ▸ hab.symm
      · exact (hx_ne hx2b.symm).elim
    exact ⟨x₁, x₂, hx₁3, hx₂3, hx_ne, hap₁, hap₂, hx_adj, hxw₁, hxw₂⟩
  -- Core helper excluding `D u₀ u₁ ∧ D u₀ u₄ ∧ D u₂ u₁ ∧ D u₂ u₃ ∧ D u₃ u₄` on nodup 5-tuples.
  have no_two_source_one_dir : ∀ u₀ u₁ u₂ u₃ u₄ : W,
      ([u₀, u₁, u₂, u₃, u₄] : List W).Nodup →
      ¬ (D u₀ u₁ ∧ D u₀ u₄ ∧ D u₂ u₁ ∧ D u₂ u₃ ∧ D u₃ u₄) := by
    rintro u₀ u₁ u₂ u₃ u₄ hnod ⟨h01, h04, h21, h23, h34⟩
    have hnod' := hnod
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod'
    obtain ⟨_, ⟨h1_rest, _⟩⟩ := hnod'
    have hu14 : u₁ ≠ u₄ := fun h => h1_rest (Or.inr (Or.inr h))
    have hu13 : u₁ ≠ u₃ := fun h => h1_rest (Or.inr (Or.inl h))
    obtain ⟨x₀₁, x₀₄, hx₀₁3, hx₀₄3, hx₀_ne, hap₀₁, hap₀₄, hx₀_adj, hx₀₁_u₁, hx₀₄_u₄⟩ :=
      two_out_feet hu14 h01 h04
    obtain ⟨x₂₁, x₂₃, hx₂₁3, hx₂₃3, hx₂_ne, hap₂₁, hap₂₃, hx₂_adj, hx₂₁_u₁, hx₂₃_u₃⟩ :=
      two_out_feet hu13 h21 h23
    obtain ⟨_, x₃₄, hx₃₄3, hap₃₄, hx₃₄_u₄⟩ := h34
    have hu₃_x₃₄ : G.Adj u₃.val x₃₄ := hap₃₄ ▸ hD_adj_src hx₃₄3
    have hd_ne : u₃.val ≠ x₃₄ := by
      intro heq
      have h4 : G.degree u₃.val = 4 := u₃.2
      rw [heq] at h4
      omega
    have hg_inj := vec8_inj_of_apex apex hnod
      hap₀₄ hap₀₁ (hapex_deg4 u₁) hap₂₁ hap₂₃ (hapex_deg4 u₃) hap₃₄ (hapex_deg4 u₄)
      hx₀_ne.symm hx₂_ne hd_ne
    have hc8 : cycleGraph 8 ⊑ G := by
      apply cycleGraph_of_fin_map G (by decide)
        (![x₀₄, x₀₁, u₁.val, x₂₁, x₂₃, u₃.val, x₃₄, u₄.val]) hg_inj
      intro i
      fin_cases i
      · exact hx₀_adj.symm
      · exact hx₀₁_u₁
      · exact hx₂₁_u₁.symm
      · exact hx₂_adj
      · exact hx₂₃_u₃
      · exact hu₃_x₃₄
      · exact hx₃₄_u₄
      · exact hx₀₄_u₄.symm
    exact hno8 hc8
  have hD_no_pent : ∀ u₀ u₁ u₂ u₃ u₄ : W,
      ([u₀, u₁, u₂, u₃, u₄] : List W).Nodup →
      ¬ (D u₀ u₁ ∧ D u₀ u₄ ∧ D u₂ u₁ ∧ D u₂ u₃ ∧ (D u₃ u₄ ∨ D u₄ u₃)) := by
    rintro u₀ u₁ u₂ u₃ u₄ hnod ⟨h01, h04, h21, h23, h34 | h43⟩
    · exact no_two_source_one_dir u₀ u₁ u₂ u₃ u₄ hnod ⟨h01, h04, h21, h23, h34⟩
    · have hnod_rev : ([u₂, u₁, u₀, u₄, u₃] : List W).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnod ⊢
        tauto
      exact no_two_source_one_dir u₂ u₁ u₀ u₄ u₃ hnod_rev ⟨h21, h23, h01, h04, h43⟩
  -- Finish from the disjunctive quotient witness.
  have finish_from_quotient :
      (∃ k : ℕ, 2 ≤ k ∧
        ((cycleGraph (2 ^ k) ⊑ U) ∨
          ∃ (r : ℕ) (hr : 3 ≤ r) (f : Fin r ↪ W),
            (∀ i : Fin r, D (f i) (f ⟨(i.val + 1) % r, Nat.mod_lt _ (by omega)⟩)) ∧
            2 * r ≤ 2 ^ k ∧ 2 ^ k ≤ 3 * r)) →
      ∃ (j : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ j ∧ c.IsCycle ∧ c.length = 2 ^ j := by
    rintro ⟨k, hk, hcU | ⟨r, hr, f, hf, hlo, hhi⟩⟩
    · have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      have hcG : cycleGraph (2 ^ (k + 1)) ⊑ G := by
        have heq : 2 * 2 ^ k = 2 ^ (k + 1) := by ring
        rw [← heq]
        exact lift_double (by omega) hcU
      have hgt2 : 2 < 2 ^ (k + 1) := by omega
      obtain ⟨v, c, hcyc, hlen⟩ := (cycleGraph_isContained_iff hgt2).mp hcG
      exact ⟨k + 1, v, c, by omega, hcyc, hlen⟩
    · have hcG : cycleGraph (2 ^ k) ⊑ G := lift_dir_interval hr f hf hlo hhi
      have hpow_ge4 : 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
      obtain ⟨v, c, hcyc, hlen⟩ := (cycleGraph_isContained_iff (by omega : 2 < 2 ^ k)).mp hcG
      exact ⟨k, v, c, hk, hcyc, hlen⟩
  obtain ⟨hW13, hW17_of_tri_free⟩ := moore_bound_four_reg_c4_free U u_base hU_deg hU_c4
  by_cases htri : ∃ a b c : W, U.Adj a b ∧ U.Adj b c ∧ U.Adj c a
  · exact finish_from_quotient
      (hH2 W U D hU_conn hW13 hU_deg hU_adj hD_irrefl hD_asymm
        (fun u => by convert hD_out u) (fun w => by convert hD_in w)
        htri hD_no_dir_tri (fun a b hab => by convert hU_c4 a b hab) hD_no_pent)
  · have htri_free : ∀ a b c : W, U.Adj a b → U.Adj b c → ¬ U.Adj c a :=
      fun a b c hab hbc hca => htri ⟨a, b, c, hab, hbc, hca⟩
    exact finish_from_quotient
      (hH1 W U D hU_conn (hW17_of_tri_free htri_free) hU_deg hU_adj hD_irrefl hD_asymm
        (fun u => by convert hD_out u) (fun w => by convert hD_in w)
        htri_free (fun a b hab => by convert hU_c4 a b hab) hD_no_pent)

end OMA.R_Erdos64_erdos_64_R2_H2_R1_H1_R1_H1_R1
