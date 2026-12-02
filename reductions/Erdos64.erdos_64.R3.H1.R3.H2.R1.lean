import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Paths

/-! The remaining 2-connected branch, outside walks of length at most 2.
Minimum degree at least 4 and pairwise distance at most 3 still force a
4-cycle or an 8-cycle. The argument is Temeller's theorem, formalized by
David I. Goldstick under the Apache-2.0 license
(https://github.com/innov8ion/erdos64-diam3). A degree-3 vertex incident to
two edges that lie in triangles on distinct third vertices forces a 4-cycle,
with no distance hypothesis. The same 4-cycle or 8-cycle conclusion holds for any
triangle-free edge when every distance is at most 3, with no further
restriction on the degrees of its neighbours beyond the minimum degree.
The complementary hypothesis keeps every remaining graph in this branch. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph

section Helpers

variable {V : Type*} {G : SimpleGraph V}

/-- Four pairwise distinct vertices forming a closed walk of length 4 yield a 4-cycle. -/
private lemma exists_cycle_four_of_nodup {v0 v1 v2 v3 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h30 : G.Adj v3 v0)
    (h02 : v0 ≠ v2) (h13 : v1 ≠ v3) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  have h01' : v0 ≠ v1 := h01.ne
  have h12' : v1 ≠ v2 := h12.ne
  have h23' : v2 ≠ v3 := h23.ne
  have h30' : v3 ≠ v0 := h30.ne
  let c : G.Walk v0 v0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
  refine ⟨v0, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [c], ?_⟩
  · simp [c, Walk.edges, h01', h01'.symm, h12', h23', h30', h30'.symm, h02, h02.symm, h13]
  · simp [c, Walk.support, h01'.symm, h12', h23', h30', h02.symm, h13]

/-- Eight pairwise distinct vertices forming a closed walk of length 8 yield an 8-cycle. -/
private lemma exists_cycle_eight_of_nodup {v0 v1 v2 v3 v4 v5 v6 v7 : V}
    (h01 : G.Adj v0 v1) (h12 : G.Adj v1 v2) (h23 : G.Adj v2 v3) (h34 : G.Adj v3 v4)
    (h45 : G.Adj v4 v5) (h56 : G.Adj v5 v6) (h67 : G.Adj v6 v7) (h70 : G.Adj v7 v0)
    (hnodup : ([v0, v1, v2, v3, v4, v5, v6, v7] : List V).Nodup) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, ← ne_eq] at hnodup
  rcases hnodup with
    ⟨⟨h01', h02, h03, h04, h05, h06, h07⟩,
     ⟨h12', h13, h14, h15, h16, h17⟩,
     ⟨h23', h24, h25, h26, h27⟩,
     ⟨h34', h35, h36, h37⟩,
     ⟨h45', h46, h47⟩,
     ⟨h56', h57⟩,
     h67'⟩
  let c : G.Walk v0 v0 :=
    Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h34
      (Walk.cons h45 (Walk.cons h56 (Walk.cons h67 (Walk.cons h70 Walk.nil)))))))
  refine ⟨v0, c, ?_, rfl⟩
  rw [Walk.isCycle_def]
  refine ⟨⟨?_⟩, by simp [c], ?_⟩
  · simp [c, Walk.edges,
      h01', h01'.symm, h02, h02.symm, h03, h03.symm, h04, h04.symm,
      h05, h05.symm, h06, h06.symm, h07, h07.symm,
      h12', h13, h14, h15, h16, h17,
      h23', h24, h25, h26, h27,
      h34', h35, h36, h37,
      h45', h46, h47, h56', h57, h67']
  · simp [c, Walk.support,
      h01'.symm, h02.symm, h03.symm, h04.symm, h05.symm, h06.symm, h07.symm,
      h12', h13, h14, h15, h16, h17,
      h23', h24, h25, h26, h27,
      h34', h35, h36, h37,
      h45', h46, h47, h56', h57, h67']

/-- **(P1)** If `G` has no 4-cycle, any two distinct vertices have at most one common neighbor. -/
private lemma eq_of_common_neighbors
    (hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    {x y w1 w2 : V} (hxy : x ≠ y)
    (hx1 : G.Adj x w1) (hy1 : G.Adj y w1) (hx2 : G.Adj x w2) (hy2 : G.Adj y w2) :
    w1 = w2 := by
  by_contra h12
  exact hno4 (exists_cycle_four_of_nodup hx1 hy1.symm hy2 hx2.symm hxy h12)

/-- Any two distinct vertices at extended distance ≤ 3 are joined by an edge, a 2-path,
or a simple 3-path. -/
private lemma exists_short_path {x y : V} (hxy : x ≠ y) (hd : G.edist x y ≤ 3) :
    G.Adj x y ∨
    (∃ w : V, G.Adj x w ∧ G.Adj w y) ∨
    (∃ p q : V, G.Adj x p ∧ G.Adj p q ∧ G.Adj q y ∧
      p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ p ≠ q) := by
  have hne_top : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (by simp) hd
  obtain ⟨W, hW⟩ := G.exists_walk_of_edist_ne_top hne_top
  have hlen : W.length ≤ 3 := by
    have : (W.length : ℕ∞) ≤ (3 : ℕ) := by simpa [hW] using hd
    exact Nat.cast_le.mp this
  cases W with
  | nil => exact (hxy rfl).elim
  | @cons _ p _ h1 W1 =>
    cases W1 with
    | nil => exact Or.inl h1
    | @cons _ q _ h2 W2 =>
      cases W2 with
      | nil => exact Or.inr (Or.inl ⟨p, h1, h2⟩)
      | @cons _ r _ h3 W3 =>
        cases W3 with
        | nil =>
          by_cases hpy : p = y
          · subst hpy; exact Or.inl h1
          · by_cases hqx : q = x
            · subst hqx; exact Or.inl h3
            · exact Or.inr (Or.inr ⟨p, q, h1, h2, h3, h1.ne.symm, hpy, hqx, h3.ne, h2.ne⟩)
        | cons _ _ =>
          simp only [Walk.length_cons] at hlen
          omega

/-- Version-independent cardinality bound for `Finset.sdiff`. -/
private lemma le_card_sdiff_add_card {α : Type*} [DecidableEq α] (s t : Finset α) :
    s.card ≤ (s \ t).card + t.card := by
  calc s.card ≤ ((s \ t) ∪ t).card := Finset.card_le_card (fun a ha => by
        by_cases h : a ∈ t
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨ha, h⟩))
    _ ≤ (s \ t).card + t.card := Finset.card_union_le _ _

/-- A `Finset` of cardinality at least 2 contains two distinct elements. -/
private lemma exists_two_of_two_le_card {α : Type*} {s : Finset α} (h : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b :=
  Finset.one_lt_card.mp (by omega)

/-- If every two pairs satisfying `R` share a coordinate, then all pairs share a single
fixed first coordinate or a single fixed second coordinate. -/
private lemma star_of_pairwise_share_coord {α : Type*} [Nonempty α] (R : α → α → Prop)
    (h : ∀ a1 b1 a2 b2, R a1 b1 → R a2 b2 → a1 = a2 ∨ b1 = b2) :
    (∃ a0, ∀ a b, R a b → a = a0) ∨ (∃ b0, ∀ a b, R a b → b = b0) := by
  by_cases hex : ∃ a1 b1 a2 b2, R a1 b1 ∧ R a2 b2 ∧ a1 ≠ a2
  · obtain ⟨a1, b1, a2, b2, h1, h2, ha12⟩ := hex
    have hb12 : b1 = b2 := (h a1 b1 a2 b2 h1 h2).resolve_left ha12
    subst hb12
    refine Or.inr ⟨b1, fun a b hab => ?_⟩
    by_contra hbb
    have ha1 : a = a1 := (h a b a1 b1 hab h1).resolve_right hbb
    have ha2 : a = a2 := (h a b a2 b1 hab h2).resolve_right hbb
    exact ha12 (ha1.symm.trans ha2)
  · have hex' : ∀ a1 b1 a2 b2, R a1 b1 → R a2 b2 → a1 = a2 := by
      intro a1 b1 a2 b2 h1 h2
      by_contra hne
      exact hex ⟨a1, b1, a2, b2, h1, h2, hne⟩
    by_cases hne : ∃ a0 b0, R a0 b0
    · obtain ⟨a0, b0, h0⟩ := hne
      exact Or.inl ⟨a0, fun a b hab => hex' a b a0 b0 hab h0⟩
    · exact Or.inl ⟨Classical.arbitrary α, fun a b hab => (hne ⟨a, b, hab⟩).elim⟩

end Helpers

section Case1

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Case 1:** Every edge lies in a triangle. -/
private lemma case1_all_edges_in_triangle
    [Nonempty V]
    (hdeg : ∀ v : V, 4 ≤ G.degree v)
    (hdiam : ∀ u v : V, G.edist u v ≤ 3)
    (hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    (htri : ∀ u v : V, G.Adj u v → ∃ t : V, G.Adj u t ∧ G.Adj v t) :
    False := by
  let x : V := Classical.arbitrary V
  have hx_card : 4 ≤ (G.neighborFinset x).card := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg x
  obtain ⟨y1, hy1_mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  have hxy1 : G.Adj x y1 := (mem_neighborFinset G x y1).mp hy1_mem
  obtain ⟨y1', hxy1', hy1y1'⟩ := htri x y1 hxy1
  have hcard_rem : 2 ≤ (G.neighborFinset x \ {y1, y1'}).card := by
    have h1 := le_card_sdiff_add_card (G.neighborFinset x) {y1, y1'}
    have h2 : ({y1, y1'} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨y2, hy2_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x \ {y1, y1'}).card)
  have hxy2 : G.Adj x y2 := (mem_neighborFinset G x y2).mp (Finset.mem_sdiff.mp hy2_sdiff).1
  have hy2_ne : y2 ≠ y1 ∧ y2 ≠ y1' := by
    simpa using (Finset.mem_sdiff.mp hy2_sdiff).2
  obtain ⟨y2', hxy2', hy2y2'⟩ := htri x y2 hxy2
  -- Pairwise distinctness of x, y1, y1', y2, y2'
  have hxy1_ne : x ≠ y1 := hxy1.ne
  have hxy1'_ne : x ≠ y1' := hxy1'.ne
  have hxy2_ne : x ≠ y2 := hxy2.ne
  have hxy2'_ne : x ≠ y2' := hxy2'.ne
  have hy1y1'_ne : y1 ≠ y1' := hy1y1'.ne
  have hy2y2'_ne : y2 ≠ y2' := hy2y2'.ne
  have hy2'_ne_y1 : y2' ≠ y1 := by
    rintro rfl
    have := eq_of_common_neighbors hno4 hxy1_ne hxy1' hy1y1' hxy2 hy2y2'.symm
    exact hy2_ne.2 this.symm
  have hy2'_ne_y1' : y2' ≠ y1' := by
    rintro rfl
    have := eq_of_common_neighbors hno4 hxy1'_ne hxy1 hy1y1'.symm hxy2 hy2y2'.symm
    exact hy2_ne.1 this.symm
  -- Helper: any outer neighbor of y ∈ N(x) (with partner y') is non-adjacent to x and unique to y.
  have outer_not_adj_x : ∀ {y y' z : V}, G.Adj x y → G.Adj x y' → G.Adj y y' →
      G.Adj y z → z ≠ x → z ≠ y' → ¬ G.Adj x z := by
    intro y y' z hxy hxy' hyy' hyz hzx hzy' hxz
    exact hzy' (eq_of_common_neighbors hno4 hxy.ne hxz hyz hxy' hyy')
  have outer_only_nbr_in_Nx : ∀ {y y' z y_other : V}, G.Adj x y → G.Adj x y' → G.Adj y y' →
      G.Adj y z → z ≠ x → z ≠ y' → G.Adj x y_other → G.Adj y_other z → y_other = y := by
    intro y y' z y_other hxy hxy' hyy' hyz hzx hzy' hxo hoz
    exact eq_of_common_neighbors hno4 (Ne.symm hzx) hxo hoz.symm hxy hyz.symm
  -- Subcase 1a packaged as a reusable lemma for ANY adjacent outer neighbors (u1 of y1, u2 of y2)
  have adj_outer_contra : ∀ {u1 u2 : V},
      G.Adj y1 u1 → u1 ≠ x → u1 ≠ y1' →
      G.Adj y2 u2 → u2 ≠ x → u2 ≠ y2' →
      G.Adj u1 u2 → False := by
    intro u1 u2 hy1u1 hu1x hu1y1' hy2u2 hu2x hu2y2' hu1u2
    obtain ⟨t, hu1t, hu2t⟩ := htri u1 u2 hu1u2
    have hu1_nx : ¬ G.Adj x u1 := outer_not_adj_x hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1'
    have hu2_nx : ¬ G.Adj x u2 := outer_not_adj_x hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2'
    have hu1_not_y2 : ¬ G.Adj y2 u1 := fun h =>
      hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy2 h)
    have hu1_not_y1' : ¬ G.Adj y1' u1 := fun h =>
      hy1y1'_ne.symm (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy1' h)
    have hu1_not_y2' : ¬ G.Adj y2' u1 := fun h =>
      hy2'_ne_y1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1u1 hu1x hu1y1' hxy2' h)
    have hu2_not_y1 : ¬ G.Adj y1 u2 := fun h =>
      hy2_ne.1.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy1 h)
    have hu2_not_y1' : ¬ G.Adj y1' u2 := fun h =>
      hy2_ne.2.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy1' h)
    have hu2_not_y2' : ¬ G.Adj y2' u2 := fun h =>
      hy2y2'_ne.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2u2 hu2x hu2y2' hxy2' h)
    -- Cycle: x - y1' - y1 - u1 - t - u2 - y2 - y2' - x
    refine hno8 (exists_cycle_eight_of_nodup hxy1' hy1y1'.symm hy1u1 hu1t hu2t.symm
      hy2u2.symm hy2y2' hxy2'.symm ?_)
    have ht_x : t ≠ x := fun h => hu1_nx (h ▸ hu1t.symm)
    have ht_y1' : t ≠ y1' := fun h => hu1_not_y1' (h ▸ hu1t.symm)
    have ht_y1 : t ≠ y1 := fun h => hu2_not_y1 (h ▸ hu2t.symm)
    have ht_u1 : t ≠ u1 := hu1t.ne.symm
    have ht_u2 : t ≠ u2 := hu2t.ne.symm
    have ht_y2 : t ≠ y2 := fun h => hu1_not_y2 (h ▸ hu1t.symm)
    have ht_y2' : t ≠ y2' := fun h => hu2_not_y2' (h ▸ hu2t.symm)
    have hu1_y2 : u1 ≠ y2 := fun h => hu1_nx (h ▸ hxy2)
    have hu1_y2' : u1 ≠ y2' := fun h => hu1_nx (h ▸ hxy2')
    have hu2_y1 : u2 ≠ y1 := fun h => hu2_nx (h ▸ hxy1)
    have hu2_y1' : u2 ≠ y1' := fun h => hu2_nx (h ▸ hxy1')
    simp [hxy1'_ne, hxy1_ne, hu1x.symm, ht_x.symm, hu2x.symm, hxy2_ne, hxy2'_ne,
      hy1y1'_ne.symm, hu1y1'.symm, ht_y1'.symm, hu2_y1'.symm, hy2_ne.2.symm, hy2'_ne_y1'.symm,
      hy1u1.ne, ht_y1.symm, hu2_y1.symm, hy2_ne.1.symm, hy2'_ne_y1.symm,
      ht_u1.symm, hu1u2.ne, hu1_y2, hu1_y2', ht_u2, ht_y2, ht_y2',
      hy2u2.ne.symm, hu2y2', hy2y2'_ne]
  -- Pick outer neighbor z1 of y1 and outer neighbor z2 of y2
  have hz1_card : 2 ≤ (G.neighborFinset y1 \ {x, y1'}).card := by
    have h1 := le_card_sdiff_add_card (G.neighborFinset y1) {x, y1'}
    have h2 : ({x, y1'} : Finset V).card ≤ 2 := Finset.card_le_two
    have h3 : 4 ≤ (G.neighborFinset y1).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg y1
    omega
  obtain ⟨z1, hz1_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y1 \ {x, y1'}).card)
  have hy1z1 : G.Adj y1 z1 := (mem_neighborFinset G y1 z1).mp (Finset.mem_sdiff.mp hz1_sdiff).1
  have hz1_ne : z1 ≠ x ∧ z1 ≠ y1' := by simpa using (Finset.mem_sdiff.mp hz1_sdiff).2
  have hz2_card : 2 ≤ (G.neighborFinset y2 \ {x, y2'}).card := by
    have h1 := le_card_sdiff_add_card (G.neighborFinset y2) {x, y2'}
    have h2 : ({x, y2'} : Finset V).card ≤ 2 := Finset.card_le_two
    have h3 : 4 ≤ (G.neighborFinset y2).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg y2
    omega
  obtain ⟨z2, hz2_sdiff⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset y2 \ {x, y2'}).card)
  have hy2z2 : G.Adj y2 z2 := (mem_neighborFinset G y2 z2).mp (Finset.mem_sdiff.mp hz2_sdiff).1
  have hz2_ne : z2 ≠ x ∧ z2 ≠ y2' := by simpa using (Finset.mem_sdiff.mp hz2_sdiff).2
  have hz1_nx : ¬ G.Adj x z1 := outer_not_adj_x hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2
  have hz2_nx : ¬ G.Adj x z2 := outer_not_adj_x hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2
  have hz1z2_ne : z1 ≠ z2 := by
    rintro rfl
    exact hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2 hy2z2)
  have hz1_not_y2 : ¬ G.Adj y2 z1 := fun h =>
    hy2_ne.1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2 h)
  have hz1_not_y1' : ¬ G.Adj y1' z1 := fun h =>
    hy1y1'_ne.symm (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy1' h)
  have hz1_not_y2' : ¬ G.Adj y2' z1 := fun h =>
    hy2'_ne_y1 (outer_only_nbr_in_Nx hxy1 hxy1' hy1y1' hy1z1 hz1_ne.1 hz1_ne.2 hxy2' h)
  have hz2_not_y1 : ¬ G.Adj y1 z2 := fun h =>
    hy2_ne.1.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy1 h)
  have hz2_not_y1' : ¬ G.Adj y1' z2 := fun h =>
    hy2_ne.2.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy1' h)
  have hz2_not_y2' : ¬ G.Adj y2' z2 := fun h =>
    hy2y2'_ne.symm (outer_only_nbr_in_Nx hxy2 hxy2' hy2y2' hy2z2 hz2_ne.1 hz2_ne.2 hxy2' h)
  have hz1_y2 : z1 ≠ y2 := fun h => hz1_nx (h ▸ hxy2)
  have hz1_y2' : z1 ≠ y2' := fun h => hz1_nx (h ▸ hxy2')
  have hz2_y1 : z2 ≠ y1 := fun h => hz2_nx (h ▸ hxy1)
  have hz2_y1' : z2 ≠ y1' := fun h => hz2_nx (h ▸ hxy1')
  -- Short path from z1 to z2
  rcases exists_short_path hz1z2_ne (hdiam z1 z2) with h1 | ⟨w, hz1w, hwz2⟩ |
    ⟨p, q, hz1p, hpq, hqz2, hpz1, hpz2, hqz1, hqz2_ne, hpq_ne⟩
  · -- Length 1
    exact adj_outer_contra hy1z1 hz1_ne.1 hz1_ne.2 hy2z2 hz2_ne.1 hz2_ne.2 h1
  · -- Length 2: x - y1' - y1 - z1 - w - z2 - y2 - y2' - x
    refine hno8 (exists_cycle_eight_of_nodup hxy1' hy1y1'.symm hy1z1 hz1w hwz2
      hy2z2.symm hy2y2' hxy2'.symm ?_)
    have hw_x : w ≠ x := fun h => hz1_nx (h ▸ hz1w.symm)
    have hw_y1' : w ≠ y1' := fun h => hz1_not_y1' (h ▸ hz1w.symm)
    have hw_y1 : w ≠ y1 := fun h => hz2_not_y1 (h ▸ hwz2)
    have hw_z1 : w ≠ z1 := hz1w.ne.symm
    have hw_z2 : w ≠ z2 := hwz2.ne
    have hw_y2 : w ≠ y2 := fun h => hz1_not_y2 (h ▸ hz1w.symm)
    have hw_y2' : w ≠ y2' := fun h => hz2_not_y2' (h ▸ hwz2)
    simp [hxy1'_ne, hxy1_ne, hz1_ne.1.symm, hw_x.symm, hz2_ne.1.symm, hxy2_ne, hxy2'_ne,
      hy1y1'_ne.symm, hz1_ne.2.symm, hw_y1'.symm, hz2_y1'.symm, hy2_ne.2.symm, hy2'_ne_y1'.symm,
      hy1z1.ne, hw_y1.symm, hz2_y1.symm, hy2_ne.1.symm, hy2'_ne_y1.symm,
      hw_z1.symm, hz1z2_ne, hz1_y2, hz1_y2', hw_z2, hw_y2, hw_y2',
      hy2z2.ne.symm, hz2_ne.2, hy2y2'_ne]
  · -- Length 3: z1 - p - q - z2
    by_cases hpy1 : p = y1
    · -- p = y1: q is an outer neighbor of y1 adjacent to z2
      subst hpy1
      have hqx : q ≠ x := fun h => hz2_nx (h ▸ hqz2)
      have hqy1' : q ≠ y1' := fun h => hz2_not_y1' (h ▸ hqz2)
      exact adj_outer_contra hpq hqx hqy1' hy2z2 hz2_ne.1 hz2_ne.2 hqz2
    · by_cases hqy2 : q = y2
      · -- q = y2: p is an outer neighbor of y2 adjacent to z1
        subst hqy2
        have hpx : p ≠ x := fun h => hz1_nx (h ▸ hz1p.symm)
        have hpy2' : p ≠ y2' := fun h => hz1_not_y2' (h ▸ hz1p.symm)
        exact adj_outer_contra hy1z1 hz1_ne.1 hz1_ne.2 hpq.symm hpx hpy2' hz1p
      · -- Otherwise: x - y1' - y1 - z1 - p - q - z2 - y2 - x
        refine hno8 (exists_cycle_eight_of_nodup hxy1' hy1y1'.symm hy1z1 hz1p hpq hqz2
          hy2z2.symm hxy2.symm ?_)
        have hp_x : p ≠ x := fun h => hz1_nx (h ▸ hz1p.symm)
        have hp_y1' : p ≠ y1' := fun h => hz1_not_y1' (h ▸ hz1p.symm)
        have hp_y2 : p ≠ y2 := fun h => hz1_not_y2 (h ▸ hz1p.symm)
        have hq_x : q ≠ x := fun h => hz2_nx (h ▸ hqz2)
        have hq_y1' : q ≠ y1' := fun h => hz2_not_y1' (h ▸ hqz2)
        have hq_y1 : q ≠ y1 := fun h => hz2_not_y1 (h ▸ hqz2)
        simp [hxy1'_ne, hxy1_ne, hz1_ne.1.symm, hp_x.symm, hq_x.symm, hz2_ne.1.symm, hxy2_ne,
          hy1y1'_ne.symm, hz1_ne.2.symm, hp_y1'.symm, hq_y1'.symm, hz2_y1'.symm, hy2_ne.2.symm,
          hy1z1.ne, Ne.symm hpy1, hq_y1.symm, hz2_y1.symm, hy2_ne.1.symm,
          hpz1.symm, hqz1.symm, hz1z2_ne, hz1_y2,
          hpq_ne, hpz2, hp_y2, hqz2_ne, hqy2, hy2z2.ne.symm]

end Case1

section Case2

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Case 2 (oriented):** Given a triangle-free edge `u ~ v` such that all bridges attach to a
single vertex `bstar ∈ B = N(v) \ {u}`, derive a contradiction. -/
private lemma case2_oriented
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    (hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x)
    (hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (bstar : V) (hbstar_B : bstar ∈ G.neighborFinset v \ {u})
    (hbstar_all : ∀ a ∈ G.neighborFinset u \ {v}, ∀ b ∈ G.neighborFinset v \ {u},
      ∀ z : V, z ∈ G.neighborFinset a \ insert u (G.neighborFinset u \ {v}) →
               z ∈ G.neighborFinset b \ insert v (G.neighborFinset v \ {u}) →
               b = bstar) :
    False := by
  set A : Finset V := G.neighborFinset u \ {v}
  set B : Finset V := G.neighborFinset v \ {u}
  have huv_ne : u ≠ v := huv.ne
  -- Basic facts about A and B
  have hA_card : 2 ≤ A.card := by
    have h1 : (G.neighborFinset u).card ≤ A.card + ({v} : Finset V).card :=
      le_card_sdiff_add_card (G.neighborFinset u) {v}
    have h2 : 3 ≤ (G.neighborFinset u).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdu
    simp only [Finset.card_singleton] at h1
    omega
  have hB_card : 2 ≤ B.card := by
    have h1 : (G.neighborFinset v).card ≤ B.card + ({u} : Finset V).card :=
      le_card_sdiff_add_card (G.neighborFinset v) {u}
    have h2 : 3 ≤ (G.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdv
    simp only [Finset.card_singleton] at h1
    omega
  have mem_A : ∀ {a}, a ∈ A ↔ G.Adj u a ∧ a ≠ v := by
    intro a; simp [A, mem_neighborFinset]
  have mem_B : ∀ {b}, b ∈ B ↔ G.Adj v b ∧ b ≠ u := by
    intro b; simp [B, mem_neighborFinset]
  have u_not_A : u ∉ A := fun h => (mem_A.mp h).1.ne rfl
  have v_not_A : v ∉ A := fun h => (mem_A.mp h).2 rfl
  have u_not_B : u ∉ B := fun h => (mem_B.mp h).2 rfl
  have v_not_B : v ∉ B := fun h => (mem_B.mp h).1.ne rfl
  have AB_disj : ∀ {x}, x ∈ A → x ∉ B := fun hxA hxB =>
    hnotri _ ⟨(mem_A.mp hxA).1, (mem_B.mp hxB).1⟩
  have no_edge_AB : ∀ {a b}, a ∈ A → b ∈ B → ¬ G.Adj a b := by
    intro a b ha hb hab
    have hau : G.Adj u a := (mem_A.mp ha).1
    have hbv : G.Adj v b := (mem_B.mp hb).1
    have hub : u ≠ b := fun h => u_not_B (h ▸ hb)
    have hva : v ≠ a := fun h => v_not_A (h ▸ ha)
    exact hno4 (exists_cycle_four_of_nodup hau hab hbv.symm huv.symm hub hva.symm)
  -- Children sets
  let ChA : V → Finset V := fun a => G.neighborFinset a \ insert u A
  let ChB : V → Finset V := fun b => G.neighborFinset b \ insert v B
  have hChB_card_nopar : ∀ {b}, b ∈ B → (∀ b' ∈ B, ¬ G.Adj b b') → 2 ≤ (ChB b).card := by
    intro b hb hnopar
    have hsub : G.neighborFinset b ⊆ ChB b ∪ {v} := by
      intro z hz
      by_cases hzv : z = v
      · exact Finset.mem_union_right _ (by simp [hzv])
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, ?_⟩)
        intro hz_in
        rcases Finset.mem_insert.mp hz_in with rfl | hzB
        · exact hzv rfl
        · exact hnopar z hzB ((mem_neighborFinset G b z).mp hz)
    have hdeg_b : 3 ≤ (G.neighborFinset b).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using
        hdegB b (mem_B.mp hb).1 (mem_B.mp hb).2
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (ChB b) {v}
    simp only [Finset.card_singleton] at hc2
    omega
  have hChB_pos : ∀ {b}, b ∈ B → 0 < (ChB b).card := by
    intro b hb
    have hpar_le : (G.neighborFinset b ∩ B).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro b1 hb1 b2 hb2
      simp only [Finset.mem_inter, mem_neighborFinset] at hb1 hb2
      exact eq_of_common_neighbors hno4 (mem_B.mp hb).1.ne (mem_B.mp hb1.2).1 hb1.1
        (mem_B.mp hb2.2).1 hb2.1
    have hsub : G.neighborFinset b ⊆ ChB b ∪ insert v (G.neighborFinset b ∩ B) := by
      intro z hz
      by_cases hzB : z ∈ insert v B
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_insert.mp hzB with rfl | hzB'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzB'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzB⟩)
    have h3 : 3 ≤ (G.neighborFinset b).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using
        hdegB b (mem_B.mp hb).1 (mem_B.mp hb).2
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (ChB b) (insert v (G.neighborFinset b ∩ B))
    have hc3 := Finset.card_insert_le v (G.neighborFinset b ∩ B)
    omega
  -- Basic properties of children
  have chA_props : ∀ {a x}, a ∈ A → x ∈ ChA a →
      G.Adj a x ∧ x ≠ u ∧ x ≠ v ∧ x ∉ A ∧ x ∉ B ∧ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
    intro a x ha hx
    have hax : G.Adj a x := (mem_neighborFinset G a x).mp (Finset.mem_sdiff.mp hx).1
    have hnot : x ≠ u ∧ x ∉ A := by simpa using (Finset.mem_sdiff.mp hx).2
    have hxv : x ≠ v := fun h => hnotri a ⟨(mem_A.mp ha).1, h ▸ hax.symm⟩
    have hxB : x ∉ B := fun h => no_edge_AB ha h hax
    have hux : ¬ G.Adj u x := fun h => hnot.2 (mem_A.mpr ⟨h, hxv⟩)
    have hvx : ¬ G.Adj v x := fun h => hxB (mem_B.mpr ⟨h, hnot.1⟩)
    exact ⟨hax, hnot.1, hxv, hnot.2, hxB, hux, hvx⟩
  have chB_props : ∀ {b y}, b ∈ B → y ∈ ChB b →
      G.Adj b y ∧ y ≠ u ∧ y ≠ v ∧ y ∉ A ∧ y ∉ B ∧ ¬ G.Adj u y ∧ ¬ G.Adj v y := by
    intro b y hb hy
    have hby : G.Adj b y := (mem_neighborFinset G b y).mp (Finset.mem_sdiff.mp hy).1
    have hnot : y ≠ v ∧ y ∉ B := by simpa using (Finset.mem_sdiff.mp hy).2
    have hyu : y ≠ u := fun h => hnotri b ⟨h ▸ hby.symm, (mem_B.mp hb).1⟩
    have hyA : y ∉ A := fun h => no_edge_AB h hb hby.symm
    have huy : ¬ G.Adj u y := fun h => hyA (mem_A.mpr ⟨h, hnot.1⟩)
    have hvy : ¬ G.Adj v y := fun h => hnot.2 (mem_B.mpr ⟨h, hyu⟩)
    exact ⟨hby, hyu, hnot.1, hyA, hnot.2, huy, hvy⟩
  have chA_unique : ∀ {a1 a2 x}, a1 ∈ A → a2 ∈ A → x ∈ ChA a1 → G.Adj a2 x → a1 = a2 := by
    intro a1 a2 x ha1 ha2 hx1 ha2x
    have hp := chA_props ha1 hx1
    exact eq_of_common_neighbors hno4 hp.2.1.symm (mem_A.mp ha1).1 hp.1.symm
      (mem_A.mp ha2).1 ha2x.symm
  have chB_unique : ∀ {b1 b2 y}, b1 ∈ B → b2 ∈ B → y ∈ ChB b1 → G.Adj b2 y → b1 = b2 := by
    intro b1 b2 y hb1 hb2 hy1 hb2y
    have hp := chB_props hb1 hy1
    exact eq_of_common_neighbors hno4 hp.2.2.1.symm (mem_B.mp hb1).1 hp.1.symm
      (mem_B.mp hb2).1 hb2y.symm
  -- Step 1 (choice of b ∈ B): pick b ≠ bstar and ¬ G.Adj bstar b
  have hbstar_par_le : (G.neighborFinset bstar ∩ B).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro b1 hb1 b2 hb2
    simp only [Finset.mem_inter, mem_neighborFinset] at hb1 hb2
    exact eq_of_common_neighbors hno4 (mem_B.mp hbstar_B).1.ne (mem_B.mp hb1.2).1 hb1.1
      (mem_B.mp hb2.2).1 hb2.1
  have hb_rem_pos : 0 < (B \ insert bstar (G.neighborFinset bstar ∩ B)).card := by
    by_contra hzero
    have hcard0 : (B \ insert bstar (G.neighborFinset bstar ∩ B)).card = 0 := by omega
    have hempty : B \ insert bstar (G.neighborFinset bstar ∩ B) = ∅ :=
      Finset.card_eq_zero.mp hcard0
    have hsub : B ⊆ insert bstar (G.neighborFinset bstar ∩ B) := by
      intro x hx
      by_contra hxout
      have hxmem : x ∈ B \ insert bstar (G.neighborFinset bstar ∩ B) :=
        Finset.mem_sdiff.mpr ⟨hx, hxout⟩
      rw [hempty] at hxmem
      simp at hxmem
    have hB_le : B.card ≤ 2 := by
      have h1 := Finset.card_le_card hsub
      have h2 := Finset.card_insert_le bstar (G.neighborFinset bstar ∩ B)
      omega
    have hB_eq : B.card = 2 := by omega
    have hpartner : (G.neighborFinset bstar ∩ B).Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hsub1 : B ⊆ {bstar} := by simpa [hem] using hsub
      have hle1 : B.card ≤ 1 := by simpa using Finset.card_le_card hsub1
      omega
    obtain ⟨b, hb_inter⟩ := hpartner
    have hb_Bpair : b ∈ B := (Finset.mem_inter.mp hb_inter).2
    have hbs : G.Adj bstar b :=
      (mem_neighborFinset G bstar b).mp (Finset.mem_inter.mp hb_inter).1
    have hb_ne : b ≠ bstar := hbs.ne.symm
    have y_not_s : ∀ {y}, y ∈ ChB b → ¬ G.Adj bstar y := by
      intro y hy hsy
      have hp := chB_props hb_Bpair hy
      exact hno4 (exists_cycle_four_of_nodup (mem_B.mp hbstar_B).1 hsy hp.1.symm
        (mem_B.mp hb_Bpair).1.symm hp.2.2.1.symm hb_ne.symm)
    have y_not_A : ∀ {y a}, y ∈ ChB b → a ∈ A → ¬ G.Adj a y := by
      intro y a hy ha hay
      have hp := chB_props hb_Bpair hy
      have hy_chA : y ∈ ChA a :=
        Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a y).mpr hay, by simp [hp.2.1, hp.2.2.2.1]⟩
      exact hb_ne (hbstar_all a ha b hb_Bpair y hy_chA hy)
    have len3_false : ∀ {y a p q}, y ∈ ChB b → a ∈ A →
        G.Adj y p → G.Adj p q → G.Adj q a →
        p ≠ y → p ≠ a → q ≠ y → q ≠ a → p ≠ q → False := by
      intro y a p q hy ha hyp hpq hqa hpy hpa hqy hqa_ne hpq_ne
      have hp := chB_props hb_Bpair hy
      have hqu : q ≠ u := by
        intro h
        have hpu : G.Adj u p := h ▸ hpq.symm
        have hpv : p ≠ v := fun hv => hp.2.2.2.2.2.2 (hv ▸ hyp.symm)
        exact y_not_A hy (mem_A.mpr ⟨hpu, hpv⟩) hyp.symm
      have hqv : q ≠ v := fun h =>
        AB_disj ha (mem_B.mpr ⟨h ▸ hqa, (mem_A.mp ha).1.ne.symm⟩)
      have hqs : q ≠ bstar := fun h => no_edge_AB ha hbstar_B (h ▸ hqa.symm)
      have hqb : q ≠ b := fun h => no_edge_AB ha hb_Bpair (h ▸ hqa.symm)
      have hpu_ne : p ≠ u := fun h => hp.2.2.2.2.2.1 (h ▸ hyp.symm)
      have hpv_ne : p ≠ v := fun h => hp.2.2.2.2.2.2 (h ▸ hyp.symm)
      have hps : p ≠ bstar := fun h => y_not_s hy (h ▸ hyp.symm)
      have hpb : p ≠ b := by
        intro h
        have hbq : G.Adj b q := h ▸ hpq
        by_cases hqA : q ∈ A
        · exact no_edge_AB hqA hb_Bpair hbq.symm
        · have hqCh : q ∈ ChA a := by
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a q).mpr hqa.symm, ?_⟩
            intro hin
            rcases Finset.mem_insert.mp hin with rfl | hqA'
            · exact hqu rfl
            · exact hqA hqA'
          have hqChB : q ∈ ChB b := by
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b q).mpr hbq, ?_⟩
            intro hin
            rcases Finset.mem_insert.mp hin with rfl | hqB
            · exact (chA_props ha hqCh).2.2.1 rfl
            · exact no_edge_AB ha hqB (chA_props ha hqCh).1
          exact hb_ne (hbstar_all a ha b hb_Bpair q hqCh hqChB)
      have hyu : y ≠ u := hp.2.1
      have hyv : y ≠ v := hp.2.2.1
      have hya : y ≠ a := fun h => hp.2.2.2.1 (h ▸ ha)
      have hys : y ≠ bstar := fun h => hp.2.2.2.2.1 (h ▸ hbstar_B)
      have hyb : y ≠ b := hp.1.ne.symm
      have hau : G.Adj a u := (mem_A.mp ha).1.symm
      have huv' : G.Adj u v := huv
      have hvs : G.Adj v bstar := (mem_B.mp hbstar_B).1
      have hby : G.Adj b y := hp.1
      refine hno8 (exists_cycle_eight_of_nodup hyp hpq hqa hau huv' hvs hbs hby ?_)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
      refine ⟨⟨hpy.symm, hqy.symm, hya, hyu, hyv, hys, hyb⟩,
        ⟨hpq_ne, hpa, hpu_ne, hpv_ne, hps, hpb⟩,
        ⟨hqa_ne, hqu, hqv, hqs, hqb⟩,
        ⟨hau.ne, (mem_A.mp ha).2, fun h => AB_disj ha (h ▸ hbstar_B),
          fun h => AB_disj ha (h ▸ hb_Bpair)⟩,
        ⟨huv_ne, (mem_B.mp hbstar_B).2.symm, (mem_B.mp hb_Bpair).2.symm⟩,
        ⟨hvs.ne, (mem_B.mp hb_Bpair).1.ne⟩, hbs.ne⟩
    have common : ∀ {y a}, y ∈ ChB b → a ∈ A →
        ∃ w, G.Adj y w ∧ G.Adj a w ∧ w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B := by
      intro y a hy ha
      have hy_ne_a : y ≠ a := fun h => (chB_props hb_Bpair hy).2.2.2.1 (h ▸ ha)
      rcases exists_short_path hy_ne_a (hdiam y a) with h1 | ⟨w, hyw, hwa⟩ |
        ⟨p, q, hyp, hpq, hqa, hpy, hpa, hqy, hqa_ne, hpq_ne⟩
      · exact (y_not_A hy ha h1.symm).elim
      · refine ⟨w, hyw, hwa.symm, ?_, ?_, ?_, ?_⟩
        · rintro rfl; exact (chB_props hb_Bpair hy).2.2.2.2.2.1 hyw.symm
        · rintro rfl; exact (chB_props hb_Bpair hy).2.2.2.2.2.2 hyw.symm
        · intro hwA; exact y_not_A hy hwA hyw.symm
        · intro hwB; exact no_edge_AB ha hwB hwa.symm
      · exact (len3_false hy ha hyp hpq hqa hpy hpa hqy hqa_ne hpq_ne).elim
    by_cases htwo : 2 ≤ (ChB b).card
    · obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_two_of_two_le_card htwo
      obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_of_two_le_card hA_card
      obtain ⟨w1, hy1w1, ha1w1, hw1u, hw1v, hw1A, hw1B⟩ := common hy1 ha1
      obtain ⟨w2, hy2w2, ha2w2, hw2u, hw2v, hw2A, hw2B⟩ := common hy2 ha2
      have hw12 : w1 ≠ w2 := by
        intro h
        exact hno4 (exists_cycle_four_of_nodup (chB_props hb_Bpair hy1).1.symm
          (chB_props hb_Bpair hy2).1 (h.symm ▸ hy2w2) hy1w1.symm hy12
          (fun hwb => hw1B (hwb ▸ hb_Bpair)))
      have hy1a2 : y1 ≠ a2 := fun h => (chB_props hb_Bpair hy1).2.2.2.1 (h ▸ ha2)
      have hy1w2 : y1 ≠ w2 := fun h => y_not_A hy1 ha2 (h ▸ ha2w2)
      have hy2a1 : y2 ≠ a1 := fun h => (chB_props hb_Bpair hy2).2.2.2.1 (h ▸ ha1)
      have hy2w1 : y2 ≠ w1 := fun h => y_not_A hy2 ha1 (h ▸ ha1w1)
      have ha1b : a1 ≠ b := fun h => AB_disj ha1 (h ▸ hb_Bpair)
      have ha2b : a2 ≠ b := fun h => AB_disj ha2 (h ▸ hb_Bpair)
      have ha1y1 : a1 ≠ y1 := fun h => (chB_props hb_Bpair hy1).2.2.2.1 (h ▸ ha1)
      have ha2y2 : a2 ≠ y2 := fun h => (chB_props hb_Bpair hy2).2.2.2.1 (h ▸ ha2)
      have hy1u : y1 ≠ u := (chB_props hb_Bpair hy1).2.1
      have hy1b : y1 ≠ b := (chB_props hb_Bpair hy1).1.ne.symm
      have hy2u : y2 ≠ u := (chB_props hb_Bpair hy2).2.1
      have hy2b : y2 ≠ b := (chB_props hb_Bpair hy2).1.ne.symm
      have hw1a1 : w1 ≠ a1 := fun h => hw1A (h ▸ ha1)
      have hw1a2 : w1 ≠ a2 := fun h => hw1A (h ▸ ha2)
      have hw1b : w1 ≠ b := fun h => hw1B (h ▸ hb_Bpair)
      have hw2a1 : w2 ≠ a1 := fun h => hw2A (h.symm ▸ ha1)
      have hw2b : w2 ≠ b := fun h => hw2B (h ▸ hb_Bpair)
      refine hno8 (exists_cycle_eight_of_nodup hy1w1 ha1w1.symm (mem_A.mp ha1).1.symm
        (mem_A.mp ha2).1 ha2w2 hy2w2.symm (chB_props hb_Bpair hy2).1.symm
        (chB_props hb_Bpair hy1).1 ?_)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
      refine ⟨⟨hy1w1.ne, ha1y1.symm, hy1u, hy1a2, hy1w2, hy12, hy1b⟩,
        ⟨hw1a1, hw1u, hw1a2, hw12, hy2w1.symm, hw1b⟩,
        ⟨(mem_A.mp ha1).1.ne.symm, ha12, hw2a1.symm, hy2a1.symm, ha1b⟩,
        ⟨(mem_A.mp ha2).1.ne, hw2u.symm, hy2u.symm, (mem_B.mp hb_Bpair).2.symm⟩,
        ⟨ha2w2.ne, ha2y2, ha2b⟩,
        ⟨hy2w2.ne.symm, hw2b⟩, hy2b⟩
    · have hone : (ChB b).card = 1 := by
        have hpos := hChB_pos hb_Bpair
        omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hChB_pos hb_Bpair)
      have hy_only : ∀ y' ∈ ChB b, y' = y := by
        intro y' hy'
        by_contra hne
        have hcard := Finset.card_erase_add_one hy
        rw [Finset.erase_eq, hone] at hcard
        have hy_out : y' ∈ ChB b \ {y} :=
          Finset.mem_sdiff.mpr ⟨hy', by simpa using hne⟩
        have hempty : ChB b \ {y} = ∅ := Finset.card_eq_zero.mp (by omega)
        rw [hempty] at hy_out
        simp at hy_out
      have hNb : ∀ {z}, G.Adj b z → z = v ∨ z = bstar ∨ z = y := by
        intro z hz
        by_cases hzv : z = v
        · exact Or.inl hzv
        · by_cases hzB : z ∈ B
          · have hpar_le : (G.neighborFinset b ∩ B).card ≤ 1 := by
              refine Finset.card_le_one.mpr ?_
              intro c1 hc1 c2 hc2
              simp only [Finset.mem_inter, mem_neighborFinset] at hc1 hc2
              exact eq_of_common_neighbors hno4 (mem_B.mp hb_Bpair).1.ne
                (mem_B.mp hc1.2).1 hc1.1 (mem_B.mp hc2.2).1 hc2.1
            have hz_inter : z ∈ G.neighborFinset b ∩ B :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G b z).mpr hz, hzB⟩
            have hs_inter : bstar ∈ G.neighborFinset b ∩ B :=
              Finset.mem_inter.mpr ⟨(mem_neighborFinset G b bstar).mpr hbs.symm, hbstar_B⟩
            exact Or.inr (Or.inl ((Finset.card_le_one.mp hpar_le) z hz_inter bstar hs_inter))
          · have hzch : z ∈ ChB b := by
              refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b z).mpr hz, ?_⟩
              intro hin
              rcases Finset.mem_insert.mp hin with rfl | hzB'
              · exact hzv rfl
              · exact hzB hzB'
            exact Or.inr (Or.inr (hy_only z hzch))
      by_cases hpartner : ∃ a ∈ A, (G.neighborFinset a ∩ A).Nonempty
      · obtain ⟨a1, ha1_and⟩ := hpartner
        obtain ⟨ha1, hneA⟩ := ha1_and
        obtain ⟨ap, hap⟩ := hneA
        have hapA : ap ∈ A := (Finset.mem_inter.mp hap).2
        have ha1ap : G.Adj a1 ap :=
          (mem_neighborFinset G a1 ap).mp (Finset.mem_inter.mp hap).1
        obtain ⟨w1, hy1w1, ha1w1, hw1u, hw1v, hw1A, hw1B⟩ := common hy ha1
        have hyP := chB_props hb_Bpair hy
        have ha1u : a1 ≠ u := (mem_A.mp ha1).1.ne.symm
        have ha1v : a1 ≠ v := (mem_A.mp ha1).2
        have ha1s : a1 ≠ bstar := fun h => AB_disj ha1 (h ▸ hbstar_B)
        have ha1b : a1 ≠ b := fun h => AB_disj ha1 (h ▸ hb_Bpair)
        have ha1y : a1 ≠ y := fun h => hyP.2.2.2.1 (h ▸ ha1)
        have ha1w : a1 ≠ w1 := fun h => hw1A (h ▸ ha1)
        have hapu : ap ≠ u := (mem_A.mp hapA).1.ne.symm
        have hapv : ap ≠ v := (mem_A.mp hapA).2
        have haps : ap ≠ bstar := fun h => AB_disj hapA (h ▸ hbstar_B)
        have hapb : ap ≠ b := fun h => AB_disj hapA (h ▸ hb_Bpair)
        have hapy : ap ≠ y := fun h => hyP.2.2.2.1 (h.symm ▸ hapA)
        have hapw : ap ≠ w1 := fun h => hw1A (h ▸ hapA)
        have hus : u ≠ bstar := (mem_B.mp hbstar_B).2.symm
        have hub : u ≠ b := (mem_B.mp hb_Bpair).2.symm
        have huy : u ≠ y := hyP.2.1.symm
        have huw : u ≠ w1 := hw1u.symm
        have hvs : v ≠ bstar := (mem_B.mp hbstar_B).1.ne
        have hvb : v ≠ b := (mem_B.mp hb_Bpair).1.ne
        have hvy : v ≠ y := hyP.2.2.1.symm
        have hvw : v ≠ w1 := hw1v.symm
        have hsy : bstar ≠ y := fun h => hyP.2.2.2.2.1 (h ▸ hbstar_B)
        have hsw : bstar ≠ w1 := fun h => hw1B (h ▸ hbstar_B)
        have hbw : b ≠ w1 := fun h => hw1B (h ▸ hb_Bpair)
        refine hno8 (exists_cycle_eight_of_nodup ha1ap (mem_A.mp hapA).1.symm huv
          (mem_B.mp hbstar_B).1 hbs hyP.1 hy1w1 ha1w1.symm ?_)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
        exact ⟨⟨ha1ap.ne, ha1u, ha1v, ha1s, ha1b, ha1y, ha1w⟩,
          ⟨hapu, hapv, haps, hapb, hapy, hapw⟩,
          ⟨huv.ne, hus, hub, huy, huw⟩,
          ⟨hvs, hvb, hvy, hvw⟩,
          ⟨hbs.ne, hsy, hsw⟩,
          ⟨hyP.1.ne, hbw⟩, hy1w1.ne⟩
      ·
        obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_of_two_le_card hA_card
        obtain ⟨w1, hy1w1, ha1w1, hw1u, hw1v, hw1A, hw1B⟩ := common hy ha1
        obtain ⟨w2, hy2w2, ha2w2, hw2u, hw2v, hw2A, hw2B⟩ := common hy ha2
        have hw12 : w1 ≠ w2 := by
          intro h
          exact hno4 (exists_cycle_four_of_nodup (mem_A.mp ha1).1.symm (mem_A.mp ha2).1
            (h.symm ▸ ha2w2) ha1w1.symm ha12 hw1u.symm)
        have hx_pos : 0 < (ChA a1 \ {w1}).card := by
          have hempty : G.neighborFinset a1 ∩ A = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp (fun h => hpartner ⟨a1, ha1, h⟩)
          have hau : G.Adj u a1 := (mem_A.mp ha1).1
          have hsub : G.neighborFinset a1 ⊆ ChA a1 ∪ insert u (G.neighborFinset a1 ∩ A) := by
            intro z hz
            by_cases hzA : z ∈ insert u A
            · refine Finset.mem_union_right _ ?_
              rcases Finset.mem_insert.mp hzA with rfl | hzA'
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzA'⟩)
            · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzA⟩)
          have h3 : 3 ≤ (G.neighborFinset a1).card := by
            simpa [SimpleGraph.card_neighborFinset_eq_degree] using
              hdegA a1 hau (mem_A.mp ha1).2
          have h0 : (G.neighborFinset a1 ∩ A).card = 0 := by simp [hempty]
          have hc1 := Finset.card_le_card hsub
          have hc2 := Finset.card_union_le (ChA a1) (insert u (G.neighborFinset a1 ∩ A))
          have hc3 := Finset.card_insert_le u (G.neighborFinset a1 ∩ A)
          have h2 : 2 ≤ (ChA a1).card := by omega
          have h1 := le_card_sdiff_add_card (ChA a1) {w1}
          simp only [Finset.card_singleton] at h1
          omega
        obtain ⟨x, hxmem⟩ := Finset.card_pos.mp hx_pos
        have hx : x ∈ ChA a1 := (Finset.mem_sdiff.mp hxmem).1
        have hx_w1 : x ≠ w1 := fun h => (Finset.mem_sdiff.mp hxmem).2 (by simp [h])
        have hxP := chA_props ha1 hx
        have hyP := chB_props hb_Bpair hy
        have hxy : x ≠ y := fun h => y_not_A hy ha1 (h ▸ hxP.1)
        have hx_w2 : x ≠ w2 := by
          intro h
          exact hno4 (exists_cycle_four_of_nodup ha1w1 hy1w1.symm (h.symm ▸ hy2w2) hxP.1.symm
            (fun h' => hyP.2.2.2.1 (h' ▸ ha1)) hx_w1.symm)
        have ha1u : a1 ≠ u := (mem_A.mp ha1).1.ne.symm
        have ha1v : a1 ≠ v := (mem_A.mp ha1).2
        have ha1s : a1 ≠ bstar := fun h => AB_disj ha1 (h ▸ hbstar_B)
        have ha1b : a1 ≠ b := fun h => AB_disj ha1 (h ▸ hb_Bpair)
        have ha1y : a1 ≠ y := fun h => hyP.2.2.2.1 (h ▸ ha1)
        have ha1nw1 : a1 ≠ w1 := fun h => hw1A (h ▸ ha1)
        have ha1w2 : a1 ≠ w2 := fun h => hw2A (h ▸ ha1)
        have ha1x : a1 ≠ x := hxP.1.ne
        have hus : u ≠ bstar := (mem_B.mp hbstar_B).2.symm
        have hub : u ≠ b := (mem_B.mp hb_Bpair).2.symm
        have huy : u ≠ y := hyP.2.1.symm
        have hux : u ≠ x := hxP.2.1.symm
        have huw1 : u ≠ w1 := hw1u.symm
        have huw2 : u ≠ w2 := hw2u.symm
        have hua2 : u ≠ a2 := (mem_A.mp ha2).1.ne
        have hvs : v ≠ bstar := (mem_B.mp hbstar_B).1.ne
        have hvb : v ≠ b := (mem_B.mp hb_Bpair).1.ne
        have hvy : v ≠ y := hyP.2.2.1.symm
        have hvx : v ≠ x := hxP.2.2.1.symm
        have hvw1 : v ≠ w1 := hw1v.symm
        have hsb : bstar ≠ b := hbs.ne
        have hsy : bstar ≠ y := fun h => hyP.2.2.2.2.1 (h ▸ hbstar_B)
        have hsx : bstar ≠ x := fun h => hxP.2.2.2.2.1 (h ▸ hbstar_B)
        have hsw1 : bstar ≠ w1 := fun h => hw1B (h ▸ hbstar_B)
        have hsw2 : bstar ≠ w2 := fun h => hw2B (h ▸ hbstar_B)
        have hsa2 : bstar ≠ a2 := fun h => AB_disj ha2 (h ▸ hbstar_B)
        have hby : b ≠ y := hyP.1.ne
        have hbx : b ≠ x := fun h => hxP.2.2.2.2.1 (h ▸ hb_Bpair)
        have hbw1 : b ≠ w1 := fun h => hw1B (h ▸ hb_Bpair)
        have hbw2 : b ≠ w2 := fun h => hw2B (h ▸ hb_Bpair)
        have hba2 : b ≠ a2 := fun h => AB_disj ha2 (h ▸ hb_Bpair)
        have hyw1 : y ≠ w1 := hy1w1.ne
        have hyw2 : y ≠ w2 := hy2w2.ne
        have hya2 : y ≠ a2 := fun h => hyP.2.2.2.1 (h ▸ ha2)
        have hyx : y ≠ x := hxy.symm
        have hx_a2 : x ≠ a2 := fun h => hxP.2.2.2.1 (h ▸ ha2)
        have hw2a2 : w2 ≠ a2 := ha2w2.ne.symm
        have c4_xv : G.Adj x v → False := by
          intro hxv
          exact hno4 (exists_cycle_four_of_nodup (mem_A.mp ha1).1 hxP.1 hxv huv.symm
            hux ha1v)
        have c4_xy : G.Adj x y → False := by
          intro hxy'
          exact hno4 (exists_cycle_four_of_nodup hxP.1 hxy' hy1w1 ha1w1.symm ha1y hx_w1)
        have c8_xw1 : G.Adj x w1 → False := by
          intro hxw
          refine hno8 (exists_cycle_eight_of_nodup (mem_A.mp ha1).1 hxP.1 hxw hy1w1.symm
            hyP.1.symm hbs.symm (mem_B.mp hbstar_B).1.symm huv.symm ?_)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨ha1u.symm, hux, huw1, huy, hub, hus, huv.ne⟩,
            ⟨ha1x, ha1nw1, ha1y, ha1b, ha1s, ha1v⟩,
            ⟨hxw.ne, hxy, hbx.symm, hsx.symm, hvx.symm⟩,
            ⟨hyw1.symm, hbw1.symm, hsw1.symm, hvw1.symm⟩,
            ⟨hby.symm, hsy.symm, hvy.symm⟩,
            ⟨hsb.symm, hvb.symm⟩, hvs.symm⟩
        have c8_xs : G.Adj x bstar → False := by
          intro hxs
          refine hno8 (exists_cycle_eight_of_nodup (mem_A.mp ha1).1 hxP.1 hxs hbs hyP.1 hy2w2
            ha2w2.symm (mem_A.mp ha2).1.symm ?_)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨ha1u.symm, hux, hus, hub, huy, huw2, hua2⟩,
            ⟨ha1x, ha1s, ha1b, ha1y, ha1w2, ha12⟩,
            ⟨hxs.ne, hbx.symm, hxy, hx_w2, hx_a2⟩,
            ⟨hsb, hsy, hsw2, hsa2⟩,
            ⟨hby, hbw2, hba2⟩,
            ⟨hyw2, hya2⟩, hw2a2⟩
        have hxb : x ≠ b := hbx.symm
        rcases exists_short_path hxb (hdiam x b) with hdir | ⟨p, hxp, hpb⟩ |
          ⟨p, q, hxp, hpq, hqb, hpx, hpb_ne, hqx, hqb_ne, hpqne⟩
        · have hxB : x ∈ ChB b := by
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b x).mpr hdir.symm, ?_⟩
            intro hin
            rcases Finset.mem_insert.mp hin with rfl | hxB'
            · exact hvx rfl
            · exact hxP.2.2.2.2.1 hxB'
          exact hb_ne (hbstar_all a1 ha1 b hb_Bpair x hx hxB)
        · rcases hNb hpb.symm with hpv | hps | hpy
          · exact c4_xv (hpv ▸ hxp)
          · exact c8_xs (hps ▸ hxp)
          · exact c4_xy (hpy ▸ hxp)
        · rcases hNb hqb.symm with hqv | hqs | hqy
          · by_cases hps : p = bstar
            · exact c8_xs (hps ▸ hxp)
            · by_cases hpw1 : p = w1
              · exact c8_xw1 (hpw1 ▸ hxp)
              · refine hno8 (exists_cycle_eight_of_nodup hxP.1 hxp (hqv ▸ hpq)
                  (mem_B.mp hbstar_B).1 hbs hyP.1 hy1w1 ha1w1.symm ?_)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                exact ⟨⟨ha1x, (fun h => hnotri a1 ⟨(mem_A.mp ha1).1,
                      (h.symm ▸ (hqv ▸ hpq)).symm⟩), ha1v, ha1s, ha1b, ha1y, ha1nw1⟩,
                  ⟨hxp.ne, hvx.symm, hsx.symm, hbx.symm, hxy, hx_w1⟩,
                  ⟨hqv ▸ hpqne, hps, hpb_ne,
                    (fun h => hyP.2.2.2.2.2.2 ((h.symm ▸ (hqv ▸ hpq)).symm)), hpw1⟩,
                  ⟨hvs, hvb, hvy, hvw1⟩,
                  ⟨hsb, hsy, hsw1⟩,
                  ⟨hby, hbw1⟩, hyw1⟩
          · by_cases hpv : p = v
            · exact c4_xv (hpv ▸ hxp)
            · by_cases hpw1 : p = w1
              · exact c8_xw1 (hpw1 ▸ hxp)
              · refine hno8 (exists_cycle_eight_of_nodup ha1w1 hy1w1.symm hyP.1.symm
                  (mem_B.mp hb_Bpair).1.symm (mem_B.mp hbstar_B).1 (hqs ▸ hpq).symm
                  hxp.symm hxP.1.symm ?_)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                exact ⟨⟨ha1nw1, ha1y, ha1b, ha1v, ha1s,
                    (fun h => no_edge_AB ha1 hbstar_B (h.symm ▸ (hqs ▸ hpq))), ha1x⟩,
                  ⟨hyw1.symm, hbw1.symm, hvw1.symm, hsw1.symm, (fun h => hpw1 h.symm), hx_w1.symm⟩,
                  ⟨hby.symm, hvy.symm, hsy.symm,
                    (fun h => y_not_s hy ((h.symm ▸ (hqs ▸ hpq)).symm)), hyx⟩,
                  ⟨hvb.symm, hsb.symm, hpb_ne.symm, hbx⟩,
                  ⟨hvs, (fun h => hpv h.symm), hvx⟩,
                  ⟨(hqs ▸ hpqne).symm, hsx⟩, hxp.ne.symm⟩
          · refine hno8 (exists_cycle_eight_of_nodup (mem_A.mp ha1).1.symm huv
              (mem_B.mp hbstar_B).1 hbs hyP.1 (hqy ▸ hpq).symm hxp.symm hxP.1.symm ?_)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
            exact ⟨⟨ha1u, ha1v, ha1s, ha1b, ha1y,
                (fun h => y_not_A hy ha1 (h.symm ▸ (hqy ▸ hpq))), ha1x⟩,
              ⟨huv.ne, hus, hub, huy,
                (fun h => hyP.2.2.2.2.2.1 (h.symm ▸ (hqy ▸ hpq))), hux⟩,
              ⟨hvs, hvb, hvy, (fun h => hyP.2.2.2.2.2.2 (h.symm ▸ (hqy ▸ hpq))), hvx⟩,
              ⟨hsb, hsy, (fun h => y_not_s hy (h.symm ▸ (hqy ▸ hpq))), hsx⟩,
              ⟨hby, hpb_ne.symm, hbx⟩,
              ⟨(hqy ▸ hpqne).symm, hyx⟩, hxp.ne.symm⟩

  have hdegApar : ∀ x : V, G.Adj u x → x ≠ v →
      (∃ y : V, G.Adj u y ∧ y ≠ v ∧ y ≠ x ∧ G.Adj x y) → 4 ≤ G.degree x := by
    intro a0 ha0 hne0 hpartner
    by_contra hlt
    have hdeg3 : G.degree a0 = 3 := by
      have h3 : 3 ≤ G.degree a0 := hdegA a0 ha0 hne0
      omega
    obtain ⟨ap, hapu, hapv, hapa, haap⟩ := hpartner
    have ha0A : a0 ∈ A := mem_A.mpr ⟨ha0, hne0⟩
    have hapA : ap ∈ A := mem_A.mpr ⟨hapu, hapv⟩
    have ha0u : G.Adj a0 u := ha0.symm
    have hap_ne_u : ap ≠ u := hapu.ne.symm
    have ha0_ne_u : a0 ≠ u := ha0u.ne
    have hpar_le : (G.neighborFinset a0 ∩ A).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro c1 hc1 c2 hc2
      simp only [Finset.mem_inter, mem_neighborFinset] at hc1 hc2
      exact eq_of_common_neighbors hno4 ha0.ne (mem_A.mp hc1.2).1 hc1.1
        (mem_A.mp hc2.2).1 hc2.1
    have hap_inter : ap ∈ G.neighborFinset a0 ∩ A :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G a0 ap).mpr haap, hapA⟩
    have hN3 : (G.neighborFinset a0).card = 3 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg3
    have hch_ge : 1 ≤ (ChA a0).card := by
      have hsub : G.neighborFinset a0 ⊆ ChA a0 ∪ insert u (G.neighborFinset a0 ∩ A) := by
        intro z hz
        by_cases hzA : z ∈ insert u A
        · refine Finset.mem_union_right _ ?_
          rcases Finset.mem_insert.mp hzA with rfl | hzA'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzA'⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzA⟩)
      have hcap : (G.neighborFinset a0 ∩ A).card = 1 := by
        have hpos : 0 < (G.neighborFinset a0 ∩ A).card := Finset.card_pos.mpr ⟨ap, hap_inter⟩
        omega
      have hu_out : u ∉ G.neighborFinset a0 ∩ A := fun h => u_not_A (Finset.mem_inter.mp h).2
      have hins : (insert u (G.neighborFinset a0 ∩ A)).card = 2 := by
        rw [Finset.card_insert_of_notMem hu_out, hcap]
      have hc1 := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (ChA a0) (insert u (G.neighborFinset a0 ∩ A))
      omega
    have hch_le : (ChA a0).card ≤ 1 := by
      have hu_mem : u ∈ G.neighborFinset a0 := (mem_neighborFinset G a0 u).mpr ha0u
      have hap_mem : ap ∈ G.neighborFinset a0 := (mem_neighborFinset G a0 ap).mpr haap
      have hu_ch : u ∉ ChA a0 := fun h => (chA_props ha0A h).2.1 rfl
      have hap_ch : ap ∉ ChA a0 := fun h => (chA_props ha0A h).2.2.2.1 hapA
      have hux : u ≠ ap := hap_ne_u.symm
      have hsub : insert u (insert ap (ChA a0)) ⊆ G.neighborFinset a0 := by
        intro z hz
        simp only [Finset.mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · exact hu_mem
        · exact hap_mem
        · exact (Finset.mem_sdiff.mp hz).1
      have hu_ins : u ∉ insert ap (ChA a0) := by
        intro h
        rcases Finset.mem_insert.mp h with rfl | hch
        · exact hux rfl
        · exact hu_ch hch
      have hcard : (insert u (insert ap (ChA a0))).card = (ChA a0).card + 2 := by
        rw [Finset.card_insert_of_notMem hu_ins, Finset.card_insert_of_notMem hap_ch]
      have := Finset.card_le_card hsub
      omega
    have hch_one : (ChA a0).card = 1 := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < (ChA a0).card)
    have hx_only : ∀ x' ∈ ChA a0, x' = x := by
      intro x' hx'
      by_contra hne
      have hcard := Finset.card_erase_add_one hx
      rw [Finset.erase_eq, hch_one] at hcard
      have hx_out : x' ∈ ChA a0 \ {x} :=
        Finset.mem_sdiff.mpr ⟨hx', by simpa using hne⟩
      have hempty : ChA a0 \ {x} = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hempty] at hx_out
      simp at hx_out
    have hxP := chA_props ha0A hx
    have hxa : G.Adj x a0 := hxP.1.symm
    have hNsub : ({u, ap, x} : Finset V) ⊆ G.neighborFinset a0 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hzu | hzap | hzx
      · rw [hzu]; exact (mem_neighborFinset G a0 u).mpr ha0u
      · rw [hzap]; exact (mem_neighborFinset G a0 ap).mpr haap
      · rw [hzx]; exact (mem_neighborFinset G a0 x).mpr hxP.1
    have hNcard3 : ({u, ap, x} : Finset V).card = 3 := by
      have hu_out : u ∉ ({ap, x} : Finset V) := by
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hap_ne_u.symm h
        · exact hxP.2.1.symm h
      have hap_out : ap ∉ ({x} : Finset V) := by
        intro h
        exact hxP.2.2.2.1 (Finset.mem_singleton.mp h ▸ hapA)
      rw [Finset.card_insert_of_notMem hu_out, Finset.card_insert_of_notMem hap_out,
        Finset.card_singleton]
    have hNeq : ({u, ap, x} : Finset V) = G.neighborFinset a0 :=
      Finset.eq_of_subset_of_card_le hNsub (by simp [hN3, hNcard3])
    have not_adj_a0 : ∀ {z}, z ≠ u → z ≠ ap → z ≠ x → ¬ G.Adj a0 z := by
      intro z hzu hzap hzx hz
      have hzmem : z ∈ ({u, ap, x} : Finset V) := by
        rw [hNeq]
        exact (mem_neighborFinset G a0 z).mpr hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with rfl | rfl | rfl
      · exact hzu rfl
      · exact hzap rfl
      · exact hzx rfl
    have hpar_ap : (G.neighborFinset ap ∩ A).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro c1 hc1 c2 hc2
      simp only [Finset.mem_inter, mem_neighborFinset] at hc1 hc2
      exact eq_of_common_neighbors hno4 hapu.ne (mem_A.mp hc1.2).1 hc1.1
        (mem_A.mp hc2.2).1 hc2.1
    have ha0_inter : a0 ∈ G.neighborFinset ap ∩ A :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G ap a0).mpr haap.symm, ha0A⟩
    have ht_pos : 0 < (G.neighborFinset ap \ {u, a0}).card := by
      have h1 := le_card_sdiff_add_card (G.neighborFinset ap) ({u, a0} : Finset V)
      have hpair : ({u, a0} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (by simp [ha0_ne_u.symm]), Finset.card_singleton]
      have h3 : 3 ≤ (G.neighborFinset ap).card := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdegA ap hapu hapv
      omega
    obtain ⟨t, ht_sdiff⟩ := Finset.card_pos.mp ht_pos
    have htap : G.Adj ap t :=
      (mem_neighborFinset G ap t).mp (Finset.mem_sdiff.mp ht_sdiff).1
    have ht_ne_pair : t ≠ u ∧ t ≠ a0 := by simpa using (Finset.mem_sdiff.mp ht_sdiff).2
    have htA : t ∉ A := by
      intro htA
      have ht_inter : t ∈ G.neighborFinset ap ∩ A :=
        Finset.mem_inter.mpr ⟨(mem_neighborFinset G ap t).mpr htap, htA⟩
      exact ht_ne_pair.2
        ((Finset.card_le_one.mp hpar_ap) t ht_inter a0 ha0_inter)
    have ht : t ∈ ChA ap := by
      refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G ap t).mpr htap, ?_⟩
      intro hin
      rcases Finset.mem_insert.mp hin with rfl | htA'
      · exact ht_ne_pair.1 rfl
      · exact htA htA'
    have htP := chA_props hapA ht
    have hxt : x ≠ t := fun h =>
      hapa (chA_unique hapA ha0A (h ▸ ht) hxP.1)
    have hxt_adj : ¬ G.Adj x t := by
      intro hxta
      exact hno4 (exists_cycle_four_of_nodup hxa haap htap hxta.symm
        (fun h => hxP.2.2.2.1 (h ▸ hapA)) ht_ne_pair.2.symm)
    obtain ⟨b, hbmem⟩ := Finset.card_pos.mp hb_rem_pos
    have hbB : b ∈ B := (Finset.mem_sdiff.mp hbmem).1
    have hb_out : b ∉ insert bstar (G.neighborFinset bstar ∩ B) :=
      (Finset.mem_sdiff.mp hbmem).2
    have hb_ne_s : b ≠ bstar := fun h => hb_out (h ▸ Finset.mem_insert_self _ _)
    have hbbs : ¬ G.Adj bstar b := by
      intro h
      exact hb_out (Finset.mem_insert_of_mem
        (Finset.mem_inter.mpr ⟨(mem_neighborFinset G bstar b).mpr h, hbB⟩))
    have hvb : G.Adj v b := (mem_B.mp hbB).1
    have hvbs : G.Adj v bstar := (mem_B.mp hbstar_B).1
    have hx_not_b : ¬ G.Adj x b := by
      intro hxb
      have hxB : x ∈ ChB b := by
        refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b x).mpr hxb.symm, ?_⟩
        intro hin
        rcases Finset.mem_insert.mp hin with rfl | hxB'
        · exact hxP.2.2.1 rfl
        · exact hxP.2.2.2.2.1 hxB'
      exact hb_ne_s (hbstar_all a0 ha0A b hbB x hx hxB)
    have ht_not_b : ¬ G.Adj t b := by
      intro htb
      have htB : t ∈ ChB b := by
        refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b t).mpr htb.symm, ?_⟩
        intro hin
        rcases Finset.mem_insert.mp hin with rfl | htB'
        · exact htP.2.2.1 rfl
        · exact htP.2.2.2.2.1 htB'
      exact hb_ne_s (hbstar_all ap hapA b hbB t ht htB)
    have hbt : b ≠ t := fun h => htP.2.2.2.2.1 (h ▸ hbB)
    have hbx : b ≠ x := fun h => hxP.2.2.2.2.1 (h ▸ hbB)
    have hba0 : b ≠ a0 := fun h => AB_disj ha0A (h ▸ hbB)
    have hbap : b ≠ ap := fun h => AB_disj hapA (h ▸ hbB)
    have hbu : b ≠ u := (mem_B.mp hbB).2
    have hbv : b ≠ v := hvb.ne.symm
    have hs_a0 : bstar ≠ a0 := fun h => AB_disj ha0A (h ▸ hbstar_B)
    have hs_ap : bstar ≠ ap := fun h => AB_disj hapA (h ▸ hbstar_B)
    have hs_u : bstar ≠ u := (mem_B.mp hbstar_B).2
    have hs_v : bstar ≠ v := hvbs.ne.symm
    have hs_x : bstar ≠ x := fun h => hxP.2.2.2.2.1 (h ▸ hbstar_B)
    have hs_t : bstar ≠ t := fun h => htP.2.2.2.2.1 (h ▸ hbstar_B)
    have hv_a0 : v ≠ a0 := (mem_A.mp ha0A).2.symm
    have hv_ap : v ≠ ap := hapv.symm
    have hv_x : v ≠ x := hxP.2.2.1.symm
    have hv_t : v ≠ t := htP.2.2.1.symm
    have ha0_ap : a0 ≠ ap := haap.ne
    have ha0_t : a0 ≠ t := ht_ne_pair.2.symm
    have ha0_x : a0 ≠ x := hxP.1.ne
    have hap_t : ap ≠ t := htap.ne
    have hap_x : ap ≠ x := fun h => hxP.2.2.2.1 (h ▸ hapA)
    by_cases hxb : G.Adj x bstar
    · have htb_ne : t ≠ b := hbt.symm
      rcases exists_short_path htb_ne (hdiam t b) with hdir | ⟨r, htr, hrb⟩ |
        ⟨r, q, htr, hrq, hqb, hrt, hrb_ne, hqt, hqb_ne, hrqne⟩
      · exact ht_not_b hdir
      · have hr_v : r ≠ v := fun h => htP.2.2.2.2.2.2 (h ▸ htr.symm)
        have hr_s : r ≠ bstar := fun h => hbbs (h ▸ hrb)
        have hr_x : r ≠ x := fun h => hx_not_b (h ▸ hrb)
        have hr_a0 : r ≠ a0 := fun h => no_edge_AB ha0A hbB (h ▸ hrb)
        have hr_ap : r ≠ ap := fun h => no_edge_AB hapA hbB (h ▸ hrb)
        have hr_u : r ≠ u := fun h => htP.2.2.2.2.2.1 (h ▸ htr.symm)
        refine hno8 (exists_cycle_eight_of_nodup hrb hvb.symm hvbs hxb.symm hxa haap htap htr ?_)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
        exact ⟨⟨hrb.ne, hr_v, hr_s, hr_x, hr_a0, hr_ap, htr.ne.symm⟩,
          ⟨hbv, hb_ne_s, hbx, hba0, hbap, hbt⟩,
          ⟨hvbs.ne, hv_x, hv_a0, hv_ap, hv_t⟩,
          ⟨hs_x, hs_a0, hs_ap, hs_t⟩,
          ⟨hxa.ne, hap_x.symm, hxt⟩,
          ⟨ha0_ap, ha0_t⟩, hap_t⟩
      · by_cases hr_ap : r = ap
        · have hq_v : q ≠ v := fun h =>
            AB_disj hapA (mem_B.mpr ⟨(h ▸ (hr_ap ▸ hrq)).symm, hap_ne_u⟩)
          have hq_s : q ≠ bstar := fun h =>
            no_edge_AB hapA hbstar_B (h ▸ (hr_ap ▸ hrq))
          have hq_x : q ≠ x := fun h => hx_not_b (h ▸ hqb)
          have hq_a0 : q ≠ a0 := fun h => no_edge_AB ha0A hbB (h ▸ hqb)
          have hq_u : q ≠ u := fun h =>
            AB_disj (mem_A.mpr ⟨h ▸ hqb, hbv⟩) hbB
          have hq_ap : q ≠ ap := fun h => hrqne (hr_ap.trans h.symm)
          refine hno8 (exists_cycle_eight_of_nodup hqb hvb.symm hvbs hxb.symm hxa ha0u hapu
            (hr_ap ▸ hrq) ?_)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨hqb.ne, hq_v, hq_s, hq_x, hq_a0, hq_u, hq_ap⟩,
            ⟨hbv, hb_ne_s, hbx, hba0, hbu, hbap⟩,
            ⟨hvbs.ne, hv_x, hv_a0, huv.ne.symm, hv_ap⟩,
            ⟨hs_x, hs_a0, hs_u, hs_ap⟩,
            ⟨hxa.ne, hxP.2.1, hap_x.symm⟩,
            ⟨ha0_ne_u, ha0_ap⟩, hapu.ne⟩
        · by_cases hr_s : r = bstar
          · by_cases hq_v : q = v
            · have htbs : G.Adj t bstar := hr_s ▸ htr
              obtain ⟨w, hw⟩ := Finset.card_pos.mp (hChB_pos hbB)
              have hwP := chB_props hbB hw
              have hw_x : w ≠ x := fun h =>
                hb_ne_s (hbstar_all a0 ha0A b hbB x hx (h ▸ hw))
              have hw_t : w ≠ t := fun h =>
                hb_ne_s (hbstar_all ap hapA b hbB t ht (h ▸ hw))
              have hw_not_bs : ¬ G.Adj w bstar := by
                intro hws
                exact hno4 (exists_cycle_four_of_nodup hwP.1.symm hvb.symm hvbs hws.symm
                  hwP.2.2.1 hb_ne_s)
              have w_not_A : ∀ {z}, z ∈ A → ¬ G.Adj z w := by
                intro z hz hzw
                have hwch : w ∈ ChA z := by
                  refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G z w).mpr hzw, ?_⟩
                  intro hin
                  rcases Finset.mem_insert.mp hin with rfl | hwA
                  · exact hwP.2.1 rfl
                  · exact hwP.2.2.2.1 hwA
                exact hb_ne_s (hbstar_all z hz b hbB w hwch hw)
              rcases exists_short_path hw_x (hdiam w x) with hdir | ⟨m, hwm, hmx⟩ |
                ⟨m, n, hwm, hmn, hnx, hm_w, hm_x, hn_w, hn_x, hmn_ne⟩
              · refine hno8 (exists_cycle_eight_of_nodup hxP.1 hdir.symm hwP.1.symm hvb.symm
                  hvbs htbs.symm htap.symm haap.symm ?_)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                exact ⟨⟨ha0_x, (fun h => hwP.2.2.2.1 (h ▸ ha0A)), hba0.symm, (mem_A.mp ha0A).2,
                    hs_a0.symm, ha0_t, ha0_ap⟩,
                  ⟨hw_x.symm, hbx.symm, hxP.2.2.1, hs_x.symm, hxt, hap_x.symm⟩,
                  ⟨hwP.1.ne.symm, hwP.2.2.1, (fun h => hwP.2.2.2.2.1 (h ▸ hbstar_B)), hw_t,
                    (fun h => hwP.2.2.2.1 (h ▸ hapA))⟩,
                  ⟨hbv, hb_ne_s, hbt, hbap⟩,
                  ⟨hvbs.ne, hv_t, hv_ap⟩,
                  ⟨hs_t, hs_ap⟩, hap_t.symm⟩
              · have hm_b : m ≠ b := fun h => hx_not_b (h ▸ hmx).symm
                have hm_v : m ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hmx)
                have hm_u : m ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hmx)
                have hm_ap : m ≠ ap := fun h =>
                  hapa (chA_unique ha0A hapA hx (h ▸ hmx)).symm
                have hm_a0 : m ≠ a0 := fun h => w_not_A ha0A (h ▸ hwm.symm)
                have hm_t : m ≠ t := fun h => hxt_adj (h ▸ hmx).symm
                refine hno8 (exists_cycle_eight_of_nodup hwm.symm hwP.1.symm hvb.symm huv.symm
                  hapu haap.symm hxP.1 hmx.symm ?_)
                simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                  List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                exact ⟨⟨hwm.ne.symm, hm_b, hm_v, hm_u, hm_ap, hm_a0, hmx.ne⟩,
                  ⟨hwP.1.ne.symm, hwP.2.2.1, hwP.2.1, (fun h => hwP.2.2.2.1 (h ▸ hapA)),
                    (fun h => hwP.2.2.2.1 (h ▸ ha0A)), hw_x⟩,
                  ⟨hbv, hbu, hbap, hba0, hbx⟩,
                  ⟨huv.ne.symm, hv_ap, hv_a0, hv_x⟩,
                  ⟨hapu.ne, ha0_ne_u.symm, hxP.2.1.symm⟩,
                  ⟨ha0_ap.symm, hap_x⟩, ha0_x⟩
              · by_cases hm_b : m = b
                · have hn_bs : n ≠ bstar := fun h => hbbs ((h ▸ (hm_b ▸ hmn)).symm)
                  have hn_t : n ≠ t := fun h => hxt_adj (h ▸ hnx).symm
                  have hn_ap : n ≠ ap := fun h =>
                    hapa (chA_unique ha0A hapA hx (h ▸ hnx)).symm
                  have hn_u : n ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hnx)
                  have hn_v : n ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hnx)
                  have hn_b : n ≠ b := fun h => hmn_ne (hm_b.trans h.symm)
                  refine hno8 (exists_cycle_eight_of_nodup hnx hxb htbs.symm htap.symm
                    hapu.symm huv hvb (hm_b ▸ hmn) ?_)
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                  exact ⟨⟨hnx.ne, hn_bs, hn_t, hn_ap, hn_u, hn_v, hn_b⟩,
                    ⟨hs_x.symm, hxt, hap_x.symm, hxP.2.1, hxP.2.2.1, hbx.symm⟩,
                    ⟨hs_t, hs_ap, hs_u, hs_v, hb_ne_s.symm⟩,
                    ⟨hap_t.symm, ht_ne_pair.1, htP.2.2.1, htb_ne⟩,
                    ⟨hap_ne_u, hapv, hbap.symm⟩,
                    ⟨huv.ne, hbu.symm⟩, hbv.symm⟩
                · have hm_v : m ≠ v := fun h => hwP.2.2.2.2.2.2 (h ▸ hwm.symm)
                  have hm_u : m ≠ u := fun h => hwP.2.2.2.2.2.1 (h ▸ hwm.symm)
                  have hm_a0 : m ≠ a0 := fun h => w_not_A ha0A (h ▸ hwm.symm)
                  have hm_ap : m ≠ ap := fun h => w_not_A hapA (h ▸ hwm.symm)
                  have hn_b : n ≠ b := fun h => hx_not_b (h ▸ hnx).symm
                  have hn_v : n ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hnx)
                  have hn_u : n ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hnx)
                  have hn_a0 : n ≠ a0 := fun h =>
                    not_adj_a0 hm_u hm_ap hm_x (h ▸ hmn).symm
                  have hn_t : n ≠ t := fun h => hxt_adj (h ▸ hnx).symm
                  refine hno8 (exists_cycle_eight_of_nodup hwm.symm hwP.1.symm hvb.symm huv.symm
                    ha0 hxP.1 hnx.symm hmn.symm ?_)
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                  exact ⟨⟨hm_w, hm_b, hm_v, hm_u, hm_a0, hm_x, hmn_ne⟩,
                    ⟨hwP.1.ne.symm, hwP.2.2.1, hwP.2.1, (fun h => hwP.2.2.2.1 (h ▸ ha0A)),
                      hw_x, hn_w.symm⟩,
                    ⟨hbv, hbu, hba0, hbx, hn_b.symm⟩,
                    ⟨huv.ne.symm, hv_a0, hv_x, hn_v.symm⟩,
                    ⟨ha0.ne, hxP.2.1.symm, hn_u.symm⟩,
                    ⟨ha0_x, hn_a0.symm⟩, hn_x.symm⟩
            · exact hno4 (exists_cycle_four_of_nodup (hr_s ▸ hrq).symm hvbs.symm hvb hqb.symm
                hq_v hb_ne_s.symm)
          · have hq_v : q ≠ v := by
              intro hqv
              have hrv : G.Adj r v := hqv ▸ hrq
              by_cases hru : r = u
              · exact htP.2.2.2.2.2.1 (hru ▸ htr).symm
              · have hrB : r ∈ B := mem_B.mpr ⟨hrv.symm, hru⟩
                have htBr : t ∈ ChB r := by
                  refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G r t).mpr htr.symm, ?_⟩
                  intro hin
                  rcases Finset.mem_insert.mp hin with rfl | htB
                  · exact htP.2.2.1 rfl
                  · exact htP.2.2.2.2.1 htB
                exact hr_s (hbstar_all ap hapA r hrB t ht htBr)
            have hr_a0 : r ≠ a0 := fun h =>
              not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h ▸ htr).symm
            have hr_u : r ≠ u := fun h => htP.2.2.2.2.2.1 (h ▸ htr.symm)
            have hr_v : r ≠ v := fun h => htP.2.2.2.2.2.2 (h ▸ htr.symm)
            have hr_x : r ≠ x := fun h => hxt_adj (h ▸ htr).symm
            have hq_ap : q ≠ ap := fun h => no_edge_AB hapA hbB (h ▸ hqb)
            have hq_a0 : q ≠ a0 := fun h => no_edge_AB ha0A hbB (h ▸ hqb)
            have hq_u : q ≠ u := fun h =>
              AB_disj (mem_A.mpr ⟨h ▸ hqb, hbv⟩) hbB
            have hq_x : q ≠ x := fun h => hx_not_b (h ▸ hqb)
            have hq_s : q ≠ bstar := fun h => hbbs (h ▸ hqb)
            refine hno8 (exists_cycle_eight_of_nodup hrq.symm htr.symm htap.symm haap.symm
              ha0u huv hvb hqb.symm ?_)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
            exact ⟨⟨hrqne.symm, hqt, hq_ap, hq_a0, hq_u, hq_v, hqb_ne⟩,
              ⟨hrt, hr_ap, hr_a0, hr_u, hr_v, hrb_ne⟩,
              ⟨hap_t.symm, ht_ne_pair.2, ht_ne_pair.1, htP.2.2.1, htb_ne⟩,
              ⟨ha0_ap.symm, hap_ne_u, hapv, hbap.symm⟩,
              ⟨ha0_ne_u, (mem_A.mp ha0A).2, hba0.symm⟩,
              ⟨huv.ne, hbu.symm⟩, hvb.ne⟩
    · have hxb_ne : x ≠ b := hbx.symm
      rcases exists_short_path hxb_ne (hdiam x b) with hdir | ⟨w, hxw, hwb⟩ |
        ⟨p, q, hxp, hpq, hqb, hp_x, hp_b, hq_x, hq_b, hpq_ne⟩
      · exact hx_not_b hdir
      · have hw_ch : w ∈ ChB b := by
          refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b w).mpr hwb.symm, ?_⟩
          intro hin
          rcases Finset.mem_insert.mp hin with rfl | hwB
          · exact hxP.2.2.2.2.2.2 hxw.symm
          · have hxch : x ∈ ChB w := by
              refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G w x).mpr hxw.symm, ?_⟩
              intro hin'
              rcases Finset.mem_insert.mp hin' with rfl | hxB
              · exact hxP.2.2.1 rfl
              · exact hxP.2.2.2.2.1 hxB
            exact hxb ((hbstar_all a0 ha0A w hwB x hx hxch) ▸ hxw)
        have hwP := chB_props hbB hw_ch
        have hw_not_bs : ¬ G.Adj w bstar := by
          intro hws
          exact hno4 (exists_cycle_four_of_nodup hwb hvb.symm hvbs hws.symm hwP.2.2.1 hb_ne_s)
        have hw_t : w ≠ t := fun h =>
          hb_ne_s (hbstar_all ap hapA b hbB t ht (h ▸ hw_ch))
        have w_not_A : ∀ {z}, z ∈ A → ¬ G.Adj z w := by
          intro z hz hzw
          have hwch : w ∈ ChA z := by
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G z w).mpr hzw, ?_⟩
            intro hin
            rcases Finset.mem_insert.mp hin with rfl | hwA
            · exact hwP.2.1 rfl
            · exact hwP.2.2.2.1 hwA
          exact hb_ne_s (hbstar_all z hz b hbB w hwch hw_ch)
        have hxs_ne : x ≠ bstar := hs_x.symm
        rcases exists_short_path hxs_ne (hdiam x bstar) with hdir | ⟨p, hxp, hpb⟩ |
          ⟨p, q, hxp, hpq, hqb, hp_x, hp_s, hq_x, hq_s, hpq_ne⟩
        · exact hxb hdir
        · by_cases hp_w : p = w
          · exact hw_not_bs (hp_w ▸ hpb)
          · have hp_x : p ≠ x := hxp.ne.symm
            have hp_bs : p ≠ bstar := hpb.ne
            have hp_b : p ≠ b := fun h => hbbs (h ▸ hpb).symm
            have hp_v : p ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hxp).symm
            have hp_u : p ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hxp).symm
            have hp_a0 : p ≠ a0 := fun h => no_edge_AB ha0A hbstar_B (h ▸ hpb)
            have hp_ap : p ≠ ap := fun h => no_edge_AB hapA hbstar_B (h ▸ hpb)
            have htp : t ≠ p := fun h => hxt_adj (h ▸ hxp)
            rcases exists_short_path htp (hdiam t p) with hdir | ⟨s, hts, hsp⟩ |
              ⟨r, q, htr, hrq, hqp, hr_t, hr_p, hq_t, hq_p, hrq_ne⟩
            · refine hno8 (exists_cycle_eight_of_nodup hapu.symm huv hvb hwP.1 hxw.symm hxp
                hdir.symm htap.symm ?_)
              simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
              exact ⟨⟨hap_ne_u, hapv, hbap.symm, (fun h => hwP.2.2.2.1 (h ▸ hapA)), hap_x,
                  hp_ap.symm, hap_t⟩,
                ⟨huv.ne, hbu.symm, hwP.2.1.symm, hxP.2.1.symm, hp_u.symm, ht_ne_pair.1.symm⟩,
                ⟨hbv.symm, hwP.2.2.1.symm, hxP.2.2.1.symm, hp_v.symm, htP.2.2.1.symm⟩,
                ⟨hwP.1.ne, hbx, hp_b.symm, hbt⟩,
                ⟨hxw.ne.symm, (fun h => hp_w h.symm), hw_t⟩,
                ⟨hxp.ne, hxt⟩, htp.symm⟩
            · by_cases h_sap : s = ap
              · exact hno4 (exists_cycle_four_of_nodup haap (h_sap ▸ hsp) hxp.symm hxa
                  hp_a0.symm hap_x)
              · by_cases h_sbs : s = bstar
                · refine hno8 (exists_cycle_eight_of_nodup hxw hwb hvb.symm hvbs
                    (h_sbs ▸ hts).symm htap.symm haap.symm hxP.1 ?_)
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                  exact ⟨⟨hxw.ne, hbx.symm, hxP.2.2.1, hs_x.symm, hxt, hap_x.symm, ha0_x.symm⟩,
                    ⟨hwb.ne, hwP.2.2.1, (fun h => hwP.2.2.2.2.1 (h ▸ hbstar_B)), hw_t,
                      (fun h => hwP.2.2.2.1 (h ▸ hapA)), (fun h => hwP.2.2.2.1 (h ▸ ha0A))⟩,
                    ⟨hbv, hb_ne_s, hbt, hbap, hba0⟩,
                    ⟨hvbs.ne, hv_t, hv_ap, hv_a0⟩,
                    ⟨hs_t, hs_ap, hs_a0⟩,
                    ⟨hap_t.symm, ha0_t.symm⟩, ha0_ap.symm⟩
                · have hsv : s ≠ v := fun h => htP.2.2.2.2.2.2 (h ▸ hts).symm
                  have hsu : s ≠ u := fun h => htP.2.2.2.2.2.1 (h ▸ hts).symm
                  have hsa0 : s ≠ a0 := fun h =>
                    not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h ▸ hts).symm
                  refine hno8 (exists_cycle_eight_of_nodup hsp hpb hvbs.symm huv.symm ha0 haap
                    htap hts ?_)
                  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                    List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                  exact ⟨⟨hsp.ne, h_sbs, hsv, hsu, hsa0, h_sap, hts.ne.symm⟩,
                    ⟨hpb.ne, hp_v, hp_u, hp_a0, hp_ap, htp.symm⟩,
                    ⟨hvbs.ne.symm, hs_u, hs_a0, hs_ap, hs_t⟩,
                    ⟨huv.ne.symm, hv_a0, hv_ap, hv_t⟩,
                    ⟨ha0.ne, hapu.ne, ht_ne_pair.1.symm⟩,
                    ⟨ha0_ap, ha0_t⟩, hap_t⟩
            · have hr_u : r ≠ u := fun h => htP.2.2.2.2.2.1 (h ▸ htr).symm
              have hr_v : r ≠ v := fun h => htP.2.2.2.2.2.2 (h ▸ htr).symm
              have hr_a0 : r ≠ a0 := fun h =>
                not_adj_a0 ht_ne_pair.1 hap_t.symm hxt.symm (h ▸ htr).symm
              have hr_x : r ≠ x := fun h => hxt_adj (h ▸ htr).symm
              have hr_b : r ≠ b := fun h => ht_not_b (h ▸ htr)
              have hq_a0 : q ≠ a0 := fun h => not_adj_a0 hp_u hp_ap hp_x (h ▸ hqp)
              have hq_v : q ≠ v := by
                intro hqv
                have hpv : G.Adj v p := hqv ▸ hqp
                by_cases hpu : p = u
                · exact hxP.2.2.2.2.2.1 (hpu ▸ hxp).symm
                · have hpB : p ∈ B := mem_B.mpr ⟨hpv, hpu⟩
                  have hxch : x ∈ ChB p := by
                    refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p x).mpr hxp.symm, ?_⟩
                    intro hin
                    rcases Finset.mem_insert.mp hin with rfl | hxB
                    · exact hxP.2.2.1 rfl
                    · exact hxP.2.2.2.2.1 hxB
                  exact hp_bs (hbstar_all a0 ha0A p hpB x hx hxch)
              by_cases hq_b : q = b
              · exact hno4 (exists_cycle_four_of_nodup hvb.symm hvbs hpb.symm (hq_b ▸ hqp).symm
                  hb_ne_s hp_v.symm)
              · by_cases hq_ap : q = ap
                · exact hno4 (exists_cycle_four_of_nodup hxP.1 hxp (hq_ap ▸ hqp).symm haap.symm
                    hp_a0.symm hap_x.symm)
                · by_cases hr_ap : r = ap
                  · by_cases hq_u : q = u
                    · exact hno4 (exists_cycle_four_of_nodup hxP.1 hxp (hq_u ▸ hqp).symm ha0
                        hp_a0.symm hxP.2.1)
                    · have hq_w : q ≠ w := fun h => w_not_A hapA (h ▸ (hr_ap ▸ hrq))
                      have hq_x : q ≠ x := fun h =>
                        hapa (chA_unique ha0A hapA hx (h ▸ (hr_ap ▸ hrq))).symm
                      have hq_s : q ≠ bstar := fun h =>
                        no_edge_AB hapA hbstar_B (h ▸ (hr_ap ▸ hrq))
                      have hq_apr : q ≠ ap := fun h => hrq_ne (hr_ap.trans h.symm)
                      refine hno8 (exists_cycle_eight_of_nodup (hr_ap ▸ hrq).symm hapu.symm huv
                        hvb hwP.1 hxw.symm hxp hqp.symm ?_)
                      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                        not_or, List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                      exact ⟨⟨hq_apr, hq_u, hq_v, hq_b, hq_w, hq_x, hq_p⟩,
                        ⟨hap_ne_u, hapv, hbap.symm, (fun h => hwP.2.2.2.1 (h ▸ hapA)), hap_x,
                          hp_ap.symm⟩,
                        ⟨huv.ne, hbu.symm, hwP.2.1.symm, hxP.2.1.symm, hp_u.symm⟩,
                        ⟨hbv.symm, hwP.2.2.1.symm, hxP.2.2.1.symm, hp_v.symm⟩,
                        ⟨hwP.1.ne, hbx, hp_b.symm⟩,
                        ⟨hxw.ne.symm, (fun h => hp_w h.symm)⟩, hxp.ne⟩
                  · by_cases hr_w : r = w
                    · by_cases hq_x : q = x
                      · refine hno8 (exists_cycle_eight_of_nodup htap (hr_w ▸ htr)
                          (hq_x ▸ (hr_w ▸ hrq)) hxp hpb hvbs.symm huv.symm hapu ?_)
                        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                          not_or, List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                        exact ⟨⟨hap_t, (fun h => hwP.2.2.2.1 (h ▸ hapA)), hap_x, hp_ap.symm,
                            hs_ap.symm, hapv, hap_ne_u⟩,
                          ⟨hw_t.symm, hxt.symm, htp, hs_t.symm, hv_t.symm, ht_ne_pair.1⟩,
                          ⟨hxw.ne.symm, (fun h => hp_w h.symm),
                            (fun h => hwP.2.2.2.2.1 (h ▸ hbstar_B)),
                            hwP.2.2.1, hwP.2.1⟩,
                          ⟨hxp.ne, hs_x.symm, hxP.2.2.1, hxP.2.1⟩,
                          ⟨hp_bs, hp_v, hp_u⟩,
                          ⟨hvbs.ne.symm, hs_u⟩, huv.ne.symm⟩
                      · exact hno4 (exists_cycle_four_of_nodup hqp hxp.symm hxw (hr_w ▸ hrq)
                          hq_x hp_w)
                    · by_cases hq_u : q = u
                      · exact hno4 (exists_cycle_four_of_nodup htr.symm htap.symm hapu.symm
                          (hq_u ▸ hrq).symm hr_ap ht_ne_pair.1)
                      · by_cases hq_x : q = x
                        · refine hno8 (exists_cycle_eight_of_nodup (hq_x ▸ hrq) hxw hwb hvb.symm
                            huv.symm hapu htap htr ?_)
                          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                            not_or, List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                          exact ⟨⟨hr_x, hr_w, hr_b, hr_v, hr_u, hr_ap, hr_t⟩,
                            ⟨hxw.ne, hbx.symm, hxP.2.2.1, hxP.2.1, hap_x.symm, hxt⟩,
                            ⟨hwb.ne, hwP.2.2.1, hwP.2.1, (fun h => hwP.2.2.2.1 (h ▸ hapA)),
                              hw_t⟩,
                            ⟨hbv, hbu, hbap, hbt⟩,
                            ⟨huv.ne.symm, hv_ap, hv_t⟩,
                            ⟨hap_ne_u.symm, ht_ne_pair.1.symm⟩, hap_t⟩
                        · refine hno8 (exists_cycle_eight_of_nodup hrq.symm htr.symm htap.symm
                            hapu.symm ha0 hxP.1 hxp hqp.symm ?_)
                          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                            not_or, List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
                          exact ⟨⟨hrq_ne.symm, hq_t, hq_ap, hq_u, hq_a0, hq_x, hq_p⟩,
                            ⟨hr_t, hr_ap, hr_u, hr_a0, hr_x, hr_p⟩,
                            ⟨hap_t.symm, ht_ne_pair.1, ha0_t.symm, hxt.symm, htp⟩,
                            ⟨hap_ne_u, ha0_ap.symm, hap_x, hp_ap.symm⟩,
                            ⟨ha0.ne, hxP.2.1.symm, hp_u.symm⟩,
                            ⟨ha0_x, hp_a0.symm⟩, hxp.ne⟩
        · have hp_a0 : p ≠ a0 := by
            intro hp
            have haq : G.Adj a0 q := hp ▸ hpq
            have hqu : q ≠ u := fun h =>
              AB_disj (mem_A.mpr ⟨h ▸ hqb, hs_v⟩) hbstar_B
            have hqap : q ≠ ap := fun h => no_edge_AB hapA hbstar_B (h ▸ hqb)
            exact not_adj_a0 hqu hqap hq_x haq
          have hp_ap : p ≠ ap := fun h =>
            hapa (chA_unique ha0A hapA hx (h ▸ hxp).symm).symm
          have hp_u : p ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hxp).symm
          have hp_v : p ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hxp).symm
          have hq_a0 : q ≠ a0 := fun h => no_edge_AB ha0A hbstar_B (h ▸ hqb)
          have hq_ap : q ≠ ap := fun h => no_edge_AB hapA hbstar_B (h ▸ hqb)
          have hq_u : q ≠ u := fun h =>
            AB_disj (mem_A.mpr ⟨h ▸ hqb, hs_v⟩) hbstar_B
          have hq_v : q ≠ v := by
            intro hqv
            have hpv : G.Adj p v := hqv ▸ hpq
            by_cases hpu : p = u
            · exact hxP.2.2.2.2.2.1 (hpu ▸ hxp).symm
            · have hpB : p ∈ B := mem_B.mpr ⟨hpv.symm, hpu⟩
              have hxch : x ∈ ChB p := by
                refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p x).mpr hxp.symm, ?_⟩
                intro hin
                rcases Finset.mem_insert.mp hin with rfl | hxB
                · exact hxP.2.2.1 rfl
                · exact hxP.2.2.2.2.1 hxB
              exact hp_s (hbstar_all a0 ha0A p hpB x hx hxch)
          refine hno8 (exists_cycle_eight_of_nodup hxp.symm hxa haap hapu.symm huv hvbs hqb.symm
            hpq.symm ?_)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨hp_x, hp_a0, hp_ap, hp_u, hp_v, hp_s, hpq_ne⟩,
            ⟨hxa.ne, hap_x.symm, hxP.2.1, hxP.2.2.1, hs_x.symm, hq_x.symm⟩,
            ⟨ha0_ap, ha0_ne_u, (mem_A.mp ha0A).2, hs_a0.symm, hq_a0.symm⟩,
            ⟨hap_ne_u, hapv, hs_ap.symm, hq_ap.symm⟩,
            ⟨huv.ne, hs_u.symm, hq_u.symm⟩,
            ⟨hvbs.ne, hq_v.symm⟩, hq_s.symm⟩
      · have hp_a0 : p ≠ a0 := by
          intro hp
          have haq : G.Adj a0 q := hp ▸ hpq
          have hqu : q ≠ u := fun h => AB_disj (mem_A.mpr ⟨h ▸ hqb, hbv⟩) hbB
          have hqap : q ≠ ap := fun h => no_edge_AB hapA hbB (h ▸ hqb)
          exact not_adj_a0 hqu hqap hq_x haq
        have hp_ap : p ≠ ap := fun h =>
          hapa (chA_unique ha0A hapA hx (h ▸ hxp).symm).symm
        have hp_u : p ≠ u := fun h => hxP.2.2.2.2.2.1 (h ▸ hxp).symm
        have hp_v : p ≠ v := fun h => hxP.2.2.2.2.2.2 (h ▸ hxp).symm
        have hp_t : p ≠ t := fun h => hxt_adj (h ▸ hxp)
        have hq_a0 : q ≠ a0 := fun h => no_edge_AB ha0A hbB (h ▸ hqb)
        have hq_ap : q ≠ ap := fun h => no_edge_AB hapA hbB (h ▸ hqb)
        have hq_u : q ≠ u := fun h => AB_disj (mem_A.mpr ⟨h ▸ hqb, hbv⟩) hbB
        have hq_t : q ≠ t := fun h => ht_not_b (h ▸ hqb)
        have hq_v : q ≠ v := by
          intro hqv
          have hpv : G.Adj p v := hqv ▸ hpq
          by_cases hpu : p = u
          · exact hxP.2.2.2.2.2.1 (hpu ▸ hxp).symm
          · have hpB : p ∈ B := mem_B.mpr ⟨hpv.symm, hpu⟩
            have hxch : x ∈ ChB p := by
              refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G p x).mpr hxp.symm, ?_⟩
              intro hin
              rcases Finset.mem_insert.mp hin with rfl | hxB
              · exact hxP.2.2.1 rfl
              · exact hxP.2.2.2.2.1 hxB
            exact hxb ((hbstar_all a0 ha0A p hpB x hx hxch) ▸ hxp)
        refine hno8 (exists_cycle_eight_of_nodup hxp.symm hxa haap hapu.symm huv hvb hqb.symm
          hpq.symm ?_)
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
        exact ⟨⟨hp_x, hp_a0, hp_ap, hp_u, hp_v, hp_b, hpq_ne⟩,
          ⟨hxa.ne, hap_x.symm, hxP.2.1, hxP.2.2.1, hbx.symm, hq_x.symm⟩,
          ⟨ha0_ap, ha0_ne_u, (mem_A.mp ha0A).2, hba0.symm, hq_a0.symm⟩,
          ⟨hap_ne_u, hapv, hbap.symm, hq_ap.symm⟩,
          ⟨huv.ne, hbu.symm, hq_u.symm⟩,
          ⟨hbv.symm, hq_v.symm⟩, hq_b.symm⟩
  have hChA_card : ∀ {a}, a ∈ A → 2 ≤ (ChA a).card := by
    intro a ha
    have hau : G.Adj u a := (mem_A.mp ha).1
    have hpar_le : (G.neighborFinset a ∩ A).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro a1 ha1 a2 ha2
      simp only [Finset.mem_inter, mem_neighborFinset] at ha1 ha2
      exact eq_of_common_neighbors hno4 hau.ne (mem_A.mp ha1.2).1 ha1.1
        (mem_A.mp ha2.2).1 ha2.1
    have hsub : G.neighborFinset a ⊆ ChA a ∪ (insert u (G.neighborFinset a ∩ A)) := by
      intro z hz
      by_cases hzA : z ∈ insert u A
      · refine Finset.mem_union_right _ ?_
        rcases Finset.mem_insert.mp hzA with rfl | hzA'
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨hz, hzA'⟩)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hz, hzA⟩)
    have hgap : (G.neighborFinset a ∩ A).card + 3 ≤ (G.neighborFinset a).card := by
      by_cases hpar : (G.neighborFinset a ∩ A).Nonempty
      · obtain ⟨y, hy⟩ := hpar
        have hyA : y ∈ A := (Finset.mem_inter.mp hy).2
        have hyadj : G.Adj a y := (mem_neighborFinset G a y).mp (Finset.mem_inter.mp hy).1
        have h4 : 4 ≤ (G.neighborFinset a).card := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using
            hdegApar a hau (mem_A.mp ha).2
              ⟨y, (mem_A.mp hyA).1, (mem_A.mp hyA).2, hyadj.ne.symm, hyadj⟩
        omega
      · have h3 : 3 ≤ (G.neighborFinset a).card := by
          simpa [SimpleGraph.card_neighborFinset_eq_degree] using
            hdegA a hau (mem_A.mp ha).2
        have hempty : G.neighborFinset a ∩ A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hpar
        have h0 : (G.neighborFinset a ∩ A).card = 0 := by simp [hempty]
        omega
    have hc1 := Finset.card_le_card hsub
    have hc2 := Finset.card_union_le (ChA a) (insert u (G.neighborFinset a ∩ A))
    have hc3 := Finset.card_insert_le u (G.neighborFinset a ∩ A)
    omega
  obtain ⟨b, hb_sdiff⟩ := Finset.card_pos.mp hb_rem_pos
  have hb_B : b ∈ B := (Finset.mem_sdiff.mp hb_sdiff).1
  have hb_not_bstar : b ≠ bstar := fun h =>
    (Finset.mem_sdiff.mp hb_sdiff).2 (by simp [h])
  have hb_not_adj_bstar : ¬ G.Adj bstar b := fun h =>
    (Finset.mem_sdiff.mp hb_sdiff).2
      (Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨(mem_neighborFinset G bstar b).mpr h, hb_B⟩))
  -- Consequences of choosing b:
  -- (a) No child of b is adjacent to any a ∈ A; no child of any a ∈ A is adjacent to b.
  have chB_b_not_adj_A : ∀ {y a}, y ∈ ChB b → a ∈ A → ¬ G.Adj a y := by
    intro y a hy ha hay
    have hp := chB_props hb_B hy
    have hy_chA : y ∈ ChA a := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G a y).mpr hay, by simp [hp.2.1, hp.2.2.2.1]⟩
    exact hb_not_bstar (hbstar_all a ha b hb_B y hy_chA hy)
  have chA_not_adj_b : ∀ {a x}, a ∈ A → x ∈ ChA a → ¬ G.Adj b x := by
    intro a x ha hx hbx
    have hp := chA_props ha hx
    have hx_chB : x ∈ ChB b := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G b x).mpr hbx, by simp [hp.2.2.1, hp.2.2.2.2.1]⟩
    exact hb_not_bstar (hbstar_all a ha b hb_B x hx hx_chB)
  have chA_chB_b_disj : ∀ {a x}, a ∈ A → x ∈ ChA a → x ∉ ChB b := fun ha hx hxB =>
    chA_not_adj_b ha hx (chB_props hb_B hxB).1
  -- (b) No child of any a ∈ A is adjacent to any partner bhat ∈ B of b.
  have chA_not_adj_bhat : ∀ {a x bhat}, a ∈ A → x ∈ ChA a → bhat ∈ B → G.Adj b bhat →
      ¬ G.Adj bhat x := by
    intro a x bhat ha hx hbhat hbbhat hbhatx
    have hp := chA_props ha hx
    have hx_chB : x ∈ ChB bhat := Finset.mem_sdiff.mpr
      ⟨(mem_neighborFinset G bhat x).mpr hbhatx, by simp [hp.2.2.1, hp.2.2.2.2.1]⟩
    have hbhat_eq : bhat = bstar := hbstar_all a ha bhat hbhat x hx hx_chB
    exact hb_not_adj_bstar (hbhat_eq ▸ hbbhat.symm)
  -- Step 2: The funnel
  let Reaches : V → V → Prop := fun y a => y ∈ ChB b ∧ a ∈ A ∧ ∃ x ∈ ChA a, G.Adj y x
  let Linked : V → Prop := fun y => ∃ a, Reaches y a
  have funnel_contradiction : ∀ {y1 y2 a1 a2}, y1 ≠ y2 → a1 ≠ a2 →
      Reaches y1 a1 → Reaches y2 a2 → False := by
    intro y1 y2 a1 a2 hy12 ha12 ⟨hy1, ha1, x1, hx1, hy1x1⟩ ⟨hy2, ha2, x2, hx2, hy2x2⟩
    have hp_y1 := chB_props hb_B hy1
    have hp_y2 := chB_props hb_B hy2
    have hp_x1 := chA_props ha1 hx1
    have hp_x2 := chA_props ha2 hx2
    have hx12 : x1 ≠ x2 := fun h => ha12 (chA_unique ha1 ha2 hx1 (h ▸ hp_x2.1))
    have hx1y1 : x1 ≠ y1 := fun h => chA_chB_b_disj ha1 hx1 (h ▸ hy1)
    have hx1y2 : x1 ≠ y2 := fun h => chA_chB_b_disj ha1 hx1 (h ▸ hy2)
    have hx2y1 : x2 ≠ y1 := fun h => chA_chB_b_disj ha2 hx2 (h ▸ hy1)
    have hx2y2 : x2 ≠ y2 := fun h => chA_chB_b_disj ha2 hx2 (h ▸ hy2)
    have hba1 : b ≠ a1 := fun h => AB_disj ha1 (h ▸ hb_B)
    have hba2 : b ≠ a2 := fun h => AB_disj ha2 (h ▸ hb_B)
    have hbu : b ≠ u := (mem_B.mp hb_B).2
    have ha1u : a1 ≠ u := (mem_A.mp ha1).1.ne.symm
    have ha2u : a2 ≠ u := (mem_A.mp ha2).1.ne.symm
    have hby1_ne : b ≠ y1 := hp_y1.1.ne
    have hby2_ne : b ≠ y2 := hp_y2.1.ne
    have hbx1_ne : b ≠ x1 := fun h => hp_x1.2.2.2.2.1 (h ▸ hb_B)
    have hbx2_ne : b ≠ x2 := fun h => hp_x2.2.2.2.2.1 (h ▸ hb_B)
    have hy1a1_ne : y1 ≠ a1 := fun h => hp_y1.2.2.2.1 (h ▸ ha1)
    have hy1a2_ne : y1 ≠ a2 := fun h => hp_y1.2.2.2.1 (h ▸ ha2)
    have hy2a1_ne : y2 ≠ a1 := fun h => hp_y2.2.2.2.1 (h ▸ ha1)
    have hy2a2_ne : y2 ≠ a2 := fun h => hp_y2.2.2.2.1 (h ▸ ha2)
    have hx1a1_ne : x1 ≠ a1 := hp_x1.1.ne.symm
    have hx1a2_ne : x1 ≠ a2 := fun h => hp_x1.2.2.2.1 (h ▸ ha2)
    have hx2a1_ne : x2 ≠ a1 := fun h => hp_x2.2.2.2.1 (h ▸ ha1)
    have hx2a2_ne : x2 ≠ a2 := hp_x2.1.ne.symm
    -- Cycle: b - y1 - x1 - a1 - u - a2 - x2 - y2 - b
    refine hno8 (exists_cycle_eight_of_nodup hp_y1.1 hy1x1 hp_x1.1.symm
      (mem_A.mp ha1).1.symm (mem_A.mp ha2).1 hp_x2.1 hy2x2.symm hp_y2.1.symm ?_)
    simp [hby1_ne, hbx1_ne, hba1, hbu, hba2, hbx2_ne, hby2_ne,
      hx1y1.symm, hy1a1_ne, hp_y1.2.1, hy1a2_ne, hx2y1.symm, hy12,
      hx1a1_ne, hp_x1.2.1, hx1a2_ne, hx12, hx1y2,
      ha1u, ha12, hx2a1_ne.symm, hy2a1_ne.symm,
      ha2u.symm, hp_x2.2.1.symm, hp_y2.2.1.symm,
      hx2a2_ne.symm, hy2a2_ne.symm, hx2y2]
  -- Funnel dichotomy: either there is a unique linked child y0, OR there exists a ∈ A reached by no child of b.
  have funnel_dichotomy :
      (∃ y0 ∈ ChB b, Linked y0 ∧ ∀ y ∈ ChB b, Linked y → y = y0) ∨
      (∃ a ∈ A, ∀ y ∈ ChB b, ∀ x ∈ ChA a, ¬ G.Adj y x) := by
    by_cases huniq : ∃ y0 ∈ ChB b, Linked y0 ∧ ∀ y ∈ ChB b, Linked y → y = y0
    · exact Or.inl huniq
    · right
      by_cases hex : ∃ y1 ∈ ChB b, Linked y1
      · obtain ⟨y1, hy1, a0, hreach1⟩ := hex
        have hex2 : ∃ y2 ∈ ChB b, Linked y2 ∧ y2 ≠ y1 := by
          by_contra hnone
          refine huniq ⟨y1, hy1, ⟨a0, hreach1⟩, fun y hy hly => ?_⟩
          by_contra hy_ne
          exact hnone ⟨y, hy, hly, hy_ne⟩
        obtain ⟨y2, hy2, ⟨a2, hreach2⟩, hy21⟩ := hex2
        have ha20 : a2 = a0 := by
          by_contra hne
          exact funnel_contradiction hy21 hne hreach2 hreach1
        rw [ha20] at hreach2
        -- Pick a ∈ A \ {a0}
        have hrem : 0 < (A \ {a0}).card := by
          have h1 := le_card_sdiff_add_card A {a0}
          simp only [Finset.card_singleton] at h1
          omega
        obtain ⟨a, ha_sdiff⟩ := Finset.card_pos.mp hrem
        have ha_A : a ∈ A := (Finset.mem_sdiff.mp ha_sdiff).1
        have ha_ne : a ≠ a0 := by simpa using (Finset.mem_sdiff.mp ha_sdiff).2
        refine ⟨a, ha_A, fun y hy x hx hyx => ?_⟩
        by_cases hyy1 : y = y1
        · subst hyy1
          exact funnel_contradiction hy21.symm ha_ne ⟨hy1, ha_A, x, hx, hyx⟩ hreach2
        · exact funnel_contradiction hyy1 ha_ne ⟨hy, ha_A, x, hx, hyx⟩ hreach1
      · obtain ⟨a, ha_A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact ⟨a, ha_A, fun y hy x hx hyx => hex ⟨y, hy, ⟨a, hy, ha_A, x, hx, hyx⟩⟩⟩
  -- Step 3: Short connections between x ∈ ChA a and y ∈ ChB b
  have short_conn : ∀ {a x y}, a ∈ A → x ∈ ChA a → y ∈ ChB b →
      G.Adj x y ∨
      (∃ w : V, G.Adj x w ∧ G.Adj w y ∧ w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B) ∨
      (∃ x' ∈ ChA a, G.Adj x' y) ∨
      (∃ y' ∈ ChB b, G.Adj x y') := by
    intro a x y ha hx hy
    have hpx := chA_props ha hx
    have hpy := chB_props hb_B hy
    have hxy_ne : x ≠ y := fun h => chA_chB_b_disj ha hx (h ▸ hy)
    rcases exists_short_path hxy_ne (hdiam x y) with h1 | ⟨w, hxw, hwy⟩ |
      ⟨p, q, hxp, hpq, hqy, hpx_ne, hpy_ne, hqx_ne, hqy_ne, hpq_ne⟩
    · exact Or.inl h1
    · -- Length 2: w ∉ {u, v} ∪ A ∪ B
      refine Or.inr (Or.inl ⟨w, hxw, hwy, ?_, ?_, ?_, ?_⟩)
      · rintro rfl; exact hpy.2.2.2.2.2.1 hwy
      · rintro rfl; exact hpy.2.2.2.2.2.2 hwy
      · intro hwA; exact chB_b_not_adj_A hy hwA hwy
      · intro hwB
        have hwb : w = b := (chB_unique hb_B hwB hy hwy).symm
        exact chA_not_adj_b ha hx (hwb ▸ hxw.symm)
    · -- Length 3: x - p - q - y
      by_cases hpa : p = a
      · rw [hpa] at hpq
        have hq_chA : q ∈ ChA a := by
          refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a q).mpr hpq, ?_⟩
          intro hq_in
          rcases Finset.mem_insert.mp hq_in with rfl | hqA
          · exact hpy.2.2.2.2.2.1 hqy
          · exact chB_b_not_adj_A hy hqA hqy
        exact Or.inr (Or.inr (Or.inl ⟨q, hq_chA, hqy⟩))
      · by_cases hqb : q = b
        · rw [hqb] at hpq
          have hp_chB : p ∈ ChB b := by
            refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G b p).mpr hpq.symm, ?_⟩
            intro hp_in
            rcases Finset.mem_insert.mp hp_in with rfl | hpB
            · exact hpx.2.2.2.2.2.2 hxp.symm
            · exact chA_not_adj_bhat ha hx hpB hpq.symm hxp.symm
          exact Or.inr (Or.inr (Or.inr ⟨p, hp_chB, hxp⟩))
        · -- Otherwise: 8-cycle u - a - x - p - q - y - b - v - u
          exfalso
          have hau : G.Adj u a := (mem_A.mp ha).1
          have hvb : G.Adj v b := (mem_B.mp hb_B).1
          have hpu : p ≠ u := fun h => hpx.2.2.2.2.2.1 (h ▸ hxp.symm)
          have hpv : p ≠ v := fun h => hpx.2.2.2.2.2.2 (h ▸ hxp.symm)
          have hpb : p ≠ b := fun h => chA_not_adj_b ha hx (h ▸ hxp.symm)
          have hqu : q ≠ u := fun h => hpy.2.2.2.2.2.1 (h ▸ hqy)
          have hqv : q ≠ v := fun h => hpy.2.2.2.2.2.2 (h ▸ hqy)
          have hqa : q ≠ a := fun h => chB_b_not_adj_A hy ha (h ▸ hqy)
          have hub : u ≠ b := (mem_B.mp hb_B).2.symm
          have hva : v ≠ a := (mem_A.mp ha).2.symm
          have hab : a ≠ b := fun h => AB_disj ha (h ▸ hb_B)
          have hay : a ≠ y := fun h => hpy.2.2.2.1 (h ▸ ha)
          have hbx : b ≠ x := fun h => hpx.2.2.2.2.1 (h ▸ hb_B)
          refine hno8 (exists_cycle_eight_of_nodup hau hpx.1 hxp hpq hqy hpy.1.symm
            hvb.symm huv.symm ?_)
          simp [hau.ne, hpx.2.1.symm, hpu.symm, hqu.symm, hpy.2.1.symm, hub, huv_ne,
            hpx.1.ne, Ne.symm hpa, hqa.symm, hay, hab, hva.symm,
            hpx_ne.symm, hqx_ne.symm, hxy_ne, hbx.symm, hpx.2.2.1,
            hpq_ne, hpy_ne, hpb, hpv,
            hqy_ne, hqb, hqv,
            hpy.1.ne.symm, hpy.2.2.1, hvb.ne.symm]
  -- Helper: given y0 ∈ ChB b and a ∈ A, there exists x ∈ ChA a not adjacent to y0.
  have exists_chA_not_adj : ∀ {a y0}, a ∈ A → y0 ∈ ChB b → ∃ x ∈ ChA a, ¬ G.Adj y0 x := by
    intro a y0 ha hy0
    have hpy0 := chB_props hb_B hy0
    have hay0 : a ≠ y0 := fun h => hpy0.2.2.2.1 (h ▸ ha)
    have hinter_le : (ChA a ∩ G.neighborFinset y0).card ≤ 1 := by
      refine Finset.card_le_one.mpr ?_
      intro x1 hx1 x2 hx2
      simp only [Finset.mem_inter, mem_neighborFinset] at hx1 hx2
      exact eq_of_common_neighbors hno4 hay0 (chA_props ha hx1.1).1 hx1.2
        (chA_props ha hx2.1).1 hx2.2
    have hrem_pos : 0 < (ChA a \ (ChA a ∩ G.neighborFinset y0)).card := by
      have h1 := le_card_sdiff_add_card (ChA a) (ChA a ∩ G.neighborFinset y0)
      have h2 := hChA_card ha
      omega
    obtain ⟨x, hx_sdiff⟩ := Finset.card_pos.mp hrem_pos
    refine ⟨x, (Finset.mem_sdiff.mp hx_sdiff).1, fun h => ?_⟩
    exact (Finset.mem_sdiff.mp hx_sdiff).2
      (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx_sdiff).1, (mem_neighborFinset G y0 x).mpr h⟩)
  -- Step 4: Split on whether b has a partner bhat ∈ B
  by_cases hpar : ∃ bhat ∈ B, G.Adj b bhat
  · -- Step 4a: b has a partner bhat ∈ B
    obtain ⟨bhat, hbhat_B, hbbhat⟩ := hpar
    -- Common neighbor w ∉ {u, v} ∪ A ∪ B is impossible
    have no_common_outer : ∀ {a x y w}, a ∈ A → x ∈ ChA a → y ∈ ChB b →
        G.Adj x w → G.Adj w y → w ≠ u → w ≠ v → w ∉ A → w ∉ B → False := by
      intro a x y w ha hx hy hxw hwy hwu hwv hwA hwB
      have hpx := chA_props ha hx
      have hpy := chB_props hb_B hy
      have hau : G.Adj u a := (mem_A.mp ha).1
      have hvbhat : G.Adj v bhat := (mem_B.mp hbhat_B).1
      have hxy : x ≠ y := fun h => chA_chB_b_disj ha hx (h ▸ hy)
      have hxb : x ≠ b := fun h => hpx.2.2.2.2.1 (h ▸ hb_B)
      have hxbhat : x ≠ bhat := fun h => hpx.2.2.2.2.1 (h ▸ hbhat_B)
      have hwb : w ≠ b := fun h => hwB (h ▸ hb_B)
      have hwbhat : w ≠ bhat := fun h => hwB (h ▸ hbhat_B)
      have hwa : w ≠ a := fun h => hwA (h ▸ ha)
      have hybhat : y ≠ bhat := fun h => hpy.2.2.2.2.1 (h ▸ hbhat_B)
      have hya : y ≠ a := fun h => hpy.2.2.2.1 (h ▸ ha)
      have hba : b ≠ a := fun h => AB_disj ha (h ▸ hb_B)
      have hbhata : bhat ≠ a := fun h => AB_disj ha (h ▸ hbhat_B)
      have hbu : b ≠ u := (mem_B.mp hb_B).2
      have hbv : b ≠ v := (mem_B.mp hb_B).1.ne.symm
      have hbhatu : bhat ≠ u := (mem_B.mp hbhat_B).2
      have hva : v ≠ a := (mem_A.mp ha).2.symm
      -- Cycle: x - w - y - b - bhat - v - u - a - x
      refine hno8 (exists_cycle_eight_of_nodup hxw hwy hpy.1.symm hbbhat hvbhat.symm
        huv.symm hau hpx.1 ?_)
      simp [hxw.ne, hxy, hxb, hxbhat, hpx.2.2.1, hpx.2.1, hpx.1.ne.symm,
        hwy.ne, hwb, hwbhat, hwv, hwu, hwa,
        hpy.1.ne.symm, hybhat, hpy.2.2.1, hpy.2.1, hya,
        hbbhat.ne, hbv, hbu, hba,
        hvbhat.ne.symm, hbhatu, hbhata,
        huv_ne.symm, hva, hau.ne]
    rcases funnel_dichotomy with ⟨y0, hy0, hlink, hy0_uniq⟩ | ⟨a, ha, hno_edge⟩
    · -- Exactly one linked child y0 of b
      by_cases htwo : 2 ≤ (ChB b).card
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        obtain ⟨x, hx, hny0x⟩ := exists_chA_not_adj ha hy0
        have hy_rem_pos : 0 < (ChB b \ {y0}).card := by
          have h1 := le_card_sdiff_add_card (ChB b) {y0}
          simp only [Finset.card_singleton] at h1
          omega
        obtain ⟨y, hy_sdiff⟩ := Finset.card_pos.mp hy_rem_pos
        have hy : y ∈ ChB b := (Finset.mem_sdiff.mp hy_sdiff).1
        have hy_ne : y ≠ y0 := by simpa using (Finset.mem_sdiff.mp hy_sdiff).2
        rcases short_conn ha hx hy with h1 | ⟨w, hxw, hwy, hwu, hwv, hwA, hwB⟩ |
          ⟨x', hx', hx'y⟩ | ⟨y', hy', hxy'⟩
        · exact hy_ne (hy0_uniq y hy ⟨a, hy, ha, x, hx, h1.symm⟩)
        · exact no_common_outer ha hx hy hxw hwy hwu hwv hwA hwB
        · exact hy_ne (hy0_uniq y hy ⟨a, hy, ha, x', hx', hx'y.symm⟩)
        · have hy'eq : y' = y0 := hy0_uniq y' hy' ⟨a, hy', ha, x, hx, hxy'.symm⟩
          exact hny0x (hy'eq ▸ hxy'.symm)
      · have hone : (ChB b).card = 1 := by
          have hpos := hChB_pos hb_B
          omega
        have hy0_only : ∀ y ∈ ChB b, y = y0 := by
          intro y hy
          by_contra hy_ne
          have hcard := Finset.card_erase_add_one hy0
          rw [Finset.erase_eq, hone] at hcard
          have hy_out : y ∈ ChB b \ {y0} :=
            Finset.mem_sdiff.mpr ⟨hy, by simpa using hy_ne⟩
          have hempty : ChB b \ {y0} = ∅ := Finset.card_eq_zero.mp (by omega)
          rw [hempty] at hy_out
          simp at hy_out
        obtain ⟨a0, hreach⟩ := hlink
        obtain ⟨_, ha0, x0, hx0, hy0x0⟩ := hreach
        obtain ⟨x1, hx1, hnx1⟩ := exists_chA_not_adj ha0 hy0
        have hpx0 := chA_props ha0 hx0
        have hpx1 := chA_props ha0 hx1
        have hpy0 := chB_props hb_B hy0
        have hx1bhat : x1 ≠ bhat := fun h => hpx1.2.2.2.2.1 (h ▸ hbhat_B)
        rcases exists_short_path hx1bhat (hdiam x1 bhat) with hdir | ⟨w, hx1w, hwb⟩ |
          ⟨p, q, hxp, hpq, hqb, hpx1ne, hpbhat, hqx1, hqbhat, hpqne⟩
        · exact (chA_not_adj_bhat ha0 hx1 hbhat_B hbbhat hdir.symm).elim
        · -- y0 - x0 - a0 - x1 - w - bhat - v - b
          refine hno8 (exists_cycle_eight_of_nodup hy0x0 hpx0.1.symm hpx1.1 hx1w hwb
            (mem_B.mp hbhat_B).1.symm (mem_B.mp hb_B).1 hpy0.1 ?_)
          have hy0a0 : y0 ≠ a0 := fun h => hpy0.2.2.2.1 (h ▸ ha0)
          have hy0x1 : y0 ≠ x1 := fun h => chA_chB_b_disj ha0 hx1 (h.symm ▸ hy0)
          have hy0w : y0 ≠ w := fun h => hnx1 (h.symm ▸ hx1w.symm)
          have hy0bhat : y0 ≠ bhat := fun h => hpy0.2.2.2.2.1 (h ▸ hbhat_B)
          have hx0x1 : x0 ≠ x1 := fun h => hnx1 (h.symm ▸ hy0x0)
          have hx0w : x0 ≠ w := fun h =>
            chA_not_adj_bhat ha0 hx0 hbhat_B hbbhat (h.symm ▸ hwb.symm)
          have hx0bhat : x0 ≠ bhat := fun h => hpx0.2.2.2.2.1 (h ▸ hbhat_B)
          have hx0v : x0 ≠ v := hpx0.2.2.1
          have ha0w : a0 ≠ w := fun h => no_edge_AB ha0 hbhat_B (h.symm ▸ hwb)
          have ha0bhat : a0 ≠ bhat := fun h => AB_disj ha0 (h.symm ▸ hbhat_B)
          have ha0v : a0 ≠ v := (mem_A.mp ha0).2
          have ha0b : a0 ≠ b := fun h => AB_disj ha0 (h.symm ▸ hb_B)
          have hx1wne : x1 ≠ w := hx1w.ne
          have hx1v : x1 ≠ v := hpx1.2.2.1
          have hx1b : x1 ≠ b := fun h => hpx1.2.2.2.2.1 (h ▸ hb_B)
          have hwbhat : w ≠ bhat := hwb.ne
          have hwv : w ≠ v := fun h => hpx1.2.2.2.2.2.2 (h ▸ hx1w.symm)
          have hwb_ne : w ≠ b := fun h => chA_not_adj_b ha0 hx1 (h ▸ hx1w.symm)
          have hbhatv : bhat ≠ v := (mem_B.mp hbhat_B).1.ne.symm
          have hbhatb : bhat ≠ b := hbbhat.ne.symm
          have hvb : v ≠ b := (mem_B.mp hb_B).1.ne
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨hy0x0.ne, hy0a0, hy0x1, hy0w, hy0bhat, hpy0.2.2.1, hpy0.1.ne.symm⟩,
            ⟨hpx0.1.ne.symm, hx0x1, hx0w, hx0bhat, hx0v, fun h => hpx0.2.2.2.2.1 (h ▸ hb_B)⟩,
            ⟨hpx1.1.ne, ha0w, ha0bhat, ha0v, ha0b⟩,
            ⟨hx1wne, hx1bhat, hx1v, hx1b⟩,
            ⟨hwbhat, hwv, hwb_ne⟩,
            ⟨hbhatv, hbhatb⟩, hvb⟩
        · have hpa0 : p ≠ a0 := by
            intro h
            have hpqa : G.Adj a0 q := h ▸ hpq
            have hqch : q ∈ ChA a0 := by
              refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a0 q).mpr hpqa, ?_⟩
              intro hin
              rcases Finset.mem_insert.mp hin with rfl | hqA
              · exact hnotri bhat ⟨hqb, (mem_B.mp hbhat_B).1⟩
              · exact no_edge_AB hqA hbhat_B hqb
            exact chA_not_adj_bhat ha0 hqch hbhat_B hbbhat hqb.symm
          have hpb : p ≠ b := fun h => chA_not_adj_b ha0 hx1 (h ▸ hxp.symm)
          have hpu : p ≠ u := fun h => hpx1.2.2.2.2.2.1 (h ▸ hxp.symm)
          have hpv : p ≠ v := fun h => hpx1.2.2.2.2.2.2 (h ▸ hxp.symm)
          have hqa0 : q ≠ a0 := fun h => no_edge_AB ha0 hbhat_B (h ▸ hqb)
          have hqu : q ≠ u := fun h => hnotri bhat ⟨h ▸ hqb, (mem_B.mp hbhat_B).1⟩
          have ha0bhat : a0 ≠ bhat := fun h => AB_disj ha0 (h.symm ▸ hbhat_B)
          have ha0b : a0 ≠ b := fun h => AB_disj ha0 (h.symm ▸ hb_B)
          have hbhatv : bhat ≠ v := (mem_B.mp hbhat_B).1.ne.symm
          have hbhatu : bhat ≠ u := (mem_B.mp hbhat_B).2
          have hvb : v ≠ b := (mem_B.mp hb_B).1.ne
          have hbu : b ≠ u := (mem_B.mp hb_B).2
          have hx1b : x1 ≠ b := fun h => hpx1.2.2.2.2.1 (h ▸ hb_B)
          by_cases hqv : q = v
          · have hpv_edge : G.Adj p v := hqv ▸ hpq
            have hvbhat_edge : G.Adj v bhat := hqv ▸ hqb
            have hpx0p : p ≠ x0 := fun h => hpx0.2.2.2.2.2.2 ((h ▸ hpv_edge).symm)
            have hpy0p : p ≠ y0 := fun h => hnx1 (h ▸ hxp.symm)
            have hy0a0 : y0 ≠ a0 := fun h => hpy0.2.2.2.1 (h ▸ ha0)
            have hy0x1 : y0 ≠ x1 := fun h => chA_chB_b_disj ha0 hx1 (h.symm ▸ hy0)
            have hx1x0 : x1 ≠ x0 := fun h => hnx1 (h.symm ▸ hy0x0)
            have hx0bhat : x0 ≠ bhat := fun h => hpx0.2.2.2.2.1 (h ▸ hbhat_B)
            have hx0b : x0 ≠ b := fun h => hpx0.2.2.2.2.1 (h ▸ hb_B)
            refine hno8 (exists_cycle_eight_of_nodup hpx1.1 hxp hpv_edge hvbhat_edge hbbhat.symm
              hpy0.1 hy0x0 hpx0.1.symm ?_)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
            exact ⟨⟨hpx1.1.ne, hpa0.symm, (mem_A.mp ha0).2, ha0bhat, ha0b, hy0a0.symm, hpx0.1.ne⟩,
              ⟨hxp.ne, hpx1.2.2.1, hx1bhat, hx1b, hy0x1.symm, hx1x0⟩,
              ⟨hpv, hpbhat, hpb, hpy0p, hpx0p⟩,
              ⟨hbhatv.symm, hvb, hpy0.2.2.1.symm, hpx0.2.2.1.symm⟩,
              ⟨hbbhat.ne.symm, fun h => hpy0.2.2.2.2.1 (h.symm ▸ hbhat_B), hx0bhat.symm⟩,
              ⟨hpy0.1.ne, hx0b.symm⟩, hy0x0.ne⟩
          · have hqbne : q ≠ b := by
              intro h
              have hpnb : p ∈ G.neighborFinset b := (mem_neighborFinset G b p).mpr (h ▸ hpq).symm
              have hpar_le : (G.neighborFinset b ∩ B).card ≤ 1 := by
                refine Finset.card_le_one.mpr ?_
                intro c1 hc1 c2 hc2
                simp only [Finset.mem_inter, mem_neighborFinset] at hc1 hc2
                exact eq_of_common_neighbors hno4 (mem_B.mp hb_B).1.ne (mem_B.mp hc1.2).1 hc1.1
                  (mem_B.mp hc2.2).1 hc2.1
              by_cases hpv' : p = v
              · exact hpv hpv'
              · by_cases hpB : p ∈ B
                · have hbhat_inter : bhat ∈ G.neighborFinset b ∩ B :=
                    Finset.mem_inter.mpr ⟨(mem_neighborFinset G b bhat).mpr hbbhat, hbhat_B⟩
                  have hp_eq : p = bhat :=
                    (Finset.card_le_one.mp hpar_le) p
                      (Finset.mem_inter.mpr ⟨hpnb, hpB⟩) bhat hbhat_inter
                  exact hpbhat hp_eq
                · have hpch : p ∈ ChB b := by
                    refine Finset.mem_sdiff.mpr ⟨hpnb, ?_⟩
                    intro hin
                    rcases Finset.mem_insert.mp hin with rfl | hpB'
                    · exact hpv' rfl
                    · exact hpB hpB'
                  exact hnx1 ((hy0_only p hpch) ▸ hxp.symm)
            refine hno8 (exists_cycle_eight_of_nodup hpx1.1 hxp hpq hqb hbbhat.symm
              (mem_B.mp hb_B).1.symm huv.symm (mem_A.mp ha0).1 ?_)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
            exact ⟨⟨hpx1.1.ne, hpa0.symm, hqa0.symm, ha0bhat, ha0b, (mem_A.mp ha0).2,
                (mem_A.mp ha0).1.ne.symm⟩,
              ⟨hxp.ne, hqx1.symm, hx1bhat, hx1b, hpx1.2.2.1, hpx1.2.1⟩,
              ⟨hpqne, hpbhat, hpb, hpv, hpu⟩,
              ⟨hqbhat, hqbne, hqv, hqu⟩,
              ⟨hbbhat.ne.symm, hbhatv, hbhatu⟩,
              ⟨hvb.symm, hbu⟩, huv.ne.symm⟩
    · -- Number of linked children ≠ 1: no edge between ChA a and ChB b
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by have := hChA_card ha; omega : 0 < (ChA a).card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (hChB_pos hb_B)
      rcases short_conn ha hx hy with h1 | ⟨w, hxw, hwy, hwu, hwv, hwA, hwB⟩ |
        ⟨x', hx', hx'y⟩ | ⟨y', hy', hxy'⟩
      · exact hno_edge y hy x hx h1.symm
      · exact no_common_outer ha hx hy hxw hwy hwu hwv hwA hwB
      · exact hno_edge y hy x' hx' hx'y.symm
      · exact hno_edge y' hy' x hx hxy'.symm
  · -- Step 4b: b has no partner in B, so |ChB b| ≥ 3
    have hnopar : ∀ bhat ∈ B, ¬ G.Adj b bhat := fun bhat hbhat h => hpar ⟨bhat, hbhat, h⟩
    have hChB_b_2 : 2 ≤ (ChB b).card := hChB_card_nopar hb_B hnopar
    rcases funnel_dichotomy with ⟨y0, hy0, hlink, hy0_uniq⟩ | ⟨a, ha, hno_edge⟩
    · -- Subcase 4b(2): exactly one linked child y0 of b.
      -- Two unlinked children need |ChB b| ≥ 3. The doubleton is a separate cycle.
      have hChB_b_3 : 3 ≤ (ChB b).card := by
        by_contra hsmall
        have htwo : (ChB b).card = 2 := by omega
        have hrem : (ChB b \ {y0}).card = 1 := by
          have hcard := Finset.card_erase_add_one hy0
          rw [Finset.erase_eq, htwo] at hcard
          omega
        obtain ⟨y1, hy1uniq⟩ := Finset.card_eq_one.mp hrem
        have hy1mem : y1 ∈ ChB b \ {y0} := by simp [hy1uniq]
        have hy1 : y1 ∈ ChB b := (Finset.mem_sdiff.mp hy1mem).1
        have hy1_ne : y1 ≠ y0 := by simpa using (Finset.mem_sdiff.mp hy1mem).2
        obtain ⟨a0, hreach⟩ := hlink
        obtain ⟨_, ha0, x0, hx0, hy0x0⟩ := hreach
        have outer : ∀ {a x}, a ∈ A → x ∈ ChA a → ¬ G.Adj y0 x →
            ∃ w, G.Adj x w ∧ G.Adj w y1 ∧ w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B ∧
              ∀ a' ∈ A, ¬ G.Adj a' w := by
          intro a x ha hx hny0x
          have hny1 : ¬ G.Adj y1 x := fun h =>
            hy1_ne (hy0_uniq y1 hy1 ⟨a, hy1, ha, x, hx, h⟩)
          rcases short_conn ha hx hy1 with hdir | ⟨w, hxw, hwy, hwu, hwv, hwA, hwB⟩ |
            ⟨x', hx', hx'y⟩ | ⟨y', hy', hxy'⟩
          · exact (hny1 hdir.symm).elim
          · refine ⟨w, hxw, hwy, hwu, hwv, hwA, hwB, ?_⟩
            intro a' ha' haw
            have hwch : w ∈ ChA a' := by
              refine Finset.mem_sdiff.mpr ⟨(mem_neighborFinset G a' w).mpr haw, ?_⟩
              simp [hwu, hwA]
            exact hy1_ne (hy0_uniq y1 hy1 ⟨a', hy1, ha', w, hwch, hwy.symm⟩)
          · exact (hy1_ne (hy0_uniq y1 hy1 ⟨a, hy1, ha, x', hx', hx'y.symm⟩)).elim
          · have hy'eq : y' = y0 := hy0_uniq y' hy' ⟨a, hy', ha, x, hx, hxy'.symm⟩
            exact (hny0x (hy'eq ▸ hxy'.symm)).elim
        have hy0_not_y1 : ¬ G.Adj y0 y1 := by
          intro hy0y1
          obtain ⟨x1, hx1, hnx1⟩ := exists_chA_not_adj ha0 hy0
          obtain ⟨w, hx1w, hwy1, hwu, hwv, hwA, hwB, _⟩ := outer ha0 hx1 hnx1
          have hpx1 := chA_props ha0 hx1
          have hpy0 := chB_props hb_B hy0
          have hpy1 := chB_props hb_B hy1
          have hpx0 := chA_props ha0 hx0
          refine hno8 (exists_cycle_eight_of_nodup hy0y1 hwy1.symm hx1w.symm hpx1.1.symm
            (mem_A.mp ha0).1.symm huv (mem_B.mp hb_B).1 hpy0.1 ?_)
          have hy0w : y0 ≠ w := fun h => hnx1 (h.symm ▸ hx1w.symm)
          have hy0x1 : y0 ≠ x1 := fun h => chA_chB_b_disj ha0 hx1 (h.symm ▸ hy0)
          have hy0a0 : y0 ≠ a0 := fun h => hpy0.2.2.2.1 (h ▸ ha0)
          have hy1w : y1 ≠ w := hwy1.ne.symm
          have hy1x1 : y1 ≠ x1 := fun h => chA_chB_b_disj ha0 hx1 (h ▸ hy1)
          have hy1a0 : y1 ≠ a0 := fun h => hpy1.2.2.2.1 (h ▸ ha0)
          have hwa0 : w ≠ a0 := fun h => hwA (h.symm ▸ ha0)
          have hx1b : x1 ≠ b := fun h => hpx1.2.2.2.2.1 (h ▸ hb_B)
          have ha0b : a0 ≠ b := fun h => AB_disj ha0 (h ▸ hb_B)
          have hub : u ≠ b := (mem_B.mp hb_B).2.symm
          have hvb : v ≠ b := (mem_B.mp hb_B).1.ne
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨hy0y1.ne, hy0w, hy0x1, hy0a0, hpy0.2.1, hpy0.2.2.1, hpy0.1.ne.symm⟩,
            ⟨hy1w, hy1x1, hy1a0, hpy1.2.1, hpy1.2.2.1, hpy1.1.ne.symm⟩,
            ⟨hx1w.ne.symm, hwa0, hwu, hwv, fun h => hwB (h ▸ hb_B)⟩,
            ⟨hpx1.1.ne.symm, hpx1.2.1, hpx1.2.2.1, hx1b⟩,
            ⟨(mem_A.mp ha0).1.ne.symm, (mem_A.mp ha0).2, ha0b⟩,
            ⟨huv.ne, hub⟩, hvb⟩
        obtain ⟨x1, hx1, hnx1⟩ := exists_chA_not_adj ha0 hy0
        obtain ⟨w, hx1w, hwy1, hwu, hwv, hwA, hwB, hwall⟩ := outer ha0 hx1 hnx1
        have hArem : 0 < (A \ {a0}).card := by
          have h1 := le_card_sdiff_add_card A {a0}
          simp only [Finset.card_singleton] at h1
          omega
        obtain ⟨a2, ha2s⟩ := Finset.card_pos.mp hArem
        have ha2 : a2 ∈ A := (Finset.mem_sdiff.mp ha2s).1
        have ha20 : a2 ≠ a0 := by simpa using (Finset.mem_sdiff.mp ha2s).2
        have c8_cross : ∀ {x2 w2}, x2 ∈ ChA a2 → w2 ≠ w →
            G.Adj x2 w2 → G.Adj w2 y1 → w2 ≠ u → w2 ≠ v → w2 ∉ A → w2 ∉ B → False := by
          intro x2 w2 hx2 hw2ne hx2w hwy2 hwu2 hwv2 hwA2 hwB2
          have hpx1 := chA_props ha0 hx1
          have hpx2 := chA_props ha2 hx2
          have hpy1 := chB_props hb_B hy1
          refine hno8 (exists_cycle_eight_of_nodup (mem_A.mp ha0).1 hpx1.1 hx1w hwy1
            hwy2.symm hx2w.symm hpx2.1.symm (mem_A.mp ha2).1.symm ?_)
          have hau0 : G.Adj u a0 := (mem_A.mp ha0).1
          have hau2 : G.Adj u a2 := (mem_A.mp ha2).1
          have hux2 : u ≠ x2 := hpx2.2.1.symm
          have ha0w : a0 ≠ w := fun h => hwA (h.symm ▸ ha0)
          have ha0y1 : a0 ≠ y1 := fun h => hpy1.2.2.2.1 (h.symm ▸ ha0)
          have ha0w2 : a0 ≠ w2 := fun h => hwA2 (h.symm ▸ ha0)
          have ha0x2 : a0 ≠ x2 := fun h => hpx2.2.2.2.1 (h.symm ▸ ha0)
          have hx1y1 : x1 ≠ y1 := fun h => chA_chB_b_disj ha0 hx1 (h ▸ hy1)
          have hx1w2 : x1 ≠ w2 := fun h =>
            hy1_ne (hy0_uniq y1 hy1 ⟨a0, hy1, ha0, x1, hx1, (h ▸ hwy2).symm⟩)
          have hx1x2 : x1 ≠ x2 := fun h =>
            ha20 ((chA_unique (a1 := a0) (a2 := a2) (x := x1) ha0 ha2 hx1 (h ▸ hpx2.1)).symm)
          have hx1a2 : x1 ≠ a2 := fun h => hpx1.2.2.2.1 (h ▸ ha2)
          have hwx2 : w ≠ x2 := fun h =>
            hy1_ne (hy0_uniq y1 hy1 ⟨a2, hy1, ha2, x2, hx2, (h ▸ hwy1).symm⟩)
          have hwa2 : w ≠ a2 := fun h => hwA (h.symm ▸ ha2)
          have hy1x2 : y1 ≠ x2 := fun h => chA_chB_b_disj ha2 hx2 (h ▸ hy1)
          have hy1a2 : y1 ≠ a2 := fun h => hpy1.2.2.2.1 (h ▸ ha2)
          have hw2a2 : w2 ≠ a2 := fun h => hwA2 (h.symm ▸ ha2)
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
          exact ⟨⟨hau0.ne, hpx1.2.1.symm, hwu.symm, hpy1.2.1.symm, hwu2.symm, hux2, hau2.ne⟩,
            ⟨hpx1.1.ne, ha0w, ha0y1, ha0w2, ha0x2, ha20.symm⟩,
            ⟨hx1w.ne, hx1y1, hx1w2, hx1x2, hx1a2⟩,
            ⟨hwy1.ne, hw2ne.symm, hwx2, hwa2⟩,
            ⟨hwy2.ne.symm, hy1x2, hy1a2⟩,
            ⟨hx2w.ne.symm, hw2a2⟩, hpx2.1.ne.symm⟩
        by_cases hhit : ∃ x ∈ ChA a2, G.Adj y0 x
        · obtain ⟨x3, hx3, hx3y0⟩ := hhit
          obtain ⟨x2, hx2, hnx2⟩ := exists_chA_not_adj ha2 hy0
          obtain ⟨w2, hx2w, hw2y, hwu2, hwv2, hwA2, hwB2, _⟩ := outer ha2 hx2 hnx2
          by_cases hw2w : w2 = w
          · subst hw2w
            have hpx0 := chA_props ha0 hx0
            have hpx1 := chA_props ha0 hx1
            have hpx2 := chA_props ha2 hx2
            have hpx3 := chA_props ha2 hx3
            have hpy0 := chB_props hb_B hy0
            refine hno8 (exists_cycle_eight_of_nodup hy0x0 hpx0.1.symm hpx1.1 hx1w hx2w.symm
              hpx2.1.symm hpx3.1 hx3y0.symm ?_)
            have hy0a0 : y0 ≠ a0 := fun h => hpy0.2.2.2.1 (h ▸ ha0)
            have hy0x1 : y0 ≠ x1 := fun h => chA_chB_b_disj ha0 hx1 (h.symm ▸ hy0)
            have hy0w : y0 ≠ w2 := fun h => hnx1 (h.symm ▸ hx1w.symm)
            have hy0x2 : y0 ≠ x2 := fun h => chA_chB_b_disj ha2 hx2 (h ▸ hy0)
            have hy0a2 : y0 ≠ a2 := fun h => hpy0.2.2.2.1 (h ▸ ha2)
            have hx0x1 : x0 ≠ x1 := fun h => hnx1 (h.symm ▸ hy0x0)
            have hx0w : x0 ≠ w2 := fun h =>
              hy1_ne (hy0_uniq y1 hy1 ⟨a0, hy1, ha0, x0, hx0, (h.symm ▸ hw2y).symm⟩)
            have hx0x2 : x0 ≠ x2 := fun h =>
              ha20 ((chA_unique (a1 := a0) (a2 := a2) (x := x0) ha0 ha2 hx0 (h ▸ hpx2.1)).symm)
            have hx0a2 : x0 ≠ a2 := fun h => hpx0.2.2.2.1 (h ▸ ha2)
            have hx0x3 : x0 ≠ x3 := fun h =>
              ha20 ((chA_unique (a1 := a0) (a2 := a2) (x := x0) ha0 ha2 hx0 (h ▸ hpx3.1)).symm)
            have ha0w : a0 ≠ w2 := fun h => hwA2 (h ▸ ha0)
            have ha0x2 : a0 ≠ x2 := fun h => hpx2.2.2.2.1 (h.symm ▸ ha0)
            have ha0x3 : a0 ≠ x3 := fun h => hpx3.2.2.2.1 (h.symm ▸ ha0)
            have hx1w2 : x1 ≠ w2 := hx1w.ne
            have hx1x2 : x1 ≠ x2 := fun h =>
              ha20 ((chA_unique (a1 := a0) (a2 := a2) (x := x1) ha0 ha2 hx1 (h ▸ hpx2.1)).symm)
            have hx1a2 : x1 ≠ a2 := fun h => hpx1.2.2.2.1 (h ▸ ha2)
            have hx1x3 : x1 ≠ x3 := fun h =>
              ha20 ((chA_unique (a1 := a0) (a2 := a2) (x := x1) ha0 ha2 hx1 (h ▸ hpx3.1)).symm)
            have hw2x2 : w2 ≠ x2 := hx2w.ne.symm
            have hw2a2 : w2 ≠ a2 := fun h => hwA2 (h.symm ▸ ha2)
            have hw2x3 : w2 ≠ x3 := fun h =>
              hy1_ne (hy0_uniq y1 hy1 ⟨a2, hy1, ha2, x3, hx3, (h.symm ▸ hw2y).symm⟩)
            have hx23 : x2 ≠ x3 := fun h => hnx2 (h.symm ▸ hx3y0)
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
              List.nodup_nil, and_true, not_false_eq_true, ← ne_eq]
            exact ⟨⟨hy0x0.ne, hy0a0, hy0x1, hy0w, hy0x2, hy0a2, hx3y0.ne⟩,
              ⟨hpx0.1.ne.symm, hx0x1, hx0w, hx0x2, hx0a2, hx0x3⟩,
              ⟨hpx1.1.ne, ha0w, ha0x2, ha20.symm, ha0x3⟩,
              ⟨hx1w2, hx1x2, hx1a2, hx1x3⟩,
              ⟨hw2x2, hw2a2, hw2x3⟩,
              ⟨hpx2.1.ne.symm, hx23⟩, hpx3.1.ne⟩
          · exact c8_cross hx2 hw2w hx2w hw2y hwu2 hwv2 hwA2 hwB2
        · obtain ⟨x2, hx2, x3, hx3, hx23⟩ := exists_two_of_two_le_card (hChA_card ha2)
          have hnx2 : ¬ G.Adj y0 x2 := fun h => hhit ⟨x2, hx2, h⟩
          have hnx3 : ¬ G.Adj y0 x3 := fun h => hhit ⟨x3, hx3, h⟩
          obtain ⟨w2, hx2w, hw2y, hwu2, hwv2, hwA2, hwB2, _⟩ := outer ha2 hx2 hnx2
          obtain ⟨w3, hx3w, hw3y, hwu3, hwv3, hwA3, hwB3, _⟩ := outer ha2 hx3 hnx3
          have hw23 : w2 ≠ w3 := by
            rintro rfl
            have hpx2 := chA_props ha2 hx2
            have hpx3 := chA_props ha2 hx3
            have ha2w : a2 ≠ w2 := fun h => hwA2 (h.symm ▸ ha2)
            exact hno4 (exists_cycle_four_of_nodup hpx2.1.symm hpx3.1 hx3w hx2w.symm
              hx23 ha2w)
          by_cases hw2w : w2 = w
          · have hw3w : w3 ≠ w := fun h => hw23 (hw2w.trans h.symm)
            exact c8_cross hx3 hw3w hx3w hw3y hwu3 hwv3 hwA3 hwB3
          · exact c8_cross hx2 hw2w hx2w hw2y hwu2 hwv2 hwA2 hwB2
      obtain ⟨a1, ha1, a2, ha2, ha12⟩ := exists_two_of_two_le_card (by omega : 2 ≤ A.card)
      obtain ⟨x1, hx1, hny0x1⟩ := exists_chA_not_adj ha1 hy0
      obtain ⟨x2, hx2, hny0x2⟩ := exists_chA_not_adj ha2 hy0
      have hy_rem_2 : 2 ≤ (ChB b \ {y0}).card := by
        have h1 := le_card_sdiff_add_card (ChB b) {y0}
        simp only [Finset.card_singleton] at h1
        omega
      obtain ⟨y1, hy1_s, y2, hy2_s, hy12⟩ := exists_two_of_two_le_card hy_rem_2
      have hy1 : y1 ∈ ChB b := (Finset.mem_sdiff.mp hy1_s).1
      have hy1_ne : y1 ≠ y0 := by simpa using (Finset.mem_sdiff.mp hy1_s).2
      have hy2 : y2 ∈ ChB b := (Finset.mem_sdiff.mp hy2_s).1
      have hy2_ne : y2 ≠ y0 := by simpa using (Finset.mem_sdiff.mp hy2_s).2
      -- For each i ∈ {1, 2} and j ∈ {1, 2}, obtain common outer neighbor w_{ij}
      have get_w : ∀ {ai xi yj}, ai ∈ A → xi ∈ ChA ai → ¬ G.Adj y0 xi →
          yj ∈ ChB b → yj ≠ y0 →
          ∃ w : V, G.Adj xi w ∧ G.Adj w yj ∧ w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B := by
        intro ai xi yj hai hxi hny0xi hyj hyj_ne
        rcases short_conn hai hxi hyj with h1 | hw | ⟨x', hx', hx'y⟩ | ⟨y', hy', hxy'⟩
        · exact (hyj_ne (hy0_uniq yj hyj ⟨ai, hyj, hai, xi, hxi, h1.symm⟩)).elim
        · exact hw
        · exact (hyj_ne (hy0_uniq yj hyj ⟨ai, hyj, hai, x', hx', hx'y.symm⟩)).elim
        · have hy'eq : y' = y0 := hy0_uniq y' hy' ⟨ai, hy', hai, xi, hxi, hxy'.symm⟩
          exact (hny0xi (hy'eq ▸ hxy'.symm)).elim
      -- Show w_{1j} = w_{2j} for any unlinked yj ∈ ChB b
      have hpx1 := chA_props ha1 hx1
      have hpx2 := chA_props ha2 hx2
      have hx12 : x1 ≠ x2 := fun h => ha12 (chA_unique ha1 ha2 hx1 (h ▸ hpx2.1))
      have common_w : ∀ {yj}, yj ∈ ChB b → yj ≠ y0 →
          ∃ w : V, G.Adj x1 w ∧ G.Adj x2 w ∧ G.Adj w yj ∧ w ∉ B := by
        intro yj hyj hyj_ne
        obtain ⟨w1, hx1w1, hw1y, hw1u, _, hw1A, hw1B⟩ := get_w ha1 hx1 hny0x1 hyj hyj_ne
        obtain ⟨w2, hx2w2, hw2y, hw2u, _, hw2A, _⟩ := get_w ha2 hx2 hny0x2 hyj hyj_ne
        have hw12 : w1 = w2 := by
          by_contra hne
          have hpy := chB_props hb_B hyj
          have hau1 : G.Adj u a1 := (mem_A.mp ha1).1
          have hau2 : G.Adj u a2 := (mem_A.mp ha2).1
          have hx1y : x1 ≠ yj := fun h => chA_chB_b_disj ha1 hx1 (h ▸ hyj)
          have hx2y : x2 ≠ yj := fun h => chA_chB_b_disj ha2 hx2 (h ▸ hyj)
          have hw1x2 : w1 ≠ x2 := fun h =>
            hyj_ne (hy0_uniq yj hyj ⟨a2, hyj, ha2, x2, hx2, h ▸ hw1y.symm⟩)
          have hw2x1 : w2 ≠ x1 := fun h =>
            hyj_ne (hy0_uniq yj hyj ⟨a1, hyj, ha1, x1, hx1, h ▸ hw2y.symm⟩)
          have hx1a2 : x1 ≠ a2 := fun h => hpx1.2.2.2.1 (h ▸ ha2)
          have hx2a1 : x2 ≠ a1 := fun h => hpx2.2.2.2.1 (h ▸ ha1)
          have hw1a1 : w1 ≠ a1 := fun h => hw1A (h ▸ ha1)
          have hw1a2 : w1 ≠ a2 := fun h => hw1A (h ▸ ha2)
          have hw2a1 : w2 ≠ a1 := fun h => hw2A (h ▸ ha1)
          have hw2a2 : w2 ≠ a2 := fun h => hw2A (h ▸ ha2)
          have hya1 : yj ≠ a1 := fun h => hpy.2.2.2.1 (h ▸ ha1)
          have hya2 : yj ≠ a2 := fun h => hpy.2.2.2.1 (h ▸ ha2)
          -- Cycle: x1 - w1 - yj - w2 - x2 - a2 - u - a1 - x1
          refine hno8 (exists_cycle_eight_of_nodup hx1w1 hw1y hw2y.symm hx2w2.symm
            hpx2.1.symm hau2.symm hau1 hpx1.1 ?_)
          simp [hx1w1.ne, hx1y, hw2x1.symm, hx12, hx1a2, hpx1.2.1, hpx1.1.ne.symm,
            hw1y.ne, hne, hw1x2, hw1a2, hw1u, hw1a1,
            hw2y.ne.symm, hx2y.symm, hya2, hpy.2.1, hya1,
            hx2w2.ne.symm, hw2a2, hw2u, hw2a1,
            hpx2.1.ne.symm, hpx2.2.1, hx2a1,
            hau2.ne.symm, ha12.symm, hau1.ne]
        subst hw12
        exact ⟨w1, hx1w1, hx2w2, hw1y, hw1B⟩
      obtain ⟨w1, hx1w1, hx2w1, hw1y1, hw1B⟩ := common_w hy1 hy1_ne
      obtain ⟨w2, hx1w2, hx2w2, hw2y2, _⟩ := common_w hy2 hy2_ne
      have hw12 : w1 ≠ w2 := by
        rintro rfl
        have hw1b : w1 ≠ b := fun h => hw1B (h ▸ hb_B)
        exact hw1b (eq_of_common_neighbors hno4 hy12 hw1y1.symm hw2y2.symm
          (chB_props hb_B hy1).1.symm (chB_props hb_B hy2).1.symm)
      exact hw12 (eq_of_common_neighbors hno4 hx12 hx1w1 hx2w1 hx1w2 hx2w2)
    · -- Subcase 4b(1): number of linked children ≠ 1, so no edge between ChA a and ChB b
      obtain ⟨x1, hx1, x2, hx2, hx12⟩ := exists_two_of_two_le_card (hChA_card ha)
      obtain ⟨y1, hy1, y2, hy2, hy12⟩ := exists_two_of_two_le_card (by omega : 2 ≤ (ChB b).card)
      have get_w : ∀ {xi yj}, xi ∈ ChA a → yj ∈ ChB b →
          ∃ w : V, G.Adj xi w ∧ G.Adj w yj ∧ w ≠ u ∧ w ≠ v ∧ w ∉ A ∧ w ∉ B := by
        intro xi yj hxi hyj
        rcases short_conn ha hxi hyj with h1 | hw | ⟨x', hx', hx'y⟩ | ⟨y', hy', hxy'⟩
        · exact (hno_edge yj hyj xi hxi h1.symm).elim
        · exact hw
        · exact (hno_edge yj hyj x' hx' hx'y.symm).elim
        · exact (hno_edge y' hy' xi hxi hxy'.symm).elim
      obtain ⟨w1, hx1w1, hw1y1, _, _, hw1A, hw1B⟩ := get_w hx1 hy1
      obtain ⟨w2, hx2w2, hw2y2, _, _, hw2A, hw2B⟩ := get_w hx2 hy2
      have hpx1 := chA_props ha hx1
      have hpx2 := chA_props ha hx2
      have hpy1 := chB_props hb_B hy1
      have hpy2 := chB_props hb_B hy2
      have hw12 : w1 ≠ w2 := by
        rintro rfl
        have hw1a : w1 ≠ a := fun h => hw1A (h ▸ ha)
        exact hw1a (eq_of_common_neighbors hno4 hx12 hx1w1 hx2w2 hpx1.1.symm hpx2.1.symm)
      have hw1x2 : w1 ≠ x2 := fun h => hno_edge y1 hy1 x2 hx2 (h ▸ hw1y1.symm)
      have hw1y2 : w1 ≠ y2 := fun h => hno_edge y2 hy2 x1 hx1 (h ▸ hx1w1.symm)
      have hw2x1 : w2 ≠ x1 := fun h => hno_edge y2 hy2 x1 hx1 (h ▸ hw2y2.symm)
      have hw2y1 : w2 ≠ y1 := fun h => hno_edge y1 hy1 x2 hx2 (h ▸ hx2w2.symm)
      have hx1y1 : x1 ≠ y1 := fun h => chA_chB_b_disj ha hx1 (h ▸ hy1)
      have hx1y2 : x1 ≠ y2 := fun h => chA_chB_b_disj ha hx1 (h ▸ hy2)
      have hx2y1 : x2 ≠ y1 := fun h => chA_chB_b_disj ha hx2 (h ▸ hy1)
      have hx2y2 : x2 ≠ y2 := fun h => chA_chB_b_disj ha hx2 (h ▸ hy2)
      have hab : a ≠ b := fun h => AB_disj ha (h ▸ hb_B)
      have haw1 : a ≠ w1 := fun h => hw1A (h ▸ ha)
      have haw2 : a ≠ w2 := fun h => hw2A (h ▸ ha)
      have hay1 : a ≠ y1 := fun h => hpy1.2.2.2.1 (h ▸ ha)
      have hay2 : a ≠ y2 := fun h => hpy2.2.2.2.1 (h ▸ ha)
      have hbx1 : b ≠ x1 := fun h => hpx1.2.2.2.2.1 (h ▸ hb_B)
      have hbx2 : b ≠ x2 := fun h => hpx2.2.2.2.2.1 (h ▸ hb_B)
      have hbw1 : b ≠ w1 := fun h => hw1B (h ▸ hb_B)
      have hbw2 : b ≠ w2 := fun h => hw2B (h ▸ hb_B)
      -- Cycle: a - x1 - w1 - y1 - b - y2 - w2 - x2 - a
      refine hno8 (exists_cycle_eight_of_nodup hpx1.1 hx1w1 hw1y1 hpy1.1.symm
        hpy2.1 hw2y2.symm hx2w2.symm hpx2.1.symm ?_)
      simp [hpx1.1.ne, haw1, hay1, hab, hay2, haw2, hpx2.1.ne,
        hx1w1.ne, hx1y1, hbx1.symm, hx1y2, hw2x1.symm, hx12,
        hw1y1.ne, hbw1.symm, hw1y2, hw12, hw1x2,
        hpy1.1.ne.symm, hy12, hw2y1.symm, hx2y1.symm,
        hpy2.1.ne, hbw2, hbx2,
        hw2y2.ne.symm, hx2y2.symm, hx2w2.ne.symm]

/-- **Case 2:** Some edge `u ~ v` lies in no triangle. -/
private lemma case2_edge_of_degrees
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    (hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x)
    (hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x)
    (hdegASwap : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x)
    (hdegBSwap : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)) :
    False := by
  have : Nonempty V := ⟨u⟩
  set A : Finset V := G.neighborFinset u \ {v}
  set B : Finset V := G.neighborFinset v \ {u}
  let ChA : V → Finset V := fun a => G.neighborFinset a \ insert u A
  let ChB : V → Finset V := fun b => G.neighborFinset b \ insert v B
  let BridgeLabel : V → V → Prop := fun a b =>
    a ∈ A ∧ b ∈ B ∧ ∃ z : V, z ∈ ChA a ∧ z ∈ ChB b
  have mem_A : ∀ {a}, a ∈ A ↔ G.Adj u a ∧ a ≠ v := by
    intro a; simp [A, mem_neighborFinset]
  have mem_B : ∀ {b}, b ∈ B ↔ G.Adj v b ∧ b ≠ u := by
    intro b; simp [B, mem_neighborFinset]
  have AB_disj : ∀ {x}, x ∈ A → x ∉ B := fun hxA hxB =>
    hnotri _ ⟨(mem_A.mp hxA).1, (mem_B.mp hxB).1⟩
  have hshare : ∀ a1 b1 a2 b2, BridgeLabel a1 b1 → BridgeLabel a2 b2 → a1 = a2 ∨ b1 = b2 := by
    intro a1 b1 a2 b2 ⟨ha1, hb1, z1, hz1A, hz1B⟩ ⟨ha2, hb2, z2, hz2A, hz2B⟩
    by_contra h
    have ha12 : a1 ≠ a2 := fun h' => h (Or.inl h')
    have hb12 : b1 ≠ b2 := fun h' => h (Or.inr h')
    have ha1z1 : G.Adj a1 z1 := (mem_neighborFinset G a1 z1).mp (Finset.mem_sdiff.mp hz1A).1
    have hb1z1 : G.Adj b1 z1 := (mem_neighborFinset G b1 z1).mp (Finset.mem_sdiff.mp hz1B).1
    have ha2z2 : G.Adj a2 z2 := (mem_neighborFinset G a2 z2).mp (Finset.mem_sdiff.mp hz2A).1
    have hb2z2 : G.Adj b2 z2 := (mem_neighborFinset G b2 z2).mp (Finset.mem_sdiff.mp hz2B).1
    have hz1_notA : z1 ≠ u ∧ z1 ∉ A := by simpa using (Finset.mem_sdiff.mp hz1A).2
    have hz1_notB : z1 ≠ v ∧ z1 ∉ B := by simpa using (Finset.mem_sdiff.mp hz1B).2
    have hz2_notA : z2 ≠ u ∧ z2 ∉ A := by simpa using (Finset.mem_sdiff.mp hz2A).2
    have hz2_notB : z2 ≠ v ∧ z2 ∉ B := by simpa using (Finset.mem_sdiff.mp hz2B).2
    have hz12 : z1 ≠ z2 := by
      rintro rfl
      exact ha12 (eq_of_common_neighbors hno4 hz1_notA.1.symm
        (mem_A.mp ha1).1 ha1z1.symm (mem_A.mp ha2).1 ha2z2.symm)
    have hau1 : G.Adj u a1 := (mem_A.mp ha1).1
    have hau2 : G.Adj u a2 := (mem_A.mp ha2).1
    have hvb1 : G.Adj v b1 := (mem_B.mp hb1).1
    have hvb2 : G.Adj v b2 := (mem_B.mp hb2).1
    -- Cycle: u - a1 - z1 - b1 - v - b2 - z2 - a2 - u
    refine hno8 (exists_cycle_eight_of_nodup hau1 ha1z1 hb1z1.symm hvb1.symm
      hvb2 hb2z2 ha2z2.symm hau2.symm ?_)
    have ha1b1 : a1 ≠ b1 := fun heq => AB_disj ha1 (heq ▸ hb1)
    have ha1b2 : a1 ≠ b2 := fun heq => AB_disj ha1 (heq ▸ hb2)
    have ha2b1 : a2 ≠ b1 := fun heq => AB_disj ha2 (heq ▸ hb1)
    have ha2b2 : a2 ≠ b2 := fun heq => AB_disj ha2 (heq ▸ hb2)
    have hz1a2 : z1 ≠ a2 := fun heq => hz1_notA.2 (heq ▸ ha2)
    have hz1b2 : z1 ≠ b2 := fun heq => hz1_notB.2 (heq ▸ hb2)
    have hz2a1 : z2 ≠ a1 := fun heq => hz2_notA.2 (heq ▸ ha1)
    have hz2b1 : z2 ≠ b1 := fun heq => hz2_notB.2 (heq ▸ hb1)
    simp [hau1.ne, hz1_notA.1.symm, (mem_B.mp hb1).2.symm, huv.ne, (mem_B.mp hb2).2.symm,
      hz2_notA.1.symm, hau2.ne,
      ha1z1.ne, ha1b1, (mem_A.mp ha1).2, ha1b2, hz2a1.symm, ha12,
      hb1z1.ne.symm, hz1_notB.1, hz1b2, hz12, hz1a2,
      hvb1.ne.symm, hb12, hz2b1.symm, ha2b1.symm,
      hvb2.ne, hz2_notB.1.symm, (mem_A.mp ha2).2.symm,
      hb2z2.ne, ha2b2.symm, ha2z2.ne.symm]
  have hA_pos : 0 < A.card := by
    have h1 : (G.neighborFinset u).card ≤ A.card + ({v} : Finset V).card :=
      le_card_sdiff_add_card (G.neighborFinset u) {v}
    have h2 : 3 ≤ (G.neighborFinset u).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdu
    simp only [Finset.card_singleton] at h1
    omega
  have hB_pos : 0 < B.card := by
    have h1 : (G.neighborFinset v).card ≤ B.card + ({u} : Finset V).card :=
      le_card_sdiff_add_card (G.neighborFinset v) {u}
    have h2 : 3 ≤ (G.neighborFinset v).card := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdv
    simp only [Finset.card_singleton] at h1
    omega
  have hduSwap : 3 ≤ G.degree v := hdv
  have hdvSwap : 3 ≤ G.degree u := hdu
  rcases star_of_pairwise_share_coord BridgeLabel hshare with ⟨a0, ha0⟩ | ⟨b0, hb0⟩
  · -- All bridges share first coordinate a0: swap u and v
    by_cases ha0A : a0 ∈ A
    · exact case2_oriented hdiam hno4 hno8 huv.symm hduSwap hdvSwap
        hdegASwap hdegBSwap
        (fun t ⟨hvt, hut⟩ => hnotri t ⟨hut, hvt⟩) a0 ha0A
        (fun b hb a ha z hzB hzA => ha0 a b ⟨ha, hb, z, hzA, hzB⟩)
    · -- No bridges at all; pick any astar ∈ A and swap u and v
      obtain ⟨astar, hastar⟩ := Finset.card_pos.mp hA_pos
      exact case2_oriented hdiam hno4 hno8 huv.symm hduSwap hdvSwap
        hdegASwap hdegBSwap
        (fun t ⟨hvt, hut⟩ => hnotri t ⟨hut, hvt⟩) astar hastar
        (fun b hb a ha z hzB hzA => (ha0A (ha0 a b ⟨ha, hb, z, hzA, hzB⟩ ▸ ha)).elim)
  · -- All bridges share second coordinate b0
    by_cases hb0B : b0 ∈ B
    · exact case2_oriented hdiam hno4 hno8 huv hdu hdv hdegA hdegB hnotri b0 hb0B
        (fun a ha b hb z hzA hzB => hb0 a b ⟨ha, hb, z, hzA, hzB⟩)
    · -- No bridges at all; pick any bstar ∈ B
      obtain ⟨bstar, hbstar⟩ := Finset.card_pos.mp hB_pos
      exact case2_oriented hdiam hno4 hno8 huv hdu hdv hdegA hdegB hnotri bstar hbstar
        (fun a ha b hb z hzA hzB => (hb0B (hb0 a b ⟨ha, hb, z, hzA, hzB⟩ ▸ hb)).elim)

/-- The degree-4 form of a triangle-free edge, recovered from the degree facts. -/
private lemma case2_edge_not_in_triangle
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    (hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4)
    (hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hside : ∀ x : V, (G.Adj u x ∧ x ≠ v) ∨ (G.Adj v x ∧ x ≠ u) → 4 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)) :
    False := by
  exact case2_edge_of_degrees hdiam hno4 hno8 huv hdu hdv
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inl ⟨hx, hne⟩)
      omega)
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inr ⟨hx, hne⟩)
      omega)
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inr ⟨hx, hne⟩)
      omega)
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inl ⟨hx, hne⟩)
      omega)
    hnotri

end Case2

section MainTheorems

variable {V : Type*} [Fintype V]

/-- **Main Theorem (distance form):** Every finite simple graph with minimum degree at least 4
and all pairwise extended distances at most 3 contains a simple cycle of length 4 or 8. -/
theorem exists_cycle_four_or_eight_of_edist_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 4)
    (hdiam : ∀ u v : V, G.edist u v ≤ 3) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  have hne : Nonempty V := by
    by_contra h
    have : IsEmpty V := not_nonempty_iff.mp h
    have h0 : G.minDegree = 0 := by simp [SimpleGraph.minDegree]
    omega
  have hdeg : ∀ v : V, 4 ≤ G.degree v := fun v => le_trans hmin (G.minDegree_le_degree v)
  by_contra hno
  have hno4 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨v, c, hc, hlen⟩
    exact hno ⟨v, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨v, c, hc, hlen⟩
    exact hno ⟨v, c, hc, Or.inr hlen⟩
  by_cases htri : ∀ u v : V, G.Adj u v → ∃ t : V, G.Adj u t ∧ G.Adj v t
  · exact case1_all_edges_in_triangle hdeg hdiam hno4 hno8 htri
  · have hex : ∃ u v : V, G.Adj u v ∧ ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t) := by
      by_contra h
      apply htri
      intro u v huv
      by_contra ht
      exact h ⟨u, v, huv, fun t h' => ht ⟨t, h'⟩⟩
    obtain ⟨u, v, huv, hnotri⟩ := hex
    exact case2_edge_not_in_triangle hdiam hno4 hno8 huv
      (by have h4 := hdeg u; omega) (by have h4 := hdeg v; omega) (fun x _ => hdeg x) hnotri

/-- A triangle-free edge whose endpoints and all of their neighbours have degree at least 4
still forces a 4-cycle or an 8-cycle when every distance is at most 3. Degree-3 vertices
may occur farther from that edge. -/
theorem exists_cycle_four_or_eight_of_shielded_edge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    {u v : V} (huv : G.Adj u v)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (hdegN : ∀ x : V, G.Adj u x ∨ G.Adj v x → 4 ≤ G.degree x) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inr hlen⟩
  exact case2_edge_not_in_triangle hdiam hno4 hno8 huv
    (by have h4 := hdegN u (Or.inr huv.symm); omega)
    (by have h4 := hdegN v (Or.inl huv); omega)
    (fun x hx => hdegN x (hx.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))) hnotri

/-- A triangle-free edge forces a 4-cycle or an 8-cycle when every distance is at most 3,
both endpoints have degree at least 3, and every other neighbour of either endpoint has
degree at least 4. -/
theorem exists_cycle_four_or_eight_of_loose_edge
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hside : ∀ x : V, (G.Adj u x ∧ x ≠ v) ∨ (G.Adj v x ∧ x ≠ u) → 4 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inr hlen⟩
  exact case2_edge_not_in_triangle hdiam hno4 hno8 huv hdu hdv hside hnotri

/-- A triangle-free edge whose endpoints and their neighbours have degree at least 3
forces a 4-cycle or an 8-cycle when every distance is at most 3. -/
theorem exists_cycle_four_or_eight_of_two_partner_sides
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x)
    (hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inr hlen⟩
  exact case2_edge_of_degrees hdiam hno4 hno8 huv hdu hdv hdegA hdegB hdegB hdegA hnotri

/-- Neighbours of either end may have degree 3. Every bridge meets one fixed
neighbour of `v`. Every distance is at most 3. -/
theorem exists_cycle_four_or_eight_of_independent_side
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x)
    (hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (bstar : V) (hbstar : bstar ∈ G.neighborFinset v \ {u})
    (hpin : ∀ a ∈ G.neighborFinset u \ {v}, ∀ b ∈ G.neighborFinset v \ {u},
      ∀ z ∈ G.neighborFinset a \ insert u (G.neighborFinset u \ {v}),
        z ∈ G.neighborFinset b \ insert v (G.neighborFinset v \ {u}) → b = bstar) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inr hlen⟩
  exact case2_oriented hdiam hno4 hno8 huv hdu hdv hdegA hdegB hnotri bstar hbstar hpin

/-- One end of a triangle-free edge may have degree 3 when every proper neighbour of
either end has degree at least 4, the other end has degree at least 4, and every
bridge between the two neighbourhoods is attached to one fixed neighbour of the
higher-degree end. -/
theorem exists_cycle_four_or_eight_of_pinned_bridge
    (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    (hdiam : ∀ x y : V, G.edist x y ≤ 3)
    {u v : V} (huv : G.Adj u v)
    (hdu : 3 ≤ G.degree u) (hdv : 3 ≤ G.degree v)
    (hside : ∀ x : V, (G.Adj u x ∧ x ≠ v) ∨ (G.Adj v x ∧ x ≠ u) → 4 ≤ G.degree x)
    (hnotri : ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t))
    (bstar : V) (hbstar : bstar ∈ G.neighborFinset v \ {u})
    (hpin : ∀ a ∈ G.neighborFinset u \ {v}, ∀ b ∈ G.neighborFinset v \ {u},
      ∀ z ∈ G.neighborFinset a \ insert u (G.neighborFinset u \ {v}),
        z ∈ G.neighborFinset b \ insert v (G.neighborFinset v \ {u}) → b = bstar) :
    ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  classical
  by_contra hno
  have hno4 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 4 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inl hlen⟩
  have hno8 : ¬ ∃ (w : V) (c : G.Walk w w), c.IsCycle ∧ c.length = 8 := by
    rintro ⟨w, c, hc, hlen⟩
    exact hno ⟨w, c, hc, Or.inr hlen⟩
  exact case2_oriented hdiam hno4 hno8 huv hdu hdv
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inl ⟨hx, hne⟩)
      omega)
    (fun x hx hne => by
      have h4 : 4 ≤ G.degree x := hside x (Or.inr ⟨hx, hne⟩)
      omega)
    hnotri bstar hbstar hpin

/-- **Main Theorem (extended diameter form):** Every finite simple graph with `G.minDegree ≥ 4`
and `G.ediam ≤ 3` contains a simple cycle of length 4 or 8. -/
theorem exists_cycle_four_or_eight_of_ediam_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 4)
    (hediam : G.ediam ≤ 3) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) :=
  exists_cycle_four_or_eight_of_edist_le_three G hmin (G.ediam_le_iff.mp hediam)

/-- **Main Theorem (connected + `diam ≤ 3` form):** Every connected finite simple graph with
`G.minDegree ≥ 4` and `G.diam ≤ 3` contains a simple cycle of length 4 or 8. -/
theorem exists_cycle_four_or_eight_of_connected_diam_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 4)
    (hconn : G.Connected)
    (hdiam : G.diam ≤ 3) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ (c.length = 4 ∨ c.length = 8) := by
  have : Nonempty V := hconn.nonempty
  have hne_top : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hconn
  have hediam : G.ediam ≤ 3 := by
    cases h : G.ediam with
    | top => exact (hne_top h).elim
    | coe n =>
      have hn : n ≤ 3 := by simpa [SimpleGraph.diam, h] using hdiam
      exact Nat.cast_le.mpr hn
  exact exists_cycle_four_or_eight_of_ediam_le_three G hmin hediam

/-- **Erdős–Gyárfás Corollary (`ediam ≤ 3`):** Every finite simple graph with `G.minDegree ≥ 4`
and `G.ediam ≤ 3` satisfies the conclusion of Erdős Problem #64 (`∃ k ≥ 2`, cycle of length `2^k`). -/
theorem erdos_64_of_minDegree_ge_four_ediam_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 4)
    (hediam : G.ediam ≤ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨v, c, hc, hlen | hlen⟩ := exists_cycle_four_or_eight_of_ediam_le_three G hmin hediam
  · exact ⟨2, v, c, le_rfl, hc, by simpa using hlen⟩
  · exact ⟨3, v, c, by omega, hc, by simpa using hlen⟩

/-- **Erdős–Gyárfás Corollary (`Connected ∧ diam ≤ 3`):** Every connected finite simple graph with
`G.minDegree ≥ 4` and `G.diam ≤ 3` satisfies the conclusion of Erdős Problem #64. -/
theorem erdos_64_of_minDegree_ge_four_connected_diam_le_three
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree ≥ 4)
    (hconn : G.Connected)
    (hdiam : G.diam ≤ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), k ≥ 2 ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨v, c, hc, hlen | hlen⟩ :=
    exists_cycle_four_or_eight_of_connected_diam_le_three G hmin hconn hdiam
  · exact ⟨2, v, c, le_rfl, hc, by simpa using hlen⟩
  · exact ⟨3, v, c, by omega, hc, by simpa using hlen⟩

end MainTheorems

/-- Three distinct neighbors of a degree-3 vertex cannot all complete a
triangle unless two of them close a 4-cycle through that vertex. -/
theorem c4_of_degree_three_triangulated
    {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] {x : V}
    (hdeg : G.degree x = 3)
    (htri : ∀ ⦃u v : V⦄, G.Adj u v → ∃ t : V, G.Adj u t ∧ G.Adj v t) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  classical
  have hcard : (G.neighborFinset x).card = 3 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  obtain ⟨n1, hn1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x).card)
  obtain ⟨n2, hn2, hn21⟩ :=
    Finset.exists_mem_ne (by omega : 1 < (G.neighborFinset x).card) n1
  have hn2e : n2 ∈ (G.neighborFinset x).erase n1 := Finset.mem_erase.mpr ⟨hn21, hn2⟩
  have hrest : 0 < (((G.neighborFinset x).erase n1).erase n2).card := by
    rw [Finset.card_erase_of_mem hn2e, Finset.card_erase_of_mem hn1]
    omega
  obtain ⟨n3, hn3⟩ := Finset.card_pos.mp hrest
  have hn3e := Finset.mem_of_mem_erase hn3
  have hn3m := Finset.mem_of_mem_erase hn3e
  have hx1 : G.Adj x n1 := (mem_neighborFinset G x n1).mp hn1
  have hx2 : G.Adj x n2 := (mem_neighborFinset G x n2).mp hn2
  have hx3 : G.Adj x n3 := (mem_neighborFinset G x n3).mp hn3m
  have h12 : n1 ≠ n2 := hn21.symm
  have h13 : n1 ≠ n3 := ((Finset.mem_erase.mp hn3e).1).symm
  have h23 : n2 ≠ n3 := ((Finset.mem_erase.mp hn3).1).symm
  have honly : ({n1, n2, n3} : Finset V) = G.neighborFinset x := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hn1
      · exact hn2
      · exact hn3m
    · have hcard3 : ({n1, n2, n3} : Finset V).card = 3 := by
        have h1_out : n1 ∉ ({n2, n3} : Finset V) := by simp [h12, h13]
        have h2_out : n2 ∉ ({n3} : Finset V) := by simp [h23]
        rw [Finset.card_insert_of_notMem h1_out, Finset.card_insert_of_notMem h2_out,
          Finset.card_singleton]
      omega
  obtain ⟨p, hxp, h1p⟩ := htri hx1
  have hp_mem : p ∈ ({n1, n2, n3} : Finset V) := by
    rw [honly]
    exact (mem_neighborFinset G x p).mpr hxp
  have hp_ne : p ≠ n1 := h1p.ne.symm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp_mem
  rcases hp_mem with hp | hp | hp
  · exact (hp_ne hp).elim
  · have h12e : G.Adj n1 n2 := by simpa [hp] using h1p
    obtain ⟨q, hxq, h3q⟩ := htri hx3
    have hq_mem : q ∈ ({n1, n2, n3} : Finset V) := by
      rw [honly]
      exact (mem_neighborFinset G x q).mpr hxq
    have hq_ne : q ≠ n3 := h3q.ne.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with hq | hq | hq
    · have h31 : G.Adj n3 n1 := by simpa [hq] using h3q
      exact exists_cycle_four_of_nodup h12e hx2.symm hx3 h31 hx1.ne.symm h23
    · have h32 : G.Adj n3 n2 := by simpa [hq] using h3q
      exact exists_cycle_four_of_nodup h12e h32.symm hx3.symm hx1 h13 hx2.ne.symm
    · exact (hq_ne hq).elim
  · have h13e : G.Adj n1 n3 := by simpa [hp] using h1p
    obtain ⟨q, hxq, h2q⟩ := htri hx2
    have hq_mem : q ∈ ({n1, n2, n3} : Finset V) := by
      rw [honly]
      exact (mem_neighborFinset G x q).mpr hxq
    have hq_ne : q ≠ n2 := h2q.ne.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    rcases hq_mem with hq | hq | hq
    · have h21 : G.Adj n2 n1 := by simpa [hq] using h2q
      exact exists_cycle_four_of_nodup h21.symm hx2.symm hx3 h13e.symm hx1.ne.symm h23
    · exact (hq_ne hq).elim
    · have h2n3 : G.Adj n2 n3 := by simpa [hq] using h2q
      exact exists_cycle_four_of_nodup h13e h2n3.symm hx2.symm hx1 h12 hx3.ne.symm

/-- Two edges at a degree-3 vertex, each completed to a triangle by a third
vertex other than the opposite neighbour, close a 4-cycle. -/
theorem c4_of_degree_three_two_triangles
    {V : Type} {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    {x a b : V} (hdeg : G.degree x = 3)
    (hxa : G.Adj x a) (hxb : G.Adj x b) (hab : a ≠ b)
    (ht : ∃ t : V, t ≠ b ∧ G.Adj x t ∧ G.Adj a t)
    (hs : ∃ s : V, s ≠ a ∧ G.Adj x s ∧ G.Adj b s) :
    ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 4 := by
  obtain ⟨t, htb, hxt, hat⟩ := ht
  obtain ⟨s, hsa, hxs, hbs⟩ := hs
  have hta : t ≠ a := hat.ne.symm
  have hsb : s ≠ b := hbs.ne.symm
  have hcard : (G.neighborFinset x).card = 3 := by
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdeg
  have ha_mem : a ∈ G.neighborFinset x := (mem_neighborFinset G x a).mpr hxa
  have hb_mem : b ∈ G.neighborFinset x := (mem_neighborFinset G x b).mpr hxb
  have ht_mem : t ∈ G.neighborFinset x := (mem_neighborFinset G x t).mpr hxt
  have hcard3 : ({a, b, t} : Finset V).card = 3 := by
    have ha_out : a ∉ ({b, t} : Finset V) := by simp [hab, hat.ne]
    have hb_out : b ∉ ({t} : Finset V) := by simp [htb.symm]
    rw [Finset.card_insert_of_notMem ha_out, Finset.card_insert_of_notMem hb_out,
      Finset.card_singleton]
  have hthree : ({a, b, t} : Finset V) = G.neighborFinset x := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact ha_mem
      · exact hb_mem
      · exact ht_mem
    · simp [hcard, hcard3]
  have hs_mem : s ∈ ({a, b, t} : Finset V) := by
    rw [hthree]
    exact (mem_neighborFinset G x s).mpr hxs
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
  rcases hs_mem with hs_eq | hs_eq | hs_eq
  · exact (hsa hs_eq).elim
  · exact (hsb hs_eq).elim
  · exact exists_cycle_four_of_nodup hxa.symm hxb (hs_eq ▸ hbs) hat.symm hab hxt.ne

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    ((4 ≤ G.minDegree ∧ ∀ u v : V, G.edist u v ≤ 3) ∨
      (∃ x a b : V, G.degree x = 3 ∧ G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧
        (∃ t : V, t ≠ b ∧ G.Adj x t ∧ G.Adj a t) ∧
        (∃ s : V, s ≠ a ∧ G.Adj x s ∧ G.Adj b s)) ∨
      ((∀ p q : V, G.edist p q ≤ 3) ∧
        ∃ u v : V, G.Adj u v ∧ (∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)))) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    ¬ (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    ¬ ((4 ≤ G.minDegree ∧ ∀ u v : V, G.edist u v ≤ 3) ∨
        (∃ x a b : V, G.degree x = 3 ∧ G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧
          (∃ t : V, t ≠ b ∧ G.Adj x t ∧ G.Adj a t) ∧
          (∃ s : V, s ≠ a ∧ G.Adj x s ∧ G.Adj b s)) ∨
        ((∀ p q : V, G.edist p q ≤ 3) ∧
          ∃ u v : V, G.Adj u v ∧ (∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)))) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem degree_four_diameter_three
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hdeg : 4 ≤ G.minDegree) (hdist : ∀ u v : V, G.edist u v ≤ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨v, c, hc, hlen | hlen⟩ :=
    exists_cycle_four_or_eight_of_edist_le_three G hdeg hdist
  · exact ⟨2, v, c, by decide, hc, by rw [hlen]; decide⟩
  · exact ⟨3, v, c, by decide, hc, by rw [hlen]; decide⟩

theorem degree_or_triangles : H1 := by
  intro V G _ _ hmin hsplit
  classical
  rcases hsplit with ⟨h4, hdist⟩ | ⟨x, a, b, hx, hxa, hxb, hab, ht, hs⟩ | ⟨hdist, u, v, huv, hnotri⟩
  · exact degree_four_diameter_three G h4 hdist
  · obtain ⟨w, c, hc, hlen⟩ :=
      c4_of_degree_three_two_triangles hx hxa hxb hab ht hs
    exact ⟨2, w, c, by decide, hc, by rw [hlen]; decide⟩
  · have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
    have hdv : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
    have hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x :=
      fun x _ _ => le_trans hmin (G.minDegree_le_degree x)
    have hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x :=
      fun x _ _ => le_trans hmin (G.minDegree_le_degree x)
    obtain ⟨w, c, hc, hlen | hlen⟩ :=
      exists_cycle_four_or_eight_of_two_partner_sides G hdist huv hdu hdv
        hdegA hdegB hnotri
    · exact ⟨2, w, c, by decide, hc, by rw [hlen]; decide⟩
    · exact ⟨3, w, c, by decide, hc, by rw [hlen]; decide⟩

/-- Minimum degree at least 3 and pairwise distance at most 3 force a
power-of-two cycle. Every edge lying in a triangle is included on the
degree-3 branch, and that branch does not use the distance hypothesis. -/
theorem edist_le_three
    {V : Type} (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (hdist : ∀ u v : V, G.edist u v ≤ 3) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases h4 : 4 ≤ G.minDegree
  · exact degree_four_diameter_three G h4 hdist
  · by_cases htri : ∀ u v : V, G.Adj u v → ∃ t : V, G.Adj u t ∧ G.Adj v t
    · have hne : Nonempty V := by
        by_contra hempty
        haveI : IsEmpty V := not_nonempty_iff.mp hempty
        haveI : Subsingleton V := ⟨fun u => isEmptyElim u⟩
        have : G.minDegree = 0 := G.minDegree_of_subsingleton
        omega
      obtain ⟨x, hx⟩ := G.exists_minimal_degree_vertex
      have h3 : G.degree x = 3 := by
        have hmin3 : G.minDegree = 3 := by omega
        omega
      obtain ⟨v, c, hc, hlen⟩ := c4_of_degree_three_triangulated h3 htri
      exact ⟨2, v, c, by decide, hc, by rw [hlen]; decide⟩
    · have hex : ∃ u v : V, G.Adj u v ∧ ∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t) := by
        by_contra hnone
        exact htri (by
          intro u v huv
          by_contra hno
          exact hnone ⟨u, v, huv, fun t ht => hno ⟨t, ht⟩⟩)
      obtain ⟨u, v, huv, hnotri⟩ := hex
      have hdu : 3 ≤ G.degree u := le_trans hmin (G.minDegree_le_degree u)
      have hdv : 3 ≤ G.degree v := le_trans hmin (G.minDegree_le_degree v)
      have hdegA : ∀ x : V, G.Adj u x → x ≠ v → 3 ≤ G.degree x :=
        fun x _ _ => le_trans hmin (G.minDegree_le_degree x)
      have hdegB : ∀ x : V, G.Adj v x → x ≠ u → 3 ≤ G.degree x :=
        fun x _ _ => le_trans hmin (G.minDegree_le_degree x)
      obtain ⟨w, c, hc, hlen | hlen⟩ :=
        exists_cycle_four_or_eight_of_two_partner_sides G hdist huv hdu hdv
          hdegA hdegB hnotri
      · exact ⟨2, w, c, by decide, hc, by rw [hlen]; decide⟩
      · exact ⟨3, w, c, by decide, hc, by rw [hlen]; decide⟩

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro high rest V G _ _ hdeg hcut hfar
  classical
  by_cases hstrong :
      (4 ≤ G.minDegree ∧ ∀ u v : V, G.edist u v ≤ 3) ∨
        (∃ x a b : V, G.degree x = 3 ∧ G.Adj x a ∧ G.Adj x b ∧ a ≠ b ∧
          (∃ t : V, t ≠ b ∧ G.Adj x t ∧ G.Adj a t) ∧
          (∃ s : V, s ≠ a ∧ G.Adj x s ∧ G.Adj b s)) ∨
        ((∀ p q : V, G.edist p q ≤ 3) ∧
          ∃ u v : V, G.Adj u v ∧ (∀ t : V, ¬ (G.Adj u t ∧ G.Adj v t)))
  · exact high V G hdeg hstrong
  · exact rest V G hdeg hcut hfar hstrong

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
