import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.ChainOfFn
import Mathlib.Tactic.FinCases

/-! A 4-cycle is already a dyadic cycle. An 8-cycle appears when the two children of
one vertex send edges into the other two branches, and also when two triangles
on neighbors of one vertex share a common neighbor. A disconnected graph reduces
to one component, which is strictly smaller. A bridge contracts to one vertex.
Every cycle of that contraction lies on one side and keeps its length. -/

namespace OMA.R_Erdos64_erdos_64_R9

open SimpleGraph Walk Finset

-- Cubic graphs with no 4-cycle and no split second neighborhood.
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    Nonempty V → (∀ v, G.degree v = 3) →
    (¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup) →
    (¬ ∃ v a b c a1 a2 b1 c1,
      G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
      G.Adj a a1 ∧ G.Adj a a2 ∧ G.Adj b b1 ∧ G.Adj c c1 ∧
      G.Adj a1 b1 ∧ G.Adj a2 c1 ∧
      ([v, a, b, c, a1, a2, b1, c1] : List V).Nodup) →
    (¬ ∃ v a b x a1 a2 b1 b2,
      G.Adj v a ∧ G.Adj v b ∧
      G.Adj a a1 ∧ G.Adj a a2 ∧ G.Adj a1 a2 ∧
      G.Adj b b1 ∧ G.Adj b b2 ∧ G.Adj b1 b2 ∧
      G.Adj a1 x ∧ G.Adj b1 x ∧
      ([v, a, b, x, a1, a2, b1, b2] : List V).Nodup) →
    (¬ ∃ (k : ℕ) (u : V) (c1 c2 : G.Walk u u),
      2 ≤ k ∧ c1.IsCycle ∧ c2.IsCycle ∧
      c1.length = 2 ^ k + 1 ∧ c2.length = 2 ^ k + 1 ∧
      c1.getVert 1 = c2.getVert 1 ∧
      (c1.drop 1).support.tail.Disjoint (c2.drop 1).reverse.support.tail) →
    (¬ ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16) →
    (∀ u v, G.Reachable u v) →
    (∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- The noncubic case after removing dispensable edges and vertices.
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
    (¬ ∃ v a b x a1 a2 b1 b2,
      G.Adj v a ∧ G.Adj v b ∧
      G.Adj a a1 ∧ G.Adj a a2 ∧ G.Adj a1 a2 ∧
      G.Adj b b1 ∧ G.Adj b b2 ∧ G.Adj b1 b2 ∧
      G.Adj a1 x ∧ G.Adj b1 x ∧
      ([v, a, b, x, a1, a2, b1, b2] : List V).Nodup) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8) →
    (¬ ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16) →
    (∀ u v, G.Reachable u v) →
    (∀ a b, G.Adj a b → (G.deleteEdges {s(a, b)}).Reachable a b) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem cycle_of_chain {V : Type} {G : SimpleGraph V} (l : List V)
    (hne : l ≠ []) (nodup : l.Nodup) (chain : l.IsChain G.Adj)
    (long : 3 ≤ l.length) (close : G.Adj (l.getLast hne) (l.head hne)) :
    ∃ c : G.Walk (l.head hne) (l.head hne), c.IsCycle ∧ c.length = l.length := by
  let p := ofSupport l hne chain
  have hp : p.IsPath := IsPath.mk' (by simp [p, nodup])
  have notEdge : s(l.head hne, l.getLast hne) ∉ p.edges := by
    intro hmem
    have hzip : p.edges = List.zipWith (s(·, ·)) l l.tail := by
      simpa [p] using (edges_eq_zipWith_support (p := p))
    rw [hzip] at hmem
    obtain ⟨k, hk, heq⟩ := List.mem_iff_getElem.mp hmem
    have hklt : k < l.length - 1 := by
      simpa [List.length_tail, List.length_zipWith, Nat.min_eq_right] using hk
    have htail_idx : k < l.tail.length := by simpa [List.length_tail] using hklt
    have hnext : k + 1 < l.length := by omega
    have hk0 : k < l.length := by omega
    have htail : l.tail[k]'htail_idx = l[k + 1]'hnext := by
      simp [List.getElem_tail]
    have hpair : (List.zipWith (s(·, ·)) l l.tail)[k]'hk = s(l[k]'hk0, l[k + 1]'hnext) := by
      rw [List.getElem_zipWith]
      simp [htail]
    rw [hpair] at heq
    have hlast : l.getLast hne = l[l.length - 1] := by
      simpa using List.getLast_eq_getElem (l := l) (h := hne)
    have hhead : l[0] = l.head hne := by simp [List.getElem_zero]
    rcases Sym2.eq_iff.mp heq with hsame | hswap
    · have hkzero : k = 0 := by
        have hkeq : l[k] = l[0] := by simpa [hhead] using hsame.1
        exact (List.Nodup.getElem_inj_iff nodup).mp hkeq
      have hklast : k + 1 = l.length - 1 := by
        have hkeq : l[k + 1] = l[l.length - 1] := by simpa [hlast] using hsame.2
        exact (List.Nodup.getElem_inj_iff nodup).mp hkeq
      omega
    · have hbad : k + 1 = 0 := by
        have hkeq : l[k + 1] = l[0] := by simpa [hhead] using hswap.2
        exact (List.Nodup.getElem_inj_iff nodup).mp hkeq
      omega
  let c := (p.reverse).cons close.symm
  refine ⟨c, ?_, ?_⟩
  · rw [cons_isCycle_iff]
    refine ⟨hp.reverse, ?_⟩
    simpa [Walk.edges_reverse] using notEdge
  · have h1 : c.length = p.length + 1 := by simp [c]
    have h2 : p.length = l.length - 1 := by simp [p]
    omega

theorem c4_of_quad {V : Type} {G : SimpleGraph V} {a b c d : V}
    (ab : G.Adj a b) (bc : G.Adj b c) (cd : G.Adj c d) (da : G.Adj d a)
    (nd : ([a, b, c, d] : List V).Nodup) :
    ∃ w, ∃ p : G.Walk w w, p.IsCycle ∧ p.length = 4 := by
  let cyc : List V := [a, b, c, d]
  have chain : cyc.IsChain G.Adj := by simp [cyc, ab, bc, cd]
  have hne : cyc ≠ [] := by simp [cyc]
  have close : G.Adj (cyc.getLast hne) (cyc.head hne) := by simpa [cyc] using da
  have ndc : cyc.Nodup := by simpa [cyc] using nd
  obtain ⟨p, hp, hl⟩ := cycle_of_chain cyc hne ndc chain (by simp [cyc]) close
  refine ⟨cyc.head hne, p, hp, ?_⟩
  simpa [cyc] using hl

theorem ports_of_triangle_cover {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniform : ∀ v, G.degree v = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (cover : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) (v : V) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      G.Adj v a ∧ G.Adj v b ∧ G.Adj a b ∧ G.Adj v c ∧
      ¬ G.Adj a c ∧ ¬ G.Adj b c ∧
      G.neighborFinset v = {a, b, c} := by
  classical
  obtain ⟨a, b, ha, hb, hab⟩ := cover v
  have hne : a ≠ b := G.ne_of_adj hab
  have hcard : #(G.neighborFinset v) = 3 := by
    simp [card_neighborFinset_eq_degree, uniform v]
  have hamem : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
  have hbmem : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hb
  have hb_erase : b ∈ (G.neighborFinset v).erase a :=
    mem_erase.mpr ⟨hne.symm, hbmem⟩
  have hleft : #(((G.neighborFinset v).erase a).erase b) = 1 := by
    rw [card_erase_of_mem hb_erase, card_erase_of_mem hamem, hcard]
  obtain ⟨c, hc⟩ := card_eq_one.mp hleft
  have hcmem_erase : c ∈ ((G.neighborFinset v).erase a).erase b := by simp [hc]
  have hc_ne_b : c ≠ b := (mem_erase.mp hcmem_erase).1
  have hcmem_a : c ∈ (G.neighborFinset v).erase a := mem_of_mem_erase hcmem_erase
  have hc_ne_a : c ≠ a := (mem_erase.mp hcmem_a).1
  have hcmem : c ∈ G.neighborFinset v := mem_of_mem_erase hcmem_a
  have hcadj : G.Adj v c := (G.mem_neighborFinset v c).mp hcmem
  have hset : G.neighborFinset v = {a, b, c} := by
    ext w
    constructor
    · intro hw
      by_cases hwa : w = a
      · simp [hwa]
      · by_cases hwb : w = b
        · simp [hwb]
        · have : w ∈ ((G.neighborFinset v).erase a).erase b :=
            mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hw⟩⟩
          simp [hc] at this
          simp [this]
    · intro hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h | h
      · simpa [h] using hamem
      · simpa [h] using hbmem
      · simpa [h] using hcmem
  have hav : a ≠ v := (G.ne_of_adj ha).symm
  have hbv : b ≠ v := (G.ne_of_adj hb).symm
  have hcv : c ≠ v := (G.ne_of_adj hcadj).symm
  have hnot_ac : ¬ G.Adj a c := by
    intro hac
    apply noC4
    refine ⟨a, b, v, c, hab, hb.symm, hcadj, hac.symm, ?_⟩
    exact List.Nodup.cons (by simp [hne, hc_ne_a.symm, hav])
      (List.Nodup.cons (by simp [hc_ne_b.symm, hbv])
        (List.Nodup.cons (by simp [hcv.symm]) (List.nodup_singleton _)))
  have hnot_bc : ¬ G.Adj b c := by
    intro hbc
    apply noC4
    refine ⟨b, a, v, c, hab.symm, ha.symm, hcadj, hbc.symm, ?_⟩
    exact List.Nodup.cons (by simp [hne.symm, hc_ne_b.symm, hbv])
      (List.Nodup.cons (by simp [hc_ne_a.symm, hav])
        (List.Nodup.cons (by simp [hcv.symm]) (List.nodup_singleton _)))
  exact ⟨a, b, c, hne, hc_ne_a.symm, hc_ne_b.symm, ha, hb, hab, hcadj, hnot_ac, hnot_bc, hset⟩

theorem ports_prod {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniform : ∀ v, G.degree v = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (cover : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) (v : V) :
    ∃ p : V × V × V,
      p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧
      G.Adj v p.1 ∧ G.Adj v p.2.1 ∧ G.Adj p.1 p.2.1 ∧ G.Adj v p.2.2 ∧
      ¬ G.Adj p.1 p.2.2 ∧ ¬ G.Adj p.2.1 p.2.2 ∧
      G.neighborFinset v = {p.1, p.2.1, p.2.2} := by
  obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    ports_of_triangle_cover G uniform noC4 cover v
  exact ⟨(a, b, c), h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

theorem mate_exit {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniform : ∀ v, G.degree v = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (cover : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : G.Adj a b) (hc : G.Adj v c)
    (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c)
    (hset : G.neighborFinset v = {a, b, c}) :
    ∃ e, e ≠ c ∧ G.neighborFinset a = {v, b, e} ∧ ¬ G.Adj v e ∧ ¬ G.Adj b e ∧
      G.Adj a e := by
  classical
  obtain ⟨a', b', c', ha'b', ha'c', hb'c', haa', hab', hab_pair, hac', hna, hnb, hseta⟩ :=
    ports_of_triangle_cover G uniform noC4 cover a
  have hvmem : v ∈ G.neighborFinset a := (G.mem_neighborFinset a v).mpr ha.symm
  have hbmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
  have hvne : v ≠ b := G.ne_of_adj hb
  have hv_not_exit : v ≠ c' := by
    intro h
    have hb_in : b ∈ ({a', b', c'} : Finset V) := by simpa [hseta] using hbmem
    simp only [mem_insert, mem_singleton] at hb_in
    rcases hb_in with h1 | h1 | h1
    · exact hna (by simpa [h1, h] using hb.symm)
    · exact hnb (by simpa [h1, h] using hb.symm)
    · exact hvne (h.trans h1.symm)
  have hb_not_exit : b ≠ c' := by
    intro h
    have hv_in : v ∈ ({a', b', c'} : Finset V) := by simpa [hseta] using hvmem
    simp only [mem_insert, mem_singleton] at hv_in
    rcases hv_in with h1 | h1 | h1
    · exact hna (by simpa [h1, h] using hb)
    · exact hnb (by simpa [h1, h] using hb)
    · exact hvne (h1.trans h.symm)
  have hv_pair : v ∈ ({a', b'} : Finset V) := by
    have hv_in : v ∈ ({a', b', c'} : Finset V) := by simpa [hseta] using hvmem
    simp only [mem_insert, mem_singleton] at hv_in
    rcases hv_in with h1 | h1 | h1
    · simp [h1]
    · simp [h1]
    · exact absurd h1 hv_not_exit
  have hb_pair : b ∈ ({a', b'} : Finset V) := by
    have hb_in : b ∈ ({a', b', c'} : Finset V) := by simpa [hseta] using hbmem
    simp only [mem_insert, mem_singleton] at hb_in
    rcases hb_in with h1 | h1 | h1
    · simp [h1]
    · simp [h1]
    · exact absurd h1 hb_not_exit
  have hpair_eq : ({v, b} : Finset V) = {a', b'} := by
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with h | h
      · simpa [h] using hv_pair
      · simpa [h] using hb_pair
    · simp [ha'b', hvne]
  have hset_eq : G.neighborFinset a = {v, b, c'} := by
    rw [hseta]
    ext t
    simp only [mem_insert, mem_singleton]
    constructor
    · intro ht
      rcases ht with h | h | h
      · have : a' ∈ ({v, b} : Finset V) := by
          simpa [hpair_eq] using (show a' ∈ ({a', b'} : Finset V) by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> simp [h, h']
      · have : b' ∈ ({v, b} : Finset V) := by
          simpa [hpair_eq] using (show b' ∈ ({a', b'} : Finset V) by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> simp [h, h']
      · simp [h]
    · intro ht
      rcases ht with h | h | h
      · have : v ∈ ({a', b'} : Finset V) := by
          simpa [← hpair_eq] using (show v ∈ ({v, b} : Finset V) by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> simp [h, h']
      · have : b ∈ ({a', b'} : Finset V) := by
          simpa [← hpair_eq] using (show b ∈ ({v, b} : Finset V) by simp)
        simp only [mem_insert, mem_singleton] at this
        rcases this with h' | h' <;> simp [h, h']
      · simp [h]
  have hne_c : c' ≠ c := by
    intro h
    exact hnac (by simpa [h] using hac')
  have hnv : ¬ G.Adj v c' := by
    intro hvc
    simp only [mem_insert, mem_singleton] at hv_pair
    rcases hv_pair with h | h
    · exact hna (by simpa [h] using hvc)
    · exact hnb (by simpa [h] using hvc)
  have hnb' : ¬ G.Adj b c' := by
    intro hbc
    simp only [mem_insert, mem_singleton] at hb_pair
    rcases hb_pair with h | h
    · exact hna (by simpa [h] using hbc)
    · exact hnb (by simpa [h] using hbc)
  exact ⟨c', hne_c, hset_eq, hnv, hnb', hac'⟩

theorem exits_independent {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (uniform : ∀ v, G.degree v = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (cover : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b)
    {v a b c : V}
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : G.Adj a b) (hc : G.Adj v c)
    (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c)
    (hset : G.neighborFinset v = {a, b, c}) :
    ∃ ea eb, ea ≠ c ∧ eb ≠ c ∧ ea ≠ eb ∧
      ¬ G.Adj ea c ∧ ¬ G.Adj eb c ∧ ¬ G.Adj ea eb ∧
      G.Adj a ea ∧ G.Adj b eb ∧
      ea ∉ ({v, a, b} : Finset V) ∧ eb ∉ ({v, a, b} : Finset V) ∧
      c ∉ ({v, a, b} : Finset V) := by
  classical
  obtain ⟨ea, hea_c, hseta, hnv, hnb, hae⟩ :=
    mate_exit G uniform noC4 cover ha hb hab hc hnac hnbc hset
  have hset' : G.neighborFinset v = {b, a, c} := by
    rw [hset]
    ext x
    simp only [mem_insert, mem_singleton]
    tauto
  obtain ⟨eb, heb_c, hsetb, hnvb, hna, hbe⟩ :=
    mate_exit G uniform noC4 cover hb ha hab.symm hc hnbc hnac hset'
  have nodup4 {w x y z : V} (h1 : w ≠ x) (h2 : w ≠ y) (h3 : w ≠ z)
      (h4 : x ≠ y) (h5 : x ≠ z) (h6 : y ≠ z) :
      ([w, x, y, z] : List V).Nodup :=
    List.Nodup.cons (by simp [h1, h2, h3])
      (List.Nodup.cons (by simp [h4, h5])
        (List.Nodup.cons (by simp [h6]) (List.nodup_singleton _)))
  have hea_v : ea ≠ v := by
    intro h
    have hset2 : G.neighborFinset a = {b, v} := by simpa [h, G.ne_of_adj hb] using hseta
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform a] at h2
    rw [Finset.card_insert_of_notMem (by simp [(G.ne_of_adj hb).symm]), Finset.card_singleton] at h2
    omega
  have hea_b : ea ≠ b := by
    intro h
    have hset2 : G.neighborFinset a = {v, b} := by simpa [h, G.ne_of_adj hb] using hseta
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform a, G.ne_of_adj hb] at h2
  have hea_a : ea ≠ a := (G.ne_of_adj hae).symm
  have heb_v : eb ≠ v := by
    intro h
    have hset2 : G.neighborFinset b = {a, v} := by simpa [h, G.ne_of_adj ha] using hsetb
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform b] at h2
    rw [Finset.card_insert_of_notMem (by simp [(G.ne_of_adj ha).symm]), Finset.card_singleton] at h2
    omega
  have heb_a : eb ≠ a := by
    intro h
    have hset2 : G.neighborFinset b = {v, a} := by simpa [h, G.ne_of_adj ha] using hsetb
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform b, G.ne_of_adj ha] at h2
  have heb_b : eb ≠ b := (G.ne_of_adj hbe).symm
  have hcv : c ≠ v := (G.ne_of_adj hc).symm
  have hca : c ≠ a := by
    intro h
    have hset2 : G.neighborFinset v = {b, a} := by simpa [h, G.ne_of_adj hab] using hset
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform v] at h2
    rw [Finset.card_insert_of_notMem (by simp [(G.ne_of_adj hab).symm]), Finset.card_singleton] at h2
    omega
  have hcb : c ≠ b := by
    intro h
    have hset2 : G.neighborFinset v = {a, b} := by simpa [h, G.ne_of_adj hab] using hset
    have h2 := congrArg Finset.card hset2
    simp [card_neighborFinset_eq_degree, uniform v, G.ne_of_adj hab] at h2
  have hea_eb : ea ≠ eb := by
    intro h
    apply noC4
    refine ⟨v, a, ea, b, ha, hae, ?_, hb.symm, ?_⟩
    · simpa [h] using hbe.symm
    · exact nodup4 (G.ne_of_adj ha) hea_v.symm (G.ne_of_adj hb) hea_a.symm
        (G.ne_of_adj hab) hea_b
  have hnac_e : ¬ G.Adj ea c := by
    intro h
    apply noC4
    refine ⟨v, a, ea, c, ha, hae, h, hc.symm,
      nodup4 (G.ne_of_adj ha) hea_v.symm hcv.symm hea_a.symm hca.symm hea_c⟩
  have hnbc_e : ¬ G.Adj eb c := by
    intro h
    apply noC4
    refine ⟨v, b, eb, c, hb, hbe, h, hc.symm,
      nodup4 (G.ne_of_adj hb) heb_v.symm hcv.symm heb_b.symm hcb.symm heb_c⟩
  have hnab : ¬ G.Adj ea eb := by
    intro h
    apply noC4
    refine ⟨a, ea, eb, b, hae, h, hbe.symm, hab.symm,
      nodup4 hea_a.symm heb_a.symm (G.ne_of_adj hab) hea_eb hea_b heb_b⟩
  refine ⟨ea, eb, hea_c, heb_c, hea_eb, hnac_e, hnbc_e, hnab, hae, hbe, ?_, ?_, ?_⟩
  · simp [hea_v, hea_a, hea_b]
  · simp [heb_v, heb_a, heb_b]
  · simp [hcv, hca, hcb]

theorem c8_of_split {V : Type} {G : SimpleGraph V}
    {v a b c a1 a2 b1 c1 : V}
    (_va : G.Adj v a) (vb : G.Adj v b) (vc : G.Adj v c)
    (aa1 : G.Adj a a1) (aa2 : G.Adj a a2)
    (bb1 : G.Adj b b1) (cc1 : G.Adj c c1)
    (e1 : G.Adj a1 b1) (e2 : G.Adj a2 c1)
    (nd : ([v, a, b, c, a1, a2, b1, c1] : List V).Nodup) :
    ∃ w, ∃ p : G.Walk w w, p.IsCycle ∧ p.length = 8 := by
  let orig : List V := [v, a, b, c, a1, a2, b1, c1]
  let cyc : List V := [a1, b1, b, v, c, c1, a2, a]
  let idx : Fin 8 → Fin 8
    | 0 => 4
    | 1 => 6
    | 2 => 2
    | 3 => 0
    | 4 => 3
    | 5 => 7
    | 6 => 5
    | 7 => 1
  have hidx : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij <;> rfl
  have hget (i : Fin 8) : cyc[i.1] = orig[(idx i).1] := by
    fin_cases i <;> rfl
  have ndc : cyc.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have horig : orig[(idx i).1] = orig[(idx j).1] := by
      simpa [hget i, hget j] using hij
    have heq : idx i = idx j := (List.Nodup.injective_get nd) (by simpa using horig)
    exact hidx heq
  have chain : cyc.IsChain G.Adj := by
    simp [cyc, e1, bb1.symm, vb.symm, vc, cc1, e2.symm, aa2.symm]
  have hne : cyc ≠ [] := by simp [cyc]
  have close : G.Adj (cyc.getLast hne) (cyc.head hne) := by
    simpa [cyc] using aa1
  obtain ⟨p, hp, hl⟩ := cycle_of_chain cyc hne ndc chain (by simp [cyc]) close
  refine ⟨cyc.head hne, p, hp, ?_⟩
  simpa [cyc] using hl

theorem c8_of_linked_triangles {V : Type} {G : SimpleGraph V}
    {v a b x a1 a2 b1 b2 : V}
    (va : G.Adj v a) (vb : G.Adj v b)
    (aa1 : G.Adj a a1) (aa2 : G.Adj a a2) (a12 : G.Adj a1 a2)
    (bb1 : G.Adj b b1) (bb2 : G.Adj b b2) (b12 : G.Adj b1 b2)
    (xa : G.Adj a1 x) (xb : G.Adj b1 x)
    (nd : ([v, a, b, x, a1, a2, b1, b2] : List V).Nodup) :
    ∃ w, ∃ p : G.Walk w w, p.IsCycle ∧ p.length = 8 := by
  let orig : List V := [v, a, b, x, a1, a2, b1, b2]
  let cyc : List V := [v, a, a2, a1, x, b1, b2, b]
  let idx : Fin 8 → Fin 8
    | 0 => 0
    | 1 => 1
    | 2 => 5
    | 3 => 4
    | 4 => 3
    | 5 => 6
    | 6 => 7
    | 7 => 2
  have hidx : Function.Injective idx := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [idx] at hij <;> rfl
  have hget (i : Fin 8) : cyc[i.1] = orig[(idx i).1] := by
    fin_cases i <;> rfl
  have ndc : cyc.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j hij
    have horig : orig[(idx i).1] = orig[(idx j).1] := by
      simpa [hget i, hget j] using hij
    have heq : idx i = idx j := (List.Nodup.injective_get nd) (by simpa using horig)
    exact hidx heq
  have chain : cyc.IsChain G.Adj := by
    simp [cyc, va, aa2, a12.symm, xa, xb.symm, b12, bb2.symm]
  have hne : cyc ≠ [] := by simp [cyc]
  have close : G.Adj (cyc.getLast hne) (cyc.head hne) := by
    simpa [cyc] using vb.symm
  obtain ⟨p, hp, hl⟩ := cycle_of_chain cyc hne ndc chain (by simp [cyc]) close
  refine ⟨cyc.head hne, p, hp, ?_⟩
  simpa [cyc] using hl

theorem dyadic_of_equal_paths {V : Type} {G : SimpleGraph V} {u v : V}
    {p r : G.Walk u v} (hp : p.IsPath) (hr : r.IsPath) (k : ℕ)
    (hk : 2 ≤ k) (hpL : p.length = 2 ^ k) (hrL : r.length = 2 ^ k)
    (hdisj : p.support.tail.Disjoint r.reverse.support.tail) :
    ∃ w, ∃ c : G.Walk w w, c.IsCycle ∧ c.length = 2 ^ (k + 1) := by
  have hlong : 1 < p.length := by
    rw [hpL]
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have hcyc : (p.append r.reverse).IsCycle :=
    hp.isCycle_append hr.reverse hdisj (Or.inl (by omega))
  refine ⟨u, p.append r.reverse, hcyc, ?_⟩
  have hlen : (p.append r.reverse).length = p.length + r.length := by simp
  rw [hlen, hpL, hrL]
  have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
    have : 2 ^ k + 2 ^ k = 2 ^ k * 2 := by omega
    simpa [Nat.pow_succ, Nat.mul_comm] using this
  exact this

theorem dyadic_of_shared_edge {V : Type} {G : SimpleGraph V} {u : V}
    {c1 c2 : G.Walk u u} (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (k : ℕ)
    (hk : 2 ≤ k) (h1 : c1.length = 2 ^ k + 1) (h2 : c2.length = 2 ^ k + 1)
    (hvert : c1.getVert 1 = c2.getVert 1)
    (hdisj : (c1.drop 1).support.tail.Disjoint (c2.drop 1).reverse.support.tail) :
    ∃ w, ∃ c : G.Walk w w, c.IsCycle ∧ c.length = 2 ^ (k + 1) := by
  have hlen1 : 1 ≤ c1.length := by simp [h1]
  have hlen2 : 1 ≤ c2.length := by simp [h2]
  have hp : (c1.drop 1).IsPath := by
    apply IsPath.mk'
    rw [drop_support_eq_support_drop_min, Nat.min_eq_left hlen1, List.drop_one]
    exact hc1.support_nodup
  have hr : (c2.drop 1).IsPath := by
    apply IsPath.mk'
    rw [drop_support_eq_support_drop_min, Nat.min_eq_left hlen2, List.drop_one]
    exact hc2.support_nodup
  have hpL : (c1.drop 1).length = 2 ^ k := by simp [h1]
  have hrL : (c2.drop 1).length = 2 ^ k := by simp [h2]
  let r : G.Walk (c1.getVert 1) u := (c2.drop 1).copy hvert.symm rfl
  have hr' : r.IsPath := by simpa [r] using hr
  have hrL' : r.length = 2 ^ k := by simpa [r] using hrL
  have hdisj' : (c1.drop 1).support.tail.Disjoint r.reverse.support.tail := by
    simpa [r] using hdisj
  exact dyadic_of_equal_paths hp hr' k hk hpL hrL' hdisj'

theorem nonempty_of_min_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : 3 ≤ G.minDegree) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hv | hv
  · haveI := hv
    have hz := G.minDegree_of_subsingleton
    omega
  · exact hv

theorem delete_edge_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b : V) (minimum : 3 ≤ G.minDegree)
    (ha : 3 < G.degree a) (hb : 3 < G.degree b) (x : V) :
    3 ≤ (G.deleteEdges {s(a, b)}).degree x := by
  let H := G.deleteEdges {s(a, b)}
  change 3 ≤ H.degree x
  let removed : Finset V := if x = a then {b} else if x = b then {a} else ∅
  have inclusion : G.neighborFinset x ⊆ H.neighborFinset x ∪ removed := by
    intro y hy
    have adj := (G.mem_neighborFinset x y).mp hy
    apply Finset.mem_union.mpr
    by_cases h : s(x, y) = s(a, b)
    · right
      rcases (Sym2.mk_eq_mk_iff (p := (x, y)) (q := (a, b))).mp h with hd | hd
      · have hx : x = a := congrArg Prod.fst hd
        have hyb : y = b := congrArg Prod.snd hd
        simp [removed, hx, hyb]
      · have hx : x = b := congrArg Prod.fst hd
        have hya : y = a := congrArg Prod.snd hd
        by_cases hab : a = b <;> simp [removed, hx, hya, hab, eq_comm]
    · left
      apply (H.mem_neighborFinset x y).mpr
      exact SimpleGraph.deleteEdges_adj.mpr ⟨adj, by simpa using h⟩
  have cardinal : G.degree x ≤ H.degree x + removed.card := by
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_le_card inclusion).trans (Finset.card_union_le _ _)
  have loss : removed.card ≤ 1 := by
    dsimp [removed]
    split
    · simp
    · split <;> simp
  by_cases endpoints : x = a ∨ x = b
  · have larger : 3 < G.degree x := endpoints.elim (fun hx => hx.symm ▸ ha)
      (fun hx => hx.symm ▸ hb)
    omega
  · have noLoss : removed.card = 0 := by simp [removed, (not_or.mp endpoints).1,
      (not_or.mp endpoints).2]
    have lower := minimum.trans (G.minDegree_le_degree x)
    omega

theorem dyadic_of_triangle_cover {n : ℕ}
    (ih : ∀ m, m < n → ∀ (W : Type) (Q : SimpleGraph W) [Fintype W] [DecidableRel Q.Adj],
      Fintype.card W + Q.edgeFinset.card = m → 3 ≤ Q.minDegree →
      ∃ (k : ℕ) (w : W) (c : Q.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (uniform : ∀ v, G.degree v = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (cover : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let ports (v : V) : V × V × V := Classical.choose (ports_prod G uniform noC4 cover v)
  have spec (v : V) := Classical.choose_spec (ports_prod G uniform noC4 cover v)
  let tri (v : V) : Finset V := {v, (ports v).1, (ports v).2.1}
  have mem_self (v : V) : v ∈ tri v := by simp [tri]
  have unpacked (v : V) :
      (ports v).1 ≠ (ports v).2.1 ∧ (ports v).1 ≠ (ports v).2.2 ∧
      (ports v).2.1 ≠ (ports v).2.2 ∧
      G.Adj v (ports v).1 ∧ G.Adj v (ports v).2.1 ∧ G.Adj (ports v).1 (ports v).2.1 ∧
      G.Adj v (ports v).2.2 ∧
      ¬ G.Adj (ports v).1 (ports v).2.2 ∧ ¬ G.Adj (ports v).2.1 (ports v).2.2 ∧
      G.neighborFinset v = {(ports v).1, (ports v).2.1, (ports v).2.2} := spec v
  have exit_out (v : V) : (ports v).2.2 ∉ tri v := by
    have h := unpacked v
    simp only [tri, mem_insert, mem_singleton]
    push Not
    exact ⟨(G.ne_of_adj h.2.2.2.2.2.2.1).symm, h.2.1.symm, h.2.2.1.symm⟩
  have card_tri (v : V) : #(tri v) = 3 := by
    have h := unpacked v
    have ha : (ports v).1 ≠ v := (G.ne_of_adj h.2.2.2.1).symm
    have hb : (ports v).2.1 ≠ v := (G.ne_of_adj h.2.2.2.2.1).symm
    simp only [tri]
    rw [Finset.card_insert_of_notMem (by
        intro hv
        simp only [mem_insert, mem_singleton] at hv
        rcases hv with h | h
        · exact ha.symm h
        · exact hb.symm h),
      Finset.card_insert_of_notMem (by
        intro hv
        simp only [mem_singleton] at hv
        exact h.1 hv), Finset.card_singleton]
  have clique (v : V) {x y : V} (hx : x ∈ tri v) (hy : y ∈ tri v) (hne : x ≠ y) : G.Adj x y := by
    have h := unpacked v
    simp only [tri, mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl
    · rcases hy with rfl | rfl | rfl
      · exact (hne rfl).elim
      · exact h.2.2.2.1
      · exact h.2.2.2.2.1
    · rcases hy with rfl | rfl | rfl
      · exact h.2.2.2.1.symm
      · exact (hne rfl).elim
      · exact h.2.2.2.2.2.1
    · rcases hy with rfl | rfl | rfl
      · exact h.2.2.2.2.1.symm
      · exact h.2.2.2.2.2.1.symm
      · exact (hne rfl).elim
  have same (v : V) {x : V} (hx : x ∈ tri v) : tri x = tri v := by
    have unique {y : V} {s : Finset V} (hy : y ∈ s) (hcard : #s = 3)
        (hcl : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → G.Adj a b) : s = tri y := by
      rcases unpacked y with ⟨hne_ab, hne_ac, hne_bc, hya, hyb, hab, hyc, hnac, hnbc, hset⟩
      obtain ⟨p, q, r, hpq, hpr, hqr, hs⟩ := Finset.card_eq_three.mp hcard
      have hym : y ∈ ({p, q, r} : Finset V) := by simpa [hs] using hy
      simp only [mem_insert, mem_singleton] at hym
      have pair_is_mates (u w : V) (huw : u ≠ w) (hyu : G.Adj y u) (hyw : G.Adj y w)
          (huw_adj : G.Adj u w) : ({u, w} : Finset V) = {(ports y).1, (ports y).2.1} := by
        have humem : u ∈ ({(ports y).1, (ports y).2.1, (ports y).2.2} : Finset V) := by
          have : u ∈ G.neighborFinset y := (G.mem_neighborFinset y u).mpr hyu
          simpa [hset] using this
        have hwmem : w ∈ ({(ports y).1, (ports y).2.1, (ports y).2.2} : Finset V) := by
          have : w ∈ G.neighborFinset y := (G.mem_neighborFinset y w).mpr hyw
          simpa [hset] using this
        simp only [mem_insert, mem_singleton] at humem hwmem
        have not_exit (t : V) (ht : t = (ports y).2.2) (hother : V)
            (hmem : hother ∈ ({(ports y).1, (ports y).2.1} : Finset V))
            (hadj : G.Adj t hother) : False := by
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h
          · exact hnac (by simpa [ht, h] using hadj.symm)
          · exact hnbc (by simpa [ht, h] using hadj.symm)
        have u_ne_exit : u ≠ (ports y).2.2 := by
          intro ht
          have : w ∈ ({(ports y).1, (ports y).2.1} : Finset V) := by
            rcases hwmem with h | h | h
            · simp [h]
            · simp [h]
            · exact False.elim (huw (ht.trans h.symm))
          exact not_exit u ht w this (by simpa [ht] using huw_adj)
        have w_ne_exit : w ≠ (ports y).2.2 := by
          intro ht
          have : u ∈ ({(ports y).1, (ports y).2.1} : Finset V) := by
            rcases humem with h | h | h
            · simp [h]
            · simp [h]
            · exact False.elim (huw (h.trans ht.symm))
          exact not_exit w ht u this (by simpa [ht] using huw_adj.symm)
        have u_pair : u ∈ ({(ports y).1, (ports y).2.1} : Finset V) := by
          rcases humem with h | h | h
          · simp [h]
          · simp [h]
          · exact absurd h u_ne_exit
        have w_pair : w ∈ ({(ports y).1, (ports y).2.1} : Finset V) := by
          rcases hwmem with h | h | h
          · simp [h]
          · simp [h]
          · exact absurd h w_ne_exit
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with h | h
          · simpa [h] using u_pair
          · simpa [h] using w_pair
        · have hcu : #({u, w} : Finset V) = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [huw]), Finset.card_singleton]
          have hcm : #({(ports y).1, (ports y).2.1} : Finset V) = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hne_ab]), Finset.card_singleton]
          omega
      rcases hym with rfl | rfl | rfl
      · have hq : G.Adj y q := hcl y (by simp [hs]) q (by simp [hs]) hpq
        have hr : G.Adj y r := hcl y (by simp [hs]) r (by simp [hs]) hpr
        have hqr' : G.Adj q r := hcl q (by simp [hs]) r (by simp [hs]) hqr
        have hpair := pair_is_mates q r hqr hq hr hqr'
        simp [tri, hs, hpair]
      · have hp : G.Adj y p := hcl y (by simp [hs]) p (by simp [hs]) hpq.symm
        have hr : G.Adj y r := hcl y (by simp [hs]) r (by simp [hs]) hqr
        have hpr' : G.Adj p r := hcl p (by simp [hs]) r (by simp [hs]) hpr
        have hpair := pair_is_mates p r hpr hp hr hpr'
        simp only [tri, hs]
        rw [show ({p, y, r} : Finset V) = insert y ({p, r} : Finset V) by
          ext t; simp only [mem_insert, mem_singleton]; tauto]
        rw [hpair]
      · have hp : G.Adj y p := hcl y (by simp [hs]) p (by simp [hs]) hpr.symm
        have hq : G.Adj y q := hcl y (by simp [hs]) q (by simp [hs]) hqr.symm
        have hpq' : G.Adj p q := hcl p (by simp [hs]) q (by simp [hs]) hpq
        have hpair := pair_is_mates p q hpq hp hq hpq'
        simp only [tri, hs]
        rw [show ({p, q, y} : Finset V) = insert y ({p, q} : Finset V) by
          ext t; simp only [mem_insert, mem_singleton]; tauto]
        rw [hpair]
    exact (unique hx (card_tri v) (fun a ha b hb hne => clique v ha hb hne)).symm
  let W := {s : Finset V // ∃ v, tri v = s}
  have finiteW : Finite W := Finite.of_surjective (fun v : V => (⟨tri v, v, rfl⟩ : W))
    (fun ⟨s, v, hv⟩ => ⟨v, Subtype.ext hv⟩)
  haveI : Fintype W := Fintype.ofFinite W
  let Q : SimpleGraph W := {
    Adj := fun s t => s ≠ t ∧ ∃ x y, x ∈ s.1 ∧ y ∈ t.1 ∧ G.Adj x y
    symm := ⟨fun s t h => ⟨h.1.symm, by
      obtain ⟨x, y, hx, hy, hxy⟩ := h.2
      exact ⟨y, x, hy, hx, hxy.symm⟩⟩⟩
    loopless := ⟨fun s h => h.1 rfl⟩
  }
  haveI : DecidableRel Q.Adj := fun _ _ => Classical.dec _
  haveI : Nonempty V := nonempty_of_min_degree G minimum
  have degree3 : ∀ w : W, Q.degree w = 3 := by
    intro w
    obtain ⟨v, hv⟩ := w.2
    rcases unpacked v with ⟨_, _, _, hva, hvb, hab, hvc, hnac, hnbc, hset⟩
    obtain ⟨ea, eb, hea_c, heb_c, hea_eb, hnae, hnbe, hnab, hae, hbe, hea_mem, heb_mem, hc_mem⟩ :=
      exits_independent G uniform noC4 cover hva hvb hab hvc hnac hnbc hset
    obtain ⟨ea0, _, hseta, _, _, _⟩ :=
      mate_exit G uniform noC4 cover hva hvb hab hvc hnac hnbc hset
    obtain ⟨eb0, _, hsetb, _, _, _⟩ :=
      mate_exit G uniform noC4 cover hvb hva hab.symm hvc hnbc hnac
        (by rw [hset]; ext t; simp only [mem_insert, mem_singleton]; tauto)
    have split_out {t : V} (ht : t ∉ ({v, (ports v).1, (ports v).2.1} : Finset V)) :
        t ≠ v ∧ t ≠ (ports v).1 ∧ t ≠ (ports v).2.1 := by
      simpa [mem_insert, mem_singleton] using ht
    obtain ⟨hea_v, hea_a, hea_b⟩ := split_out hea_mem
    obtain ⟨heb_v, heb_a, heb_b⟩ := split_out heb_mem
    obtain ⟨hc_v, hc_a, hc_b⟩ := split_out hc_mem
    have hea_eq : ea = ea0 := by
      have hmem : ea ∈ G.neighborFinset (ports v).1 := (G.mem_neighborFinset _ _).mpr hae
      have hmem' : ea ∈ ({v, (ports v).2.1, ea0} : Finset V) := by simpa [hseta] using hmem
      simp only [mem_insert, mem_singleton] at hmem'
      rcases hmem' with h | h | h
      · exact absurd h hea_v
      · exact absurd h hea_b
      · exact h
    have heb_eq : eb = eb0 := by
      have hmem : eb ∈ G.neighborFinset (ports v).2.1 := (G.mem_neighborFinset _ _).mpr hbe
      have hmem' : eb ∈ ({v, (ports v).1, eb0} : Finset V) := by simpa [hsetb] using hmem
      simp only [mem_insert, mem_singleton] at hmem'
      rcases hmem' with h | h | h
      · exact absurd h heb_v
      · exact absurd h heb_a
      · exact h
    let tc : W := ⟨tri (ports v).2.2, (ports v).2.2, rfl⟩
    let ta : W := ⟨tri ea, ea, rfl⟩
    let tb : W := ⟨tri eb, eb, rfl⟩
    have hwc : w ≠ tc := by
      intro h
      have hin : (ports v).2.2 ∈ tri v := by
        have : (ports v).2.2 ∈ tc.1 := mem_self _
        rw [← h] at this
        simpa [hv] using this
      exact exit_out v hin
    have hwa : w ≠ ta := by
      intro h
      have hin : ea ∈ tri v := by
        have : ea ∈ ta.1 := mem_self _
        rw [← h] at this
        simpa [hv] using this
      exact hea_mem (by simpa [tri] using hin)
    have hwb : w ≠ tb := by
      intro h
      have hin : eb ∈ tri v := by
        have : eb ∈ tb.1 := mem_self _
        rw [← h] at this
        simpa [hv] using this
      exact heb_mem (by simpa [tri] using hin)
    have hca : tc ≠ ta := by
      intro h
      have hea_tc : ea ∈ tc.1 := by
        rw [h]
        exact mem_self ea
      have hcl := clique (ports v).2.2 (mem_self _) hea_tc hea_c.symm
      exact hnae hcl.symm
    have hcb : tc ≠ tb := by
      intro h
      have heb_tc : eb ∈ tc.1 := by
        rw [h]
        exact mem_self eb
      have hcl := clique (ports v).2.2 (mem_self _) heb_tc heb_c.symm
      exact hnbe hcl.symm
    have habt : ta ≠ tb := by
      intro h
      have heb_ta : eb ∈ ta.1 := by
        rw [h]
        exact mem_self eb
      have hcl := clique ea (mem_self _) heb_ta hea_eb
      exact hnab hcl
    have hadj_c : Q.Adj w tc := by
      refine ⟨hwc, v, (ports v).2.2, ?_, mem_self _, hvc⟩
      simpa [hv] using mem_self v
    have hadj_a : Q.Adj w ta := by
      refine ⟨hwa, (ports v).1, ea, ?_, mem_self _, hae⟩
      have : (ports v).1 ∈ tri v := by simp [tri]
      simpa [hv] using this
    have hadj_b : Q.Adj w tb := by
      refine ⟨hwb, (ports v).2.1, eb, ?_, mem_self _, hbe⟩
      have : (ports v).2.1 ∈ tri v := by simp [tri]
      simpa [hv] using this
    have hsetn : Q.neighborFinset w = {tc, ta, tb} := by
      ext t
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      constructor
      · intro ht
        obtain ⟨hne, x, y, hx, hy, hxy⟩ := ht
        have hx' : x ∈ tri v := by simpa [hv] using hx
        have y_out : y ∉ tri v := by
          intro hyv
          have ht1 : t.1 = tri y := by
            obtain ⟨z, hz⟩ := t.2
            have : y ∈ tri z := by simpa [hz] using hy
            simpa [hz] using (same z this).symm
          have : t.1 = w.1 := by simpa [hv] using ht1.trans (same v hyv)
          exact hne (Subtype.ext this.symm)
        have hx'' : x = v ∨ x = (ports v).1 ∨ x = (ports v).2.1 := by
          simpa [tri, mem_insert, mem_singleton] using hx'
        rcases hx'' with hxeq | hxeq | hxeq
        · have hxyv : G.Adj v y := by simpa [hxeq] using hxy
          have hy_n : y ∈ ({(ports v).1, (ports v).2.1, (ports v).2.2} : Finset V) := by
            have : y ∈ G.neighborFinset v := (G.mem_neighborFinset v y).mpr hxyv
            simpa [hset] using this
          simp only [mem_insert, mem_singleton] at hy_n
          rcases hy_n with h | h | h
          · exact (y_out (by simp [tri, h])).elim
          · exact (y_out (by simp [tri, h])).elim
          · have : t.1 = tri y := by
              obtain ⟨z, hz⟩ := t.2
              have : y ∈ tri z := by simpa [hz] using hy
              simpa [hz] using (same z this).symm
            have : t = tc := by
              apply Subtype.ext
              simpa [tc, h] using this
            simp [this]
        · have hxya : G.Adj (ports v).1 y := by simpa [hxeq] using hxy
          have hy_n : y ∈ ({v, (ports v).2.1, ea0} : Finset V) := by
            have : y ∈ G.neighborFinset (ports v).1 := (G.mem_neighborFinset _ y).mpr hxya
            simpa [hseta] using this
          simp only [mem_insert, mem_singleton] at hy_n
          rcases hy_n with h | h | h
          · exact (y_out (by simp [tri, h])).elim
          · exact (y_out (by simp [tri, h])).elim
          · have : t.1 = tri y := by
              obtain ⟨z, hz⟩ := t.2
              have : y ∈ tri z := by simpa [hz] using hy
              simpa [hz] using (same z this).symm
            have : t = ta := by
              apply Subtype.ext
              simpa [ta, h, hea_eq] using this
            simp [this]
        · have hxyb : G.Adj (ports v).2.1 y := by simpa [hxeq] using hxy
          have hy_n : y ∈ ({v, (ports v).1, eb0} : Finset V) := by
            have : y ∈ G.neighborFinset (ports v).2.1 := (G.mem_neighborFinset _ y).mpr hxyb
            simpa [hsetb] using this
          simp only [mem_insert, mem_singleton] at hy_n
          rcases hy_n with h | h | h
          · exact (y_out (by simp [tri, h])).elim
          · exact (y_out (by simp [tri, h])).elim
          · have : t.1 = tri y := by
              obtain ⟨z, hz⟩ := t.2
              have : y ∈ tri z := by simpa [hz] using hy
              simpa [hz] using (same z this).symm
            have : t = tb := by
              apply Subtype.ext
              simpa [tb, h, heb_eq] using this
            simp [this]
      · intro ht
        rcases ht with h | h | h
        · simpa [h] using hadj_c
        · simpa [h] using hadj_a
        · simpa [h] using hadj_b
    have hcardn : #(Q.neighborFinset w) = 3 := by
      rw [hsetn,
        Finset.card_insert_of_notMem (by
          intro ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with h | h
          · exact hca h
          · exact hcb h),
        Finset.card_insert_of_notMem (by
          intro ht
          simp only [mem_singleton] at ht
          exact habt ht),
        Finset.card_singleton]
    simpa [card_neighborFinset_eq_degree] using hcardn
  have card_eq : Fintype.card V = 3 * Fintype.card W := by
    have fiber (s : W) :
        #((Finset.univ : Finset V).filter (fun v => tri v = s.1)) = 3 := by
      have hs : (Finset.univ : Finset V).filter (fun v => tri v = s.1) = s.1 := by
        ext v
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro hv
          simpa [hv] using mem_self v
        · intro hv
          obtain ⟨u, hu⟩ := s.2
          have : v ∈ tri u := by simpa [hu] using hv
          simpa [hu] using same u this
      obtain ⟨u, hu⟩ := s.2
      simpa [hs, hu] using card_tri u
    have hpart := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset W))
      (f := fun v => (⟨tri v, v, rfl⟩ : W)) (fun _ _ => by simp)
    have hterms : ∀ s ∈ (Finset.univ : Finset W),
        #((Finset.univ : Finset V).filter (fun v => (⟨tri v, v, rfl⟩ : W) = s)) = 3 := by
      intro s _
      have : (Finset.univ : Finset V).filter (fun v => (⟨tri v, v, rfl⟩ : W) = s) =
          (Finset.univ : Finset V).filter (fun v => tri v = s.1) := by
        ext v
        simp only [mem_filter, mem_univ, true_and, Subtype.ext_iff]
      simpa [this] using fiber s
    have hcard : Fintype.card V = Fintype.card W * 3 := by
      simpa [hterms, Finset.sum_const, Finset.card_univ] using hpart
    simpa [mul_comm] using hcard
  haveI : Nonempty W := by
    obtain ⟨v⟩ := ‹Nonempty V›
    exact ⟨⟨tri v, v, rfl⟩⟩
  have hmin : 3 ≤ Q.minDegree := Q.le_minDegree_of_forall_le_degree 3 (fun w => by simp [degree3])
  have sumQ : ∑ w : W, Q.degree w = 2 * #Q.edgeFinset := Q.sum_degrees_eq_twice_card_edges
  have sumQ3 : ∑ w : W, Q.degree w = Fintype.card W * 3 := by
    simp [degree3, Finset.sum_const, Finset.card_univ]
  have sumG : ∑ v : V, G.degree v = 2 * #G.edgeFinset := G.sum_degrees_eq_twice_card_edges
  have sumG3 : ∑ v : V, G.degree v = Fintype.card V * 3 := by
    simp [uniform, Finset.sum_const, Finset.card_univ]
  have nonemptyW : 0 < Fintype.card W := Fintype.card_pos
  have smaller : Fintype.card W + Q.edgeFinset.card < n := by
    have h1 : 2 * (Fintype.card W + Q.edgeFinset.card) = 5 * Fintype.card W := by
      omega
    have h2 : 2 * n = 15 * Fintype.card W := by
      omega
    omega
  obtain ⟨k, w0, cyc, hk, hcyc, hlen⟩ := ih _ smaller W Q rfl hmin
  have hm : 3 ≤ cyc.length := hcyc.three_le_length
  let bridge : ∀ i, i < cyc.length → V × V := fun i hi =>
    let e := (cyc.adj_getVert_succ hi).2
    let x := Classical.choose e
    let rest := Classical.choose_spec e
    (x, Classical.choose rest)
  have bridge_spec (i : ℕ) (hi : i < cyc.length) :
      (bridge i hi).1 ∈ (cyc.getVert i).1 ∧ (bridge i hi).2 ∈ (cyc.getVert (i + 1)).1 ∧
        G.Adj (bridge i hi).1 (bridge i hi).2 := by
    dsimp [bridge]
    have hy := Classical.choose_spec
      (Classical.choose_spec (cyc.adj_getVert_succ hi).2)
    exact ⟨hy.1, hy.2.1, hy.2.2⟩
  have one_exit {x y y' : V} {s : Finset V} (hx : x ∈ s) (hs : ∃ v, tri v = s)
      (hy : y ∉ s) (hy' : y' ∉ s) (hxy : G.Adj x y) (hxy' : G.Adj x y') : y = y' := by
    obtain ⟨v, hv⟩ := hs
    have hx' : x ∈ tri v := by simpa [hv] using hx
    have htri : tri x = s := by simpa [hv] using same v hx'
    rcases unpacked x with ⟨_, _, _, _, _, _, hxc, _, _, hset⟩
    have hy_n : y ∈ ({(ports x).1, (ports x).2.1, (ports x).2.2} : Finset V) := by
      have : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxy
      simpa [hset] using this
    have hy'_n : y' ∈ ({(ports x).1, (ports x).2.1, (ports x).2.2} : Finset V) := by
      have : y' ∈ G.neighborFinset x := (G.mem_neighborFinset x y').mpr hxy'
      simpa [hset] using this
    have y_exit : y = (ports x).2.2 := by
      simp only [mem_insert, mem_singleton] at hy_n
      rcases hy_n with h | h | h
      · have hmem : y ∈ s := by
          rw [← htri, h]
          simp [tri]
        exact False.elim (hy hmem)
      · have hmem : y ∈ s := by
          rw [← htri, h]
          simp [tri]
        exact False.elim (hy hmem)
      · exact h
    have y'_exit : y' = (ports x).2.2 := by
      simp only [mem_insert, mem_singleton] at hy'_n
      rcases hy'_n with h | h | h
      · have hmem : y' ∈ s := by
          rw [← htri, h]
          simp [tri]
        exact False.elim (hy' hmem)
      · have hmem : y' ∈ s := by
          rw [← htri, h]
          simp [tri]
        exact False.elim (hy' hmem)
      · exact h
    exact y_exit.trans y'_exit.symm
  have cycle_disj {i j : ℕ} (hi : i ≤ cyc.length - 1) (hj : j ≤ cyc.length - 1) (hne : i ≠ j) :
      Disjoint (cyc.getVert i).1 (cyc.getVert j).1 := by
    have hverts : cyc.getVert i ≠ cyc.getVert j := by
      intro h
      exact hne (hcyc.getVert_injOn' (by rw [Set.mem_ofPred_eq]; omega) (by rw [Set.mem_ofPred_eq]; omega) h)
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨u, hu⟩ := (cyc.getVert i).2
    obtain ⟨w, hw⟩ := (cyc.getVert j).2
    have hx' : x ∈ tri u := by simpa [hu] using hx
    have hy' : x ∈ tri w := by simpa [hw] using hy
    have : (cyc.getVert i).1 = (cyc.getVert j).1 := by
      simpa [hu, hw] using ((same u hx').symm.trans (same w hy'))
    exact hverts (Subtype.ext this)
  let vert : Fin (2 * cyc.length) → V := fun i =>
    if h : i.val % 2 = 0 then
      (bridge (i.val / 2) (by omega)).1
    else
      (bridge (i.val / 2) (by omega)).2
  have even_bridge {j : ℕ} (hj : j < cyc.length) :
      vert ⟨2 * j, by omega⟩ = (bridge j hj).1 := by
    have hdiv : (⟨2 * j, by omega⟩ : Fin (2 * cyc.length)).val / 2 = j := by simp
    simp [vert, hdiv, show (2 * j) % 2 = 0 by omega]
  have odd_bridge {j : ℕ} (hj : j < cyc.length) :
      vert ⟨2 * j + 1, by omega⟩ = (bridge j hj).2 := by
    have hdiv : (⟨2 * j + 1, by omega⟩ : Fin (2 * cyc.length)).val / 2 = j := by
      simp
      omega
    simp [vert, hdiv, show (2 * j + 1) % 2 = 1 by omega]
  have in_triangle_out {j : ℕ} (hj : j < cyc.length) :
      vert ⟨2 * j, by omega⟩ ∈ (cyc.getVert j).1 := by
    rw [even_bridge hj]
    exact (bridge_spec j hj).1
  have in_triangle_in {j : ℕ} (hj : j < cyc.length) :
      vert ⟨2 * j + 1, by omega⟩ ∈ (cyc.getVert (j + 1)).1 := by
    rw [odd_bridge hj]
    exact (bridge_spec j hj).2.1
  have bridge_adj {j : ℕ} (hj : j < cyc.length) :
      G.Adj (vert ⟨2 * j, by omega⟩) (vert ⟨2 * j + 1, by omega⟩) := by
    rw [even_bridge hj, odd_bridge hj]
    exact (bridge_spec j hj).2.2
  have get_wrap : cyc.getVert cyc.length = cyc.getVert 0 := by
    simp [Walk.getVert_length, Walk.getVert_zero]
  have port_ne {j : ℕ} (hj : j + 1 < cyc.length) :
      vert ⟨2 * j + 1, by omega⟩ ≠ vert ⟨2 * (j + 1), by omega⟩ := by
    intro h
    have hx : vert ⟨2 * (j + 1), by omega⟩ ∈ (cyc.getVert (j + 1)).1 :=
      in_triangle_out (j := j + 1) (by omega)
    have ha_out : vert ⟨2 * j, by omega⟩ ∉ (cyc.getVert (j + 1)).1 :=
      Finset.disjoint_left.mp
        (cycle_disj (i := j) (j := j + 1) (by omega) (by omega) (by omega))
        (in_triangle_out (j := j) (by omega))
    have hb_out : vert ⟨2 * (j + 1) + 1, by omega⟩ ∉ (cyc.getVert (j + 1)).1 := by
      have hidx : j + 2 = cyc.length ∨ j + 2 < cyc.length := by omega
      rcases hidx with hidx | hidx
      · have hdis := cycle_disj (i := j + 1) (j := 0) (by omega) (by omega) (by omega)
        have hmem := in_triangle_in (j := j + 1) (by omega)
        rw [hidx, get_wrap] at hmem
        exact Finset.disjoint_right.mp hdis hmem
      · have hdis := cycle_disj (i := j + 1) (j := j + 2) (by omega) (by omega) (by omega)
        exact Finset.disjoint_right.mp hdis (in_triangle_in (j := j + 1) (by omega))
    have heq := one_exit hx (cyc.getVert (j + 1)).2 ha_out hb_out
      (by simpa [h] using (bridge_adj (j := j) (by omega)).symm)
      (bridge_adj (j := j + 1) (by omega))
    have hidx : j + 2 = cyc.length ∨ j + 2 < cyc.length := by omega
    rcases hidx with hidx | hidx
    · have hdis := cycle_disj (i := j) (j := 0) (by omega) (by omega) (by omega)
      have hmem := in_triangle_in (j := j + 1) (by omega)
      rw [hidx, get_wrap] at hmem
      exact Finset.disjoint_left.mp hdis (in_triangle_out (j := j) (by omega))
        (by simpa [heq] using hmem)
    · have hdis := cycle_disj (i := j) (j := j + 2) (by omega) (by omega) (by omega)
      exact Finset.disjoint_left.mp hdis (in_triangle_out (j := j) (by omega))
        (by simpa [heq] using in_triangle_in (j := j + 1) (by omega))
  have close_ne : vert ⟨2 * cyc.length - 1, by omega⟩ ≠ vert ⟨0, by omega⟩ := by
    intro h
    have hx : vert ⟨0, by omega⟩ ∈ (cyc.getVert 0).1 := in_triangle_out (j := 0) (by omega)
    have hfin0 : (⟨2 * (cyc.length - 1), by omega⟩ : Fin (2 * cyc.length)) =
        ⟨2 * cyc.length - 2, by omega⟩ := by ext; simp; omega
    have hfin1 : (⟨2 * (cyc.length - 1) + 1, by omega⟩ : Fin (2 * cyc.length)) =
        ⟨2 * cyc.length - 1, by omega⟩ := by ext; simp; omega
    have ha_out : vert ⟨2 * cyc.length - 2, by omega⟩ ∉ (cyc.getVert 0).1 := by
      have hdis := cycle_disj (i := cyc.length - 1) (j := 0) (by omega) (by omega) (by omega)
      have hmem := in_triangle_out (j := cyc.length - 1) (by omega)
      exact Finset.disjoint_left.mp hdis (by simpa [hfin0] using hmem)
    have hb_out : vert ⟨1, by omega⟩ ∉ (cyc.getVert 0).1 := by
      have hdis := cycle_disj (i := 0) (j := 1) (by omega) (by omega) (by omega)
      exact Finset.disjoint_right.mp hdis (in_triangle_in (j := 0) (by omega))
    have hadj_back : G.Adj (vert ⟨0, by omega⟩) (vert ⟨2 * cyc.length - 2, by omega⟩) := by
      have hadj := bridge_adj (j := cyc.length - 1) (by omega)
      have hadj' : G.Adj (vert ⟨2 * cyc.length - 2, by omega⟩)
          (vert ⟨2 * cyc.length - 1, by omega⟩) := by simpa [hfin0, hfin1] using hadj
      simpa [h] using hadj'.symm
    have heq := one_exit hx (cyc.getVert 0).2 ha_out hb_out hadj_back
      (bridge_adj (j := 0) (by omega))
    have hdis := cycle_disj (i := cyc.length - 1) (j := 1) (by omega) (by omega) (by omega)
    have hsrc := in_triangle_out (j := cyc.length - 1) (by omega)
    have hdst := in_triangle_in (j := 0) (by omega)
    exact Finset.disjoint_left.mp hdis (by simpa [hfin0] using hsrc) (by simpa [heq] using hdst)
  have port_adj {j : ℕ} (hj : j + 1 < cyc.length) :
      G.Adj (vert ⟨2 * j + 1, by omega⟩) (vert ⟨2 * (j + 1), by omega⟩) := by
    obtain ⟨u, hu⟩ := (cyc.getVert (j + 1)).2
    have hx : vert ⟨2 * j + 1, by omega⟩ ∈ tri u := by
      simpa [hu] using in_triangle_in (j := j) (by omega)
    have hy : vert ⟨2 * (j + 1), by omega⟩ ∈ tri u := by
      simpa [hu] using in_triangle_out (j := j + 1) (by omega)
    exact clique u hx hy (port_ne hj)
  have close_adj : G.Adj (vert ⟨2 * cyc.length - 1, by omega⟩) (vert ⟨0, by omega⟩) := by
    obtain ⟨u, hu⟩ := (cyc.getVert 0).2
    have hx : vert ⟨2 * cyc.length - 1, by omega⟩ ∈ tri u := by
      have hmem := in_triangle_in (j := cyc.length - 1) (by omega)
      rw [show cyc.length - 1 + 1 = cyc.length by omega, get_wrap] at hmem
      simpa [hu, show 2 * (cyc.length - 1) + 1 = 2 * cyc.length - 1 by omega] using hmem
    have hy : vert ⟨0, by omega⟩ ∈ tri u := by
      simpa [hu] using in_triangle_out (j := 0) (by omega)
    exact clique u hx hy close_ne
  let l : List V := List.ofFn vert
  have hlenl : l.length = 2 * cyc.length := by simp [l]
  have hne : l ≠ [] := by
    have : 0 < l.length := by
      rw [hlenl]
      omega
    exact List.ne_nil_of_length_pos this
  have hchain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    by_cases hparity : i % 2 = 0
    · have hj : i / 2 < cyc.length := by omega
      have h0 : (⟨i, by omega⟩ : Fin (2 * cyc.length)) = ⟨2 * (i / 2), by omega⟩ := by
        ext; simp; omega
      have h1 : (⟨i + 1, hi⟩ : Fin (2 * cyc.length)) = ⟨2 * (i / 2) + 1, by omega⟩ := by
        ext; simp; omega
      simpa [h0, h1] using bridge_adj hj
    · have hj : i / 2 + 1 < cyc.length := by omega
      have h0 : (⟨i, by omega⟩ : Fin (2 * cyc.length)) = ⟨2 * (i / 2) + 1, by omega⟩ := by
        ext; simp; omega
      have h1 : (⟨i + 1, hi⟩ : Fin (2 * cyc.length)) = ⟨2 * (i / 2 + 1), by omega⟩ := by
        ext; simp; omega
      simpa [h0, h1] using port_adj hj
  have hinj : Function.Injective vert := by
    intro a b hab
    by_contra hne_ab
    let triIdx (p : ℕ) : ℕ :=
      if p % 2 = 0 then p / 2 else if p / 2 + 1 = cyc.length then 0 else p / 2 + 1
    have idx_lt (p : Fin (2 * cyc.length)) : triIdx p.val ≤ cyc.length - 1 := by
      simp only [triIdx]
      split_ifs <;> omega
    have mem_idx (p : Fin (2 * cyc.length)) : vert p ∈ (cyc.getVert (triIdx p.val)).1 := by
      by_cases hp : p.val % 2 = 0
      · have hmem := in_triangle_out (j := p.val / 2) (by omega)
        have he : (⟨2 * (p.val / 2), by omega⟩ : Fin (2 * cyc.length)) = p := by
          ext; simp; omega
        simpa [triIdx, hp, he] using hmem
      · by_cases hlast : p.val / 2 + 1 = cyc.length
        · have hmem := in_triangle_in (j := p.val / 2) (by omega)
          rw [hlast, get_wrap] at hmem
          have he : (⟨2 * (p.val / 2) + 1, by omega⟩ : Fin (2 * cyc.length)) = p := by
            ext; simp; omega
          simpa [triIdx, hp, hlast, he] using hmem
        · have hmem := in_triangle_in (j := p.val / 2) (by omega)
          have he : (⟨2 * (p.val / 2) + 1, by omega⟩ : Fin (2 * cyc.length)) = p := by
            ext; simp; omega
          simpa [triIdx, hp, hlast, he] using hmem
    by_cases hidx : triIdx a.val = triIdx b.val
    · have slot (p : Fin (2 * cyc.length)) : p.val = 2 * triIdx p.val ∨
          p.val = if triIdx p.val = 0 then 2 * cyc.length - 1 else 2 * triIdx p.val - 1 := by
        simp only [triIdx] at *
        by_cases hp : p.val % 2 = 0
        · left
          simp [hp, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hp)]
        · right
          by_cases hlast : p.val / 2 + 1 = cyc.length
          · simp [hp, hlast]
            omega
          · simp [hp, hlast]
            omega
      have ha_slot := slot a
      have hb_slot := slot b
      have hdiff : a.val ≠ b.val := by
        intro h
        exact hne_ab (Fin.ext h)
      have hports : vert a ≠ vert b := by
        let t := triIdx a.val
        have hta : a.val = 2 * t ∨ a.val = if t = 0 then 2 * cyc.length - 1 else 2 * t - 1 := by
          simpa [t, hidx] using ha_slot
        have htb : b.val = 2 * t ∨ b.val = if t = 0 then 2 * cyc.length - 1 else 2 * t - 1 := by
          simpa [t, hidx] using hb_slot
        let partner : ℕ := if t = 0 then 2 * cyc.length - 1 else 2 * t - 1
        have hsplit : (a.val = 2 * t ∧ b.val = partner) ∨ (b.val = 2 * t ∧ a.val = partner) := by
          rcases hta with ha2 | hap <;> rcases htb with hb2 | hbp
          · exact (hdiff (ha2.trans hb2.symm)).elim
          · left
            exact ⟨ha2, by simpa [partner] using hbp⟩
          · right
            exact ⟨hb2, by simpa [partner] using hap⟩
          · exact (hdiff (hap.trans hbp.symm)).elim
        by_cases ht : t = 0
        · have hne_ports := close_ne
          rcases hsplit with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
          · have ha' : a = ⟨0, by omega⟩ := by ext; simp [ha2, ht]
            have hb' : b = ⟨2 * cyc.length - 1, by omega⟩ := by
              ext; simp [hb2, partner, ht]
            simpa [ha', hb'] using hne_ports.symm
          · have hb' : b = ⟨0, by omega⟩ := by ext; simp [hb2, ht]
            have ha' : a = ⟨2 * cyc.length - 1, by omega⟩ := by
              ext; simp [ha2, partner, ht]
            simpa [ha', hb'] using hne_ports
        · have hj : t - 1 + 1 < cyc.length := by
            have hle := idx_lt a
            omega
          have hne_ports := port_ne (j := t - 1) hj
          have hmul : (⟨2 * (t - 1 + 1), by omega⟩ : Fin (2 * cyc.length)) =
              ⟨2 * t, by omega⟩ := by ext; simp; omega
          rcases hsplit with ⟨ha2, hb2⟩ | ⟨hb2, ha2⟩
          · have ha' : a = ⟨2 * t, by omega⟩ := by ext; simp [ha2]
            have hb' : b = ⟨2 * (t - 1) + 1, by omega⟩ := by
              ext; simp [hb2, partner, ht]; omega
            simpa [ha', hb', hmul] using hne_ports.symm
          · have hb' : b = ⟨2 * t, by omega⟩ := by ext; simp [hb2]
            have ha' : a = ⟨2 * (t - 1) + 1, by omega⟩ := by
              ext; simp [ha2, partner, ht]; omega
            simpa [ha', hb', hmul] using hne_ports
      exact hports hab
    · exact Finset.disjoint_left.mp
        (cycle_disj (i := triIdx a.val) (j := triIdx b.val) (idx_lt a) (idx_lt b) hidx)
        (mem_idx a) (by simpa [hab] using mem_idx b)
  have hnodup : l.Nodup := List.nodup_ofFn_ofInjective hinj
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = vert ⟨2 * cyc.length - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = vert ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using close_adj
  obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne hnodup hchain (by rw [hlenl]; omega) hclose
  refine ⟨k + 1, l.head hne, p, by omega, hp, ?_⟩
  simp [hpl, hlenl, hlen, pow_succ, mul_comm]

/-- Contracting a bridge identifies its endpoints. The quotient is smaller, still has
minimum degree at least three, and every cycle lies entirely on one side. -/
theorem dyadic_of_bridge {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree) {u v : V} (huv : G.Adj u v)
    (hbr : ¬ (G.deleteEdges {s(u, v)}).Reachable u v) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let D := G.deleteEdges {s(u, v)}
  have noCommon (w : V) : ¬ (G.Adj u w ∧ G.Adj v w) := by
    intro h
    apply hbr
    have e1 : D.Adj u w := by
      rw [deleteEdges_adj]
      refine ⟨h.1, ?_⟩
      intro hs
      simp only [Set.mem_singleton_iff] at hs
      rcases Sym2.eq_iff.mp hs with ⟨-, hwv⟩ | ⟨hu, -⟩
      · exact h.2.ne hwv.symm
      · exact huv.ne hu
    have e2 : D.Adj w v := by
      rw [deleteEdges_adj]
      refine ⟨h.2.symm, ?_⟩
      intro hs
      simp only [Set.mem_singleton_iff] at hs
      rcases Sym2.eq_iff.mp hs with ⟨hwu, -⟩ | ⟨-, hvw⟩
      · exact h.1.ne.symm hwu
      · exact huv.ne hvw.symm
    exact ⟨Walk.cons e1 (Walk.cons e2 Walk.nil)⟩
  let S := {x : V // x ≠ v}
  haveI : Nonempty S := ⟨⟨u, huv.ne⟩⟩
  let su : S := ⟨u, huv.ne⟩
  let rel : S → S → Prop := fun x y =>
    (x.1 = u ∧ (G.Adj u y.1 ∨ G.Adj v y.1)) ∨ (x.1 ≠ u ∧ y.1 ≠ u ∧ G.Adj x.1 y.1)
  let H := SimpleGraph.fromRel rel
  have adj_su (y : S) : H.Adj su y ↔ y ≠ su ∧ (G.Adj u y.1 ∨ G.Adj v y.1) := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, hrel⟩
      refine ⟨hne.symm, ?_⟩
      rcases hrel with h | h
      · rcases h with ⟨-, hor⟩ | ⟨hnu, -, -⟩
        · exact hor
        · exact (hnu rfl).elim
      · rcases h with ⟨hyu, -⟩ | ⟨-, hnu, -⟩
        · exact (hne (Subtype.ext hyu.symm)).elim
        · exact (hnu rfl).elim
    · rintro ⟨hne, hor⟩
      exact ⟨hne.symm, Or.inl (Or.inl ⟨rfl, hor⟩)⟩
  have adj_other (x y : S) (hx : x.1 ≠ u) (hy : y.1 ≠ u) :
      H.Adj x y ↔ x ≠ y ∧ G.Adj x.1 y.1 := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · rcases h with ⟨heq, -⟩ | ⟨-, -, hg⟩
        · exact (hx heq).elim
        · exact ⟨hne, hg⟩
      · rcases h with ⟨heq, -⟩ | ⟨-, -, hg⟩
        · exact (hy heq).elim
        · exact ⟨hne, hg.symm⟩
    · rintro ⟨hne, hg⟩
      exact ⟨hne, Or.inl (Or.inr ⟨hx, hy, hg⟩)⟩
  have ordinary (x : S) (hx : x.1 ≠ u) : H.degree x = G.degree x.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    let send (w : V) : S := if h : w = v then su else ⟨w, h⟩
    apply Eq.symm
    refine @Finset.card_bij V S (G.neighborFinset x.val) (H.neighborFinset x)
      (fun w _ => send w) ?_ ?_ ?_
    · intro w hw
      rw [mem_neighborFinset] at hw
      rw [mem_neighborFinset]
      by_cases hv : w = v
      · have hsend : send w = su := by rw [hv]; simp [send, dif_pos rfl]
        rw [hsend]
        exact ((adj_su x).mpr ⟨fun h => hx (congrArg Subtype.val h), Or.inr (hv ▸ hw).symm⟩).symm
      · by_cases hwu : w = u
        · have hsend : send w = su := by
            rw [hwu]
            simp only [send]
            rw [dif_neg huv.ne]
          rw [hsend]
          exact ((adj_su x).mpr ⟨fun h => hx (congrArg Subtype.val h), Or.inl (hwu ▸ hw).symm⟩).symm
        · have hsend : send w = ⟨w, hv⟩ := by simp [send, dif_neg hv]
          rw [hsend]
          exact (adj_other x ⟨w, hv⟩ hx hwu).mpr ⟨fun h => hw.ne (congrArg Subtype.val h), hw⟩
    · intro w1 hw1 w2 hw2 heq
      by_cases h1 : w1 = v <;> by_cases h2 : w2 = v
      · exact h1.trans h2.symm
      · rw [mem_neighborFinset] at hw1 hw2
        have hu2 : w2 = u := by
          have hs1 : send w1 = su := by rw [h1]; simp [send, dif_pos rfl]
          have hs2 : send w2 = ⟨w2, h2⟩ := by simp [send, dif_neg h2]
          exact (congrArg Subtype.val ((hs1.symm.trans heq).trans hs2)).symm
        have hw1v : G.Adj x.1 v := h1 ▸ hw1
        have hw2u : G.Adj x.1 u := hu2 ▸ hw2
        exact (noCommon x.1 ⟨hw2u.symm, hw1v.symm⟩).elim
      · rw [mem_neighborFinset] at hw1 hw2
        have hu1 : w1 = u := by
          have hs2 : send w2 = su := by rw [h2]; simp [send, dif_pos rfl]
          have hs1 : send w1 = ⟨w1, h1⟩ := by simp [send, dif_neg h1]
          exact congrArg Subtype.val ((hs1.symm.trans heq).trans hs2)
        have hw2v : G.Adj x.1 v := h2 ▸ hw2
        have hw1u : G.Adj x.1 u := hu1 ▸ hw1
        exact (noCommon x.1 ⟨hw1u.symm, hw2v.symm⟩).elim
      · have hs1 : send w1 = ⟨w1, h1⟩ := by simp [send, dif_neg h1]
        have hs2 : send w2 = ⟨w2, h2⟩ := by simp [send, dif_neg h2]
        exact congrArg Subtype.val ((hs1.symm.trans heq).trans hs2)
    · intro y hy
      rw [mem_neighborFinset] at hy
      by_cases hysu : y = su
      · have hside := (adj_su x).mp (hysu ▸ hy.symm)
        rcases hside.2 with hu | hv
        · refine ⟨u, ?_, ?_⟩
          · rw [mem_neighborFinset]; exact hu.symm
          · apply Subtype.ext
            simp [send, su, dif_neg huv.ne, hysu]
        · refine ⟨v, ?_, ?_⟩
          · rw [mem_neighborFinset]; exact hv.symm
          · simp [send, hysu]
      · have hyu : y.1 ≠ u := fun h => hysu (Subtype.ext h)
        have hg := (adj_other x y hx hyu).mp hy
        refine ⟨y.1, ?_, ?_⟩
        · rw [mem_neighborFinset]; exact hg.2
        · apply Subtype.ext
          simp [send, y.2]
  have super : H.degree su = G.degree u + G.degree v - 2 := by
    have hqmem : v ∈ G.neighborFinset u := by rw [mem_neighborFinset]; exact huv
    have hpmem : u ∈ G.neighborFinset v := by rw [mem_neighborFinset]; exact huv.symm
    have hdisj : Disjoint ((G.neighborFinset u).erase v) ((G.neighborFinset v).erase u) := by
      rw [Finset.disjoint_left]
      intro w hwl hwr
      rw [mem_erase, mem_neighborFinset] at hwl hwr
      exact noCommon w ⟨hwl.2, hwr.2⟩
    have hbij : (H.neighborFinset su).card =
        (((G.neighborFinset u).erase v) ∪ ((G.neighborFinset v).erase u)).card := by
      refine Finset.card_bij (fun (y : S) (_ : y ∈ H.neighborFinset su) => y.1) ?_ ?_ ?_
      · intro y hy
        rw [mem_neighborFinset] at hy
        have hy' := (adj_su y).mp hy
        rcases hy'.2 with hu | hv
        · exact mem_union.mpr (Or.inl (mem_erase.mpr ⟨y.2, by rw [mem_neighborFinset]; exact hu⟩))
        · exact mem_union.mpr (Or.inr (mem_erase.mpr ⟨fun h =>
            hy'.1 (Subtype.ext (show y.1 = su.1 from h)), by
            rw [mem_neighborFinset]; exact hv⟩))
      · intro y1 _ y2 _ heq
        exact Subtype.ext heq
      · intro w hw
        rw [mem_union] at hw
        rcases hw with hw | hw
        · rw [mem_erase, mem_neighborFinset] at hw
          refine ⟨⟨w, hw.1⟩, ?_, rfl⟩
          rw [mem_neighborFinset]
          exact (adj_su _).mpr ⟨fun h => hw.2.ne (congrArg Subtype.val h).symm, Or.inl hw.2⟩
        · rw [mem_erase, mem_neighborFinset] at hw
          refine ⟨⟨w, hw.2.ne.symm⟩, ?_, rfl⟩
          rw [mem_neighborFinset]
          exact (adj_su _).mpr ⟨fun h => hw.1 (congrArg Subtype.val h), Or.inr hw.2⟩
    rw [← card_neighborFinset_eq_degree, hbij, Finset.card_union_of_disjoint hdisj,
      Finset.card_erase_of_mem hqmem, Finset.card_erase_of_mem hpmem,
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree]
    have hdu : 1 ≤ G.degree u := by
      have := minimum.trans (G.minDegree_le_degree u)
      omega
    have hdv : 1 ≤ G.degree v := by
      have := minimum.trans (G.minDegree_le_degree v)
      omega
    omega
  have minimumH : 3 ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro x
    by_cases hx : x = su
    · have lower : 3 ≤ G.degree u + G.degree v - 2 := by
        have hdu := minimum.trans (G.minDegree_le_degree u)
        have hdv := minimum.trans (G.minDegree_le_degree v)
        omega
      rw [hx]
      exact lower.trans (le_of_eq super.symm)
    · have hxu : x.1 ≠ u := fun h => hx (Subtype.ext h)
      have lower : 3 ≤ G.degree x.1 := minimum.trans (G.minDegree_le_degree x.1)
      exact (ordinary x hxu).symm ▸ lower
  have sumImage : ∑ x : S, G.degree x.1 =
      ∑ w ∈ (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩, G.degree w :=
    (Finset.sum_map (Finset.univ : Finset S) (⟨Subtype.val, Subtype.val_injective⟩ : S ↪ V)
      (fun w => G.degree w)).symm
  have himg : (Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ =
      (Finset.univ : Finset V).erase v := by
    ext w
    constructor
    · intro hw
      rw [Finset.mem_map] at hw
      obtain ⟨x, -, rfl⟩ := hw
      exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩
    · intro hw
      rw [Finset.mem_erase] at hw
      rw [Finset.mem_map]
      exact ⟨⟨w, hw.1⟩, Finset.mem_univ _, rfl⟩
  have sumS : ∑ x : S, G.degree x.1 + G.degree v = ∑ w : V, G.degree w := by
    rw [sumImage, himg]
    exact Finset.sum_erase_add (Finset.univ : Finset V) (fun w => G.degree w) (Finset.mem_univ v)
  have sumTwice : ∑ x : S, H.degree x + 2 = ∑ w : V, G.degree w := by
    have hadd := Finset.sum_erase_add (Finset.univ : Finset S)
      (fun x : S => H.degree x) (Finset.mem_univ su)
    have herase : ∑ x ∈ (Finset.univ : Finset S).erase su, H.degree x =
        ∑ x ∈ (Finset.univ : Finset S).erase su, G.degree x.1 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx' : x ≠ su := (Finset.mem_erase.mp hx).1
      exact ordinary x (fun h => hx' (Subtype.ext h))
    have hdu : 3 ≤ G.degree u := minimum.trans (G.minDegree_le_degree u)
    have hdv : 3 ≤ G.degree v := minimum.trans (G.minDegree_le_degree v)
    have hcancel : G.degree u + G.degree v - 2 + 2 = G.degree u + G.degree v :=
      Nat.sub_add_cancel (by omega)
    calc
      ∑ x, H.degree x + 2
          = (∑ x ∈ (Finset.univ : Finset S).erase su, H.degree x + H.degree su) + 2 := by
            rw [← hadd]
      _ = (∑ x ∈ (Finset.univ : Finset S).erase su, G.degree x.1 +
            (G.degree u + G.degree v - 2)) + 2 := by rw [herase, super]
      _ = ∑ x ∈ (Finset.univ : Finset S).erase su, G.degree x.1 +
            ((G.degree u + G.degree v - 2) + 2) := by omega
      _ = ∑ x ∈ (Finset.univ : Finset S).erase su, G.degree x.1 +
            (G.degree u + G.degree v) := by rw [hcancel]
      _ = (∑ x ∈ (Finset.univ : Finset S).erase su, G.degree x.1 + G.degree u) +
            G.degree v := by omega
      _ = (∑ x : S, G.degree x.1) + G.degree v := by
            rw [← Finset.sum_erase_add (Finset.univ : Finset S) (fun x : S => G.degree x.1)
              (Finset.mem_univ su)]
      _ = ∑ w, G.degree w := sumS
  have cards : H.edgeFinset.card + 1 = G.edgeFinset.card := by
    have sumDegH := H.sum_degrees_eq_twice_card_edges
    have sumDegG := G.sum_degrees_eq_twice_card_edges
    have htwice : 2 * H.edgeFinset.card + 2 = 2 * G.edgeFinset.card := by
      rw [← sumDegH, ← sumDegG]
      exact sumTwice
    omega
  have hcard : Fintype.card S < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := v)
      (by
        intro hr
        obtain ⟨x, hx⟩ := hr
        exact x.2 hx)
  have smaller : Fintype.card S + H.edgeFinset.card < n := by omega
  obtain ⟨k, _, cyc, hk, hc, hl⟩ := ih _ smaller S H rfl minimumH
  have build {m : ℕ} (hm : 3 ≤ m) (img : Fin m → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < m) →
        G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩))
      (close : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩))
      (inj : Function.Injective img) :
      ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = m := by
    let l := List.ofFn img
    have hne : l ≠ [] := by
      intro hempty
      have := List.ofFn_eq_nil_iff.mp hempty
      omega
    have nodup : l.Nodup := by
      rw [List.nodup_ofFn]
      exact inj
    have chain : l.IsChain G.Adj := by
      rw [List.isChain_ofFn]
      intro i hi
      simpa using adj i hi
    have hlong : 3 ≤ l.length := by simp [l, hm]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = img ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  have injGet {a : S} (p : H.Walk a a) (hp : p.IsCycle) {i j : ℕ}
      (hi : i < p.length) (hj : j < p.length) (heq : p.getVert i = p.getVert j) : i = j := by
    have hnodup := hp.nodup_dropLast_support
    have hlenp : p.support.dropLast.length = p.length := by
      rw [List.length_dropLast, p.length_support]
      omega
    have hi' : i < p.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < p.support.dropLast.length := by simpa [hlenp] using hj
    have hie : p.support.dropLast[i] = p.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  by_cases hmem : su ∈ cyc.support
  · let d := cyc.rotate su hmem
    have hd : d.IsCycle := hc.rotate hmem
    have hlen3 : 3 ≤ d.length := hd.isCircuit.three_le_length
    have notSu (t : ℕ) (ht : t < d.length) (h0 : t ≠ 0) : d.getVert t ≠ su := by
      intro heq
      exact h0 (injGet d hd ht (by omega : 0 < d.length) (heq.trans d.getVert_zero.symm))
    let nxt := d.snd
    let pred := d.penultimate
    have hnotnil : ¬ d.Nil := by
      rw [Walk.not_nil_iff_lt_length]
      omega
    have hnxt : H.Adj su nxt := d.adj_snd hnotnil
    have hpred : H.Adj su pred := (d.adj_penultimate hnotnil).symm
    have exclusive (y : S) (hy : H.Adj su y) :
        (G.Adj u y.1 ∧ ¬ G.Adj v y.1) ∨ (G.Adj v y.1 ∧ ¬ G.Adj u y.1) := by
      have hy' := (adj_su y).mp hy
      rcases hy'.2 with hu | hv
      · exact Or.inl ⟨hu, fun hva => noCommon y.1 ⟨hu, hva⟩⟩
      · exact Or.inr ⟨hv, fun hua => noCommon y.1 ⟨hua, hv⟩⟩
    have bridgeU {x : S} (hu : G.Adj u x.1) : D.Adj u x.1 := by
      rw [deleteEdges_adj]
      refine ⟨hu, ?_⟩
      intro hs
      simp only [Set.mem_singleton_iff] at hs
      rcases Sym2.eq_iff.mp hs with ⟨-, hxv⟩ | ⟨hvu, -⟩
      · exact x.2 hxv
      · exact huv.ne hvu
    have bridgeV {x : S} (hx : x ≠ su) (hv : G.Adj v x.1) : D.Adj v x.1 := by
      rw [deleteEdges_adj]
      refine ⟨hv, ?_⟩
      intro hs
      simp only [Set.mem_singleton_iff] at hs
      rcases Sym2.eq_iff.mp hs with ⟨hvu, -⟩ | ⟨-, hxu⟩
      · exact huv.ne hvu.symm
      · exact hx (Subtype.ext hxu)
    let mid : List V := List.ofFn (fun j : Fin (d.length - 1) => (d.getVert (j.1 + 1)).1)
    have hmidne : mid ≠ [] := by
      intro hempty
      have := List.ofFn_eq_nil_iff.mp hempty
      omega
    have hchain : mid.IsChain G.Adj := by
      rw [List.isChain_ofFn]
      intro i hi
      have ha := d.adj_getVert_succ (i := i + 1) (by omega)
      have h1 := notSu (i + 1) (by omega) (by omega)
      have h2 := notSu (i + 2) (by omega) (by omega)
      exact ((adj_other _ _ (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).mp ha).2
    let path := ofSupport mid hmidne hchain
    have avoid : s(u, v) ∉ path.edges := by
      intro hmeme
      obtain ⟨i, hi, heq⟩ := (Walk.mk_mem_edges_iff_exists path).mp hmeme
      have endNe (t : ℕ) (ht : t ≤ path.length) : path.getVert t ≠ u := by
        intro hu
        have hmemv : path.getVert t ∈ mid := by
          have hsup : path.support = mid := support_ofSupport hmidne hchain
          have hmems : path.getVert t ∈ path.support := path.getVert_mem_support t
          simpa [hsup] using hmems
        rw [List.mem_ofFn] at hmemv
        obtain ⟨j, hj⟩ := hmemv
        exact notSu (j.1 + 1) (by omega) (by omega) (Subtype.ext (hj.trans hu))
      rcases Sym2.eq_iff.mp heq with ⟨hl, -⟩ | ⟨-, hr⟩
      · exact endNe i (Nat.le_of_lt hi) hl
      · exact endNe (i + 1) (Nat.succ_le_of_lt hi) hr
    let q := path.toDeleteEdge s(u, v) avoid
    have hhead : mid.head hmidne = nxt.1 := by
      simp [mid, nxt, List.head_eq_getElem, List.getElem_ofFn]
    have hlast : mid.getLast hmidne = pred.1 := by
      have hidx : d.length - 1 - 1 + 1 = d.length - 1 := by omega
      simp [mid, pred, Walk.penultimate, List.getLast_eq_getElem, List.getElem_ofFn, hidx]
    have qwalk : D.Walk nxt.1 pred.1 := q.copy hhead hlast
    rcases exclusive nxt hnxt with ⟨huN, -⟩ | ⟨hvN, -⟩
    · rcases exclusive pred hpred with ⟨huP, -⟩ | ⟨hvP, -⟩
      · let img : Fin d.length → V := fun i => (d.getVert i.1).1
        obtain ⟨w, pth, hp, hpl⟩ := build hlen3 img
          (fun i hi => by
            by_cases h0 : i = 0
            · simpa [img, h0, nxt] using huN
            · have ha := d.adj_getVert_succ (i := i) (Nat.lt_of_succ_lt hi)
              have h1 := notSu i (Nat.lt_of_succ_lt hi) h0
              have h2 := notSu (i + 1) hi (by omega)
              simpa [img] using
                ((adj_other _ _ (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).mp ha).2)
          (by simpa [img, pred] using huP.symm)
          (fun i j h => by
            apply Fin.ext
            exact injGet d hd i.2 j.2 (Subtype.ext h))
        refine ⟨k, w, pth, hk, hp, ?_⟩
        rw [hpl, show d.length = cyc.length from by simp [d], hl]
      · exact (hbr ⟨(Walk.cons (bridgeU huN) qwalk).append
          (Walk.cons (bridgeV hpred.ne.symm hvP).symm Walk.nil)⟩).elim
    · rcases exclusive pred hpred with ⟨huP, -⟩ | ⟨hvP, -⟩
      · have hreach : D.Reachable v u :=
          ⟨(Walk.cons (bridgeV hnxt.ne.symm hvN) qwalk).append
            (Walk.cons (bridgeU huP).symm Walk.nil)⟩
        exact (hbr hreach.symm).elim
      · let img : Fin d.length → V := fun i =>
          if h : d.getVert i.1 = su then v else (d.getVert i.1).1
        obtain ⟨w, pth, hp, hpl⟩ := build hlen3 img
          (fun i hi => by
            by_cases h0 : i = 0
            · have hsu : d.getVert 0 = su := d.getVert_zero
              have hnot : d.getVert 1 ≠ su := notSu 1 (by omega) (by omega)
              simpa [img, h0, hsu, hnot, nxt] using hvN
            · have ha := d.adj_getVert_succ (i := i) (Nat.lt_of_succ_lt hi)
              have h1 := notSu i (Nat.lt_of_succ_lt hi) h0
              have h2 := notSu (i + 1) hi (by omega)
              have hg :=
                ((adj_other _ _ (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).mp ha).2
              simpa [img, h1, h2] using hg)
          (by
            have hnot : d.getVert (d.length - 1) ≠ su := notSu _ (by omega) (by omega)
            simpa [img, pred, d.getVert_zero, hnot] using hvP.symm)
          (fun i j h => by
            by_cases hi : d.getVert i.1 = su <;> by_cases hj : d.getVert j.1 = su
            · exact Fin.ext (injGet d hd i.2 j.2 (hi.trans hj.symm))
            · exact ((d.getVert j.1).2 (by simpa [img, hi, hj] using h.symm)).elim
            · exact ((d.getVert i.1).2 (by simpa [img, hi, hj] using h)).elim
            · exact Fin.ext (injGet d hd i.2 j.2
                (Subtype.ext (by simpa [img, hi, hj] using h))))
        refine ⟨k, w, pth, hk, hp, ?_⟩
        rw [hpl, show d.length = cyc.length from by simp [d], hl]
  · have hlen3 : 3 ≤ cyc.length := hc.isCircuit.three_le_length
    have notOn (t : ℕ) (ht : t < cyc.length) : cyc.getVert t ≠ su := by
      intro heq
      exact hmem (heq ▸ cyc.getVert_mem_support t)
    let img : Fin cyc.length → V := fun i => (cyc.getVert i.1).1
    obtain ⟨w, pth, hp, hpl⟩ := build hlen3 img
      (fun i hi => by
        have ha := cyc.adj_getVert_succ (i := i) (Nat.lt_of_succ_lt hi)
        have h1 := notOn i (Nat.lt_of_succ_lt hi)
        have h2 := notOn (i + 1) hi
        simpa [img] using
          ((adj_other _ _ (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).mp ha).2)
      (by
        have ha := cyc.adj_getVert_succ (i := cyc.length - 1) (by omega)
        have hidx : cyc.length - 1 + 1 = cyc.length := by omega
        have ha0 : H.Adj (cyc.getVert (cyc.length - 1)) (cyc.getVert 0) := by
          rw [hidx] at ha
          simpa [cyc.getVert_length, cyc.getVert_zero] using ha
        have h1 := notOn (cyc.length - 1) (by omega)
        have h2 := notOn 0 (by omega)
        have hg :=
          ((adj_other _ _ (fun h => h1 (Subtype.ext h)) (fun h => h2 (Subtype.ext h))).mp ha0).2
        simpa [img] using hg)
      (fun i j h => by
        apply Fin.ext
        exact injGet cyc hc i.2 j.2 (Subtype.ext h))
    refine ⟨k, w, pth, hk, hp, ?_⟩
    rw [hpl, hl]

theorem solve_restricted (cubic : H1) (mixed : H2) (n : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card = n → 3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G finite dec measure minimum
    classical
    haveI : Nonempty V := nonempty_of_min_degree G minimum
    by_cases hpre : G.Preconnected
    · by_cases hbridge : ∀ a b, G.Adj a b →
        (G.deleteEdges {s(a, b)}).Reachable a b
      · by_cases square : ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
            ([a, b, c, d] : List V).Nodup
        · obtain ⟨a, b, c, d, hab, hbc, hcd, hda, nd⟩ := square
          obtain ⟨w, p, hp, hl⟩ := c4_of_quad hab hbc hcd hda nd
          refine ⟨2, w, p, by decide, hp, ?_⟩
          rw [hl]
          decide
        · by_cases c8 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 8
          · obtain ⟨v, c, hc, hl⟩ := c8
            refine ⟨3, v, c, by decide, hc, ?_⟩
            rw [hl]
            decide
          · by_cases c16 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 16
            · obtain ⟨v, c, hc, hl⟩ := c16
              refine ⟨4, v, c, by decide, hc, ?_⟩
              rw [hl]
              decide
            · by_cases split : ∃ v a b c a1 a2 b1 c1,
                  G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧
                  G.Adj a a1 ∧ G.Adj a a2 ∧ G.Adj b b1 ∧ G.Adj c c1 ∧
                  G.Adj a1 b1 ∧ G.Adj a2 c1 ∧
                  ([v, a, b, c, a1, a2, b1, c1] : List V).Nodup
              · obtain ⟨v, a, b, c, a1, a2, b1, c1, hva, hvb, hvc, ha1, ha2, hb1, hc1, he1, he2, nd⟩ :=
                  split
                obtain ⟨w, p, hp, hl⟩ := c8_of_split hva hvb hvc ha1 ha2 hb1 hc1 he1 he2 nd
                refine ⟨3, w, p, by decide, hp, ?_⟩
                rw [hl]
                decide
              · by_cases linked : ∃ v a b x a1 a2 b1 b2,
                    G.Adj v a ∧ G.Adj v b ∧
                    G.Adj a a1 ∧ G.Adj a a2 ∧ G.Adj a1 a2 ∧
                    G.Adj b b1 ∧ G.Adj b b2 ∧ G.Adj b1 b2 ∧
                    G.Adj a1 x ∧ G.Adj b1 x ∧
                    ([v, a, b, x, a1, a2, b1, b2] : List V).Nodup
                · obtain ⟨v, a, b, x, a1, a2, b1, b2, va, vb, aa1, aa2, a12, bb1, bb2, b12, xa, xb, nd⟩ :=
                    linked
                  obtain ⟨w, p, hp, hl⟩ :=
                    c8_of_linked_triangles va vb aa1 aa2 a12 bb1 bb2 b12 xa xb nd
                  refine ⟨3, w, p, by decide, hp, ?_⟩
                  rw [hl]
                  decide
                · by_cases shared : ∃ (k : ℕ) (u : V) (c1 c2 : G.Walk u u),
                      2 ≤ k ∧ c1.IsCycle ∧ c2.IsCycle ∧
                      c1.length = 2 ^ k + 1 ∧ c2.length = 2 ^ k + 1 ∧
                      c1.getVert 1 = c2.getVert 1 ∧
                      (c1.drop 1).support.tail.Disjoint (c2.drop 1).reverse.support.tail
                  · obtain ⟨k, u, c1, c2, hk, hc1, hc2, h1, h2, hvert, hdisj⟩ := shared
                    obtain ⟨w, p, hp, hl⟩ := dyadic_of_shared_edge hc1 hc2 k hk h1 h2 hvert hdisj
                    refine ⟨k + 1, w, p, by omega, hp, hl⟩
                  · by_cases uniform : ∀ v, G.degree v = 3
                    · by_cases covered : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
                      · haveI : DecidableEq V := Classical.decEq V
                        exact dyadic_of_triangle_cover ih G measure minimum uniform square covered
                      · exact cubic V G inferInstance uniform square split linked shared covered c8 c16 hpre hbridge
                    have mixedDegrees : ∃ v, 3 < G.degree v := by
                      rw [not_forall] at uniform
                      obtain ⟨v, hv⟩ := uniform
                      have lower := minimum.trans (G.minDegree_le_degree v)
                      exact ⟨v, by omega⟩
                    by_cases edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
                    · by_cases vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3
                      · exact mixed V G minimum mixedDegrees edgeCondition vertexCondition linked c8 c16 hpre hbridge
                      · rw [not_forall] at vertexCondition
                        obtain ⟨a, bad⟩ := vertexCondition
                        let S : Set V := {v | v ≠ a}
                        let H := G.induce S
                        have positive : 0 < G.degree a := Nat.lt_of_lt_of_le (by decide)
                          (minimum.trans (G.minDegree_le_degree a))
                        obtain ⟨neighbor, hneighbor⟩ := (G.degree_pos_iff_exists_adj a).mp positive
                        haveI : Nonempty S := ⟨⟨neighbor, hneighbor.ne.symm⟩⟩
                        have minimumH : 3 ≤ H.minDegree := by
                          apply H.le_minDegree_of_forall_le_degree
                          intro x
                          have lower := minimum.trans (G.minDegree_le_degree x.val)
                          by_cases hx : G.Adj x.val a
                          · have higher : 3 < G.degree x.val := by
                              have ne : G.degree x.val ≠ 3 := fun eq => bad ⟨x.val, hx.symm, eq⟩
                              omega
                            have erased : (H.neighborFinset x).map (.subtype (· ∈ S)) =
                                (G.neighborFinset x.val).erase a := by
                              rw [SimpleGraph.map_neighborFinset_induce]
                              ext y
                              simp [S, and_comm]
                            have cards := congrArg Finset.card erased
                            rw [Finset.card_map, card_neighborFinset_eq_degree,
                              Finset.card_erase_of_mem ((G.mem_neighborFinset x.val a).mpr hx),
                              card_neighborFinset_eq_degree] at cards
                            omega
                          · have unchanged : H.degree x = G.degree x.val :=
                              SimpleGraph.degree_induce_of_neighborSet_subset
                                (fun y hy eq => hx (eq ▸ hy))
                            omega
                        have hv : Fintype.card S < Fintype.card V :=
                          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
                            (b := a) (fun ⟨x, eq⟩ => x.property eq)
                        have he : H.edgeFinset.card ≤ G.edgeFinset.card := by
                          have mapped := SimpleGraph.map_edgeFinset_induce (s := S) (G := G)
                          rw [← Finset.card_map (f := (Function.Embedding.subtype (· ∈ S)).sym2Map), mapped]
                          exact Finset.card_le_card Finset.inter_subset_left
                        have smaller : Fintype.card S + H.edgeFinset.card < n := by omega
                        obtain ⟨k, v, c, hk, hc, hl⟩ := ih _ smaller S H rfl minimumH
                        let lift : H →g G := ⟨Subtype.val, fun h => h⟩
                        exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩
                    · push Not at edgeCondition
                      obtain ⟨a, b, hadj, ha, hb⟩ := edgeCondition
                      have hda := minimum.trans (G.minDegree_le_degree a)
                      have hdb := minimum.trans (G.minDegree_le_degree b)
                      let H := G.deleteEdges {s(a, b)}
                      have minimumH : 3 ≤ H.minDegree :=
                        H.le_minDegree_of_forall_le_degree 3
                          (delete_edge_degree G a b minimum (by omega) (by omega))
                      have reduced : H.edgeFinset = G.edgeFinset.erase s(a, b) := by
                        ext e
                        simp [H, edgeSet_deleteEdges, and_comm]
                      have edgeOf : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
                      have strict : H.edgeFinset.card < G.edgeFinset.card := by
                        rw [reduced]
                        exact Finset.card_erase_lt_of_mem edgeOf
                      have smaller : Fintype.card V + H.edgeFinset.card < n := by omega
                      obtain ⟨k, v, walk, hk, hc, hl⟩ := ih _ smaller V H rfl minimumH
                      let hom : H →g G := Hom.ofLE (G.deleteEdges_le _)
                      have hinj : Function.Injective hom := Function.injective_id
                      exact ⟨k, v, walk.map hom, hk, hc.map hinj, by simpa using hl⟩

      · push Not at hbridge
        obtain ⟨a, b, hab, hsep⟩ := hbridge
        haveI : DecidableEq V := Classical.decEq V
        exact dyadic_of_bridge ih G measure minimum hab hsep

    · simp only [SimpleGraph.Preconnected] at hpre
      push Not at hpre
      obtain ⟨u, v, hsep⟩ := hpre
      let C := G.connectedComponentMk u
      have hu : u ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
      have hv : v ∉ C.supp := by
        intro hvmem
        exact hsep (ConnectedComponent.reachable_of_mem_supp C hu hvmem)
      haveI : Nonempty C := ⟨⟨u, hu⟩⟩
      let H := C.toSimpleGraph
      have minimumH : 3 ≤ H.minDegree := by
        apply H.le_minDegree_of_forall_le_degree
        intro x
        have hsub : G.neighborSet x.val ⊆ C.supp := by
          intro y hy
          exact ConnectedComponent.mem_supp_of_adj_mem_supp C x.prop hy
        have lower : 3 ≤ G.degree x.val := minimum.trans (G.minDegree_le_degree x.val)
        have hdeg : H.degree x = G.degree x.val := by
          rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
          refine Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_
          · intro y hy
            rw [mem_neighborFinset] at hy ⊢
            exact (C.toSimpleGraph_adj x.prop y.prop).mp (by simpa [H] using hy)
          · intro y1 _ y2 _ eq
            exact Subtype.ext eq
          · intro y hy
            rw [mem_neighborFinset] at hy
            have hyC : y ∈ C.supp := hsub hy
            refine ⟨⟨y, hyC⟩, ?_, rfl⟩
            rw [mem_neighborFinset]
            exact (C.toSimpleGraph_adj x.prop hyC).mpr hy
        exact hdeg.symm ▸ lower
      have hcard : Fintype.card C < Fintype.card V :=
        Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective (b := v)
          (by
            intro hr
            obtain ⟨x, hx⟩ := hr
            exact hv (hx ▸ x.prop))
      have he : H.edgeFinset.card ≤ G.edgeFinset.card := by
        refine Finset.card_le_card_of_injOn (fun e => Sym2.map Subtype.val e) ?_ ?_
        · intro e hemem
          rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hemem ⊢
          exact Sym2.inductionOn
            (f := fun e => e ∈ H.edgeSet → Sym2.map Subtype.val e ∈ G.edgeSet) e
            (fun x y hxy => by
              rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
              exact (C.toSimpleGraph_adj x.prop y.prop).mp hxy) hemem
        · intro e1 _ e2 _ h
          exact Sym2.map.injective Subtype.val_injective h
      have smaller : Fintype.card C + H.edgeFinset.card < n := by omega
      obtain ⟨k, w, c, hk, hc, hl⟩ := ih _ smaller C H rfl minimumH
      let lift : H →g G := ⟨Subtype.val, fun h => h⟩
      exact ⟨k, w.val, c.map lift, hk, hc.map Subtype.val_injective,
        by rw [Walk.length_map]; exact hl⟩


theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro cubic mixed V G finite dec minimum
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  have minimumH : 3 ≤ H.minDegree := i.minDegree_eq ▸ minimum
  obtain ⟨k, v, c, hk, hc, hl⟩ := solve_restricted cubic mixed _ _ H rfl minimumH
  exact ⟨k, i v, c.map i.toHom, hk, hc.map i.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R9
