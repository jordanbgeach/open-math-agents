import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Tactic.FinCases

/-! A 4-cycle is already a dyadic cycle, and so is the 8-cycle built when the two
children of one vertex send edges into the other two branches. -/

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
    (¬ ∃ (k : ℕ) (u : V) (c1 c2 : G.Walk u u),
      2 ≤ k ∧ c1.IsCycle ∧ c2.IsCycle ∧
      c1.length = 2 ^ k + 1 ∧ c2.length = 2 ^ k + 1 ∧
      c1.getVert 1 = c2.getVert 1 ∧
      (c1.drop 1).support.tail.Disjoint (c2.drop 1).reverse.support.tail) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- The noncubic case after removing dispensable edges and vertices.
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree → (∃ v, 3 < G.degree v) →
    (∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3) →
    (∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3) →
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

theorem solve_restricted (cubic : H1) (mixed : H2) (n : ℕ) :
    ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
      Fintype.card V + G.edgeFinset.card = n → 3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V G finite dec measure minimum
    classical
    haveI : Nonempty V := nonempty_of_min_degree G minimum
    by_cases square : ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
        ([a, b, c, d] : List V).Nodup
    · obtain ⟨a, b, c, d, hab, hbc, hcd, hda, nd⟩ := square
      obtain ⟨w, p, hp, hl⟩ := c4_of_quad hab hbc hcd hda nd
      refine ⟨2, w, p, by decide, hp, ?_⟩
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
      · by_cases shared : ∃ (k : ℕ) (u : V) (c1 c2 : G.Walk u u),
            2 ≤ k ∧ c1.IsCycle ∧ c2.IsCycle ∧
            c1.length = 2 ^ k + 1 ∧ c2.length = 2 ^ k + 1 ∧
            c1.getVert 1 = c2.getVert 1 ∧
            (c1.drop 1).support.tail.Disjoint (c2.drop 1).reverse.support.tail
        · obtain ⟨k, u, c1, c2, hk, hc1, hc2, h1, h2, hvert, hdisj⟩ := shared
          obtain ⟨w, p, hp, hl⟩ := dyadic_of_shared_edge hc1 hc2 k hk h1 h2 hvert hdisj
          refine ⟨k + 1, w, p, by omega, hp, hl⟩
        · by_cases uniform : ∀ v, G.degree v = 3
          · exact cubic V G inferInstance uniform square split shared
          have mixedDegrees : ∃ v, 3 < G.degree v := by
            rw [not_forall] at uniform
            obtain ⟨v, hv⟩ := uniform
            have lower := minimum.trans (G.minDegree_le_degree v)
            exact ⟨v, by omega⟩
          by_cases edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
          · by_cases vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3
            · exact mixed V G minimum mixedDegrees edgeCondition vertexCondition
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
