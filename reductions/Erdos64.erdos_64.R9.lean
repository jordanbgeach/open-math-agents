import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.List.ChainOfFn
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators

/-! A 4-cycle is already a dyadic cycle. An 8-cycle appears when the two children of
one vertex send edges into the other two branches, and also when two triangles
on neighbors of one vertex share a common neighbor. A disconnected graph reduces
to one component, which is strictly smaller. A bridge contracts to one vertex.
Every cycle of that contraction lies on one side and keeps its length.
If two cycles meet again after m steps and the remaining paths are internally
disjoint with lengths adding to 2^k, those paths form a cycle of length 2^k.
If every degree-three vertex has exactly one degree-three neighbor, the vertices
of higher degree form a smaller graph and a dyadic cycle there doubles.
If every degree-three vertex lies in a triangle with its two degree-three
neighbors, those triangles and the vertices of higher degree form a smaller
graph and a dyadic cycle there doubles.
If some nonempty set of higher-degree vertices has three distinct neighbors
in that set, each joined to it by a degree-three vertex, that set carries a
smaller minimum-degree-three graph and a dyadic cycle there doubles.
If higher-degree vertices form a cycle of length at least 16 and consecutive
vertices of that cycle are joined by a degree-three vertex, inserting those
vertices doubles the cycle.
If a proper subset induces a subgraph of minimum degree at least three, that
subgraph is strictly smaller and a dyadic cycle there is a dyadic cycle.
If a proper set has three neighbors inside it for every vertex, each joined
by an outside vertex with no further neighbor in the set, that set carries a
smaller minimum-degree-three graph and a dyadic cycle there doubles.
The same private paths are excluded when some degree exceeds three.
If successive vertices of a cycle of length 2^k, k at least 4, are joined by a
vertex off the cycle with no other neighbor on the cycle, inserting those
vertices doubles the cycle.
If a proper set has, for every vertex, three paths of length 4 to other vertices
of the set and those internal vertices are all distinct, the set carries a smaller
minimum-degree-three graph and a dyadic cycle there has four times the length.
If each step of a cycle of length 2^k, k at least 3, expands to a path of length
4 through fresh vertices, the resulting cycle has length 2^(k+2).
The expansion does not use vertex degrees, so the mixed case loses it as well.
A cubic graph that contains a triangle but is not covered by triangles is a
separate lemma.
A block decomposition of a cycle whose length is a higher power of two is that
cycle itself, so those decompositions are discharged before the cubic lemmas.
If a proper set has three paths of length 8 from each vertex to other vertices
of the set, on distinct internal vertices, the set carries a smaller
minimum-degree-three graph and a dyadic cycle there has eight times the length.
Both cubic lemmas may assume there is no such set.
A cycle of length 8, 16, or 32 is already a dyadic cycle, so both cubic lemmas
may assume there is none. -/

namespace OMA.R_Erdos64_erdos_64_R9

open SimpleGraph Walk Finset

-- Cubic graphs with no 4-cycle and no split second neighborhood.
def H1 : Prop :=
  ∀(V:Type) (G:SimpleGraph V)[Fintype V] [DecidableRel G.Adj],Nonempty V→(∀v,G.degree v=3)→(¬∃a b c d,G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a∧([a,b,c,d]:List V).Nodup)→(¬∃v a b c a1 a2 b1 c1,G.Adj v a∧G.Adj v b∧G.Adj v c∧G.Adj a a1∧G.Adj a a2∧G.Adj b b1∧G.Adj c c1∧G.Adj a1 b1∧G.Adj a2 c1∧([v,a,b,c,a1,a2,b1,c1]:List V).Nodup)→(¬∃v a b x a1 a2 b1 b2,G.Adj v a∧G.Adj v b∧G.Adj a a1∧G.Adj a a2∧G.Adj a1 a2∧G.Adj b b1∧G.Adj b b2∧G.Adj b1 b2∧G.Adj a1 x∧G.Adj b1 x∧([v,a,b,x,a1,a2,b1,b2]:List V).Nodup)→(¬∃(m a b k:ℕ) (u:V) (c1 c2:G.Walk u u),1≤ m∧1≤ a∧1≤ b∧2≤k∧a+b=2^k∧c1.IsCycle∧c2.IsCycle∧c1.length=a+m∧c2.length=b+m∧c1.getVert m=c2.getVert m∧(c1.drop m).support.tail.Disjoint (c2.drop m).reverse.support.tail)→(¬∀v,∃a b,G.Adj v a∧G.Adj v b∧G.Adj a b)→(¬∃k:ℕ,3≤k∧k≤5∧∃(v:V) (c:G.Walk v v),c.IsCycle∧c.length=2^k)→(∀u v,G.Reachable u v)→(∀a b,G.Adj a b→(G.deleteEdges {s(a,b)}).Reachable a b)→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S)∧∃u:Fin 3→V,(∀i,u i∉S∧(∀z∈S,G.Adj (u i) z→z=x∨z=a i)∧G.Adj x (u i)∧G.Adj (a i) (u i)))→(¬∃k:ℕ,4≤k∧∃w:(Fin (2^k)→V),(∀i j,i≠j→w i≠w j)∧∀i,∃u,(∀j,u≠w j∧(G.Adj u (w j)→j=i∨j=i+1))∧G.Adj (w i) u∧G.Adj (w (i+1)) u)→(¬∃k:ℕ,3≤k∧∃f:(Fin (2^k)→Fin 4→V),(∀i j p q,f i p=f j q→i=j∧p=q)∧∀i,(∀r:Fin 3,G.Adj (f i r.castSucc) (f i r.succ))∧G.Adj (f i 3) (f (i+1) 0))→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∃p:V→Fin 3→Fin 3→V,(∀x y,x∈S→y∈S→∀i j r s,p x i r=p y j s→x=y∧i=j∧r=s)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S∧∀r:Fin 3,p x i r∉S)∧(∀i,G.Adj x (p x i 0)∧G.Adj (p x i 0) (p x i 1)∧G.Adj (p x i 1) (p x i 2)∧G.Adj (p x i 2) (a i)))→(¬∃a b c,G.Adj a b∧G.Adj b c∧G.Adj c a)→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∃p:V→Fin 3→Fin 7→V,(∀x y,x∈S→y∈S→∀i j r s,p x i r=p y j s→x=y∧i=j∧r=s)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S∧∀r:Fin 7,p x i r∉S)∧(∀i,G.Adj x (p x i 0)∧(∀r:Fin 6,G.Adj (p x i r.castSucc) (p x i r.succ))∧G.Adj (p x i 6) (a i)))→∃(k:ℕ) (v:V) (c:G.Walk v v),2≤k∧c.IsCycle∧c.length=2^k

-- The noncubic case after removing dispensable edges and vertices.
def H2 : Prop :=
  ∀(V:Type) (G:SimpleGraph V)[Fintype V] [DecidableRel G.Adj],3≤G.minDegree→(∃v,3<G.degree v)→(∀⦃a b⦄,G.Adj a b→G.degree a=3∨G.degree b=3)→(∀a,∃b,G.Adj a b∧G.degree b=3)→(¬∃v a b x a1 a2 b1 b2,G.Adj v a∧G.Adj v b∧G.Adj a a1∧G.Adj a a2∧G.Adj a1 a2∧G.Adj b b1∧G.Adj b b2∧G.Adj b1 b2∧G.Adj a1 x∧G.Adj b1 x∧([v,a,b,x,a1,a2,b1,b2]:List V).Nodup)→(¬∃(v:V) (c:G.Walk v v),c.IsCycle∧c.length=8)→(¬∃(v:V) (c:G.Walk v v),c.IsCycle∧c.length=16)→(∀u v,G.Reachable u v)→(∀a b,G.Adj a b→(G.deleteEdges {s(a,b)}).Reachable a b)→(¬∀a,G.degree a=3→∃b,G.Adj a b∧G.degree b=3∧∀c,G.Adj a c→G.degree c=3→c=b)→(¬∀a,G.degree a=3→∃b c h,b≠c∧G.Adj a b∧G.Adj a c∧G.Adj b c∧G.degree b=3∧G.degree c=3∧G.Adj a h∧3<G.degree h∧∀u,G.Adj a u↔u=b∨u=c∨u=h)→(¬∃S:Finset V,(∀x∈S,3<G.degree x)∧(∃x,x∈S)∧∀x∈S,∃a b c,a≠b∧a≠c∧b≠c∧a≠x∧b≠x∧c≠x∧a∈S∧b∈S∧c∈S∧(∃u,G.degree u=3∧G.Adj x u∧G.Adj a u)∧(∃v,G.degree v=3∧G.Adj x v∧G.Adj b v)∧(∃w,G.degree w=3∧G.Adj x w∧G.Adj c w))→(¬∃k:ℕ,4≤k∧∃w:(Fin (2^k)→V),(∀i,3<G.degree (w i))∧(∀i j,i≠j→w i≠w j)∧∀i,∃u,G.degree u=3∧G.Adj (w i) u∧G.Adj (w (i+1)) u)→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∀x∈S,∃a b c,a≠b∧a≠c∧b≠c∧G.Adj x a∧G.Adj x b∧G.Adj x c∧a∈S∧b∈S∧c∈S)→(¬∃(m a b k:ℕ) (u:V) (c1 c2:G.Walk u u),1≤ m∧1≤a∧1≤b∧2≤k∧a+b=2^k∧c1.IsCycle∧c2.IsCycle∧c1.length=a+m∧c2.length=b+m∧c1.getVert m=c2.getVert m∧(c1.drop m).support.tail.Disjoint (c2.drop m).reverse.support.tail)→(¬∃k:ℕ,4≤k∧∃w:(Fin (2^k)→V),(∀i j,i≠j→w i≠w j)∧∀i,∃u,(∀j,u≠w j∧(G.Adj u (w j)→j=i∨j=i+1))∧G.Adj (w i) u∧G.Adj (w (i+1)) u)→(¬∃k:ℕ,3≤k∧∃f:(Fin (2^k)→Fin 4→V),(∀i j p q,f i p=f j q→i=j∧p=q)∧∀i,(∀r:Fin 3,G.Adj (f i r.castSucc) (f i r.succ))∧G.Adj (f i 3) (f (i+1) 0))→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S)∧∃u:Fin 3→V,(∀i,u i∉S∧(∀z∈S,G.Adj (u i) z→z=x∨z=a i)∧G.Adj x (u i)∧G.Adj (a i) (u i)))→(¬∃k:ℕ,1≤k∧∃f:(Fin (2^k)→Fin 8→V),(∀i j p q,f i p=f j q→i=j∧p=q)∧∀i,(∀r:Fin 7,G.Adj (f i r.castSucc) (f i r.succ))∧G.Adj (f i 7) (f (i+1) 0))→∃(k:ℕ) (v:V) (c:G.Walk v v),2≤k∧c.IsCycle∧c.length=2^k

def H3 : Prop :=
  ∀(V:Type) (G:SimpleGraph V)[Fintype V] [DecidableRel G.Adj],Nonempty V→(∀v,G.degree v=3)→(¬∃a b c d,G.Adj a b∧G.Adj b c∧G.Adj c d∧G.Adj d a∧([a,b,c,d]:List V).Nodup)→(∃a b c,G.Adj a b∧G.Adj b c∧G.Adj c a)→(¬∃v a b c a1 a2 b1 c1,G.Adj v a∧G.Adj v b∧G.Adj v c∧G.Adj a a1∧G.Adj a a2∧G.Adj b b1∧G.Adj c c1∧G.Adj a1 b1∧G.Adj a2 c1∧([v,a,b,c,a1,a2,b1,c1]:List V).Nodup)→(¬∃v a b x a1 a2 b1 b2,G.Adj v a∧G.Adj v b∧G.Adj a a1∧G.Adj a a2∧G.Adj a1 a2∧G.Adj b b1∧G.Adj b b2∧G.Adj b1 b2∧G.Adj a1 x∧G.Adj b1 x∧([v,a,b,x,a1,a2,b1,b2]:List V).Nodup)→(¬∃(m a b k:ℕ) (u:V) (c1 c2:G.Walk u u),1≤ m∧1≤ a∧1≤ b∧2≤k∧a+b=2^k∧c1.IsCycle∧c2.IsCycle∧c1.length=a+m∧c2.length=b+m∧c1.getVert m=c2.getVert m∧(c1.drop m).support.tail.Disjoint (c2.drop m).reverse.support.tail)→(¬∀v,∃a b,G.Adj v a∧G.Adj v b∧G.Adj a b)→(¬∃k:ℕ,3≤k∧k≤5∧∃(v:V) (c:G.Walk v v),c.IsCycle∧c.length=2^k)→(∀u v,G.Reachable u v)→(∀a b,G.Adj a b→(G.deleteEdges {s(a,b)}).Reachable a b)→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S)∧∃u:Fin 3→V,(∀i,u i∉S∧(∀z∈S,G.Adj (u i) z→z=x∨z=a i)∧G.Adj x (u i)∧G.Adj (a i) (u i)))→(¬∃k:ℕ,4≤k∧∃w:(Fin (2^k)→V),(∀i j,i≠j→w i≠w j)∧∀i,∃u,(∀j,u≠w j∧(G.Adj u (w j)→j=i∨j=i+1))∧G.Adj (w i) u∧G.Adj (w (i+1)) u)→(¬∃k:ℕ,3≤k∧∃f:(Fin (2^k)→Fin 4→V),(∀i j p q,f i p=f j q→i=j∧p=q)∧∀i,(∀r:Fin 3,G.Adj (f i r.castSucc) (f i r.succ))∧G.Adj (f i 3) (f (i+1) 0))→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∃p:V→Fin 3→Fin 3→V,(∀x y,x∈S→y∈S→∀i j r s,p x i r=p y j s→x=y∧i=j∧r=s)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S∧∀r:Fin 3,p x i r∉S)∧(∀i,G.Adj x (p x i 0)∧G.Adj (p x i 0) (p x i 1)∧G.Adj (p x i 1) (p x i 2)∧G.Adj (p x i 2) (a i)))→(¬∃S:Finset V,(∃x,x∈S)∧(∃x,x∉S)∧∃p:V→Fin 3→Fin 7→V,(∀x y,x∈S→y∈S→∀i j r s,p x i r=p y j s→x=y∧i=j∧r=s)∧∀x∈S,∃a:Fin 3→V,(∀i j,i≠j→a i≠a j)∧(∀i,a i≠x∧a i∈S∧∀r:Fin 7,p x i r∉S)∧(∀i,G.Adj x (p x i 0)∧(∀r:Fin 6,G.Adj (p x i r.castSucc) (p x i r.succ))∧G.Adj (p x i 6) (a i)))→∃(k:ℕ) (v:V) (c:G.Walk v v),2≤k∧c.IsCycle∧c.length=2^k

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

theorem dyadic_of_shared_arc {V : Type} {G : SimpleGraph V} {u : V}
    {c1 c2 : G.Walk u u} (hc1 : c1.IsCycle) (hc2 : c2.IsCycle) (m a b k : ℕ)
    (hm : 1 ≤ m) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : 2 ≤ k) (hab : a + b = 2 ^ k)
    (h1 : c1.length = a + m) (h2 : c2.length = b + m)
    (hvert : c1.getVert m = c2.getVert m)
    (hdisj : (c1.drop m).support.tail.Disjoint (c2.drop m).reverse.support.tail) :
    ∃ w, ∃ c : G.Walk w w, c.IsCycle ∧ c.length = 2 ^ k := by
  have dropNodup : ∀ (n : ℕ) {l : List V}, l.Nodup → (l.drop n).Nodup := by
    intro n l h
    induction n generalizing l with
    | zero => simpa using h
    | succ n ih =>
      cases l with
      | nil => simp
      | cons z t =>
        exact ih h.tail
  have hlen1 : m ≤ c1.length := by
    rw [h1]
    exact Nat.le_add_left m a
  have hlen2 : m ≤ c2.length := by
    rw [h2]
    exact Nat.le_add_left m b
  have hp : (c1.drop m).IsPath := by
    apply IsPath.mk'
    rw [drop_support_eq_support_drop_min, Nat.min_eq_left hlen1]
    have hm1 : m = 1 + (m - 1) := by omega
    rw [hm1, ← List.drop_drop, List.drop_one]
    exact dropNodup (m - 1) hc1.support_nodup
  have hr : (c2.drop m).IsPath := by
    apply IsPath.mk'
    rw [drop_support_eq_support_drop_min, Nat.min_eq_left hlen2]
    have hm1 : m = 1 + (m - 1) := by omega
    rw [hm1, ← List.drop_drop, List.drop_one]
    exact dropNodup (m - 1) hc2.support_nodup
  have hpL : (c1.drop m).length = a := by
    simp only [drop_length, h1]
    exact Nat.add_sub_cancel a m
  have hrL : (c2.drop m).length = b := by
    simp only [drop_length, h2]
    exact Nat.add_sub_cancel b m
  let r : G.Walk (c1.getVert m) u := (c2.drop m).copy hvert.symm rfl
  have hr' : r.IsPath := by simpa [r] using hr
  have hrL' : r.length = b := by simpa [r] using hrL
  have hdisj' : (c1.drop m).support.tail.Disjoint r.reverse.support.tail := by
    simpa [r] using hdisj
  have hlong : 1 < (c1.drop m).length ∨ 1 < r.reverse.length := by
    rw [hpL, Walk.length_reverse, hrL']
    have h4 : 4 ≤ a + b := by
      rw [hab]
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
    by_cases hlt : 1 < a
    · exact Or.inl hlt
    · right
      have ha1 : a = 1 := le_antisymm (Nat.not_lt.mp hlt) ha
      have h4' : 4 ≤ 1 + b := by simpa [ha1] using h4
      have hb3 : 3 ≤ b :=
        Nat.le_of_add_le_add_right
          (show 3 + 1 ≤ b + 1 from by
            calc
              3 + 1 = 4 := rfl
              _ ≤ 1 + b := h4'
              _ = b + 1 := Nat.add_comm 1 b)
      exact lt_of_lt_of_le (by decide : 1 < 3) hb3
  have hcyc : ((c1.drop m).append r.reverse).IsCycle :=
    hp.isCycle_append hr'.reverse hdisj' hlong
  refine ⟨c1.getVert m, (c1.drop m).append r.reverse, hcyc, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, hpL, hrL']
  exact hab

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

theorem dyadic_of_cubic_matching {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (matched : ∀ a, G.degree a = 3 →
      ∃ b, G.Adj a b ∧ G.degree b = 3 ∧ ∀ c, G.Adj a c → G.degree c = 3 → c = b) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neighborLow {x y : V} (hx : 3 < G.degree x) (hxy : G.Adj x y) : G.degree y = 3 := by
    rcases edgeCondition hxy with h | h
    · exact absurd h (by omega)
    · exact h
  have existsLow : ∃ a, G.degree a = 3 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : 0 < 3) (minimum.trans (G.minDegree_le_degree a)))
    rcases edgeCondition hb with h | h
    · exact hnone a h
    · exact hnone b h
  have split3 (a : V) (ha : G.degree a = 3) :
      ∃ p x y : V, G.Adj a p ∧ G.degree p = 3 ∧
        (∀ c, G.Adj a c → G.degree c = 3 → c = p) ∧
        x ≠ y ∧ x ≠ p ∧ y ≠ p ∧ G.Adj a x ∧ G.Adj a y ∧
        3 < G.degree x ∧ 3 < G.degree y ∧
        G.neighborFinset a = {p, x, y} := by
    obtain ⟨p, hp, hpd, huniq⟩ := matched a ha
    have hpmem : p ∈ G.neighborFinset a := (G.mem_neighborFinset a p).mpr hp
    have hcard : #(G.neighborFinset a) = 3 := by
      rw [card_neighborFinset_eq_degree, ha]
    have hrest : #((G.neighborFinset a).erase p) = 2 := by
      rw [Finset.card_erase_of_mem hpmem, hcard]
    obtain ⟨x, y, hxy, hset⟩ := Finset.card_eq_two.mp hrest
    have hxmem : x ∈ (G.neighborFinset a).erase p := by rw [hset]; simp
    have hymem : y ∈ (G.neighborFinset a).erase p := by rw [hset]; simp
    have hxp : x ≠ p := (Finset.mem_erase.mp hxmem).1
    have hyp : y ≠ p := (Finset.mem_erase.mp hymem).1
    have hxadj : G.Adj a x := (G.mem_neighborFinset a x).mp (Finset.mem_of_mem_erase hxmem)
    have hyadj : G.Adj a y := (G.mem_neighborFinset a y).mp (Finset.mem_of_mem_erase hymem)
    have high (z : V) (hzne : z ≠ p) (hzadj : G.Adj a z) : 3 < G.degree z := by
      have hge : 3 ≤ G.degree z := minimum.trans (G.minDegree_le_degree z)
      have hne3 : G.degree z ≠ 3 := fun h => hzne (huniq z hzadj h)
      omega
    refine ⟨p, x, y, hp, hpd, huniq, hxy, hxp, hyp, hxadj, hyadj,
      high x hxp hxadj, high y hyp hyadj, ?_⟩
    rw [← Finset.insert_erase hpmem, hset]
  by_cases hcoll : ∃ x y u v : V,
      x ≠ y ∧ u ≠ v ∧ 3 < G.degree x ∧ 3 < G.degree y ∧
        G.degree u = 3 ∧ G.degree v = 3 ∧
        G.Adj u x ∧ G.Adj u y ∧ G.Adj v x ∧ G.Adj v y
  · obtain ⟨x, y, u, v, hxy, huv, _hx, _hy, _hu, _hv, hux, huy, hvx, hvy⟩ := hcoll
    have nd : ([x, u, y, v] : List V).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem | hmem
        · exact hux.ne.symm hmem
        · exact hxy hmem
        · exact hvx.ne.symm hmem
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem
        · exact huy.ne hmem
        · exact huv hmem
      · intro hmem
        simp only [List.mem_singleton] at hmem
        exact hvy.ne.symm hmem
    obtain ⟨w, p, hp, hlen⟩ := c4_of_quad hux.symm huy hvy.symm hvx nd
    refine ⟨2, w, p, by decide, hp, ?_⟩
    rw [hlen]
    decide
  · let W : Type := {x : V // 3 < G.degree x}
    obtain ⟨a0, ha0⟩ := existsLow
    obtain ⟨_p, x0, _y, _hp, _hpd, _uniq, _hxy, _hxp, _hyp, _hxadj, _hyadj, hx0, _hy, _hfin⟩ :=
      split3 a0 ha0
    haveI : Nonempty W := ⟨⟨x0, hx0⟩⟩
    have highPair (a : V) (ha : G.degree a = 3) :
        ∃ x y : W, x.1 ≠ y.1 ∧ G.Adj a x.1 ∧ G.Adj a y.1 ∧
          ∀ z : W, G.Adj a z.1 → z = x ∨ z = y := by
      obtain ⟨p, x, y, _hp, hpd, _uniq, hxy, _hxp, _hyp, hxadj, hyadj, hx, hy, hfin⟩ :=
        split3 a ha
      refine ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hxadj, hyadj, ?_⟩
      intro z hz
      have hzmem : z.1 ∈ G.neighborFinset a := (G.mem_neighborFinset a z.1).mpr hz
      rw [hfin] at hzmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzmem
      rcases hzmem with h | h | h
      · exact absurd (h ▸ hpd) (by have := z.2; omega)
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    let rel : W → W → Prop := fun s t =>
      ∃ u, G.degree u = 3 ∧ G.Adj u s.1 ∧ G.Adj u t.1
    let M : SimpleGraph W := SimpleGraph.fromRel rel
    have Madj (s t : W) :
        M.Adj s t ↔ s ≠ t ∧ ∃ u, G.degree u = 3 ∧ G.Adj u s.1 ∧ G.Adj u t.1 := by
      rw [SimpleGraph.fromRel_adj]
      constructor
      · rintro ⟨hne, h | h⟩
        · exact ⟨hne, h⟩
        · obtain ⟨u, hu, hus, hut⟩ := h
          exact ⟨hne, u, hu, hut, hus⟩
      · rintro ⟨hne, h⟩
        exact ⟨hne, Or.inl h⟩
    have otherEx (s : W) (u : V) (hu : u ∈ G.neighborFinset s.1) :
        ∃ t : W, t ≠ s ∧ t ∈ M.neighborFinset s ∧ G.Adj u t.1 ∧
          ∀ z : W, G.Adj u z.1 → z = s ∨ z = t := by
      have hadj : G.Adj s.1 u := (G.mem_neighborFinset s.1 u).mp hu
      have hu3 : G.degree u = 3 := neighborLow s.2 hadj
      obtain ⟨x, y, hxy, hxadj, hyadj, hall⟩ := highPair u hu3
      have hxy' : x ≠ y := fun h => hxy (congrArg Subtype.val h)
      rcases hall s hadj.symm with rfl | rfl
      · refine ⟨y, hxy'.symm, ?_, hyadj, hall⟩
        rw [M.mem_neighborFinset]
        exact (Madj s y).2 ⟨hxy', u, hu3, hxadj, hyadj⟩
      · refine ⟨x, hxy', ?_, hxadj, ?_⟩
        · rw [M.mem_neighborFinset]
          exact (Madj s x).2 ⟨hxy'.symm, u, hu3, hyadj, hxadj⟩
        · intro z hz
          rcases hall z hz with h | h
          · exact Or.inr h
          · exact Or.inl h
    have degEq (s : W) : M.degree s = G.degree s.1 := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      apply Eq.symm
      refine @Finset.card_bij V W (G.neighborFinset s.1) (M.neighborFinset s)
        (fun u hu => Classical.choose (otherEx s u hu)) ?_ ?_ ?_
      · intro u hu
        exact (Classical.choose_spec (otherEx s u hu)).2.1
      · intro u1 hu1 u2 hu2 heq
        by_contra hne
        have spec1 := Classical.choose_spec (otherEx s u1 hu1)
        have spec2 := Classical.choose_spec (otherEx s u2 hu2)
        have hadj1 : G.Adj s.1 u1 := (G.mem_neighborFinset s.1 u1).mp hu1
        have hadj2 : G.Adj s.1 u2 := (G.mem_neighborFinset s.1 u2).mp hu2
        let t := Classical.choose (otherEx s u1 hu1)
        have hadjU2 : G.Adj u2 t.1 := by
          have hadjv := spec2.2.2.1
          rw [← heq] at hadjv
          exact hadjv
        exact (hcoll ⟨s.1, t.1, u1, u2, fun h => spec1.1 (Subtype.ext h.symm), hne, s.2, t.2,
          neighborLow s.2 hadj1, neighborLow s.2 hadj2, hadj1.symm, spec1.2.2.1,
          hadj2.symm, hadjU2⟩).elim
      · intro t ht
        have hadj : M.Adj s t := (M.mem_neighborFinset s t).mp ht
        obtain ⟨hne, u, _hu, hus, hut⟩ := (Madj s t).1 hadj
        have huG : u ∈ G.neighborFinset s.1 := (G.mem_neighborFinset s.1 u).mpr hus.symm
        refine ⟨u, huG, ?_⟩
        rcases (Classical.choose_spec (otherEx s u huG)).2.2.2 t hut with h | h
        · exact (hne h.symm).elim
        · exact h.symm
    have minimumM : 3 ≤ M.minDegree := by
      apply M.le_minDegree_of_forall_le_degree
      intro s
      have hdeg : 4 ≤ G.degree s.1 := by omega
      rw [degEq s]
      exact le_trans (by decide : 3 ≤ 4) hdeg
    have toPair {u : V} {x0 y0 : W}
        (hall : ∀ z : W, G.Adj u z.1 → z = x0 ∨ z = y0)
        {x y : W} (hx : G.Adj u x.1) (hy : G.Adj u y.1) (hne : x ≠ y) :
        s(x, y) = s(x0, y0) := by
      rcases hall x hx with hx' | hx' <;> rcases hall y hy with hy' | hy'
      · exact (hne (hx'.trans hy'.symm)).elim
      · rw [hx', hy']
      · rw [hx', hy', Sym2.eq_swap]
      · exact (hne (hx'.trans hy'.symm)).elim
    have pairOf (e : Sym2 W) (he : e ∈ M.edgeFinset) :
        ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
          ∃ u, G.degree u = 3 ∧ G.Adj u x.1 ∧ G.Adj u y.1 := by
      refine Sym2.inductionOn
        (f := fun e => e ∈ M.edgeFinset → ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
          ∃ u, G.degree u = 3 ∧ G.Adj u x.1 ∧ G.Adj u y.1) e ?_ he
      intro x y hexy
      rw [SimpleGraph.mem_edgeFinset] at hexy
      have hadj : M.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hexy
      obtain ⟨hne, u, hu, hux, huy⟩ := (Madj x y).1 hadj
      exact ⟨x, y, rfl, hne, u, hu, hux, huy⟩
    have lowOf (e : Sym2 W) (he : e ∈ M.edgeFinset) :
        ∃ u, G.degree u = 3 ∧ ∃ x y : W, e = s(x, y) ∧ G.Adj u x.1 ∧ G.Adj u y.1 := by
      obtain ⟨x, y, heq, _hne, u, hu, hux, huy⟩ := pairOf e he
      exact ⟨u, hu, x, y, heq, hux, huy⟩
    let pick (e : Sym2 W) : V :=
      if he : e ∈ M.edgeFinset then Classical.choose (lowOf e he) else a0
    have hedge : M.edgeFinset.card ≤
        (Finset.univ.filter (fun a : V => G.degree a = 3)).card := by
      refine Finset.card_le_card_of_injOn pick ?_ ?_
      · intro e he
        have he' : e ∈ M.edgeFinset := Finset.mem_coe.mp he
        have hu := (Classical.choose_spec (lowOf e he')).1
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [show pick e = Classical.choose (lowOf e he') from dif_pos he']
        exact hu
      · intro e1 he1 e2 he2 heq
        rw [Finset.mem_coe] at he1 he2
        have hpick : Classical.choose (lowOf e1 he1) = Classical.choose (lowOf e2 he2) := by
          simp only [pick, dif_pos he1, dif_pos he2] at heq
          exact heq
        have spec1 := Classical.choose_spec (lowOf e1 he1)
        have spec2 := Classical.choose_spec (lowOf e2 he2)
        rw [hpick] at spec1
        obtain ⟨x1, y1, he1s, hx1, hy1⟩ := spec1.2
        obtain ⟨x2, y2, he2s, hx2, hy2⟩ := spec2.2
        have edgeNe {x y : W} (hadj : M.Adj x y) : x ≠ y := ((Madj x y).1 hadj).1
        have adjOf (e : Sym2 W) (he : e ∈ M.edgeFinset) {x y : W} (hs : e = s(x, y)) :
            M.Adj x y := by
          have heset : e ∈ M.edgeSet := SimpleGraph.mem_edgeFinset.mp he
          rw [hs] at heset
          simpa [SimpleGraph.mem_edgeSet] using heset
        obtain ⟨x0, y0, _hne0, _hx0, _hy0, hall⟩ :=
          highPair (Classical.choose (lowOf e2 he2)) spec2.1
        have h1 : e1 = s(x0, y0) := by
          rw [he1s]
          exact toPair hall hx1 hy1 (edgeNe (adjOf e1 he1 he1s))
        have h2 : e2 = s(x0, y0) := by
          rw [he2s]
          exact toPair hall hx2 hy2 (edgeNe (adjOf e2 he2 he2s))
        exact h1.trans h2.symm
    have partition :
        (Finset.univ.filter (fun a : V => G.degree a = 3)).card +
          (Finset.univ.filter (fun a : V => 3 < G.degree a)).card = Fintype.card V := by
      have hdisj : Disjoint (Finset.univ.filter (fun a : V => G.degree a = 3))
          (Finset.univ.filter (fun a : V => 3 < G.degree a)) := by
        rw [Finset.disjoint_left]
        intro a ha hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        omega
      have hunion : (Finset.univ.filter (fun a : V => G.degree a = 3)) ∪
          (Finset.univ.filter (fun a : V => 3 < G.degree a)) = Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun _ => trivial, fun _ => ?_⟩
        have hge : 3 ≤ G.degree a := minimum.trans (G.minDegree_le_degree a)
        by_cases hdeg : G.degree a = 3
        · exact Or.inl hdeg
        · exact Or.inr (by omega)
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
      simp
    have highCard : Fintype.card W =
        (Finset.univ.filter (fun a : V => 3 < G.degree a)).card :=
      Fintype.card_subtype _
    have hle : Fintype.card W + M.edgeFinset.card ≤ Fintype.card V := by
      calc Fintype.card W + M.edgeFinset.card
          ≤ (Finset.univ.filter (fun a : V => 3 < G.degree a)).card +
              (Finset.univ.filter (fun a : V => G.degree a = 3)).card := by
            rw [highCard]
            exact Nat.add_le_add_left hedge _
        _ = Fintype.card V := by rw [Nat.add_comm]; exact partition
    have hepos : 0 < G.edgeFinset.card := by
      obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a0).mp (by rw [ha0]; decide)
      exact Finset.card_pos.mpr ⟨s(a0, b), G.mem_edgeFinset.mpr hb⟩
    have smaller : Fintype.card W + M.edgeFinset.card < n := by
      have hlt : Fintype.card V < n := by
        have hsum := Nat.add_lt_add_left hepos (Fintype.card V)
        rwa [Nat.add_zero, measure] at hsum
      exact lt_of_le_of_lt hle hlt
    obtain ⟨k, _w, cyc, hk, hc, hl⟩ := ih _ smaller W M rfl minimumM
    have hlen4 : 4 ≤ cyc.length := by
      have h4 : (4 : ℕ) = 2 ^ 2 := by decide
      rw [hl, h4]
      exact Nat.pow_le_pow_right (by decide) hk
    haveI : NeZero cyc.length := ⟨by omega⟩
    have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
      have hmod := Nat.div_add_mod i 2
      rw [h, Nat.add_zero] at hmod
      exact hmod.symm
    have odd_mul (i : ℕ) (h : i % 2 = 1) : i = 2 * (i / 2) + 1 := by
      have hmod := Nat.div_add_mod i 2
      rw [h] at hmod
      exact hmod.symm
    have even_form (i : ℕ) (h : i % 2 = 0) : i + 1 = 1 + 2 * (i / 2) := by
      have hi := even_mul i h
      conv_lhs => rw [hi]
      exact Nat.add_comm _ _
    have odd_form (i : ℕ) (h : i % 2 = 1) : i + 1 = 2 * (i / 2 + 1) := by
      have hi := odd_mul i h
      conv_lhs => rw [hi]
      calc 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 := by omega
        _ = 2 * (i / 2) + 2 * 1 := by omega
        _ = 2 * (i / 2 + 1) := by rw [← Nat.mul_add]
    have even_succ (i : ℕ) (h : i % 2 = 0) : (i + 1) / 2 = i / 2 := by
      rw [even_form i h, Nat.add_mul_div_left 1 (i / 2) (by decide : 0 < 2)]
      simp
    have odd_succ (i : ℕ) (h : i % 2 = 1) : (i + 1) / 2 = i / 2 + 1 := by
      rw [odd_form i h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
        (heq : cyc.getVert i = cyc.getVert j) : i = j := by
      have hnodup := hc.nodup_dropLast_support
      have hlenp : cyc.support.dropLast.length = cyc.length := by
        rw [List.length_dropLast, cyc.length_support]
        omega
      have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
      have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
      have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
        simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
      exact (List.Nodup.getElem_inj_iff hnodup).mp hie
    have vertStep (i : Fin cyc.length) :
        cyc.getVert (i.1 + 1) = cyc.getVert (i + 1).1 := by
      have hone : ((1 : Fin cyc.length).1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < cyc.length)
      rw [Fin.val_add, hone]
      by_cases h : i.1 + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt h]
      · have heq : i.1 + 1 = cyc.length := by omega
        rw [heq, cyc.getVert_length, Nat.mod_self, cyc.getVert_zero]
    have succ_ne (i : Fin cyc.length) : i ≠ i + 1 := by
      intro h
      have hv := congrArg Fin.val h
      have hone : ((1 : Fin cyc.length).1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < cyc.length)
      rw [Fin.val_add, hone] at hv
      by_cases hlt : i.1 + 1 < cyc.length
      · rw [Nat.mod_eq_of_lt hlt] at hv
        omega
      · have heq : i.1 + 1 = cyc.length := by omega
        rw [heq, Nat.mod_self] at hv
        omega
    have witEx (i : Fin cyc.length) :
        ∃ u, G.degree u = 3 ∧ G.Adj u (cyc.getVert i.1).1 ∧
          G.Adj u (cyc.getVert (i.1 + 1)).1 :=
      ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).2
    let witness (i : Fin cyc.length) : V := Classical.choose (witEx i)
    have wspec (i : Fin cyc.length) :
        G.degree (witness i) = 3 ∧ G.Adj (witness i) (cyc.getVert i.1).1 ∧
          G.Adj (witness i) (cyc.getVert (i.1 + 1)).1 :=
      Classical.choose_spec (witEx i)
    have onlyHigh (i : Fin cyc.length) (z : W) (hz : G.Adj (witness i) z.1) :
        z = cyc.getVert i.1 ∨ z = cyc.getVert (i + 1).1 := by
      obtain ⟨x, y, _hxy, _hxadj, _hyadj, hall⟩ := highPair (witness i) (wspec i).1
      have hadj1 : G.Adj (witness i) (cyc.getVert i.1).1 := (wspec i).2.1
      have hadj2 : G.Adj (witness i) (cyc.getVert (i + 1).1).1 := by
        simpa [vertStep i] using (wspec i).2.2
      have h1 := hall (cyc.getVert i.1) hadj1
      have h2 := hall (cyc.getVert (i + 1).1) hadj2
      have hne : cyc.getVert i.1 ≠ cyc.getVert (i + 1).1 := fun h =>
        succ_ne i (Fin.ext (injGet (i := i.1) (j := (i + 1).1) i.2 (i + 1).2 h))
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hne (h1.trans h2.symm)).elim
      · rcases hall z hz with hz' | hz'
        · exact Or.inl (hz'.trans h1.symm)
        · exact Or.inr (hz'.trans h2.symm)
      · rcases hall z hz with hz' | hz'
        · exact Or.inr (hz'.trans h2.symm)
        · exact Or.inl (hz'.trans h1.symm)
      · exact (hne (h1.trans h2.symm)).elim
    have noCross (i j : Fin cyc.length) (hi : i = j + 1) (hj : i + 1 = j) : False := by
      have hone : (1 : Fin cyc.length) + 1 = 2 := by
        apply Fin.ext
        rw [Fin.val_add]
        have h1 : ((1 : Fin cyc.length).1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < cyc.length)
        have h2 : ((2 : Fin cyc.length).1) = 2 := Nat.mod_eq_of_lt (by omega : 2 < cyc.length)
        rw [h1, h2]
        exact Nat.mod_eq_of_lt (by omega : 1 + 1 < cyc.length)
      have hsum : i + 2 = i := by
        calc i + 2 = i + (1 + 1) := by rw [← hone]
          _ = (i + 1) + 1 := by rw [add_assoc]
          _ = j + 1 := by rw [hj]
          _ = i := by rw [← hi]
      have hsub := congrArg (fun z : Fin cyc.length => z - i) hsum
      have h20 : (2 : Fin cyc.length) = 0 := by simpa using hsub
      have hv := congrArg Fin.val h20
      have h2v : ((2 : Fin cyc.length).1) = 2 := Nat.mod_eq_of_lt (by omega : 2 < cyc.length)
      have h0v : ((0 : Fin cyc.length).1) = 0 := Nat.zero_mod _
      rw [h2v, h0v] at hv
      exact absurd hv (by decide)
    let m := 2 * cyc.length
    have hmpos : 0 < m := by
      have : 1 ≤ cyc.length := by omega
      simp [m, Nat.two_mul]
      omega
    have div_lt (i : ℕ) (hi : i < m) : i / 2 < cyc.length := by
      have hi' : i < 2 * cyc.length := by simpa [m] using hi
      exact Nat.div_lt_of_lt_mul hi'
    let half (j : Fin m) : Fin cyc.length := ⟨j.1 / 2, div_lt j.1 j.2⟩
    let img : Fin m → V := fun j =>
      if j.1 % 2 = 0 then (cyc.getVert (half j).1).1 else witness (half j)
    have build {t : ℕ} (ht : 3 ≤ t) (f : Fin t → V)
        (adj : ∀ i : ℕ, (hi : i + 1 < t) →
          G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
        (close : G.Adj (f ⟨t - 1, by omega⟩) (f ⟨0, by omega⟩))
        (inj : Function.Injective f) :
        ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = t := by
      let l := List.ofFn f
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
      have hlong : 3 ≤ l.length := by simp [l, ht]
      have hclose : G.Adj (l.getLast hne) (l.head hne) := by
        have hlast : l.getLast hne = f ⟨t - 1, by omega⟩ := by
          simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
        have hhead : l.head hne = f ⟨0, by omega⟩ := by
          simp [l, List.head_eq_getElem, List.getElem_ofFn]
        simpa [hlast, hhead] using close
      obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
      refine ⟨l.head hne, p, hp, ?_⟩
      rw [hpl]
      simp [l]
    have hadjImg (i : ℕ) (hi : i + 1 < m) :
        G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h
      · have hmod : (i + 1) % 2 = 1 := by
          rw [even_form i h]
          simpa using (Nat.add_mul_mod_self_left 1 2 (i / 2))
        have hne : (i + 1) % 2 ≠ 0 := by rw [hmod]; decide
        have hdiv : (i + 1) / 2 = i / 2 := even_succ i h
        have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ = (cyc.getVert (i / 2)).1 := by
          simp [img, half, if_pos h]
        have hright : img ⟨i + 1, hi⟩ =
            witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
          simp [img, half, if_neg hne, hdiv]
        rw [hleft, hright]
        exact ((wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.1).symm
      · have hmod : (i + 1) % 2 = 0 := by
          rw [odd_form i h, Nat.mul_mod_right]
        have hdiv : (i + 1) / 2 = i / 2 + 1 := odd_succ i h
        have hlt : i / 2 + 1 < cyc.length := by
          rw [← hdiv]
          exact div_lt (i + 1) hi
        have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ =
            witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
          have hne : i % 2 ≠ 0 := by rw [h]; decide
          simp [img, half, if_neg hne]
        have hright : img ⟨i + 1, hi⟩ = (cyc.getVert (i / 2 + 1)).1 := by
          simp [img, half, if_pos hmod, hdiv]
        rw [hleft, hright]
        simpa using (wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2
    have hlastOdd : (m - 1) % 2 = 1 := by
      have hm0 : m % 2 = 0 := by simp [m, Nat.mul_mod_right]
      have hpred : m = m - 1 + 1 := by omega
      have hmod : ((m - 1) % 2 + 1) % 2 = 0 := by
        have hsum : ((m - 1) % 2 + 1 % 2) % 2 = (m - 1 + 1) % 2 := by
          rw [Nat.add_mod]
          simp
        rw [← hpred, hm0] at hsum
        simpa using hsum
      rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h
      · exfalso
        simp [h] at hmod
      · exact h
    have hhalfLast : (m - 1) / 2 = cyc.length - 1 := by
      have hpos : 1 ≤ cyc.length := by omega
      have hform : 2 * cyc.length - 1 = 2 * (cyc.length - 1) + 1 := by omega
      have hm1 : m - 1 = 2 * (cyc.length - 1) + 1 := by simpa [m] using hform
      rw [hm1, Nat.add_comm, Nat.add_mul_div_left 1 (cyc.length - 1) (by decide : 0 < 2)]
      simp
    have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
      have hne : (m - 1) % 2 ≠ 0 := by rw [hlastOdd]; decide
      have hlast : img ⟨m - 1, by omega⟩ = witness ⟨cyc.length - 1, by omega⟩ := by
        have hhalf : half ⟨m - 1, by omega⟩ = ⟨cyc.length - 1, by omega⟩ := Fin.ext hhalfLast
        simp [img, if_neg hne, hhalf]
      have hhead : img ⟨0, by omega⟩ = (cyc.getVert 0).1 := by
        simp [img, half, if_pos (by decide : (0 : ℕ) % 2 = 0)]
      have hspec := (wspec ⟨cyc.length - 1, by omega⟩).2.2
      have hidx : cyc.length - 1 + 1 = cyc.length := by omega
      rw [hidx, cyc.getVert_length] at hspec
      have hsrc : _w.1 = (cyc.getVert 0).1 := congrArg Subtype.val cyc.getVert_zero.symm
      rw [hlast, hhead]
      exact hsrc ▸ hspec
    have hinj : Function.Injective img := by
      intro a b heq
      rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
      · have hverts : cyc.getVert (half a).1 = cyc.getVert (half b).1 := by
          apply Subtype.ext
          have himga : img a = (cyc.getVert (half a).1).1 := by
            unfold img
            rw [if_pos ha]
          have himgb : img b = (cyc.getVert (half b).1).1 := by
            unfold img
            rw [if_pos hb]
          rw [← himga, ← himgb]
          exact heq
        have hi := injGet (i := (half a).1) (j := (half b).1) (half a).2 (half b).2 hverts
        apply Fin.ext
        have hdiv : a.1 / 2 = b.1 / 2 := by simpa [half] using hi
        rw [even_mul a.1 ha, even_mul b.1 hb, hdiv]
      · have hhigh : 3 < G.degree (img a) := by
          have himg : img a = (cyc.getVert (half a).1).1 := by
            unfold img
            rw [if_pos ha]
          rw [himg]
          exact (cyc.getVert (half a).1).2
        have hlow : G.degree (img b) = 3 := by
          have hne : b.1 % 2 ≠ 0 := by rw [hb]; decide
          have himg : img b = witness (half b) := by
            unfold img
            rw [if_neg hne]
          rw [himg]
          exact (wspec (half b)).1
        rw [heq] at hhigh
        omega
      · have hlow : G.degree (img a) = 3 := by
          have hne : a.1 % 2 ≠ 0 := by rw [ha]; decide
          have himg : img a = witness (half a) := by
            unfold img
            rw [if_neg hne]
          rw [himg]
          exact (wspec (half a)).1
        have hhigh : 3 < G.degree (img b) := by
          have himg : img b = (cyc.getVert (half b).1).1 := by
            unfold img
            rw [if_pos hb]
          rw [himg]
          exact (cyc.getVert (half b).1).2
        rw [heq] at hlow
        omega
      · have hneA : a.1 % 2 ≠ 0 := by rw [ha]; decide
        have hneB : b.1 % 2 ≠ 0 := by rw [hb]; decide
        have hu : witness (half a) = witness (half b) := by
          have himga : img a = witness (half a) := by
            unfold img
            rw [if_neg hneA]
          have himgb : img b = witness (half b) := by
            unfold img
            rw [if_neg hneB]
          rw [← himga, ← himgb]
          exact heq
        let hia := half a
        let hib := half b
        have hmem : hia = hib ∨ hia = hib + 1 := by
          have hadj : G.Adj (witness hib) (cyc.getVert hia.1).1 := by
            rw [← hu]
            exact (wspec hia).2.1
          rcases onlyHigh hib (cyc.getVert hia.1) hadj with h | h
          · exact Or.inl (Fin.ext (injGet (i := hia.1) (j := hib.1) hia.2 hib.2 h))
          · exact Or.inr (Fin.ext (injGet (i := hia.1) (j := (hib + 1).1) hia.2 (hib + 1).2 h))
        rcases hmem with hmem | hmem
        · apply Fin.ext
          have hdiv : a.1 / 2 = b.1 / 2 := by simpa [half] using congrArg Fin.val hmem
          rw [odd_mul a.1 ha, odd_mul b.1 hb, hdiv]
        · have hadj2 : G.Adj (witness hib) (cyc.getVert (hia + 1).1).1 := by
            have hstep := (wspec hia).2.2
            rw [vertStep hia] at hstep
            rw [← hu]
            exact hstep
          rcases onlyHigh hib (cyc.getVert (hia + 1).1) hadj2 with h | h
          · have hj : hia + 1 = hib :=
              Fin.ext (injGet (i := (hia + 1).1) (j := hib.1) (hia + 1).2 hib.2 h)
            exact (noCross hia hib hmem hj).elim
          · have hsame : cyc.getVert hia.1 = cyc.getVert (hia + 1).1 := by
              have hfirst : cyc.getVert hia.1 = cyc.getVert (hib + 1).1 := by
                rw [← hmem]
              rw [hfirst]
              exact h.symm
            exact (succ_ne hia
              (Fin.ext (injGet (i := hia.1) (j := (hia + 1).1) hia.2 (hia + 1).2 hsame))).elim
    have hm3 : 3 ≤ m := by
      have hmul : cyc.length ≤ m := by
        rw [show m = cyc.length + cyc.length by simp [m, Nat.two_mul]]
        omega
      exact le_trans (by omega : 3 ≤ cyc.length) hmul
    obtain ⟨w, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
    refine ⟨k + 1, w, path, by omega, hp, ?_⟩
    rw [hpl, show m = 2 * cyc.length by simp [m], hl, Nat.pow_succ, Nat.mul_comm]


/-- Degree-three vertices whose two degree-three neighbors are adjacent form
triangles. The representatives of those triangles, together with the vertices of
higher degree, carry a smaller minimum-degree-three graph, and a dyadic cycle
there doubles in length. -/
theorem dyadic_of_low_triangles {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (noC4 : ¬ ∃ a b c d, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧
      ([a, b, c, d] : List V).Nodup)
    (lowTri : ∀ a, G.degree a = 3 → ∃ b c h, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
      G.degree b = 3 ∧ G.degree c = 3 ∧ G.Adj a h ∧ 3 < G.degree h ∧
      ∀ u, G.Adj a u ↔ u = b ∨ u = c ∨ u = h) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neighborLow {x y : V} (hx : 3 < G.degree x) (hxy : G.Adj x y) : G.degree y = 3 := by
    rcases edgeCondition hxy with h | h
    · exact absurd h (by omega)
    · exact h
  have existsLow : ∃ a, G.degree a = 3 := by
    by_contra hnone
    push Not at hnone
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : 0 < 3) (minimum.trans (G.minDegree_le_degree a)))
    rcases edgeCondition hb with h | h
    · exact hnone a h
    · exact hnone b h
  obtain ⟨a0, ha0⟩ := existsLow
  have lowData (a : V) (ha : G.degree a = 3) :
      ∃ p : V × V × V,
        p.1 ≠ p.2.1 ∧ G.Adj a p.1 ∧ G.Adj a p.2.1 ∧ G.Adj p.1 p.2.1 ∧
        G.degree p.1 = 3 ∧ G.degree p.2.1 = 3 ∧
        G.Adj a p.2.2 ∧ 3 < G.degree p.2.2 ∧
        G.neighborFinset a = {p.1, p.2.1, p.2.2} := by
    obtain ⟨b, c, h, hbne, hab, hac, hbc, hb, hc, hah, hh, hiff⟩ := lowTri a ha
    have hn : G.neighborFinset a = {b, c, h} := by
      ext u
      simp only [mem_neighborFinset, mem_insert, mem_singleton]
      exact hiff u
    exact ⟨(b, c, h), hbne, hab, hac, hbc, hb, hc, hah, hh, hn⟩
  let pack (a : V) (ha : G.degree a = 3) : V × V × V := Classical.choose (lowData a ha)
  have pspec (a : V) (ha : G.degree a = 3) := Classical.choose_spec (lowData a ha)
  let mates (a : V) : Finset V := (G.neighborFinset a).filter (fun u => G.degree u = 3)
  let tri (a : V) : Finset V := insert a (mates a)
  have mem_self (v : V) : v ∈ tri v := by simp [tri]
  have mates_pair (a : V) (ha : G.degree a = 3) :
      mates a = {(pack a ha).1, (pack a ha).2.1} := by
    ext u
    obtain ⟨hne, hab, hac, hbc, hb, hc, hah, hh, hn⟩ := pspec a ha
    constructor
    · intro hu
      have hu' : u ∈ G.neighborFinset a ∧ G.degree u = 3 := by simpa [mates] using hu
      rw [hn] at hu'
      simp only [mem_insert, mem_singleton] at hu'
      rcases hu'.1 with rfl | rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact (show False by
          have hdeg := hu'.2
          omega).elim
    · intro hu
      simp only [mem_insert, mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hab, hb⟩
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset a _).mpr hac, hc⟩
  have mates_card (a : V) (ha : G.degree a = 3) : #(mates a) = 2 := by
    rw [mates_pair a ha, card_insert_of_notMem, card_singleton]
    intro h
    simp only [mem_singleton] at h
    exact (pspec a ha).1 h
  have tri_eq (a : V) (ha : G.degree a = 3) :
      tri a = {a, (pack a ha).1, (pack a ha).2.1} := by
    unfold tri
    rw [mates_pair a ha]
  have card_tri (a : V) (ha : G.degree a = 3) : #(tri a) = 3 := by
    rw [tri_eq a ha]
    obtain ⟨hne, hab, hac, _, _, _, _, _, _⟩ := pspec a ha
    rw [card_insert_of_notMem (by
        intro hmem
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with hmem | hmem
        · exact (G.ne_of_adj hab) hmem
        · exact (G.ne_of_adj hac) hmem),
      card_insert_of_notMem (by simpa using hne), card_singleton]
  have tri_deg (a : V) (ha : G.degree a = 3) {x : V} (hx : x ∈ tri a) : G.degree x = 3 := by
    rw [tri_eq a ha] at hx
    obtain ⟨_, _, _, _, hb, hc, _, _, _⟩ := pspec a ha
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  have clique (a : V) (ha : G.degree a = 3) {x y : V}
      (hx : x ∈ tri a) (hy : y ∈ tri a) (hne : x ≠ y) : G.Adj x y := by
    obtain ⟨_, hab, hac, hbc, _, _, _, _, _⟩ := pspec a ha
    rw [tri_eq a ha] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hne rfl).elim
    · exact hab
    · exact hac
    · exact hab.symm
    · exact (hne rfl).elim
    · exact hbc
    · exact hac.symm
    · exact hbc.symm
    · exact (hne rfl).elim
  have mates_of_pair (a : V) (ha : G.degree a = 3) (u w : V) (huw : u ≠ w)
      (hau : G.Adj a u) (haw : G.Adj a w) (hu : G.degree u = 3) (hw : G.degree w = 3) :
      mates a = {u, w} := by
    have hsub : ({u, w} : Finset V) ⊆ mates a := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset a t).mpr hau, hu⟩
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset a t).mpr haw, hw⟩
    have hcu : #({u, w} : Finset V) = 2 := by
      rw [card_insert_of_notMem (by simp [huw]), card_singleton]
    exact (eq_of_subset_of_card_le hsub (by rw [hcu, mates_card a ha])).symm
  have same (a : V) (ha : G.degree a = 3) {x : V} (hx : x ∈ tri a) : tri x = tri a := by
    obtain ⟨hne, hab, hac, hbc, hb, hc, _, _, _⟩ := pspec a ha
    rw [tri_eq a ha] at hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · rfl
    · have hbdeg : G.degree (pack a ha).1 = 3 := hb
      have hm := mates_of_pair (pack a ha).1 hbdeg a (pack a ha).2.1 (G.ne_of_adj hac)
        hab.symm hbc ha hc
      have hleft : tri (pack a ha).1 =
          insert (pack a ha).1 ({a, (pack a ha).2.1} : Finset V) := by
        unfold tri
        rw [hm]
      rw [hleft, tri_eq a ha]
      ext t
      simp only [mem_insert, mem_singleton]
      tauto
    · have hcdeg : G.degree (pack a ha).2.1 = 3 := hc
      have hm := mates_of_pair (pack a ha).2.1 hcdeg a (pack a ha).1 (G.ne_of_adj hab)
        hac.symm hbc.symm ha hb
      have hleft : tri (pack a ha).2.1 =
          insert (pack a ha).2.1 ({a, (pack a ha).1} : Finset V) := by
        unfold tri
        rw [hm]
      rw [hleft, tri_eq a ha]
      ext t
      simp only [mem_insert, mem_singleton]
      tauto
  let code (v : V) : ℕ := (Fintype.equivFin V v).1
  have code_inj {x y : V} (h : code x = code y) : x = y :=
    (Fintype.equivFin V).injective (Fin.ext h)
  have minEx (v : V) (h : G.degree v = 3) :
      ∃ x ∈ tri v, ∀ u ∈ tri v, code x ≤ code u :=
    exists_min_image (tri v) code ⟨v, mem_self v⟩
  let repV (v : V) : V :=
    if h : G.degree v = 3 then Classical.choose (minEx v h) else a0
  have repV_spec (v : V) (h : G.degree v = 3) :
      repV v ∈ tri v ∧ ∀ u ∈ tri v, code (repV v) ≤ code u := by
    have hv : repV v = Classical.choose (minEx v h) := by
      unfold repV
      rw [dif_pos h]
    rw [hv]
    exact Classical.choose_spec (minEx v h)
  have rep_unique {a : V} (ha : G.degree a = 3) {x y : V}
      (hx : x ∈ tri a) (hy : y ∈ tri a)
      (hxmin : ∀ u ∈ tri a, code x ≤ code u)
      (hymin : ∀ u ∈ tri a, code y ≤ code u) : x = y :=
    code_inj (le_antisymm (hxmin y hy) (hymin x hx))
  let isRep : V → Prop := fun v => G.degree v = 3 ∧ ∀ u ∈ tri v, code v ≤ code u
  have repIs (v : V) (h : G.degree v = 3) : isRep (repV v) := by
    have hmem := (repV_spec v h).1
    refine ⟨tri_deg v h hmem, ?_⟩
    intro u hu
    have htri : tri (repV v) = tri v := same v h hmem
    rw [htri] at hu
    exact (repV_spec v h).2 u hu
  let reps : Type := {v : V // isRep v}
  let repOf (v : V) (h : G.degree v = 3) : reps := ⟨repV v, repIs v h⟩
  have rep_self (r : reps) : repOf r.1 r.2.1 = r := by
    apply Subtype.ext
    exact rep_unique r.2.1 (repV_spec r.1 r.2.1).1 (mem_self r.1) (repV_spec r.1 r.2.1).2 r.2.2
  have rep_of_mem (r : reps) {v : V} (hv : v ∈ tri r.1) :
      repOf v (tri_deg r.1 r.2.1 hv) = r := by
    have hv3 := tri_deg r.1 r.2.1 hv
    have htri : tri v = tri r.1 := same r.1 r.2.1 hv
    have hsv := repV_spec v hv3
    have hsr := repV_spec r.1 r.2.1
    have hmemv : repV v ∈ tri r.1 := by
      rw [← htri]
      exact hsv.1
    have hminv : ∀ u ∈ tri r.1, code (repV v) ≤ code u := by
      intro u hu
      exact hsv.2 u (by rwa [htri])
    have hvals : repV v = repV r.1 := rep_unique r.2.1 hmemv hsr.1 hminv hsr.2
    have hself : repV r.1 = r.1 := congrArg Subtype.val (rep_self r)
    apply Subtype.ext
    exact hvals.trans hself
  have rep_in_own (v : V) (hv : G.degree v = 3) : v ∈ tri (repOf v hv).1 := by
    have htri : tri (repV v) = tri v := same v hv (repV_spec v hv).1
    change v ∈ tri (repV v)
    rw [htri]
    exact mem_self v
  let apex (a : V) (ha : G.degree a = 3) : {v : V // 3 < G.degree v} :=
    ⟨(pack a ha).2.2, by
      obtain ⟨_, _, _, _, _, _, _, hh, _⟩ := pspec a ha
      exact hh⟩
  have apex_adj (a : V) (ha : G.degree a = 3) : G.Adj a (apex a ha).1 := by
    obtain ⟨_, _, _, _, _, _, hah, _, _⟩ := pspec a ha
    simpa [apex] using hah
  have apex_unique (a : V) (ha : G.degree a = 3) (z : {v : V // 3 < G.degree v})
      (hz : G.Adj a z.1) : z = apex a ha := by
    obtain ⟨_, _, _, _, hb, hc, _, _, hn⟩ := pspec a ha
    have hzmem : z.1 ∈ G.neighborFinset a := (G.mem_neighborFinset a z.1).mpr hz
    rw [hn] at hzmem
    simp only [mem_insert, mem_singleton] at hzmem
    rcases hzmem with h | h | h
    · have : G.degree z.1 = 3 := by
        rw [h]
        exact hb
      omega
    · have : G.degree z.1 = 3 := by
        rw [h]
        exact hc
      omega
    · apply Subtype.ext
      simp only [apex]
      exact h
  have doublePort {a x p q : V} (ha : G.degree a = 3) (hx : 3 < G.degree x)
      (hp : p ∈ tri a) (hq : q ∈ tri a) (hne : p ≠ q)
      (hpx : G.Adj x p) (hqx : G.Adj x q) : False := by
    have hrest : #((tri a).erase p) = 2 := by
      rw [card_erase_of_mem hp, card_tri a ha]
    have hq' : q ∈ (tri a).erase p := mem_erase.mpr ⟨hne.symm, hq⟩
    have hlast : #(((tri a).erase p).erase q) = 1 := by
      rw [card_erase_of_mem hq', hrest]
    obtain ⟨r, hr⟩ := card_eq_one.mp hlast
    have hr_last : r ∈ ((tri a).erase p).erase q := by simp [hr]
    have hr_erase : r ∈ (tri a).erase p := mem_of_mem_erase hr_last
    have hr_mem : r ∈ tri a := mem_of_mem_erase hr_erase
    have hrp : r ≠ p := (mem_erase.mp hr_erase).1
    have hrq : r ≠ q := (mem_erase.mp hr_last).1
    have hpr : G.Adj p r := clique a ha hp hr_mem hrp.symm
    have hqr : G.Adj q r := clique a ha hq hr_mem hrq.symm
    have hp3 := tri_deg a ha hp
    have hq3 := tri_deg a ha hq
    have hr3 := tri_deg a ha hr_mem
    have deg_sep {u w : V} (hu : G.degree u = 3) (hw : 3 < G.degree w) : u ≠ w := by
      intro heq
      rw [heq] at hu
      omega
    have nd : ([p, x, q, r] : List V).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_,
        List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩⟩⟩
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem | hmem
        · exact deg_sep hp3 hx hmem
        · exact hne hmem
        · exact hrp.symm hmem
      · intro hmem
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hmem
        rcases hmem with hmem | hmem
        · exact deg_sep hq3 hx hmem.symm
        · exact deg_sep hr3 hx hmem.symm
      · intro hmem
        simp only [List.mem_singleton] at hmem
        exact hrq hmem.symm
    exact noC4 ⟨p, x, q, r, hpx.symm, hqx, hqr, hpr.symm, nd⟩
  let highs : Type := {v : V // 3 < G.degree v}
  let W : Type := highs ⊕ reps
  let rel : W → W → Prop := fun a b =>
    ∃ x : highs, ∃ r : reps, a = Sum.inl x ∧ b = Sum.inr r ∧
      ∃ v, v ∈ tri r.1 ∧ G.Adj x.1 v
  let Q : SimpleGraph W := SimpleGraph.fromRel rel
  haveI : DecidableEq W := Classical.decEq W
  haveI : DecidableRel Q.Adj := fun _ _ => Classical.dec _
  have qAdj (x : highs) (r : reps) :
      Q.Adj (Sum.inl x) (Sum.inr r) ↔ ∃ v, v ∈ tri r.1 ∧ G.Adj x.1 v := by
    unfold Q
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · obtain ⟨x', r', hx, hr, v, hvmem, hvadj⟩ := h
        cases hx
        cases hr
        exact ⟨v, hvmem, hvadj⟩
      · obtain ⟨x', r', _, hr, _⟩ := h
        exact False.elim (Sum.inl_ne_inr hr)
    · intro hv
      exact ⟨Sum.inl_ne_inr, Or.inl ⟨x, r, rfl, rfl, hv⟩⟩
  have qSide {a b : W} (hab : Q.Adj a b) :
      (∃ x : highs, a = Sum.inl x ∧ ∃ r : reps, b = Sum.inr r) ∨
      (∃ r : reps, a = Sum.inr r ∧ ∃ x : highs, b = Sum.inl x) := by
    rw [SimpleGraph.fromRel_adj] at hab
    rcases hab.2 with ⟨x, r, ha, hb, _⟩ | ⟨x, r, hb, ha, _⟩
    · exact Or.inl ⟨x, ha, r, hb⟩
    · exact Or.inr ⟨r, ha, x, hb⟩
  have degRep (r : reps) : Q.degree (Sum.inr r) = 3 := by
    rw [← Q.card_neighborFinset_eq_degree]
    have hbij : #(tri r.1) = #(Q.neighborFinset (Sum.inr r)) := by
      refine card_bij
        (fun v hv => Sum.inl (apex v (tri_deg r.1 r.2.1 hv)))
        (fun v hv => by
          rw [Q.mem_neighborFinset]
          exact ((qAdj (apex v (tri_deg r.1 r.2.1 hv)) r).mpr
            ⟨v, hv, (apex_adj v (tri_deg r.1 r.2.1 hv)).symm⟩).symm)
        (fun v hv w hw heq => by
          have hv3 := tri_deg r.1 r.2.1 hv
          have hw3 := tri_deg r.1 r.2.1 hw
          have hax : apex v hv3 = apex w hw3 := Sum.inl_injective heq
          by_contra hne
          exact doublePort r.2.1 (apex v hv3).2 hv hw hne
            (apex_adj v hv3).symm
            (by
              rw [hax]
              exact (apex_adj w hw3).symm))
        (fun n hn => by
          rw [Q.mem_neighborFinset] at hn
          rcases qSide hn with ⟨x, hx, r', hr⟩ | ⟨r', hr, x, hx⟩
          · exact False.elim (Sum.inr_ne_inl hx)
          · have hadj : Q.Adj (Sum.inl x) (Sum.inr r) := by simpa [hx] using hn.symm
            obtain ⟨v, hv, hvadj⟩ := (qAdj x r).mp hadj
            have hv3 := tri_deg r.1 r.2.1 hv
            have hax : apex v hv3 = x := (apex_unique v hv3 x hvadj.symm).symm
            refine ⟨v, hv, ?_⟩
            rw [hax, hx])
    rw [← hbij, card_tri r.1 r.2.1]
  have degHigh (x : highs) : Q.degree (Sum.inl x) = G.degree x.1 := by
    rw [← Q.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    apply Eq.symm
    refine card_bij
      (fun v hv => Sum.inr (repOf v (neighborLow x.2 ((G.mem_neighborFinset x.1 v).mp hv))))
      (fun v hv => by
        rw [Q.mem_neighborFinset]
        have hadj : G.Adj x.1 v := (G.mem_neighborFinset x.1 v).mp hv
        have hv3 := neighborLow x.2 hadj
        exact (qAdj x (repOf v hv3)).mpr ⟨v, rep_in_own v hv3, hadj⟩)
      (fun v hv w hw heq => by
        have hadjv : G.Adj x.1 v := (G.mem_neighborFinset x.1 v).mp hv
        have hadjw : G.Adj x.1 w := (G.mem_neighborFinset x.1 w).mp hw
        have hv3 := neighborLow x.2 hadjv
        have hw3 := neighborLow x.2 hadjw
        have hreps : repOf v hv3 = repOf w hw3 := Sum.inr_injective heq
        by_contra hne
        have hwtri : w ∈ tri (repOf v hv3).1 := by simpa [hreps] using rep_in_own w hw3
        exact doublePort (repOf v hv3).2.1 x.2 hwtri (rep_in_own v hv3)
          (Ne.symm hne) hadjw hadjv)
      (fun n hn => by
        rw [Q.mem_neighborFinset] at hn
        rcases qSide hn with ⟨x', hx', r, hr⟩ | ⟨r, hr, x', hx'⟩
        · have hadjQ : Q.Adj (Sum.inl x) (Sum.inr r) := by simpa [hr] using hn
          obtain ⟨v, hvtri, hadj⟩ := (qAdj x r).mp hadjQ
          have hv3 := neighborLow x.2 hadj
          have hr' : repOf v hv3 = r := rep_of_mem r hvtri
          refine ⟨v, (G.mem_neighborFinset x.1 v).mpr hadj, ?_⟩
          rw [hr', hr]
        · exact False.elim (Sum.inl_ne_inr hr))
  haveI : Nonempty W := ⟨Sum.inr (repOf a0 ha0)⟩
  have hminQ : 3 ≤ Q.minDegree := by
    apply Q.le_minDegree_of_forall_le_degree
    intro w
    rcases w with x | r
    · rw [degHigh x]
      have : 4 ≤ G.degree x.1 := by omega
      omega
    · rw [degRep r]
  let Lfin : Finset V := univ.filter (fun v => G.degree v = 3)
  let Hfin : Finset V := univ.filter (fun v => 3 < G.degree v)
  have ldeg (v : V) (hv : v ∈ Lfin) : G.degree v = 3 := by simpa [Lfin] using hv
  have hdis : Disjoint Lfin Hfin := by
    rw [Finset.disjoint_left]
    intro v hv hH
    have hv3 := ldeg v hv
    have hvh : 3 < G.degree v := by simpa [Hfin] using hH
    omega
  have hunion : Lfin ∪ Hfin = univ := by
    ext v
    constructor
    · intro _
      exact mem_univ _
    · intro _
      have hge : 3 ≤ G.degree v := minimum.trans (G.minDegree_le_degree v)
      by_cases h : G.degree v = 3
      · exact mem_union_left _ (by simpa [Lfin] using h)
      · exact mem_union_right _ (by
          simpa [Hfin] using lt_of_le_of_ne hge (Ne.symm h))
  have hHcard : Fintype.card highs = #Hfin :=
    Fintype.card_of_subtype Hfin (by intro v; simp [Hfin])
  have hVcard : Fintype.card V = #Lfin + Fintype.card highs := by
    rw [← card_univ, ← hunion, card_union_of_disjoint hdis, hHcard]
  let repFun (v : V) : reps :=
    if h : G.degree v = 3 then repOf v h else repOf a0 ha0
  have hLcard : #Lfin = 3 * Fintype.card reps := by
    haveI : DecidableEq reps := Classical.decEq reps
    have hmaps : (Lfin : Set V).MapsTo repFun (univ : Finset reps) := fun _ _ => mem_univ _
    have hsum := card_eq_sum_card_fiberwise hmaps
    have hfib (r : reps) : #{v ∈ Lfin | repFun v = r} = 3 := by
      have hs : Lfin.filter (fun v => repFun v = r) = tri r.1 := by
        ext v
        constructor
        · intro hvf
          have hvL : v ∈ Lfin := (mem_filter.mp hvf).1
          have hf : repFun v = r := (mem_filter.mp hvf).2
          have hv3 : G.degree v = 3 := ldeg v hvL
          have hr : repOf v hv3 = r := by
            have hfun : repFun v = repOf v hv3 := by
              unfold repFun
              rw [dif_pos hv3]
            exact hfun.symm.trans hf
          simpa [hr] using rep_in_own v hv3
        · intro hvtri
          have hv3 := tri_deg r.1 r.2.1 hvtri
          refine mem_filter.mpr ⟨by simpa [Lfin] using hv3, ?_⟩
          unfold repFun
          rw [dif_pos hv3]
          exact rep_of_mem r hvtri
      rw [hs, card_tri r.1 r.2.1]
    rw [hsum]
    have hconst : ∑ r ∈ (univ : Finset reps), #{v ∈ Lfin | repFun v = r} =
        ∑ r ∈ (univ : Finset reps), (3 : ℕ) := by
      refine sum_congr rfl ?_
      intro r _
      exact hfib r
    rw [hconst, sum_const, card_univ, nsmul_eq_mul, Nat.mul_comm]
    norm_cast
  have sumRepEdge : ∑ r : reps, Q.degree (Sum.inr r) = #Q.edgeFinset := by
    let sig := (univ : Finset reps).sigma (fun r => Q.neighborFinset (Sum.inr r))
    have hsig : #sig = ∑ r ∈ (univ : Finset reps), #(Q.neighborFinset (Sum.inr r)) :=
      card_sigma (univ : Finset reps) (fun r => Q.neighborFinset (Sum.inr r))
    have hdeg : ∑ r ∈ (univ : Finset reps), #(Q.neighborFinset (Sum.inr r)) =
        ∑ r ∈ (univ : Finset reps), Q.degree (Sum.inr r) := by
      refine sum_congr rfl ?_
      intro r _
      exact Q.card_neighborFinset_eq_degree (Sum.inr r)
    have hbij : #sig = #Q.edgeFinset := by
      refine card_bij (fun p _ => s(p.2, Sum.inr p.1))
        (fun p hp => by
          have hp' := mem_sigma.mp hp
          rw [Q.mem_edgeFinset, Q.mem_edgeSet]
          exact ((Q.mem_neighborFinset (Sum.inr p.1) p.2).mp hp'.2).symm)
        (fun p1 hp1 p2 hp2 heq => by
          rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hr : p1.1 = p2.1 := Sum.inr_injective h2
            have hn : p1.2 = p2.2 := h1
            cases p1
            cases p2
            cases hr
            cases hn
            rfl
          · have hadj := (Q.mem_neighborFinset (Sum.inr p1.1) p1.2).mp (mem_sigma.mp hp1).2
            rw [h1] at hadj
            rcases qSide hadj with ⟨x, hx, r, hr⟩ | ⟨r, hr, x, hx⟩
            · exact False.elim (Sum.inr_ne_inl hx)
            · exact False.elim (Sum.inr_ne_inl hx))
        (fun e he => by
          induction e using Sym2.inductionOn with
          | hf a b =>
            rw [Q.mem_edgeFinset, Q.mem_edgeSet] at he
            rcases qSide he with ⟨x, ha, r, hb⟩ | ⟨r, ha, x, hb⟩
            · refine ⟨⟨r, a⟩, ?_, ?_⟩
              · rw [mem_sigma, Q.mem_neighborFinset]
                exact ⟨mem_univ _, by simpa [ha, hb] using he.symm⟩
              · simp [ha, hb]
            · refine ⟨⟨r, b⟩, ?_, ?_⟩
              · rw [mem_sigma, Q.mem_neighborFinset]
                exact ⟨mem_univ _, by simpa [ha, hb] using he⟩
              · simp [ha, hb, Sym2.eq_swap])
    rw [← hdeg, ← hsig, hbij]
  have sumRepConst : ∑ r : reps, Q.degree (Sum.inr r) = Fintype.card reps * 3 := by
    rw [show (∑ r : reps, Q.degree (Sum.inr r)) =
      ∑ r ∈ (univ : Finset reps), Q.degree (Sum.inr r) from rfl]
    rw [sum_const_nat (fun r _ => degRep r), card_univ]
  have hEQcard : #Q.edgeFinset = #Lfin := by
    have hsum : ∑ r : reps, Q.degree (Sum.inr r) = #Lfin := by
      rw [sumRepConst, hLcard]
      omega
    rw [← sumRepEdge, hsum]
  have sumSplitQ : ∑ w : W, Q.degree w =
      ∑ x : highs, Q.degree (Sum.inl x) + ∑ r : reps, Q.degree (Sum.inr r) := by
    simp [W, Fintype.sum_sum_type]
  have sumHighQ : ∑ x : highs, Q.degree (Sum.inl x) = #Q.edgeFinset := by
    have hhand := Q.sum_degrees_eq_twice_card_edges
    rw [sumSplitQ, sumRepEdge] at hhand
    omega
  have sumHighG : ∑ x : highs, G.degree x.1 = ∑ x : highs, Q.degree (Sum.inl x) := by
    refine sum_congr rfl ?_
    intro x _
    exact (degHigh x).symm
  have sumH : ∑ v ∈ Hfin, G.degree v = ∑ x : highs, G.degree x.1 := by
    refine sum_bij'
      (fun v hv => (⟨v, by simpa [Hfin] using hv⟩ : highs))
      (fun x _ => x.1)
      (fun _ _ => mem_univ _)
      (fun x _ => by simpa [Hfin] using x.2)
      (fun _ _ => rfl)
      (fun _ _ => Subtype.ext rfl)
      (fun _ _ => rfl)
  have sumL : ∑ v ∈ Lfin, G.degree v = #Lfin * 3 :=
    sum_const_nat (fun v hv => ldeg v hv)
  have sumAllG : ∑ v, G.degree v = ∑ v ∈ Lfin, G.degree v + ∑ v ∈ Hfin, G.degree v := by
    rw [← hunion, sum_union hdis]
  have hEGcard : #G.edgeFinset = 2 * #Lfin := by
    have hhand := G.sum_degrees_eq_twice_card_edges
    rw [sumAllG, sumL, sumH, sumHighG, sumHighQ, hEQcard] at hhand
    omega
  have hRpos : 0 < Fintype.card reps := by
    haveI : Nonempty reps := ⟨repOf a0 ha0⟩
    exact Fintype.card_pos
  have smaller : Fintype.card W + #Q.edgeFinset < n := by
    have hW : Fintype.card W = Fintype.card highs + Fintype.card reps := by
      simp [W, Fintype.card_sum]
    rw [hW, hEQcard, hLcard, ← measure, hVcard, hEGcard]
    omega
  obtain ⟨k, w0, cyc0, hk, hc0, hl0⟩ := ih _ smaller W Q rfl hminQ
  have hlen40 : 4 ≤ cyc0.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl0, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  let u : W := if h : ∃ x : highs, w0 = Sum.inl x then w0 else cyc0.getVert 1
  have hu_mem : u ∈ cyc0.support := by
    by_cases h : ∃ x : highs, w0 = Sum.inl x
    · rw [show u = w0 from dif_pos h]
      exact cyc0.start_mem_support
    · rw [show u = cyc0.getVert 1 from dif_neg h]
      exact cyc0.getVert_mem_support 1
  let cyc := cyc0.rotate u hu_mem
  have hc : cyc.IsCycle := hc0.rotate hu_mem
  have hl : cyc.length = 2 ^ k := by simp [cyc, hl0, length_rotate]
  have hlen4 : 4 ≤ cyc.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  have hstart : ∃ x : highs, cyc.getVert 0 = Sum.inl x := by
    have h0 : cyc.getVert 0 = u := cyc.getVert_zero
    by_cases h : ∃ x : highs, w0 = Sum.inl x
    · obtain ⟨x, hx⟩ := h
      refine ⟨x, ?_⟩
      rw [h0, show u = w0 from dif_pos ⟨x, hx⟩, hx]
    · rw [h0, show u = cyc0.getVert 1 from dif_neg h]
      have hadj := cyc0.adj_getVert_succ (by omega : 0 < cyc0.length)
      rw [cyc0.getVert_zero] at hadj
      rcases qSide hadj with ⟨x, hx, r, hr⟩ | ⟨r, hr, x, hx⟩
      · exact (h ⟨x, hx⟩).elim
      · exact ⟨x, hx⟩
  have pattern : ∀ i, i ≤ cyc.length →
      ((∃ x : highs, cyc.getVert i = Sum.inl x) ↔ i % 2 = 0) := by
    intro i
    induction i with
    | zero =>
      intro _
      constructor
      · intro _
        decide
      · intro _
        exact hstart
    | succ i ihp =>
      intro hi
      have hi' : i < cyc.length := Nat.lt_of_succ_le hi
      have ih1 := ihp (Nat.le_of_lt hi')
      have hadj := cyc.adj_getVert_succ hi'
      rcases Nat.mod_two_eq_zero_or_one i with heven | hodd
      · constructor
        · intro hnext
          exfalso
          rcases qSide hadj with ⟨x, hx, r, hr⟩ | ⟨r, hr, x, hx⟩
          · obtain ⟨y, hy⟩ := hnext
            rw [hr] at hy
            cases hy
          · obtain ⟨y, hy⟩ := ih1.2 heven
            rw [hr] at hy
            cases hy
        · intro hmod
          have h1 : (i + 1) % 2 = 1 := by
            rw [Nat.add_mod, heven]
          rw [h1] at hmod
          exact absurd hmod (by decide)
      · constructor
        · intro _
          rw [Nat.add_mod, hodd]
        · intro _
          rcases qSide hadj with ⟨x, hx, r, hr⟩ | ⟨r, hr, x, hx⟩
          · have hnot : i % 2 ≠ 0 := by
              rw [hodd]
              decide
            exact absurd (ih1.1 ⟨x, hx⟩) hnot
          · exact ⟨x, hx⟩
  have hlenEven : cyc.length % 2 = 0 := by
    have hhigh : ∃ x : highs, cyc.getVert cyc.length = Sum.inl x := by
      have h0 := hstart
      obtain ⟨x, hx⟩ := h0
      refine ⟨x, ?_⟩
      exact (cyc.getVert_length.trans cyc.getVert_zero.symm).trans hx
    exact (pattern cyc.length (le_refl _)).1 hhigh
  have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
    have hmod := Nat.div_add_mod i 2
    rw [h, Nat.add_zero] at hmod
    exact hmod.symm
  let t := cyc.length / 2
  have htlen : cyc.length = 2 * t := even_mul cyc.length hlenEven
  have ht2 : 2 ≤ t := by
    have := hlen4
    rw [htlen] at this
    omega
  have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
      (heq : cyc.getVert i = cyc.getVert j) : i = j := by
    have hnodup := hc.nodup_dropLast_support
    have hlenp : cyc.support.dropLast.length = cyc.length := by
      rw [List.length_dropLast, cyc.length_support]
      omega
    have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
    have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have odd2 (b : ℕ) : (2 * b + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  have even2 (b : ℕ) : (2 * b + 2) % 2 = 0 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  have lowAt (i : ℕ) (hi : i ≤ cyc.length) (ho : i % 2 = 1) :
      ∃ r : reps, cyc.getVert i = Sum.inr r := by
    have hnot : ¬ ∃ x : highs, cyc.getVert i = Sum.inl x := by
      intro hex
      have heven := (pattern i hi).1 hex
      rw [ho] at heven
      exact absurd heven (by decide)
    cases hget : cyc.getVert i with
    | inl x => exact (hnot ⟨x, hget⟩).elim
    | inr r => exact ⟨r, rfl⟩
  let highV (i : ℕ) : highs :=
    if h : i ≤ cyc.length ∧ i % 2 = 0 then Classical.choose ((pattern i h.1).2 h.2)
    else Classical.choose hstart
  have highV_spec (i : ℕ) (hi : i ≤ cyc.length) (he : i % 2 = 0) :
      cyc.getVert i = Sum.inl (highV i) := by
    have hcond : i ≤ cyc.length ∧ i % 2 = 0 := ⟨hi, he⟩
    have hv : highV i = Classical.choose ((pattern i hcond.1).2 hcond.2) := by
      unfold highV
      rw [dif_pos hcond]
    rw [hv]
    exact Classical.choose_spec ((pattern i hcond.1).2 hcond.2)
  let lowV (i : ℕ) : reps :=
    if h : i ≤ cyc.length ∧ i % 2 = 1 then Classical.choose (lowAt i h.1 h.2)
    else repOf a0 ha0
  have lowV_spec (i : ℕ) (hi : i ≤ cyc.length) (ho : i % 2 = 1) :
      cyc.getVert i = Sum.inr (lowV i) := by
    have hcond : i ≤ cyc.length ∧ i % 2 = 1 := ⟨hi, ho⟩
    have hv : lowV i = Classical.choose (lowAt i hcond.1 hcond.2) := by
      unfold lowV
      rw [dif_pos hcond]
    rw [hv]
    exact Classical.choose_spec (lowAt i hcond.1 hcond.2)
  let ent (b : Fin t) : highs := highV (2 * b.1)
  let ex (b : Fin t) : highs := highV (2 * b.1 + 2)
  let repB (b : Fin t) : reps := lowV (2 * b.1 + 1)
  have ent_spec (b : Fin t) : cyc.getVert (2 * b.1) = Sum.inl (ent b) :=
    highV_spec (2 * b.1) (by omega) (by rw [Nat.mul_mod_right])
  have ex_spec (b : Fin t) : cyc.getVert (2 * b.1 + 2) = Sum.inl (ex b) :=
    highV_spec (2 * b.1 + 2) (by omega) (even2 b.1)
  have rep_spec (b : Fin t) : cyc.getVert (2 * b.1 + 1) = Sum.inr (repB b) :=
    lowV_spec (2 * b.1 + 1) (by omega) (odd2 b.1)
  have ent_ne_ex (b : Fin t) : ent b ≠ ex b := by
    intro h
    have hv : cyc.getVert (2 * b.1) = cyc.getVert (2 * b.1 + 2) := by
      rw [ent_spec b, ex_spec b, h]
    by_cases hlt : 2 * b.1 + 2 < cyc.length
    · have := injGet (by omega : 2 * b.1 < cyc.length) hlt hv
      omega
    · have heq : 2 * b.1 + 2 = cyc.length := by omega
      have hv1 : cyc.getVert (2 * b.1) = cyc.getVert cyc.length := by
        rw [heq] at hv
        exact hv
      have hv0 : cyc.getVert (2 * b.1) = cyc.getVert 0 :=
        hv1.trans (cyc.getVert_length.trans cyc.getVert_zero.symm)
      have := injGet (by omega : 2 * b.1 < cyc.length) (by omega : 0 < cyc.length) hv0
      omega
  have ex_ent (b : Fin t) (hb : b.1 + 1 < t) : ex b = ent ⟨b.1 + 1, hb⟩ := by
    apply Sum.inl_injective
    calc
      Sum.inl (ex b) = cyc.getVert (2 * b.1 + 2) := (ex_spec b).symm
      _ = cyc.getVert (2 * (b.1 + 1)) := by
        rw [show 2 * b.1 + 2 = 2 * (b.1 + 1) by omega]
      _ = Sum.inl (ent ⟨b.1 + 1, hb⟩) := ent_spec ⟨b.1 + 1, hb⟩
  have ex_last : ex ⟨t - 1, by omega⟩ = ent ⟨0, by omega⟩ := by
    apply Sum.inl_injective
    calc
      Sum.inl (ex ⟨t - 1, by omega⟩) = cyc.getVert (2 * (t - 1) + 2) :=
        (ex_spec ⟨t - 1, by omega⟩).symm
      _ = cyc.getVert cyc.length := by
        rw [show 2 * (t - 1) + 2 = cyc.length by omega]
      _ = cyc.getVert 0 := cyc.getVert_length.trans cyc.getVert_zero.symm
      _ = Sum.inl (ent ⟨0, by omega⟩) := ent_spec ⟨0, by omega⟩
  have ex_inj (b1 b2 : Fin t) (h : ex b1 = ex b2) : b1 = b2 := by
    let norm (b : Fin t) : ℕ := if 2 * b.1 + 2 = cyc.length then 0 else 2 * b.1 + 2
    have norm_lt (b : Fin t) : norm b < cyc.length := by
      by_cases hlen : 2 * b.1 + 2 = cyc.length
      · simp [norm, hlen]
        omega
      · simp [norm, hlen]
        omega
    have norm_eq (b : Fin t) : cyc.getVert (2 * b.1 + 2) = cyc.getVert (norm b) := by
      by_cases hlen : 2 * b.1 + 2 = cyc.length
      · simp [norm, hlen, cyc.getVert_length, cyc.getVert_zero]
      · simp [norm, hlen]
    have isLast (b : Fin t) : 2 * b.1 + 2 = cyc.length ↔ b.1 = t - 1 := by
      constructor <;> intro hb <;> omega
    have hv : cyc.getVert (norm b1) = cyc.getVert (norm b2) := by
      rw [← norm_eq b1, ← norm_eq b2, ex_spec b1, ex_spec b2, h]
    have hnorm : norm b1 = norm b2 := injGet (norm_lt b1) (norm_lt b2) hv
    by_cases h1 : b1.1 = t - 1 <;> by_cases h2 : b2.1 = t - 1
    · apply Fin.ext
      rw [h1, h2]
    · have hn1 : norm b1 = 0 := by
        simp [norm, (isLast b1).2 h1]
      have hnot : ¬ 2 * b2.1 + 2 = cyc.length := by
        intro hlen
        exact h2 ((isLast b2).1 hlen)
      have hn2 : norm b2 = 2 * b2.1 + 2 := by simp [norm, hnot]
      have : norm b2 = 0 := by rw [← hnorm, hn1]
      rw [hn2] at this
      omega
    · have hn2 : norm b2 = 0 := by
        simp [norm, (isLast b2).2 h2]
      have hnot : ¬ 2 * b1.1 + 2 = cyc.length := by
        intro hlen
        exact h1 ((isLast b1).1 hlen)
      have hn1 : norm b1 = 2 * b1.1 + 2 := by simp [norm, hnot]
      have : norm b1 = 0 := by rw [hnorm, hn2]
      rw [hn1] at this
      omega
    · have hnot1 : ¬ 2 * b1.1 + 2 = cyc.length := by
        intro hlen
        exact h1 ((isLast b1).1 hlen)
      have hnot2 : ¬ 2 * b2.1 + 2 = cyc.length := by
        intro hlen
        exact h2 ((isLast b2).1 hlen)
      have hn1 : norm b1 = 2 * b1.1 + 2 := by simp [norm, hnot1]
      have hn2 : norm b2 = 2 * b2.1 + 2 := by simp [norm, hnot2]
      have : 2 * b1.1 + 2 = 2 * b2.1 + 2 := by rw [← hn1, hnorm, hn2]
      apply Fin.ext
      omega
  have adjIn (b : Fin t) : Q.Adj (Sum.inl (ent b)) (Sum.inr (repB b)) := by
    have hstep := cyc.adj_getVert_succ (by omega : 2 * b.1 < cyc.length)
    rw [ent_spec b, rep_spec b] at hstep
    exact hstep
  have adjOut (b : Fin t) : Q.Adj (Sum.inr (repB b)) (Sum.inl (ex b)) := by
    have hstep := cyc.adj_getVert_succ (by omega : 2 * b.1 + 1 < cyc.length)
    rw [rep_spec b, ex_spec b] at hstep
    exact hstep
  have portEx (r : reps) (x : highs) (h : Q.Adj (Sum.inl x) (Sum.inr r)) :
      ∃ v, v ∈ tri r.1 ∧ G.Adj x.1 v ∧ ∀ w, w ∈ tri r.1 → G.Adj x.1 w → w = v := by
    obtain ⟨v, hv, hadj⟩ := (qAdj x r).1 h
    refine ⟨v, hv, hadj, ?_⟩
    intro w hw hwadj
    by_contra hne
    exact doublePort r.2.1 x.2 hw hv hne hwadj hadj
  let portIn (b : Fin t) : V := Classical.choose (portEx (repB b) (ent b) (adjIn b))
  have portIn_spec (b : Fin t) := Classical.choose_spec (portEx (repB b) (ent b) (adjIn b))
  let portOut (b : Fin t) : V :=
    Classical.choose (portEx (repB b) (ex b) (adjOut b).symm)
  have portOut_spec (b : Fin t) :=
    Classical.choose_spec (portEx (repB b) (ex b) (adjOut b).symm)
  have port_ne (b : Fin t) : portIn b ≠ portOut b := by
    intro h
    have hdeg := tri_deg (repB b).1 (repB b).2.1 (portIn_spec b).1
    have hent : ent b = apex (portIn b) hdeg :=
      apex_unique (portIn b) hdeg (ent b) (portIn_spec b).2.1.symm
    have hex : ex b = apex (portIn b) hdeg := by
      have hadj : G.Adj (portIn b) (ex b).1 := by
        rw [h]
        exact (portOut_spec b).2.1.symm
      exact apex_unique (portIn b) hdeg (ex b) hadj
    exact ent_ne_ex b (hent.trans hex.symm)
  have midEx (b : Fin t) :
      ∃ z, ((tri (repB b).1).erase (portIn b)).erase (portOut b) = {z} := by
    have hp := (portIn_spec b).1
    have hq := (portOut_spec b).1
    have hne := port_ne b
    have hrest : #((tri (repB b).1).erase (portIn b)) = 2 := by
      rw [card_erase_of_mem hp, card_tri (repB b).1 (repB b).2.1]
    have hqmem : portOut b ∈ (tri (repB b).1).erase (portIn b) :=
      mem_erase.mpr ⟨hne.symm, hq⟩
    have hlast : #(((tri (repB b).1).erase (portIn b)).erase (portOut b)) = 1 := by
      rw [card_erase_of_mem hqmem, hrest]
    exact card_eq_one.mp hlast
  let mid (b : Fin t) : V := Classical.choose (midEx b)
  have mid_spec (b : Fin t) :
      ((tri (repB b).1).erase (portIn b)).erase (portOut b) = {mid b} :=
    Classical.choose_spec (midEx b)
  have mid_mem (b : Fin t) : mid b ∈ tri (repB b).1 := by
    have h := mid_spec b
    have hlast : mid b ∈ ((tri (repB b).1).erase (portIn b)).erase (portOut b) := by
      rw [h]
      exact mem_singleton_self _
    exact mem_of_mem_erase (mem_of_mem_erase hlast)
  have mid_ne_in (b : Fin t) : mid b ≠ portIn b := by
    intro h
    have hmem : mid b ∈ ((tri (repB b).1).erase (portIn b)).erase (portOut b) := by
      rw [mid_spec b]
      exact mem_singleton_self _
    exact (mem_erase.mp (mem_of_mem_erase hmem)).1 h
  have mid_ne_out (b : Fin t) : mid b ≠ portOut b := by
    intro h
    have hmem : mid b ∈ ((tri (repB b).1).erase (portIn b)).erase (portOut b) := by
      simp [mid_spec b]
    exact (mem_erase.mp hmem).1 h
  have edge_pr (b : Fin t) : G.Adj (portIn b) (mid b) :=
    clique (repB b).1 (repB b).2.1 (portIn_spec b).1 (mid_mem b) (mid_ne_in b).symm
  have edge_rq (b : Fin t) : G.Adj (mid b) (portOut b) :=
    clique (repB b).1 (repB b).2.1 (mid_mem b) (portOut_spec b).1 (mid_ne_out b)
  have edge_qx (b : Fin t) : G.Adj (portOut b) (ex b).1 := (portOut_spec b).2.1.symm
  have edge_xp (b : Fin t) (hb : b.1 + 1 < t) :
      G.Adj (ex b).1 (portIn ⟨b.1 + 1, hb⟩) := by
    have hseq := ex_ent b hb
    have hadj := (portIn_spec ⟨b.1 + 1, hb⟩).2.1
    rw [hseq]
    exact hadj
  let m := 4 * t
  have hm : m = 2 * cyc.length := by
    rw [htlen]
    simp [m]
    omega
  have hm3 : 3 ≤ m := by omega
  have b_of (j : ℕ) (hj : j < m) : j / 4 < t := by
    exact Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin t := ⟨j.1 / 4, b_of j.1 j.2⟩
  let img : Fin m → V := fun j =>
    if j.1 % 4 = 0 then portIn (block j)
    else if j.1 % 4 = 1 then mid (block j)
    else if j.1 % 4 = 2 then portOut (block j)
    else (ex (block j)).1
  have img0 (j : Fin m) (h : j.1 % 4 = 0) : img j = portIn (block j) := by
    unfold img
    rw [if_pos h]
  have img1 (j : Fin m) (h : j.1 % 4 = 1) : img j = mid (block j) := by
    unfold img
    rw [if_neg (by rw [h]; decide), if_pos h]
  have img2 (j : Fin m) (h : j.1 % 4 = 2) : img j = portOut (block j) := by
    unfold img
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_pos h]
  have img3 (j : Fin m) (h : j.1 % 4 = 3) : img j = (ex (block j)).1 := by
    unfold img
    rw [if_neg (by rw [h]; decide), if_neg (by rw [h]; decide), if_neg (by rw [h]; decide)]
  have idx_form (i : ℕ) : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  have mod_step (i r : ℕ) (hr : i % 4 = r) (hr3 : r < 3) :
      (i + 1) % 4 = r + 1 ∧ (i + 1) / 4 = i / 4 := by
    have hform : i + 1 = 4 * (i / 4) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 4)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 4) (by decide : 0 < 4),
        Nat.div_eq_of_lt (by omega : r + 1 < 4), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 4 = 3) :
      (i + 1) % 4 = 0 ∧ (i + 1) / 4 = i / 4 + 1 := by
    have hform : i + 1 = 4 * (i / 4 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  have hadjImg (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hslot : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
      have := Nat.mod_lt i (by decide : 0 < 4)
      omega
    rcases hslot with h0 | h1 | h2 | h3
    · have hnext := (mod_step i 0 h0 (by decide)).1
      have hdiv := (mod_step i 0 h0 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        apply Fin.ext
        exact hdiv
      rw [img0 ⟨i, Nat.lt_of_succ_lt hi⟩ h0, img1 ⟨i + 1, hi⟩ hnext, hb]
      exact edge_pr _
    · have hnext := (mod_step i 1 h1 (by decide)).1
      have hdiv := (mod_step i 1 h1 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        apply Fin.ext
        exact hdiv
      rw [img1 ⟨i, Nat.lt_of_succ_lt hi⟩ h1, img2 ⟨i + 1, hi⟩ hnext, hb]
      exact edge_rq _
    · have hnext := (mod_step i 2 h2 (by decide)).1
      have hdiv := (mod_step i 2 h2 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, Nat.lt_of_succ_lt hi⟩ := by
        apply Fin.ext
        exact hdiv
      rw [img2 ⟨i, Nat.lt_of_succ_lt hi⟩ h2, img3 ⟨i + 1, hi⟩ hnext, hb]
      exact edge_qx _
    · have hnext := (mod_carry i h3).1
      have hdiv := (mod_carry i h3).2
      have hb : (block ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1 < t := by
        have hdiv' : (i + 1) / 4 < t := b_of (i + 1) hi
        rw [hdiv] at hdiv'
        exact hdiv'
      have hblock : block ⟨i + 1, hi⟩ = ⟨(block ⟨i, Nat.lt_of_succ_lt hi⟩).1 + 1, hb⟩ := by
        apply Fin.ext
        exact hdiv
      rw [img3 ⟨i, Nat.lt_of_succ_lt hi⟩ h3, img0 ⟨i + 1, hi⟩ hnext, hblock]
      exact edge_xp _ hb
  have hlastDiv : (m - 1) / 4 = t - 1 := by
    have hform : m - 1 = 4 * (t - 1) + 3 := by omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 3 (t - 1) (by decide : 0 < 4),
      Nat.div_eq_of_lt (by decide : 3 < 4), Nat.zero_add]
  have hlastMod : (m - 1) % 4 = 3 := by
    have hform : m - 1 = 4 * (t - 1) + 3 := by omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 3 < 4)]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hlast : img ⟨m - 1, by omega⟩ = (ex ⟨t - 1, by omega⟩).1 := by
      have hblock : block ⟨m - 1, by omega⟩ = ⟨t - 1, by omega⟩ := by
        apply Fin.ext
        exact hlastDiv
      rw [img3 ⟨m - 1, by omega⟩ hlastMod, hblock]
    have hhead : img ⟨0, by omega⟩ = portIn ⟨0, by omega⟩ := by
      have hblock : block ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
        apply Fin.ext
        simp [block]
      rw [img0 ⟨0, by omega⟩ (by
        change (0 : ℕ) % 4 = 0
        decide), hblock]
    rw [hlast, hhead, ex_last]
    exact (portIn_spec ⟨0, by omega⟩).2.1
  have rep_inj (b1 b2 : Fin t) (h : repB b1 = repB b2) : b1 = b2 := by
    have hv : cyc.getVert (2 * b1.1 + 1) = cyc.getVert (2 * b2.1 + 1) := by
      rw [rep_spec b1, rep_spec b2, h]
    have := injGet (by omega) (by omega) hv
    apply Fin.ext
    omega
  have tri_disj {r1 r2 : reps} (hne : r1 ≠ r2) {v : V}
      (hv1 : v ∈ tri r1.1) (hv2 : v ∈ tri r2.1) : False := by
    have h1 := rep_of_mem r1 hv1
    have h2 := rep_of_mem r2 hv2
    have hsame : repOf v (tri_deg r1.1 r1.2.1 hv1) = repOf v (tri_deg r2.1 r2.2.1 hv2) := by
      apply Subtype.ext
      rfl
    exact hne (h1.symm.trans (hsame.trans h2))
  have low_mem (j : Fin m) (hnot : j.1 % 4 ≠ 3) : img j ∈ tri (repB (block j)).1 := by
    have hslot : j.1 % 4 = 0 ∨ j.1 % 4 = 1 ∨ j.1 % 4 = 2 := by
      have := Nat.mod_lt j.1 (by decide : 0 < 4)
      omega
    rcases hslot with h0 | h1 | h2
    · rw [img0 j h0]
      exact (portIn_spec _).1
    · rw [img1 j h1]
      exact mid_mem _
    · rw [img2 j h2]
      exact (portOut_spec _).1
  have low_deg (j : Fin m) (hnot : j.1 % 4 ≠ 3) : G.degree (img j) = 3 :=
    tri_deg _ (repB (block j)).2.1 (low_mem j hnot)
  have hinj : Function.Injective img := by
    intro j1 j2 heq
    by_cases h1 : j1.1 % 4 = 3 <;> by_cases h2 : j2.1 % 4 = 3
    · have hv1 : img j1 = (ex (block j1)).1 := img3 j1 h1
      have hv2 : img j2 = (ex (block j2)).1 := img3 j2 h2
      have hex : ex (block j1) = ex (block j2) := by
        apply Subtype.ext
        rw [← hv1, ← hv2]
        exact heq
      have hb := ex_inj (block j1) (block j2) hex
      apply Fin.ext
      have hform1 := idx_form j1.1
      have hform2 := idx_form j2.1
      rw [h1] at hform1
      rw [h2] at hform2
      have hdiv : j1.1 / 4 = j2.1 / 4 := congrArg Fin.val hb
      rw [hdiv] at hform1
      exact hform1.trans hform2.symm
    · have hdeg1 : 3 < G.degree (img j1) := by
        rw [img3 j1 h1]
        exact (ex (block j1)).2
      have hdeg2 : G.degree (img j2) = 3 := low_deg j2 h2
      rw [heq] at hdeg1
      omega
    · have hdeg2 : 3 < G.degree (img j2) := by
        rw [img3 j2 h2]
        exact (ex (block j2)).2
      have hdeg1 : G.degree (img j1) = 3 := low_deg j1 h1
      rw [heq] at hdeg1
      omega
    · have hm1 := low_mem j1 h1
      have hm2 := low_mem j2 h2
      rw [heq] at hm1
      have hreps : repB (block j1) = repB (block j2) := by
        by_contra hne
        exact tri_disj hne hm1 hm2
      have hb := rep_inj _ _ hreps
      have slot (j : Fin m) (hnot : j.1 % 4 ≠ 3) :
          j.1 % 4 = 0 ∨ j.1 % 4 = 1 ∨ j.1 % 4 = 2 := by
        have := Nat.mod_lt j.1 (by decide : 0 < 4)
        omega
      have hs1 := slot j1 h1
      have hs2 := slot j2 h2
      have hslot : j1.1 % 4 = j2.1 % 4 := by
        by_contra hne
        rcases hs1 with hs1 | hs1 | hs1 <;> rcases hs2 with hs2 | hs2 | hs2
        · exact hne (hs1.trans hs2.symm)
        · have hA : img j1 = portIn (block j2) := by rw [img0 j1 hs1, hb]
          have hB : img j2 = mid (block j2) := img1 j2 hs2
          exact (mid_ne_in (block j2)).symm (hA.symm.trans (heq.trans hB))
        · have hA : img j1 = portIn (block j2) := by rw [img0 j1 hs1, hb]
          have hB : img j2 = portOut (block j2) := img2 j2 hs2
          exact (port_ne (block j2)) (hA.symm.trans (heq.trans hB))
        · have hA : img j1 = mid (block j2) := by rw [img1 j1 hs1, hb]
          have hB : img j2 = portIn (block j2) := img0 j2 hs2
          exact (mid_ne_in (block j2)) (hA.symm.trans (heq.trans hB))
        · exact hne (hs1.trans hs2.symm)
        · have hA : img j1 = mid (block j2) := by rw [img1 j1 hs1, hb]
          have hB : img j2 = portOut (block j2) := img2 j2 hs2
          exact (mid_ne_out (block j2)) (hA.symm.trans (heq.trans hB))
        · have hA : img j1 = portOut (block j2) := by rw [img2 j1 hs1, hb]
          have hB : img j2 = portIn (block j2) := img0 j2 hs2
          exact (port_ne (block j2)).symm (hA.symm.trans (heq.trans hB))
        · have hA : img j1 = portOut (block j2) := by rw [img2 j1 hs1, hb]
          have hB : img j2 = mid (block j2) := img1 j2 hs2
          exact (mid_ne_out (block j2)).symm (hA.symm.trans (heq.trans hB))
        · exact hne (hs1.trans hs2.symm)
      apply Fin.ext
      have hform1 := idx_form j1.1
      have hform2 := idx_form j2.1
      have hdiv : j1.1 / 4 = j2.1 / 4 := congrArg Fin.val hb
      rw [hslot] at hform1
      rw [hdiv] at hform1
      exact hform1.trans hform2.symm
  have build {len : ℕ} (ht : 3 ≤ len) (f : Fin len → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < len) →
        G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
      (close : G.Adj (f ⟨len - 1, by omega⟩) (f ⟨0, by omega⟩))
      (inj : Function.Injective f) :
      ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = len := by
    let l := List.ofFn f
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
    have hlong : 3 ≤ l.length := by simp [l, ht]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = f ⟨len - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = f ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  obtain ⟨w, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
  refine ⟨k + 1, w, path, by omega, hp, ?_⟩
  rw [hpl, hm, hl, Nat.pow_succ, Nat.mul_comm]

/-- A nonempty set of higher-degree vertices, each with three distinct neighbors
in the set joined by degree-three vertices, carries a smaller minimum-degree-three
graph. A dyadic cycle there doubles by inserting one witness on each edge. -/
theorem dyadic_of_witness_core {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (dense : ∃ S : Finset V, (∀ x ∈ S, 3 < G.degree x) ∧ (∃ x, x ∈ S) ∧
      ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
        a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
        (∃ u, G.degree u = 3 ∧ G.Adj x u ∧ G.Adj a u) ∧
        (∃ v, G.degree v = 3 ∧ G.Adj x v ∧ G.Adj b v) ∧
        (∃ w, G.degree w = 3 ∧ G.Adj x w ∧ G.Adj c w)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨S, hhigh, hsome, hcore⟩ := dense
  obtain ⟨x0, hx0⟩ := hsome
  let W := {x : V // x ∈ S}
  haveI : Nonempty W := ⟨⟨x0, hx0⟩⟩
  let rel : W → W → Prop := fun s t =>
    ∃ u, G.degree u = 3 ∧ G.Adj u s.1 ∧ G.Adj u t.1
  let M : SimpleGraph W := SimpleGraph.fromRel rel
  have Madj (s t : W) :
      M.Adj s t ↔ s ≠ t ∧ ∃ u, G.degree u = 3 ∧ G.Adj u s.1 ∧ G.Adj u t.1 := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · obtain ⟨u, hu, hus, hut⟩ := h
        exact ⟨hne, u, hu, hut, hus⟩
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  have onlyTwo (u x y : V) (hu : G.degree u = 3)
      (hx : G.Adj u x) (hy : G.Adj u y) (hne : x ≠ y)
      (hxh : 3 < G.degree x) (hyh : 3 < G.degree y)
      (z : V) (hz : G.Adj u z) (hzh : 3 < G.degree z) : z = x ∨ z = y := by
    obtain ⟨p, hp, hpd⟩ := vertexCondition u
    have hpx : p ≠ x := by intro h; rw [h] at hpd; omega
    have hpy : p ≠ y := by intro h; rw [h] at hpd; omega
    have hpz : p ≠ z := by intro h; rw [h] at hpd; omega
    have hxmem : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hx
    have hymem : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hy
    have hpmem : p ∈ G.neighborFinset u := (G.mem_neighborFinset u p).mpr hp
    have hy_not : y ∉ ({p} : Finset V) := by
      intro h
      simp only [mem_singleton] at h
      exact hpy h.symm
    have hx_not : x ∉ ({y, p} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact hne h
      · exact hpx h.symm
    have hcard : #({x, y, p} : Finset V) = 3 := by
      rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not, card_singleton]
    have hsub : ({x, y, p} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hxmem
      · exact hymem
      · exact hpmem
    have hN : #(G.neighborFinset u) = 3 := by
      rw [card_neighborFinset_eq_degree, hu]
    have hle3 : #(G.neighborFinset u) ≤ #({x, y, p} : Finset V) := by
      rw [hN, hcard]
    have heqSet : ({x, y, p} : Finset V) = G.neighborFinset u :=
      eq_of_subset_of_card_le hsub hle3
    have hzmem : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr hz
    rw [← heqSet] at hzmem
    simp only [mem_insert, mem_singleton] at hzmem
    rcases hzmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hpz rfl).elim
  have samePair (u : V) (hu : G.degree u = 3) (x1 y1 x2 y2 : W)
      (hx1 : G.Adj u x1.1) (hy1 : G.Adj u y1.1)
      (hx2 : G.Adj u x2.1) (hy2 : G.Adj u y2.1)
      (hne1 : x1 ≠ y1) (hne2 : x2 ≠ y2) : s(x1, y1) = s(x2, y2) := by
    have hvals : x1.1 ≠ y1.1 := fun h => hne1 (Subtype.ext h)
    have h1 : x2.1 = x1.1 ∨ x2.1 = y1.1 :=
      onlyTwo u x1.1 y1.1 hu hx1 hy1 hvals (hhigh _ x1.2) (hhigh _ y1.2) x2.1 hx2
        (hhigh _ x2.2)
    have h2 : y2.1 = x1.1 ∨ y2.1 = y1.1 :=
      onlyTwo u x1.1 y1.1 hu hx1 hy1 hvals (hhigh _ x1.2) (hhigh _ y1.2) y2.1 hy2
        (hhigh _ y2.2)
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne2 (Subtype.ext (h1.trans h2.symm))).elim
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩)
    · exact (hne2 (Subtype.ext (h1.trans h2.symm))).elim
  have link (x : W) {y : V} (hy : y ∈ S) (hne : y ≠ x.1)
      (h : ∃ t, G.degree t = 3 ∧ G.Adj x.1 t ∧ G.Adj y t) : M.Adj x ⟨y, hy⟩ := by
    obtain ⟨t, ht, hxt, hyt⟩ := h
    exact (Madj x ⟨y, hy⟩).2
      ⟨fun heq => hne (congrArg Subtype.val heq).symm, t, ht, hxt.symm, hyt.symm⟩
  have degreeAt (x : W) : 3 ≤ M.degree x := by
    obtain ⟨a, b, c, hab, hac, hbc, hax, hbx, hcx, haS, hbS, hcS, hu, hv, hw⟩ :=
      hcore x.1 x.2
    let ax : W := ⟨a, haS⟩
    let bx : W := ⟨b, hbS⟩
    let cx : W := ⟨c, hcS⟩
    have habw : ax ≠ bx := fun h => hab (congrArg Subtype.val h)
    have hacw : ax ≠ cx := fun h => hac (congrArg Subtype.val h)
    have hbcw : bx ≠ cx := fun h => hbc (congrArg Subtype.val h)
    have hb_not : bx ∉ ({cx} : Finset W) := by
      intro h
      simp only [mem_singleton] at h
      exact hbcw h
    have ha_not : ax ∉ ({bx, cx} : Finset W) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact habw h
      · exact hacw h
    have hcard : #({ax, bx, cx} : Finset W) = 3 := by
      rw [card_insert_of_notMem ha_not, card_insert_of_notMem hb_not, card_singleton]
    have hsub : ({ax, bx, cx} : Finset W) ⊆ M.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (M.mem_neighborFinset x ax).mpr (link x haS hax hu)
      · exact (M.mem_neighborFinset x bx).mpr (link x hbS hbx hv)
      · exact (M.mem_neighborFinset x cx).mpr (link x hcS hcx hw)
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at hle
    exact hle
  have hmin : 3 ≤ M.minDegree := by
    apply M.le_minDegree_of_forall_le_degree
    intro x
    exact degreeAt x
  have lowOf (e : Sym2 W) (he : e ∈ M.edgeFinset) :
      ∃ u, G.degree u = 3 ∧ ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
        G.Adj u x.1 ∧ G.Adj u y.1 := by
    refine Sym2.inductionOn
      (f := fun e => e ∈ M.edgeFinset →
        ∃ u, G.degree u = 3 ∧ ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
          G.Adj u x.1 ∧ G.Adj u y.1) e ?_ he
    intro x y hexy
    rw [mem_edgeFinset] at hexy
    have hadj : M.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hexy
    obtain ⟨hne, u, hu, hux, huy⟩ := (Madj x y).1 hadj
    exact ⟨u, hu, x, y, rfl, hne, hux, huy⟩
  let pick (e : Sym2 W) : V :=
    if he : e ∈ M.edgeFinset then Classical.choose (lowOf e he) else x0
  have hedge : M.edgeFinset.card ≤ #(Finset.univ \ S) := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e he
      have he' : e ∈ M.edgeFinset := Finset.mem_coe.mp he
      have heq : pick e = Classical.choose (lowOf e he') := dif_pos he'
      have hspec := Classical.choose_spec (lowOf e he')
      rw [Finset.mem_coe, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [heq]
      intro hmem
      have hgt := hhigh _ hmem
      have hdeg := hspec.1
      omega
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe] at he1 he2
      have hp : Classical.choose (lowOf e1 he1) = Classical.choose (lowOf e2 he2) := by
        unfold pick at heq
        rw [dif_pos he1, dif_pos he2] at heq
        exact heq
      have spec1 := Classical.choose_spec (lowOf e1 he1)
      have spec2 := Classical.choose_spec (lowOf e2 he2)
      rw [hp] at spec1
      obtain ⟨x1, y1, he1s, hne1, hx1, hy1⟩ := spec1.2
      obtain ⟨x2, y2, he2s, hne2, hx2, hy2⟩ := spec2.2
      have hpair := samePair (Classical.choose (lowOf e2 he2)) spec2.1
        x1 y1 x2 y2 hx1 hy1 hx2 hy2 hne1 hne2
      rw [he1s, he2s]
      exact hpair
  have hSW : Fintype.card W = #S := by
    have hfilter : Finset.univ.filter (fun a : V => a ∈ S) = S := by
      ext a
      simp [mem_filter]
    rw [Fintype.card_subtype (fun a : V => a ∈ S), hfilter]
  have hcomp : #(Finset.univ \ S) = Fintype.card V - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hWle : Fintype.card W ≤ Fintype.card V :=
    Fintype.card_subtype_le (fun a : V => a ∈ S)
  have hsum : Fintype.card W + #(Finset.univ \ S) = Fintype.card V := by
    rw [hcomp, hSW]
    exact Nat.add_sub_of_le (hSW ▸ hWle)
  have hle : Fintype.card W + M.edgeFinset.card ≤ Fintype.card V :=
    hsum ▸ Nat.add_le_add_left hedge (Fintype.card W)
  have hepos : 0 < G.edgeFinset.card := by
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (minimum.trans (G.minDegree_le_degree a)))
    exact Finset.card_pos.mpr ⟨s(a, b), G.mem_edgeFinset.mpr hb⟩
  have smaller : Fintype.card W + M.edgeFinset.card < n := by
    have hlt : Fintype.card V < n := by
      have hsum' := Nat.add_lt_add_left hepos (Fintype.card V)
      rwa [Nat.add_zero, measure] at hsum'
    exact lt_of_le_of_lt hle hlt
  obtain ⟨k, w0, cyc, hk, hc, hl⟩ := ih _ smaller W M rfl hmin
  have hlen4 : 4 ≤ cyc.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
    have hmod := Nat.div_add_mod i 2
    rw [h, Nat.add_zero] at hmod
    exact hmod.symm
  have odd_mul (i : ℕ) (h : i % 2 = 1) : i = 2 * (i / 2) + 1 := by
    have hmod := Nat.div_add_mod i 2
    rw [h] at hmod
    exact hmod.symm
  have even_form (i : ℕ) (h : i % 2 = 0) : i + 1 = 1 + 2 * (i / 2) := by
    have hi := even_mul i h
    conv_lhs => rw [hi]
    exact Nat.add_comm _ _
  have odd_form (i : ℕ) (h : i % 2 = 1) : i + 1 = 2 * (i / 2 + 1) := by
    have hi := odd_mul i h
    conv_lhs => rw [hi]
    calc 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 := by omega
      _ = 2 * (i / 2) + 2 * 1 := by omega
      _ = 2 * (i / 2 + 1) := by rw [← Nat.mul_add]
  have even_succ (i : ℕ) (h : i % 2 = 0) : (i + 1) / 2 = i / 2 := by
    rw [even_form i h, Nat.add_mul_div_left 1 (i / 2) (by decide : 0 < 2)]
    simp
  have odd_succ (i : ℕ) (h : i % 2 = 1) : (i + 1) / 2 = i / 2 + 1 := by
    rw [odd_form i h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
      (heq : cyc.getVert i = cyc.getVert j) : i = j := by
    have hnodup := hc.nodup_dropLast_support
    have hlenp : cyc.support.dropLast.length = cyc.length := by
      rw [List.length_dropLast, cyc.length_support]
      omega
    have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
    have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have witEx (i : Fin cyc.length) :
      ∃ u, G.degree u = 3 ∧ G.Adj u (cyc.getVert i.1).1 ∧
        G.Adj u (cyc.getVert (i.1 + 1)).1 :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).2
  let witness (i : Fin cyc.length) : V := Classical.choose (witEx i)
  have wspec (i : Fin cyc.length) :
      G.degree (witness i) = 3 ∧ G.Adj (witness i) (cyc.getVert i.1).1 ∧
        G.Adj (witness i) (cyc.getVert (i.1 + 1)).1 :=
    Classical.choose_spec (witEx i)
  have endsNe (i : Fin cyc.length) : cyc.getVert i.1 ≠ cyc.getVert (i.1 + 1) :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).1
  have edgeIdx (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length)
      (he : s(cyc.getVert i, cyc.getVert (i + 1)) =
        s(cyc.getVert j, cyc.getVert (j + 1))) : i = j := by
    have hnodup : cyc.edges.Nodup := ((isCycle_def cyc).mp hc).1.edges_nodup
    have hi' : i < cyc.edges.length := by rwa [cyc.length_edges]
    have hj' : j < cyc.edges.length := by rwa [cyc.length_edges]
    have hie : cyc.edges[i] = cyc.edges[j] := by
      rw [cyc.getElem_edges hi', cyc.getElem_edges hj']
      exact he
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have edgeSame (i j : Fin cyc.length) (hu : witness i = witness j) : i = j := by
    have hpair : s(cyc.getVert i.1, cyc.getVert (i.1 + 1)) =
        s(cyc.getVert j.1, cyc.getVert (j.1 + 1)) :=
      samePair (witness j) (wspec j).1
        (cyc.getVert i.1) (cyc.getVert (i.1 + 1))
        (cyc.getVert j.1) (cyc.getVert (j.1 + 1))
        (by rw [← hu]; exact (wspec i).2.1)
        (by rw [← hu]; exact (wspec i).2.2)
        (wspec j).2.1 (wspec j).2.2 (endsNe i) (endsNe j)
    exact Fin.ext (edgeIdx i.1 j.1 i.2 j.2 hpair)
  let m := 2 * cyc.length
  have hmpos : 0 < m := by
    have : 1 ≤ cyc.length := by omega
    simp [m, Nat.two_mul]
    omega
  have div_lt (i : ℕ) (hi : i < m) : i / 2 < cyc.length := by
    have hi' : i < 2 * cyc.length := by simpa [m] using hi
    exact Nat.div_lt_of_lt_mul hi'
  let half (j : Fin m) : Fin cyc.length := ⟨j.1 / 2, div_lt j.1 j.2⟩
  let img : Fin m → V := fun j =>
    if j.1 % 2 = 0 then (cyc.getVert (half j).1).1 else witness (half j)
  have build {t : ℕ} (ht : 3 ≤ t) (f : Fin t → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < t) →
        G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
      (close : G.Adj (f ⟨t - 1, by omega⟩) (f ⟨0, by omega⟩))
      (inj : Function.Injective f) :
      ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = t := by
    let l := List.ofFn f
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
    have hlong : 3 ≤ l.length := by simp [l, ht]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = f ⟨t - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = f ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  have hadjImg (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hmod : (i + 1) % 2 = 1 := by
        rw [even_form i h]
        simpa using (Nat.add_mul_mod_self_left 1 2 (i / 2))
      have hne : (i + 1) % 2 ≠ 0 := by rw [hmod]; decide
      have hdiv : (i + 1) / 2 = i / 2 := even_succ i h
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ = (cyc.getVert (i / 2)).1 := by
        simp [img, half, if_pos h]
      have hright : img ⟨i + 1, hi⟩ =
          witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_neg hne, hdiv]
      rw [hleft, hright]
      exact ((wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.1).symm
    · have hmod : (i + 1) % 2 = 0 := by
        rw [odd_form i h, Nat.mul_mod_right]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := odd_succ i h
      have hlt : i / 2 + 1 < cyc.length := by
        rw [← hdiv]
        exact div_lt (i + 1) hi
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ =
          witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        have hne : i % 2 ≠ 0 := by rw [h]; decide
        simp [img, half, if_neg hne]
      have hright : img ⟨i + 1, hi⟩ = (cyc.getVert (i / 2 + 1)).1 := by
        simp [img, half, if_pos hmod, hdiv]
      rw [hleft, hright]
      simpa using (wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2
  have hlastOdd : (m - 1) % 2 = 1 := by
    have hm0 : m % 2 = 0 := by simp [m, Nat.mul_mod_right]
    have hpred : m = m - 1 + 1 := by omega
    have hmod : ((m - 1) % 2 + 1) % 2 = 0 := by
      have hsum' : ((m - 1) % 2 + 1 % 2) % 2 = (m - 1 + 1) % 2 := by
        rw [Nat.add_mod]
        simp
      rw [← hpred, hm0] at hsum'
      simpa using hsum'
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h
    · exfalso
      simp [h] at hmod
    · exact h
  have hhalfLast : (m - 1) / 2 = cyc.length - 1 := by
    have hpos : 1 ≤ cyc.length := by omega
    have hform : 2 * cyc.length - 1 = 2 * (cyc.length - 1) + 1 := by omega
    have hm1 : m - 1 = 2 * (cyc.length - 1) + 1 := by simpa [m] using hform
    rw [hm1, Nat.add_comm, Nat.add_mul_div_left 1 (cyc.length - 1) (by decide : 0 < 2)]
    simp
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hne : (m - 1) % 2 ≠ 0 := by rw [hlastOdd]; decide
    have hlast : img ⟨m - 1, by omega⟩ = witness ⟨cyc.length - 1, by omega⟩ := by
      have hhalf : half ⟨m - 1, by omega⟩ = ⟨cyc.length - 1, by omega⟩ := Fin.ext hhalfLast
      simp [img, if_neg hne, hhalf]
    have hhead : img ⟨0, by omega⟩ = (cyc.getVert 0).1 := by
      simp [img, half, if_pos (by decide : (0 : ℕ) % 2 = 0)]
    have hspec := (wspec ⟨cyc.length - 1, by omega⟩).2.2
    have hidx : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hidx, cyc.getVert_length] at hspec
    have hsrc : w0.1 = (cyc.getVert 0).1 := congrArg Subtype.val cyc.getVert_zero.symm
    rw [hlast, hhead]
    exact hsrc ▸ hspec
  have hinj : Function.Injective img := by
    intro a b heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
    · have hverts : cyc.getVert (half a).1 = cyc.getVert (half b).1 := by
        apply Subtype.ext
        have himga : img a = (cyc.getVert (half a).1).1 := by
          unfold img
          rw [if_pos ha]
        have himgb : img b = (cyc.getVert (half b).1).1 := by
          unfold img
          rw [if_pos hb]
        rw [← himga, ← himgb]
        exact heq
      have hi := injGet (i := (half a).1) (j := (half b).1) (half a).2 (half b).2 hverts
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := by simpa [half] using hi
      rw [even_mul a.1 ha, even_mul b.1 hb, hdiv]
    · have hhighA : 3 < G.degree (img a) := by
        have himg : img a = (cyc.getVert (half a).1).1 := by
          unfold img
          rw [if_pos ha]
        rw [himg]
        exact hhigh _ (cyc.getVert (half a).1).2
      have hlow : G.degree (img b) = 3 := by
        have hne : b.1 % 2 ≠ 0 := by rw [hb]; decide
        have himg : img b = witness (half b) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half b)).1
      rw [heq] at hhighA
      omega
    · have hlow : G.degree (img a) = 3 := by
        have hne : a.1 % 2 ≠ 0 := by rw [ha]; decide
        have himg : img a = witness (half a) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half a)).1
      have hhighB : 3 < G.degree (img b) := by
        have himg : img b = (cyc.getVert (half b).1).1 := by
          unfold img
          rw [if_pos hb]
        rw [himg]
        exact hhigh _ (cyc.getVert (half b).1).2
      rw [heq] at hlow
      omega
    · have hneA : a.1 % 2 ≠ 0 := by rw [ha]; decide
      have hneB : b.1 % 2 ≠ 0 := by rw [hb]; decide
      have hu : witness (half a) = witness (half b) := by
        have himga : img a = witness (half a) := by
          unfold img
          rw [if_neg hneA]
        have himgb : img b = witness (half b) := by
          unfold img
          rw [if_neg hneB]
        rw [← himga, ← himgb]
        exact heq
      have hidx : half a = half b := edgeSame (half a) (half b) hu
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hidx
      rw [odd_mul a.1 ha, odd_mul b.1 hb, hdiv]
  have hm3 : 3 ≤ m := by
    have hmul : cyc.length ≤ m := by
      rw [show m = cyc.length + cyc.length by simp [m, Nat.two_mul]]
      omega
    exact le_trans (by omega : 3 ≤ cyc.length) hmul
  obtain ⟨w, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
  refine ⟨k + 1, w, path, by omega, hp, ?_⟩
  rw [hpl, show m = 2 * cyc.length by simp [m], hl, Nat.pow_succ, Nat.mul_comm]

/-- A proper set in which every vertex has three neighbors in the set, each
joined by an outside vertex with no other neighbor in the set, carries a
smaller minimum-degree-three graph. A dyadic cycle there doubles. -/
theorem dyadic_of_private_core {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (privateCore : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
      ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
        a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
        (∃ u, u ∉ S ∧ (∀ z ∈ S, G.Adj u z → z = x ∨ z = a) ∧ G.Adj x u ∧ G.Adj a u) ∧
        (∃ v, v ∉ S ∧ (∀ z ∈ S, G.Adj v z → z = x ∨ z = b) ∧ G.Adj x v ∧ G.Adj b v) ∧
        (∃ w, w ∉ S ∧ (∀ z ∈ S, G.Adj w z → z = x ∨ z = c) ∧ G.Adj x w ∧ G.Adj c w)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨S, hsome, _, hcore⟩ := privateCore
  obtain ⟨x0, hx0⟩ := hsome
  let W := {x : V // x ∈ S}
  haveI : Nonempty W := ⟨⟨x0, hx0⟩⟩
  let rel : W → W → Prop := fun s t =>
    ∃ u, (u ∉ S ∧ ∀ z, z ∈ S → G.Adj u z → z = s.1 ∨ z = t.1) ∧
      G.Adj u s.1 ∧ G.Adj u t.1
  let M : SimpleGraph W := SimpleGraph.fromRel rel
  haveI : DecidableRel M.Adj := Classical.decRel M.Adj
  have Madj (s t : W) :
      M.Adj s t ↔ s ≠ t ∧ ∃ u, (u ∉ S ∧ ∀ z, z ∈ S → G.Adj u z → z = s.1 ∨ z = t.1) ∧
        G.Adj u s.1 ∧ G.Adj u t.1 := by
    rw [SimpleGraph.fromRel_adj]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact ⟨hne, h⟩
      · obtain ⟨u, hpack, hus, hut⟩ := h
        refine ⟨hne, u, ⟨hpack.1, ?_⟩, hut, hus⟩
        intro z hz hadj
        rcases hpack.2 z hz hadj with hzt | hzs
        · exact Or.inr hzt
        · exact Or.inl hzs
    · rintro ⟨hne, h⟩
      exact ⟨hne, Or.inl h⟩
  have samePair (u : V) (hu : u ∉ S) (x1 y1 x2 y2 : W)
      (hpriv : ∀ z, z ∈ S → G.Adj u z → z = x1.1 ∨ z = y1.1)
      (hx1 : G.Adj u x1.1) (hy1 : G.Adj u y1.1)
      (hx2 : G.Adj u x2.1) (hy2 : G.Adj u y2.1)
      (hne1 : x1 ≠ y1) (hne2 : x2 ≠ y2) : s(x1, y1) = s(x2, y2) := by
    have h1 : x2.1 = x1.1 ∨ x2.1 = y1.1 := hpriv x2.1 x2.2 hx2
    have h2 : y2.1 = x1.1 ∨ y2.1 = y1.1 := hpriv y2.1 y2.2 hy2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact (hne2 (Subtype.ext (h1.trans h2.symm))).elim
    · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1.symm, Subtype.ext h2.symm⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h2.symm, Subtype.ext h1.symm⟩)
    · exact (hne2 (Subtype.ext (h1.trans h2.symm))).elim
  have link (x : W) {y : V} (hy : y ∈ S) (hne : y ≠ x.1)
      (h : ∃ t, t ∉ S ∧ (∀ z ∈ S, G.Adj t z → z = x.1 ∨ z = y) ∧
        G.Adj x.1 t ∧ G.Adj y t) : M.Adj x ⟨y, hy⟩ := by
    obtain ⟨t, ht, hpriv, hxt, hyt⟩ := h
    exact (Madj x ⟨y, hy⟩).2
      ⟨fun heq => hne (congrArg Subtype.val heq).symm, t, ⟨ht, hpriv⟩, hxt.symm, hyt.symm⟩
  have degreeAt (x : W) : 3 ≤ M.degree x := by
    obtain ⟨a, b, c, hab, hac, hbc, hax, hbx, hcx, haS, hbS, hcS, hu, hv, hw⟩ :=
      hcore x.1 x.2
    let ax : W := ⟨a, haS⟩
    let bx : W := ⟨b, hbS⟩
    let cx : W := ⟨c, hcS⟩
    have habw : ax ≠ bx := fun h => hab (congrArg Subtype.val h)
    have hacw : ax ≠ cx := fun h => hac (congrArg Subtype.val h)
    have hbcw : bx ≠ cx := fun h => hbc (congrArg Subtype.val h)
    have hb_not : bx ∉ ({cx} : Finset W) := by
      intro h
      simp only [mem_singleton] at h
      exact hbcw h
    have ha_not : ax ∉ ({bx, cx} : Finset W) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact habw h
      · exact hacw h
    have hcard : #({ax, bx, cx} : Finset W) = 3 := by
      rw [card_insert_of_notMem ha_not, card_insert_of_notMem hb_not, card_singleton]
    have hsub : ({ax, bx, cx} : Finset W) ⊆ M.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (M.mem_neighborFinset x ax).mpr (link x haS hax hu)
      · exact (M.mem_neighborFinset x bx).mpr (link x hbS hbx hv)
      · exact (M.mem_neighborFinset x cx).mpr (link x hcS hcx hw)
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at hle
    exact hle
  have hmin : 3 ≤ M.minDegree := by
    apply M.le_minDegree_of_forall_le_degree
    intro x
    exact degreeAt x
  have lowOf (e : Sym2 W) (he : e ∈ M.edgeFinset) :
      ∃ u, u ∉ S ∧ ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
        G.Adj u x.1 ∧ G.Adj u y.1 ∧
        ∀ z, z ∈ S → G.Adj u z → z = x.1 ∨ z = y.1 := by
    refine Sym2.inductionOn
      (f := fun e => e ∈ M.edgeFinset →
        ∃ u, u ∉ S ∧ ∃ x y : W, e = s(x, y) ∧ x ≠ y ∧
          G.Adj u x.1 ∧ G.Adj u y.1 ∧
          ∀ z, z ∈ S → G.Adj u z → z = x.1 ∨ z = y.1) e ?_ he
    intro x y hexy
    rw [mem_edgeFinset] at hexy
    have hadj : M.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hexy
    obtain ⟨hne, u, hpack, hux, huy⟩ := (Madj x y).1 hadj
    exact ⟨u, hpack.1, x, y, rfl, hne, hux, huy, hpack.2⟩
  let pick (e : Sym2 W) : V :=
    if he : e ∈ M.edgeFinset then Classical.choose (lowOf e he) else x0
  have hedge : M.edgeFinset.card ≤ #(Finset.univ \ S) := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e he
      have he' : e ∈ M.edgeFinset := Finset.mem_coe.mp he
      have heq : pick e = Classical.choose (lowOf e he') := dif_pos he'
      have hspec := Classical.choose_spec (lowOf e he')
      rw [Finset.mem_coe, Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [heq]
      intro hmem
      exact hspec.1 hmem
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe] at he1 he2
      have hp : Classical.choose (lowOf e1 he1) = Classical.choose (lowOf e2 he2) := by
        unfold pick at heq
        rw [dif_pos he1, dif_pos he2] at heq
        exact heq
      have spec1 := Classical.choose_spec (lowOf e1 he1)
      have spec2 := Classical.choose_spec (lowOf e2 he2)
      rw [hp] at spec1
      obtain ⟨x1, y1, he1s, hne1, hx1, hy1, hpriv1⟩ := spec1.2
      obtain ⟨x2, y2, he2s, hne2, hx2, hy2, _hpriv2⟩ := spec2.2
      have hpair := samePair (Classical.choose (lowOf e2 he2)) spec2.1
        x1 y1 x2 y2 hpriv1 hx1 hy1 hx2 hy2 hne1 hne2
      rw [he1s, he2s]
      exact hpair
  have hSW : Fintype.card W = #S := by
    have hfilter : Finset.univ.filter (fun a : V => a ∈ S) = S := by
      ext a
      simp [mem_filter]
    rw [Fintype.card_subtype (fun a : V => a ∈ S), hfilter]
  have hcomp : #(Finset.univ \ S) = Fintype.card V - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hWle : Fintype.card W ≤ Fintype.card V :=
    Fintype.card_subtype_le (fun a : V => a ∈ S)
  have hsum : Fintype.card W + #(Finset.univ \ S) = Fintype.card V := by
    rw [hcomp, hSW]
    exact Nat.add_sub_of_le (hSW ▸ hWle)
  have hle : Fintype.card W + M.edgeFinset.card ≤ Fintype.card V :=
    hsum ▸ Nat.add_le_add_left hedge (Fintype.card W)
  have hepos : 0 < G.edgeFinset.card := by
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (minimum.trans (G.minDegree_le_degree a)))
    exact Finset.card_pos.mpr ⟨s(a, b), G.mem_edgeFinset.mpr hb⟩
  have smaller : Fintype.card W + M.edgeFinset.card < n := by
    have hlt : Fintype.card V < n := by
      have hsum' := Nat.add_lt_add_left hepos (Fintype.card V)
      rwa [Nat.add_zero, measure] at hsum'
    exact lt_of_le_of_lt hle hlt
  obtain ⟨k, w0, cyc, hk, hc, hl⟩ := ih _ smaller W M rfl hmin
  have hlen4 : 4 ≤ cyc.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
    have hmod := Nat.div_add_mod i 2
    rw [h, Nat.add_zero] at hmod
    exact hmod.symm
  have odd_mul (i : ℕ) (h : i % 2 = 1) : i = 2 * (i / 2) + 1 := by
    have hmod := Nat.div_add_mod i 2
    rw [h] at hmod
    exact hmod.symm
  have even_form (i : ℕ) (h : i % 2 = 0) : i + 1 = 1 + 2 * (i / 2) := by
    have hi := even_mul i h
    conv_lhs => rw [hi]
    exact Nat.add_comm _ _
  have odd_form (i : ℕ) (h : i % 2 = 1) : i + 1 = 2 * (i / 2 + 1) := by
    have hi := odd_mul i h
    conv_lhs => rw [hi]
    calc 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 := by omega
      _ = 2 * (i / 2) + 2 * 1 := by omega
      _ = 2 * (i / 2 + 1) := by rw [← Nat.mul_add]
  have even_succ (i : ℕ) (h : i % 2 = 0) : (i + 1) / 2 = i / 2 := by
    rw [even_form i h, Nat.add_mul_div_left 1 (i / 2) (by decide : 0 < 2)]
    simp
  have odd_succ (i : ℕ) (h : i % 2 = 1) : (i + 1) / 2 = i / 2 + 1 := by
    rw [odd_form i h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
      (heq : cyc.getVert i = cyc.getVert j) : i = j := by
    have hnodup := hc.nodup_dropLast_support
    have hlenp : cyc.support.dropLast.length = cyc.length := by
      rw [List.length_dropLast, cyc.length_support]
      omega
    have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
    have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have witEx (i : Fin cyc.length) :
      ∃ u, (u ∉ S ∧ ∀ z, z ∈ S → G.Adj u z →
          z = (cyc.getVert i.1).1 ∨ z = (cyc.getVert (i.1 + 1)).1) ∧
        G.Adj u (cyc.getVert i.1).1 ∧ G.Adj u (cyc.getVert (i.1 + 1)).1 :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).2
  let witness (i : Fin cyc.length) : V := Classical.choose (witEx i)
  have wspec (i : Fin cyc.length) := Classical.choose_spec (witEx i)
  have endsNe (i : Fin cyc.length) : cyc.getVert i.1 ≠ cyc.getVert (i.1 + 1) :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).1
  have edgeIdx (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length)
      (he : s(cyc.getVert i, cyc.getVert (i + 1)) =
        s(cyc.getVert j, cyc.getVert (j + 1))) : i = j := by
    have hnodup : cyc.edges.Nodup := ((isCycle_def cyc).mp hc).1.edges_nodup
    have hi' : i < cyc.edges.length := by rwa [cyc.length_edges]
    have hj' : j < cyc.edges.length := by rwa [cyc.length_edges]
    have hie : cyc.edges[i] = cyc.edges[j] := by
      rw [cyc.getElem_edges hi', cyc.getElem_edges hj']
      exact he
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have edgeSame (i j : Fin cyc.length) (hu : witness i = witness j) : i = j := by
    have hpriv : ∀ z, z ∈ S → G.Adj (witness j) z →
        z = (cyc.getVert i.1).1 ∨ z = (cyc.getVert (i.1 + 1)).1 := by
      rw [← hu]
      exact (wspec i).1.2
    have hpair : s(cyc.getVert i.1, cyc.getVert (i.1 + 1)) =
        s(cyc.getVert j.1, cyc.getVert (j.1 + 1)) :=
      samePair (witness j) (wspec j).1.1
        (cyc.getVert i.1) (cyc.getVert (i.1 + 1))
        (cyc.getVert j.1) (cyc.getVert (j.1 + 1))
        hpriv
        (by rw [← hu]; exact (wspec i).2.1)
        (by rw [← hu]; exact (wspec i).2.2)
        (wspec j).2.1 (wspec j).2.2 (endsNe i) (endsNe j)
    exact Fin.ext (edgeIdx i.1 j.1 i.2 j.2 hpair)
  let m := 2 * cyc.length
  have hmpos : 0 < m := by
    have : 1 ≤ cyc.length := by omega
    simp [m, Nat.two_mul]
    omega
  have div_lt (i : ℕ) (hi : i < m) : i / 2 < cyc.length := by
    have hi' : i < 2 * cyc.length := by simpa [m] using hi
    exact Nat.div_lt_of_lt_mul hi'
  let half (j : Fin m) : Fin cyc.length := ⟨j.1 / 2, div_lt j.1 j.2⟩
  let img : Fin m → V := fun j =>
    if j.1 % 2 = 0 then (cyc.getVert (half j).1).1 else witness (half j)
  have build {t : ℕ} (ht : 3 ≤ t) (f : Fin t → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < t) →
        G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
      (close : G.Adj (f ⟨t - 1, by omega⟩) (f ⟨0, by omega⟩))
      (inj : Function.Injective f) :
      ∃ (w : V) (p : G.Walk w w), p.IsCycle ∧ p.length = t := by
    let l := List.ofFn f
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
    have hlong : 3 ≤ l.length := by simp [l, ht]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = f ⟨t - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = f ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  have hadjImg (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hmod : (i + 1) % 2 = 1 := by
        rw [even_form i h]
        simpa using (Nat.add_mul_mod_self_left 1 2 (i / 2))
      have hne : (i + 1) % 2 ≠ 0 := by rw [hmod]; decide
      have hdiv : (i + 1) / 2 = i / 2 := even_succ i h
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ = (cyc.getVert (i / 2)).1 := by
        simp [img, half, if_pos h]
      have hright : img ⟨i + 1, hi⟩ =
          witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_neg hne, hdiv]
      rw [hleft, hright]
      exact ((wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.1).symm
    · have hmod : (i + 1) % 2 = 0 := by
        rw [odd_form i h, Nat.mul_mod_right]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := odd_succ i h
      have hlt : i / 2 + 1 < cyc.length := by
        rw [← hdiv]
        exact div_lt (i + 1) hi
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ =
          witness ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        have hne : i % 2 ≠ 0 := by rw [h]; decide
        simp [img, half, if_neg hne]
      have hright : img ⟨i + 1, hi⟩ = (cyc.getVert (i / 2 + 1)).1 := by
        simp [img, half, if_pos hmod, hdiv]
      rw [hleft, hright]
      simpa using (wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2
  have hlastOdd : (m - 1) % 2 = 1 := by
    have hm0 : m % 2 = 0 := by simp [m, Nat.mul_mod_right]
    have hpred : m = m - 1 + 1 := by omega
    have hmod : ((m - 1) % 2 + 1) % 2 = 0 := by
      have hsum' : ((m - 1) % 2 + 1 % 2) % 2 = (m - 1 + 1) % 2 := by
        rw [Nat.add_mod]
        simp
      rw [← hpred, hm0] at hsum'
      simpa using hsum'
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h
    · exfalso
      simp [h] at hmod
    · exact h
  have hhalfLast : (m - 1) / 2 = cyc.length - 1 := by
    have hpos : 1 ≤ cyc.length := by omega
    have hform : 2 * cyc.length - 1 = 2 * (cyc.length - 1) + 1 := by omega
    have hm1 : m - 1 = 2 * (cyc.length - 1) + 1 := by simpa [m] using hform
    rw [hm1, Nat.add_comm, Nat.add_mul_div_left 1 (cyc.length - 1) (by decide : 0 < 2)]
    simp
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hne : (m - 1) % 2 ≠ 0 := by rw [hlastOdd]; decide
    have hlast : img ⟨m - 1, by omega⟩ = witness ⟨cyc.length - 1, by omega⟩ := by
      have hhalf : half ⟨m - 1, by omega⟩ = ⟨cyc.length - 1, by omega⟩ := Fin.ext hhalfLast
      simp [img, if_neg hne, hhalf]
    have hhead : img ⟨0, by omega⟩ = (cyc.getVert 0).1 := by
      simp [img, half, if_pos (by decide : (0 : ℕ) % 2 = 0)]
    have hadj2 : G.Adj (witness ⟨cyc.length - 1, by omega⟩)
        (cyc.getVert (cyc.length - 1 + 1)).1 := (wspec ⟨cyc.length - 1, by omega⟩).2.2
    have hv : (cyc.getVert (cyc.length - 1 + 1)).1 = (cyc.getVert 0).1 := by
      have hidx : cyc.length - 1 + 1 = cyc.length := by omega
      rw [hidx, cyc.getVert_length, cyc.getVert_zero]
    rw [hlast, hhead]
    exact hv ▸ hadj2
  have hinj : Function.Injective img := by
    intro a b heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
    · have hverts : cyc.getVert (half a).1 = cyc.getVert (half b).1 := by
        apply Subtype.ext
        have himga : img a = (cyc.getVert (half a).1).1 := by
          unfold img
          rw [if_pos ha]
        have himgb : img b = (cyc.getVert (half b).1).1 := by
          unfold img
          rw [if_pos hb]
        rw [← himga, ← himgb]
        exact heq
      have hi := injGet (i := (half a).1) (j := (half b).1) (half a).2 (half b).2 hverts
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := by simpa [half] using hi
      rw [even_mul a.1 ha, even_mul b.1 hb, hdiv]
    · have hhighA : img a ∈ S := by
        have himg : img a = (cyc.getVert (half a).1).1 := by
          unfold img
          rw [if_pos ha]
        rw [himg]
        exact (cyc.getVert (half a).1).2
      have hlow : img b ∉ S := by
        have hne : b.1 % 2 ≠ 0 := by rw [hb]; decide
        have himg : img b = witness (half b) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half b)).1.1
      rw [heq] at hhighA
      exact (hlow hhighA).elim
    · have hlow : img a ∉ S := by
        have hne : a.1 % 2 ≠ 0 := by rw [ha]; decide
        have himg : img a = witness (half a) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half a)).1.1
      have hhighB : img b ∈ S := by
        have himg : img b = (cyc.getVert (half b).1).1 := by
          unfold img
          rw [if_pos hb]
        rw [himg]
        exact (cyc.getVert (half b).1).2
      rw [heq] at hlow
      exact (hlow hhighB).elim
    · have hneA : a.1 % 2 ≠ 0 := by rw [ha]; decide
      have hneB : b.1 % 2 ≠ 0 := by rw [hb]; decide
      have hu : witness (half a) = witness (half b) := by
        have himga : img a = witness (half a) := by
          unfold img
          rw [if_neg hneA]
        have himgb : img b = witness (half b) := by
          unfold img
          rw [if_neg hneB]
        rw [← himga, ← himgb]
        exact heq
      have hidx : half a = half b := edgeSame (half a) (half b) hu
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hidx
      rw [odd_mul a.1 ha, odd_mul b.1 hb, hdiv]
  have hm3 : 3 ≤ m := by
    have hmul : cyc.length ≤ m := by
      rw [show m = cyc.length + cyc.length by simp [m, Nat.two_mul]]
      omega
    exact le_trans (by omega : 3 ≤ cyc.length) hmul
  obtain ⟨w, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
  refine ⟨k + 1, w, path, by omega, hp, ?_⟩
  rw [hpl, show m = 2 * cyc.length by simp [m], hl, Nat.pow_succ, Nat.mul_comm]

/-- A proper set with three length-4 paths from each vertex to other vertices of the
set, on distinct internal vertices, carries a smaller minimum-degree-three graph.
A dyadic cycle there expands to length 2^(k+2). -/
theorem dyadic_of_path4_core {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (path4 : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
      ∃ p : V → Fin 3 → Fin 3 → V,
        (∀ x y, x ∈ S → y ∈ S → ∀ i j r s,
          p x i r = p y j s → x = y ∧ i = j ∧ r = s) ∧
        ∀ x ∈ S, ∃ a : Fin 3 → V,
          (∀ i j, i ≠ j → a i ≠ a j) ∧
          (∀ i, a i ≠ x ∧ a i ∈ S ∧ ∀ r : Fin 3, p x i r ∉ S) ∧
          (∀ i, G.Adj x (p x i 0) ∧ G.Adj (p x i 0) (p x i 1) ∧
            G.Adj (p x i 1) (p x i 2) ∧ G.Adj (p x i 2) (a i))) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨S, hsome, _, hp⟩ := path4
  obtain ⟨p, hinjP, hcore⟩ := hp
  obtain ⟨x0, hx0⟩ := hsome
  let W := {x : V // x ∈ S}
  haveI : Nonempty W := ⟨⟨x0, hx0⟩⟩
  let nbr (x : W) : Fin 3 → V := Classical.choose (hcore x.1 x.2)
  have nspec (x : W) := Classical.choose_spec (hcore x.1 x.2)
  have ndist (x : W) : ∀ i j : Fin 3, i ≠ j → nbr x i ≠ nbr x j := (nspec x).1
  have npack (x : W) := (nspec x).2.1
  have nadj (x : W) (i : Fin 3) := (nspec x).2.2 i
  have nbrMem (x : W) (i : Fin 3) : nbr x i ∈ S := (npack x i).2.1
  let rel : W → W → Prop := fun s t => ∃ j : Fin 3, nbr s j = t.1
  let M : SimpleGraph W := SimpleGraph.fromRel rel
  haveI : DecidableRel M.Adj := Classical.decRel M.Adj
  have Madj (s t : W) :
      M.Adj s t ↔ s ≠ t ∧ ((∃ j : Fin 3, nbr s j = t.1) ∨ ∃ j : Fin 3, nbr t j = s.1) := by
    rw [SimpleGraph.fromRel_adj]
  have link (x : W) (j : Fin 3) : M.Adj x ⟨nbr x j, nbrMem x j⟩ := by
    refine (Madj x _).2 ⟨?_, Or.inl ⟨j, rfl⟩⟩
    intro heq
    exact (npack x j).1 (congrArg Subtype.val heq).symm
  have degreeAt (x : W) : 3 ≤ M.degree x := by
    let a0 : W := ⟨nbr x 0, nbrMem x 0⟩
    let a1 : W := ⟨nbr x 1, nbrMem x 1⟩
    let a2 : W := ⟨nbr x 2, nbrMem x 2⟩
    have h01 : a0 ≠ a1 := fun h => ndist x 0 1 (by decide) (congrArg Subtype.val h)
    have h02 : a0 ≠ a2 := fun h => ndist x 0 2 (by decide) (congrArg Subtype.val h)
    have h12 : a1 ≠ a2 := fun h => ndist x 1 2 (by decide) (congrArg Subtype.val h)
    have h1not : a1 ∉ ({a2} : Finset W) := by
      intro h
      simp only [mem_singleton] at h
      exact h12 h
    have h0not : a0 ∉ ({a1, a2} : Finset W) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact h01 h
      · exact h02 h
    have hcard : #({a0, a1, a2} : Finset W) = 3 := by
      rw [card_insert_of_notMem h0not, card_insert_of_notMem h1not, card_singleton]
    have hsub : ({a0, a1, a2} : Finset W) ⊆ M.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (M.mem_neighborFinset x a0).mpr (link x 0)
      · exact (M.mem_neighborFinset x a1).mpr (link x 1)
      · exact (M.mem_neighborFinset x a2).mpr (link x 2)
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at hle
    exact hle
  have hmin : 3 ≤ M.minDegree := by
    apply M.le_minDegree_of_forall_le_degree
    intro x
    exact degreeAt x
  have pOut (x : W) (j : Fin 3) (r : Fin 3) : p x.1 j r ∉ S := (npack x j).2.2 r
  have edgeKey (e : Sym2 W) (he : e ∈ M.edgeFinset) :
      ∃ q : W × Fin 3, ∃ y : W, e = s(q.1, y) ∧ nbr q.1 q.2 = y.1 ∧ q.1 ≠ y := by
    refine Sym2.inductionOn
      (f := fun e => e ∈ M.edgeFinset →
        ∃ q : W × Fin 3, ∃ y : W, e = s(q.1, y) ∧ nbr q.1 q.2 = y.1 ∧ q.1 ≠ y) e ?_ he
    intro x y hexy
    rw [mem_edgeFinset] at hexy
    have hadj : M.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hexy
    obtain ⟨_, hrel⟩ := (Madj x y).1 hadj
    rcases hrel with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨(x, j), y, rfl, hj, (Madj x y).1 hadj |>.1⟩
    · refine ⟨(y, j), x, ?_, hj, ?_⟩
      · exact Sym2.eq_swap
      · exact ((Madj x y).1 hadj).1.symm
  let pick (e : Sym2 W) : W × Fin 3 :=
    if he : e ∈ M.edgeFinset then Classical.choose (edgeKey e he) else (⟨x0, hx0⟩, 0)
  have starts : Function.Injective (fun q : W × Fin 3 => p q.1.1 q.2 0) := by
    intro q1 q2 h
    have hxy := hinjP q1.1.1 q2.1.1 q1.1.2 q2.1.2 q1.2 q2.2 (0 : Fin 3) (0 : Fin 3) h
    exact Prod.ext (Subtype.ext hxy.1) hxy.2.1
  have startOut (q : W × Fin 3) : p q.1.1 q.2 0 ∉ S := (npack q.1 q.2).2.2 0
  have hstart : #(Finset.univ : Finset (W × Fin 3)) ≤ #(Finset.univ \ S) := by
    refine Finset.card_le_card_of_injOn (fun q : W × Fin 3 => p q.1.1 q.2 0) ?_ ?_
    · intro q _
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, startOut q⟩
    · intro q1 _ q2 _ h
      exact starts h
  have hedgeEdges : M.edgeFinset.card ≤ #(Finset.univ : Finset (W × Fin 3)) := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e _
      rw [Finset.mem_coe]
      exact Finset.mem_univ _
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe] at he1 he2
      have hq : Classical.choose (edgeKey e1 he1) = Classical.choose (edgeKey e2 he2) := by
        unfold pick at heq
        rw [dif_pos he1, dif_pos he2] at heq
        exact heq
      have spec1 := Classical.choose_spec (edgeKey e1 he1)
      have spec2 := Classical.choose_spec (edgeKey e2 he2)
      rw [hq] at spec1
      obtain ⟨y1, heq1, hn1, _⟩ := spec1
      obtain ⟨y2, heq2, hn2, _⟩ := spec2
      have hy : y1 = y2 := Subtype.ext (hn1.symm.trans hn2)
      refine heq1.trans (Eq.trans ?_ heq2.symm)
      rw [hy]
  have hedge : M.edgeFinset.card ≤ #(Finset.univ \ S) := le_trans hedgeEdges hstart
  have hSW : Fintype.card W = #S := by
    have hfilter : Finset.univ.filter (fun a : V => a ∈ S) = S := by
      ext a
      simp [mem_filter]
    rw [Fintype.card_subtype (fun a : V => a ∈ S), hfilter]
  have hcomp : #(Finset.univ \ S) = Fintype.card V - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hWle : Fintype.card W ≤ Fintype.card V :=
    Fintype.card_subtype_le (fun a : V => a ∈ S)
  have hsum : Fintype.card W + #(Finset.univ \ S) = Fintype.card V := by
    rw [hcomp, hSW]
    exact Nat.add_sub_of_le (hSW ▸ hWle)
  have hle : Fintype.card W + M.edgeFinset.card ≤ Fintype.card V :=
    hsum ▸ Nat.add_le_add_left hedge (Fintype.card W)
  have hepos : 0 < G.edgeFinset.card := by
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (minimum.trans (G.minDegree_le_degree a)))
    exact Finset.card_pos.mpr ⟨s(a, b), G.mem_edgeFinset.mpr hb⟩
  have smaller : Fintype.card W + M.edgeFinset.card < n := by
    have hlt : Fintype.card V < n := by
      have hsum' := Nat.add_lt_add_left hepos (Fintype.card V)
      rwa [Nat.add_zero, measure] at hsum'
    exact lt_of_le_of_lt hle hlt
  obtain ⟨k, _w0, cyc, hk, hc, hl⟩ := ih _ smaller W M rfl hmin
  have hlen4 : 4 ≤ cyc.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  have h1n : 1 < cyc.length := by omega
  haveI : NeZero cyc.length := ⟨by omega⟩
  have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
      (heq : cyc.getVert i = cyc.getVert j) : i = j := by
    have hnodup := hc.nodup_dropLast_support
    have hlenp : cyc.support.dropLast.length = cyc.length := by
      rw [List.length_dropLast, cyc.length_support]
      omega
    have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
    have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have endsNe (i : Fin cyc.length) : cyc.getVert i.1 ≠ cyc.getVert (i.1 + 1) :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).1
  have edgeIdx (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length)
      (he : s(cyc.getVert i, cyc.getVert (i + 1)) =
        s(cyc.getVert j, cyc.getVert (j + 1))) : i = j := by
    have hnodup : cyc.edges.Nodup := ((isCycle_def cyc).mp hc).1.edges_nodup
    have hi' : i < cyc.edges.length := by rwa [cyc.length_edges]
    have hj' : j < cyc.edges.length := by rwa [cyc.length_edges]
    have hie : cyc.edges[i] = cyc.edges[j] := by
      rw [cyc.getElem_edges hi', cyc.getElem_edges hj']
      exact he
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have dirPack (i : Fin cyc.length) :
      ∃ q : W × Fin 3,
        (q.1 = cyc.getVert i.1 ∧ nbr q.1 q.2 = (cyc.getVert (i.1 + 1)).1) ∨
          (q.1 = cyc.getVert (i.1 + 1) ∧ nbr q.1 q.2 = (cyc.getVert i.1).1) := by
    obtain ⟨_, hrel⟩ := (Madj _ _).1 (cyc.adj_getVert_succ i.2)
    rcases hrel with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨(cyc.getVert i.1, j), Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨(cyc.getVert (i.1 + 1), j), Or.inr ⟨rfl, hj⟩⟩
  let pack (i : Fin cyc.length) : W × Fin 3 := Classical.choose (dirPack i)
  have pspec (i : Fin cyc.length) := Classical.choose_spec (dirPack i)
  have fwdSpec (i : Fin cyc.length) (h : (pack i).1 = cyc.getVert i.1) :
      nbr (pack i).1 (pack i).2 = (cyc.getVert (i.1 + 1)).1 := by
    rcases pspec i with h1 | h1
    · exact h1.2
    · exact (endsNe i (h.symm.trans h1.1)).elim
  have bwdSpec (i : Fin cyc.length) (h : (pack i).1 ≠ cyc.getVert i.1) :
      (pack i).1 = cyc.getVert (i.1 + 1) ∧
        nbr (pack i).1 (pack i).2 = (cyc.getVert i.1).1 := by
    rcases pspec i with h1 | h1
    · exact (h h1.1).elim
    · exact h1
  have edgeOf (i : Fin cyc.length) :
      s(cyc.getVert i.1, cyc.getVert (i.1 + 1)) =
        s((pack i).1, ⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · have hy : (⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩ : W) =
          cyc.getVert (i.1 + 1) := Subtype.ext (fwdSpec i h)
      rw [← h, ← hy]
    · have hb := bwdSpec i h
      have hx : (⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩ : W) =
          cyc.getVert i.1 := Subtype.ext hb.2
      rw [← hx, ← hb.1]
      exact Sym2.eq_swap
  have packSame (i j : Fin cyc.length) (h : pack i = pack j) : i = j := by
    have he := edgeOf i
    rw [h] at he
    exact Fin.ext (edgeIdx i.1 j.1 i.2 j.2 (he.trans (edgeOf j).symm))
  let slotRev (r : Fin 3) : Fin 3 := ⟨2 - r.1, by have := r.2; omega⟩
  have rev0 : slotRev 0 = 2 := by
    apply Fin.ext
    change 2 - (0 : Fin 3).1 = (2 : Fin 3).1
    decide
  have rev1 : slotRev 1 = 1 := by
    apply Fin.ext
    change 2 - (1 : Fin 3).1 = (1 : Fin 3).1
    decide
  have rev2 : slotRev 2 = 0 := by
    apply Fin.ext
    change 2 - (2 : Fin 3).1 = (0 : Fin 3).1
    decide
  have revInj (r1 r2 : Fin 3) (h : slotRev r1 = slotRev r2) : r1 = r2 := by
    apply Fin.ext
    have hv : 2 - r1.1 = 2 - r2.1 := by
      have := congrArg Fin.val h
      simpa [slotRev] using this
    have hr1 := r1.2
    have hr2 := r2.2
    omega
  let along (i : Fin cyc.length) (r : Fin 3) : V :=
    if (pack i).1 = cyc.getVert i.1 then p (pack i).1.1 (pack i).2 r
    else p (pack i).1.1 (pack i).2 (slotRev r)
  have alongOut (i : Fin cyc.length) (r : Fin 3) : along i r ∉ S := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h]
      exact pOut (pack i).1 (pack i).2 r
    · unfold along; rw [if_neg h]
      exact pOut (pack i).1 (pack i).2 (slotRev r)
  have headAdj (i : Fin cyc.length) : G.Adj (cyc.getVert i.1).1 (along i 0) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h, ← h]
      exact (nadj (pack i).1 (pack i).2).1
    · unfold along; rw [if_neg h, rev0]
      have hn : nbr (pack i).1 (pack i).2 = (cyc.getVert i.1).1 := (bwdSpec i h).2
      unfold nbr at hn
      exact (hn ▸ (nadj (pack i).1 (pack i).2).2.2.2).symm
  have mid01 (i : Fin cyc.length) : G.Adj (along i 0) (along i 1) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h, if_pos h]
      exact (nadj (pack i).1 (pack i).2).2.1
    · unfold along; rw [if_neg h, rev0, if_neg h, rev1]
      exact (nadj (pack i).1 (pack i).2).2.2.1.symm
  have mid12 (i : Fin cyc.length) : G.Adj (along i 1) (along i 2) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h, if_pos h]
      exact (nadj (pack i).1 (pack i).2).2.2.1
    · unfold along; rw [if_neg h, rev1, if_neg h, rev2]
      exact (nadj (pack i).1 (pack i).2).2.1.symm
  have tailAdj (i : Fin cyc.length) :
      G.Adj (along i 2) (cyc.getVert (i.1 + 1)).1 := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h]
      exact fwdSpec i h ▸ (nadj (pack i).1 (pack i).2).2.2.2
    · unfold along; rw [if_neg h, rev2, ← (bwdSpec i h).1]
      exact (nadj (pack i).1 (pack i).2).1.symm
  let m := 4 * cyc.length
  have hm : 3 ≤ m := by
    simp [m]
    omega
  have b_of (j : ℕ) (hj : j < m) : j / 4 < cyc.length :=
    Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin cyc.length := ⟨j.1 / 4, b_of j.1 j.2⟩
  let slot (j : Fin m) : Fin 4 := ⟨j.1 % 4, Nat.mod_lt j.1 (by decide : 0 < 4)⟩
  let raw (j : Fin m) : Fin 3 := ⟨j.1 % 4 - 1, by
    have := Nat.mod_lt j.1 (by decide : 0 < 4)
    omega⟩
  let stepImg (i : Fin cyc.length) (s : Fin 4) : V :=
    if s.1 = 0 then (cyc.getVert i.1).1
    else if s.1 = 1 then along i 0
    else if s.1 = 2 then along i 1
    else along i 2
  have step0 (i : Fin cyc.length) : stepImg i 0 = (cyc.getVert i.1).1 := by
    unfold stepImg
    rw [if_pos (show (0 : Fin 4).1 = 0 by rfl)]
  have step1 (i : Fin cyc.length) : stepImg i 1 = along i 0 := by
    unfold stepImg
    rw [if_neg (show (1 : Fin 4).1 ≠ 0 by decide)]
    rw [if_pos (show (1 : Fin 4).1 = 1 by rfl)]
  have step2 (i : Fin cyc.length) : stepImg i 2 = along i 1 := by
    unfold stepImg
    rw [if_neg (show (2 : Fin 4).1 ≠ 0 by decide)]
    rw [if_neg (show (2 : Fin 4).1 ≠ 1 by decide)]
    rw [if_pos (show (2 : Fin 4).1 = 2 by rfl)]
  have step3 (i : Fin cyc.length) : stepImg i 3 = along i 2 := by
    unfold stepImg
    rw [if_neg (show (3 : Fin 4).1 ≠ 0 by decide)]
    rw [if_neg (show (3 : Fin 4).1 ≠ 1 by decide)]
    rw [if_neg (show (3 : Fin 4).1 ≠ 2 by decide)]
  let img : Fin m → V := fun j => stepImg (block j) (slot j)
  have imgCore (j : Fin m) (h : (slot j).1 = 0) :
      img j = (cyc.getVert (block j).1).1 := by
    have hs : slot j = 0 := by
      apply Fin.ext
      rw [h]
      rfl
    rw [show img j = stepImg (block j) (slot j) from rfl, hs, step0]
  have imgAlong (j : Fin m) (h : (slot j).1 ≠ 0) :
      img j = along (block j) (raw j) := by
    have hv : (slot j).1 = 1 ∨ (slot j).1 = 2 ∨ (slot j).1 = 3 := by
      have hlt := (slot j).2
      omega
    rcases hv with h1 | h2 | h3
    · have hs : slot j = 1 := by
        apply Fin.ext
        rw [h1]
        rfl
      have hr : raw j = 0 := by
        apply Fin.ext
        change j.1 % 4 - 1 = (0 : Fin 3).1
        rw [show j.1 % 4 = (slot j).1 from rfl, h1]
        decide
      rw [show img j = stepImg (block j) (slot j) from rfl, hs, step1, hr]
    · have hs : slot j = 2 := by
        apply Fin.ext
        rw [h2]
        rfl
      have hr : raw j = 1 := by
        apply Fin.ext
        change j.1 % 4 - 1 = (1 : Fin 3).1
        rw [show j.1 % 4 = (slot j).1 from rfl, h2]
        decide
      rw [show img j = stepImg (block j) (slot j) from rfl, hs, step2, hr]
    · have hs : slot j = 3 := by
        apply Fin.ext
        rw [h3]
        rfl
      have hr : raw j = 2 := by
        apply Fin.ext
        change j.1 % 4 - 1 = (2 : Fin 3).1
        rw [show j.1 % 4 = (slot j).1 from rfl, h3]
        decide
      rw [show img j = stepImg (block j) (slot j) from rfl, hs, step3, hr]
  have idx_form (i : ℕ) : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  have mod_step (i r : ℕ) (hr : i % 4 = r) (hr3 : r < 3) :
      (i + 1) % 4 = r + 1 ∧ (i + 1) / 4 = i / 4 := by
    have hform : i + 1 = 4 * (i / 4) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 4)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 4) (by decide : 0 < 4),
        Nat.div_eq_of_lt (by omega : r + 1 < 4), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 4 = 3) :
      (i + 1) % 4 = 0 ∧ (i + 1) / 4 = i / 4 + 1 := by
    have hform : i + 1 = 4 * (i / 4 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  have fin4 (r : ℕ) (hr : r < 4) : ((⟨r, hr⟩ : Fin 4).1) = r := rfl
  have one_val : ((1 : Fin cyc.length).1) = 1 := Nat.mod_eq_of_lt h1n
  have hadj (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hi0 : i < m := Nat.lt_of_succ_lt hi
    have hslot : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
      have := Nat.mod_lt i (by decide : 0 < 4)
      omega
    rcases hslot with h0 | h1 | h2 | h3
    · have hnext := (mod_step i 0 h0 (by decide)).1
      have hdiv := (mod_step i 0 h0 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 0 := by
        apply Fin.ext
        simp [slot, h0, Fin.val_zero]
      have hsR : slot ⟨i + 1, hi⟩ = 1 := by
        apply Fin.ext
        simp [slot, hnext, fin4 1 (by decide : 1 < 4)]
      unfold img
      rw [hsL, hsR, hb, step0, step1]
      exact headAdj (block ⟨i, hi0⟩)
    · have hnext := (mod_step i 1 h1 (by decide)).1
      have hdiv := (mod_step i 1 h1 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 1 := by
        apply Fin.ext
        simp [slot, h1, fin4 1 (by decide : 1 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 2 := by
        apply Fin.ext
        simp [slot, hnext, fin4 2 (by decide : 2 < 4)]
      unfold img
      rw [hsL, hsR, hb, step1, step2]
      exact mid01 (block ⟨i, hi0⟩)
    · have hnext := (mod_step i 2 h2 (by decide)).1
      have hdiv := (mod_step i 2 h2 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 2 := by
        apply Fin.ext
        simp [slot, h2, fin4 2 (by decide : 2 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 3 := by
        apply Fin.ext
        simp [slot, hnext, fin4 3 (by decide : 3 < 4)]
      unfold img
      rw [hsL, hsR, hb, step2, step3]
      exact mid12 (block ⟨i, hi0⟩)
    · have hnext := (mod_carry i h3).1
      have hdiv := (mod_carry i h3).2
      have hq : i / 4 + 1 < cyc.length := by
        have hlt : (i + 1) / 4 < cyc.length := b_of (i + 1) hi
        rw [hdiv] at hlt
        exact hlt
      have hblock : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add, one_val]
        simp [block, hdiv, Nat.mod_eq_of_lt hq]
      have hsL : slot ⟨i, hi0⟩ = 3 := by
        apply Fin.ext
        simp [slot, h3, fin4 3 (by decide : 3 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 0 := by
        apply Fin.ext
        simp [slot, hnext, Fin.val_zero]
      unfold img
      rw [hsL, hsR, hblock, step3, step0]
      have htail := tailAdj (block ⟨i, hi0⟩)
      have hval : (block ⟨i, hi0⟩ + 1).1 = (block ⟨i, hi0⟩).1 + 1 := by
        rw [Fin.val_add, one_val, Nat.mod_eq_of_lt hq]
      rw [← hval] at htail
      exact htail
  have hlastMod : (m - 1) % 4 = 3 := by
    have hform : m - 1 = 4 * (cyc.length - 1) + 3 := by
      simp [m]
      omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 3 < 4)]
  have hlastDiv : (m - 1) / 4 = cyc.length - 1 := by
    have hform : m - 1 = 4 * (cyc.length - 1) + 3 := by
      simp [m]
      omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 3 (cyc.length - 1) (by decide : 0 < 4),
      Nat.div_eq_of_lt (by decide : 3 < 4), Nat.zero_add]
  have hlastEdge : G.Adj (along ⟨cyc.length - 1, by omega⟩ 2) _w0.1 := by
    have hadjLast := tailAdj ⟨cyc.length - 1, by omega⟩
    have hidx : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hidx, cyc.getVert_length] at hadjLast
    exact hadjLast
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hsL : slot ⟨m - 1, by omega⟩ = 3 := by
      apply Fin.ext
      simp [slot, hlastMod, fin4 3 (by decide : 3 < 4)]
    have hbL : block ⟨m - 1, by omega⟩ = ⟨cyc.length - 1, by omega⟩ := by
      apply Fin.ext
      simp [block, hlastDiv]
    have hsR : slot ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [slot, Fin.val_zero]
    have hbR : block ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [block, Fin.val_zero]
    unfold img
    rw [hsL, hbL, hsR, hbR, step3, step0]
    have hsrc : (cyc.getVert 0).1 = _w0.1 := congrArg Subtype.val cyc.getVert_zero
    exact hsrc.symm ▸ hlastEdge
  have hinjImg : Function.Injective img := by
    intro a b heq
    by_cases ha : (slot a).1 = 0 <;> by_cases hb : (slot b).1 = 0
    · have hverts : cyc.getVert (block a).1 = cyc.getVert (block b).1 := by
        apply Subtype.ext
        rw [← imgCore a ha, ← imgCore b hb]
        exact heq
      have hi := injGet (i := (block a).1) (j := (block b).1) (block a).2 (block b).2 hverts
      have hblock : block a = block b := Fin.ext hi
      have hslotEq : slot a = slot b := by
        apply Fin.ext
        rw [ha, hb]
      apply Fin.ext
      have hv1 : a.1 / 4 = b.1 / 4 := by simpa [block] using congrArg Fin.val hblock
      have hv2 : a.1 % 4 = b.1 % 4 := by simpa [slot] using congrArg Fin.val hslotEq
      have recon (t : ℕ) : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
      rw [recon a.1, recon b.1, hv1, hv2]
    · have hS : img b ∈ S := by
        rw [← heq]
        rw [imgCore a ha]
        exact (cyc.getVert (block a).1).2
      have hlow : img b ∉ S := by
        rw [imgAlong b hb]
        exact alongOut (block b) (raw b)
      exact (hlow hS).elim
    · have hS : img a ∈ S := by
        rw [heq]
        rw [imgCore b hb]
        exact (cyc.getVert (block b).1).2
      have hlow : img a ∉ S := by
        rw [imgAlong a ha]
        exact alongOut (block a) (raw a)
      exact (hlow hS).elim
    · have hpeq : along (block a) (raw a) = along (block b) (raw b) := by
        rw [← imgAlong a ha, ← imgAlong b hb]
        exact heq
      have fromKeys {i j : Fin cyc.length} {s t : Fin 3}
          (h : p (pack i).1.1 (pack i).2 s = p (pack j).1.1 (pack j).2 t) :
          pack i = pack j ∧ s = t := by
        have hkeys := hinjP (pack i).1.1 (pack j).1.1 (pack i).1.2 (pack j).1.2
          (pack i).2 (pack j).2 s t h
        exact ⟨Prod.ext (Subtype.ext hkeys.1) hkeys.2.1, hkeys.2.2⟩
      have slotsOfRaw (h : raw a = raw b) : slot a = slot b := by
        apply Fin.ext
        simp only [slot]
        have hsub : a.1 % 4 - 1 = b.1 % 4 - 1 := by
          have hv := congrArg Fin.val h
          simpa [raw] using hv
        have ha1 : 1 ≤ a.1 % 4 := by
          have hne : a.1 % 4 ≠ 0 := by
            have : (slot a).1 = a.1 % 4 := rfl
            exact this ▸ ha
          exact (Nat.one_le_iff_ne_zero).mpr hne
        have hb1 : 1 ≤ b.1 % 4 := by
          have hne : b.1 % 4 ≠ 0 := by
            have : (slot b).1 = b.1 % 4 := rfl
            exact this ▸ hb
          exact (Nat.one_le_iff_ne_zero).mpr hne
        rw [← Nat.sub_add_cancel ha1, ← Nat.sub_add_cancel hb1, hsub]
      have finish (hblock : block a = block b) (hslotEq : slot a = slot b) : a = b := by
        apply Fin.ext
        have hv1 : a.1 / 4 = b.1 / 4 := by simpa [block] using congrArg Fin.val hblock
        have hv2 : a.1 % 4 = b.1 % 4 := by simpa [slot] using congrArg Fin.val hslotEq
        have recon (t : ℕ) : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
        rw [recon a.1, recon b.1, hv1, hv2]
      by_cases hfa : (pack (block a)).1 = cyc.getVert (block a).1 <;>
        by_cases hfb : (pack (block b)).1 = cyc.getVert (block b).1
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (raw a) := by
          unfold along; rw [if_pos hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (raw b) := by
          unfold along; rw [if_pos hfb]
        have ⟨hpack, hst⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        exact finish (packSame (block a) (block b) hpack) (slotsOfRaw hst)
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (raw a) := by
          unfold along; rw [if_pos hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (slotRev (raw b)) := by
          unfold along; rw [if_neg hfb]
        have ⟨hpack, _⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hidx := packSame (block a) (block b) hpack
        rw [hpack, hidx] at hfa
        exact (hfb hfa).elim
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (slotRev (raw a)) := by
          unfold along; rw [if_neg hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (raw b) := by
          unfold along; rw [if_pos hfb]
        have ⟨hpack, _⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hidx := packSame (block a) (block b) hpack
        rw [hpack, hidx] at hfa
        exact (hfa hfb).elim
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (slotRev (raw a)) := by
          unfold along; rw [if_neg hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (slotRev (raw b)) := by
          unfold along; rw [if_neg hfb]
        have ⟨hpack, hst⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hraw : raw a = raw b := revInj (raw a) (raw b) hst
        exact finish (packSame (block a) (block b) hpack) (slotsOfRaw hraw)
  let l := List.ofFn img
  have hne : l ≠ [] := by
    intro hempty
    have := List.ofFn_eq_nil_iff.mp hempty
    omega
  have nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hinjImg
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa using hadj i hi
  have hlong : 3 ≤ l.length := by simp [l, hm]
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = img ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using hcloseImg
  obtain ⟨path, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
  refine ⟨k + 2, l.head hne, path, by omega, hp, ?_⟩
  rw [hpl, List.length_ofFn]
  simp only [m]
  rw [hl]
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h4, ← Nat.pow_add, Nat.add_comm]

/-- A proper set with three length-8 paths from each vertex to other vertices of the
set, on distinct internal vertices, carries a smaller minimum-degree-three graph.
A dyadic cycle there expands to length 2^(k+3). -/
theorem dyadic_of_path8_core {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (minimum : 3 ≤ G.minDegree)
    (path8 : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
      ∃ p : V → Fin 3 → Fin 7 → V,
        (∀ x y, x ∈ S → y ∈ S → ∀ i j r s,
          p x i r = p y j s → x = y ∧ i = j ∧ r = s) ∧
        ∀ x ∈ S, ∃ a : Fin 3 → V,
          (∀ i j, i ≠ j → a i ≠ a j) ∧
          (∀ i, a i ≠ x ∧ a i ∈ S ∧ ∀ r : Fin 7, p x i r ∉ S) ∧
          (∀ i, G.Adj x (p x i 0) ∧
            (∀ r : Fin 6, G.Adj (p x i r.castSucc) (p x i r.succ)) ∧
            G.Adj (p x i 6) (a i))) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨S, hsome, _, hp⟩ := path8
  obtain ⟨p, hinjP, hcore⟩ := hp
  obtain ⟨x0, hx0⟩ := hsome
  let W := {x : V // x ∈ S}
  haveI : Nonempty W := ⟨⟨x0, hx0⟩⟩
  let nbr (x : W) : Fin 3 → V := Classical.choose (hcore x.1 x.2)
  have nspec (x : W) := Classical.choose_spec (hcore x.1 x.2)
  have ndist (x : W) : ∀ i j : Fin 3, i ≠ j → nbr x i ≠ nbr x j := (nspec x).1
  have npack (x : W) := (nspec x).2.1
  have nadj (x : W) (i : Fin 3) := (nspec x).2.2 i
  have nbrMem (x : W) (i : Fin 3) : nbr x i ∈ S := (npack x i).2.1
  let rel : W → W → Prop := fun s t => ∃ j : Fin 3, nbr s j = t.1
  let M : SimpleGraph W := SimpleGraph.fromRel rel
  haveI : DecidableRel M.Adj := Classical.decRel M.Adj
  have Madj (s t : W) :
      M.Adj s t ↔ s ≠ t ∧ ((∃ j : Fin 3, nbr s j = t.1) ∨ ∃ j : Fin 3, nbr t j = s.1) := by
    rw [SimpleGraph.fromRel_adj]
  have link (x : W) (j : Fin 3) : M.Adj x ⟨nbr x j, nbrMem x j⟩ := by
    refine (Madj x _).2 ⟨?_, Or.inl ⟨j, rfl⟩⟩
    intro heq
    exact (npack x j).1 (congrArg Subtype.val heq).symm
  have degreeAt (x : W) : 3 ≤ M.degree x := by
    let a0 : W := ⟨nbr x 0, nbrMem x 0⟩
    let a1 : W := ⟨nbr x 1, nbrMem x 1⟩
    let a2 : W := ⟨nbr x 2, nbrMem x 2⟩
    have h01 : a0 ≠ a1 := fun h => ndist x 0 1 (by decide) (congrArg Subtype.val h)
    have h02 : a0 ≠ a2 := fun h => ndist x 0 2 (by decide) (congrArg Subtype.val h)
    have h12 : a1 ≠ a2 := fun h => ndist x 1 2 (by decide) (congrArg Subtype.val h)
    have h1not : a1 ∉ ({a2} : Finset W) := by
      intro h
      simp only [mem_singleton] at h
      exact h12 h
    have h0not : a0 ∉ ({a1, a2} : Finset W) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact h01 h
      · exact h02 h
    have hcard : #({a0, a1, a2} : Finset W) = 3 := by
      rw [card_insert_of_notMem h0not, card_insert_of_notMem h1not, card_singleton]
    have hsub : ({a0, a1, a2} : Finset W) ⊆ M.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact (M.mem_neighborFinset x a0).mpr (link x 0)
      · exact (M.mem_neighborFinset x a1).mpr (link x 1)
      · exact (M.mem_neighborFinset x a2).mpr (link x 2)
    have hle := Finset.card_le_card hsub
    rw [hcard, card_neighborFinset_eq_degree] at hle
    exact hle
  have hmin : 3 ≤ M.minDegree := by
    apply M.le_minDegree_of_forall_le_degree
    intro x
    exact degreeAt x
  have pOut (x : W) (j : Fin 3) (r : Fin 7) : p x.1 j r ∉ S := (npack x j).2.2 r
  have edgeKey (e : Sym2 W) (he : e ∈ M.edgeFinset) :
      ∃ q : W × Fin 3, ∃ y : W, e = s(q.1, y) ∧ nbr q.1 q.2 = y.1 ∧ q.1 ≠ y := by
    refine Sym2.inductionOn
      (f := fun e => e ∈ M.edgeFinset →
        ∃ q : W × Fin 3, ∃ y : W, e = s(q.1, y) ∧ nbr q.1 q.2 = y.1 ∧ q.1 ≠ y) e ?_ he
    intro x y hexy
    rw [mem_edgeFinset] at hexy
    have hadj : M.Adj x y := by simpa [SimpleGraph.mem_edgeSet] using hexy
    obtain ⟨_, hrel⟩ := (Madj x y).1 hadj
    rcases hrel with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨(x, j), y, rfl, hj, (Madj x y).1 hadj |>.1⟩
    · refine ⟨(y, j), x, ?_, hj, ?_⟩
      · exact Sym2.eq_swap
      · exact ((Madj x y).1 hadj).1.symm
  let pick (e : Sym2 W) : W × Fin 3 :=
    if he : e ∈ M.edgeFinset then Classical.choose (edgeKey e he) else (⟨x0, hx0⟩, 0)
  have starts : Function.Injective (fun q : W × Fin 3 => p q.1.1 q.2 0) := by
    intro q1 q2 h
    have hxy := hinjP q1.1.1 q2.1.1 q1.1.2 q2.1.2 q1.2 q2.2 (0 : Fin 7) (0 : Fin 7) h
    exact Prod.ext (Subtype.ext hxy.1) hxy.2.1
  have startOut (q : W × Fin 3) : p q.1.1 q.2 0 ∉ S := (npack q.1 q.2).2.2 0
  have hstart : #(Finset.univ : Finset (W × Fin 3)) ≤ #(Finset.univ \ S) := by
    refine Finset.card_le_card_of_injOn (fun q : W × Fin 3 => p q.1.1 q.2 0) ?_ ?_
    · intro q _
      rw [Finset.mem_coe, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ _, startOut q⟩
    · intro q1 _ q2 _ h
      exact starts h
  have hedgeEdges : M.edgeFinset.card ≤ #(Finset.univ : Finset (W × Fin 3)) := by
    refine Finset.card_le_card_of_injOn pick ?_ ?_
    · intro e _
      rw [Finset.mem_coe]
      exact Finset.mem_univ _
    · intro e1 he1 e2 he2 heq
      rw [Finset.mem_coe] at he1 he2
      have hq : Classical.choose (edgeKey e1 he1) = Classical.choose (edgeKey e2 he2) := by
        unfold pick at heq
        rw [dif_pos he1, dif_pos he2] at heq
        exact heq
      have spec1 := Classical.choose_spec (edgeKey e1 he1)
      have spec2 := Classical.choose_spec (edgeKey e2 he2)
      rw [hq] at spec1
      obtain ⟨y1, heq1, hn1, _⟩ := spec1
      obtain ⟨y2, heq2, hn2, _⟩ := spec2
      have hy : y1 = y2 := Subtype.ext (hn1.symm.trans hn2)
      refine heq1.trans (Eq.trans ?_ heq2.symm)
      rw [hy]
  have hedge : M.edgeFinset.card ≤ #(Finset.univ \ S) := le_trans hedgeEdges hstart
  have hSW : Fintype.card W = #S := by
    have hfilter : Finset.univ.filter (fun a : V => a ∈ S) = S := by
      ext a
      simp [mem_filter]
    rw [Fintype.card_subtype (fun a : V => a ∈ S), hfilter]
  have hcomp : #(Finset.univ \ S) = Fintype.card V - #S := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have hWle : Fintype.card W ≤ Fintype.card V :=
    Fintype.card_subtype_le (fun a : V => a ∈ S)
  have hsum : Fintype.card W + #(Finset.univ \ S) = Fintype.card V := by
    rw [hcomp, hSW]
    exact Nat.add_sub_of_le (hSW ▸ hWle)
  have hle : Fintype.card W + M.edgeFinset.card ≤ Fintype.card V :=
    hsum ▸ Nat.add_le_add_left hedge (Fintype.card W)
  have hepos : 0 < G.edgeFinset.card := by
    obtain ⟨a⟩ := nonempty_of_min_degree G minimum
    obtain ⟨b, hb⟩ := (G.degree_pos_iff_exists_adj a).mp
      (lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (minimum.trans (G.minDegree_le_degree a)))
    exact Finset.card_pos.mpr ⟨s(a, b), G.mem_edgeFinset.mpr hb⟩
  have smaller : Fintype.card W + M.edgeFinset.card < n := by
    have hlt : Fintype.card V < n := by
      have hsum' := Nat.add_lt_add_left hepos (Fintype.card V)
      rwa [Nat.add_zero, measure] at hsum'
    exact lt_of_le_of_lt hle hlt
  obtain ⟨k, _w0, cyc, hk, hc, hl⟩ := ih _ smaller W M rfl hmin
  have hlen4 : 4 ≤ cyc.length := by
    have h4 : (4 : ℕ) = 2 ^ 2 := by decide
    rw [hl, h4]
    exact Nat.pow_le_pow_right (by decide) hk
  have h1n : 1 < cyc.length := by omega
  haveI : NeZero cyc.length := ⟨by omega⟩
  have injGet {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length)
      (heq : cyc.getVert i = cyc.getVert j) : i = j := by
    have hnodup := hc.nodup_dropLast_support
    have hlenp : cyc.support.dropLast.length = cyc.length := by
      rw [List.length_dropLast, cyc.length_support]
      omega
    have hi' : i < cyc.support.dropLast.length := by simpa [hlenp] using hi
    have hj' : j < cyc.support.dropLast.length := by simpa [hlenp] using hj
    have hie : cyc.support.dropLast[i] = cyc.support.dropLast[j] := by
      simp [List.getElem_dropLast, support_getElem_eq_getVert, heq, hi, hj]
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have endsNe (i : Fin cyc.length) : cyc.getVert i.1 ≠ cyc.getVert (i.1 + 1) :=
    ((Madj _ _).1 (cyc.adj_getVert_succ i.2)).1
  have edgeIdx (i j : ℕ) (hi : i < cyc.length) (hj : j < cyc.length)
      (he : s(cyc.getVert i, cyc.getVert (i + 1)) =
        s(cyc.getVert j, cyc.getVert (j + 1))) : i = j := by
    have hnodup : cyc.edges.Nodup := ((isCycle_def cyc).mp hc).1.edges_nodup
    have hi' : i < cyc.edges.length := by rwa [cyc.length_edges]
    have hj' : j < cyc.edges.length := by rwa [cyc.length_edges]
    have hie : cyc.edges[i] = cyc.edges[j] := by
      rw [cyc.getElem_edges hi', cyc.getElem_edges hj']
      exact he
    exact (List.Nodup.getElem_inj_iff hnodup).mp hie
  have dirPack (i : Fin cyc.length) :
      ∃ q : W × Fin 3,
        (q.1 = cyc.getVert i.1 ∧ nbr q.1 q.2 = (cyc.getVert (i.1 + 1)).1) ∨
          (q.1 = cyc.getVert (i.1 + 1) ∧ nbr q.1 q.2 = (cyc.getVert i.1).1) := by
    obtain ⟨_, hrel⟩ := (Madj _ _).1 (cyc.adj_getVert_succ i.2)
    rcases hrel with ⟨j, hj⟩ | ⟨j, hj⟩
    · exact ⟨(cyc.getVert i.1, j), Or.inl ⟨rfl, hj⟩⟩
    · exact ⟨(cyc.getVert (i.1 + 1), j), Or.inr ⟨rfl, hj⟩⟩
  let pack (i : Fin cyc.length) : W × Fin 3 := Classical.choose (dirPack i)
  have pspec (i : Fin cyc.length) := Classical.choose_spec (dirPack i)
  have fwdSpec (i : Fin cyc.length) (h : (pack i).1 = cyc.getVert i.1) :
      nbr (pack i).1 (pack i).2 = (cyc.getVert (i.1 + 1)).1 := by
    rcases pspec i with h1 | h1
    · exact h1.2
    · exact (endsNe i (h.symm.trans h1.1)).elim
  have bwdSpec (i : Fin cyc.length) (h : (pack i).1 ≠ cyc.getVert i.1) :
      (pack i).1 = cyc.getVert (i.1 + 1) ∧
        nbr (pack i).1 (pack i).2 = (cyc.getVert i.1).1 := by
    rcases pspec i with h1 | h1
    · exact (h h1.1).elim
    · exact h1
  have edgeOf (i : Fin cyc.length) :
      s(cyc.getVert i.1, cyc.getVert (i.1 + 1)) =
        s((pack i).1, ⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · have hy : (⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩ : W) =
          cyc.getVert (i.1 + 1) := Subtype.ext (fwdSpec i h)
      rw [← h, ← hy]
    · have hb := bwdSpec i h
      have hx : (⟨nbr (pack i).1 (pack i).2, nbrMem (pack i).1 (pack i).2⟩ : W) =
          cyc.getVert i.1 := Subtype.ext hb.2
      rw [← hx, ← hb.1]
      exact Sym2.eq_swap
  have packSame (i j : Fin cyc.length) (h : pack i = pack j) : i = j := by
    have he := edgeOf i
    rw [h] at he
    exact Fin.ext (edgeIdx i.1 j.1 i.2 j.2 (he.trans (edgeOf j).symm))

  let slotRev (r : Fin 7) : Fin 7 := ⟨6 - r.1, by have := r.2; omega⟩
  have revLast : slotRev 0 = 6 := by
    apply Fin.ext
    change 6 - (0 : Fin 7).1 = (6 : Fin 7).1
    decide
  have revFirst : slotRev 6 = 0 := by
    apply Fin.ext
    change 6 - (6 : Fin 7).1 = (0 : Fin 7).1
    decide
  have revInj (r1 r2 : Fin 7) (h : slotRev r1 = slotRev r2) : r1 = r2 := by
    apply Fin.ext
    have hv : 6 - r1.1 = 6 - r2.1 := by
      have := congrArg Fin.val h
      simpa [slotRev] using this
    have hr1 := r1.2
    have hr2 := r2.2
    omega
  let along (i : Fin cyc.length) (r : Fin 7) : V :=
    if (pack i).1 = cyc.getVert i.1 then p (pack i).1.1 (pack i).2 r
    else p (pack i).1.1 (pack i).2 (slotRev r)
  have alongOut (i : Fin cyc.length) (r : Fin 7) : along i r ∉ S := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h]
      exact pOut (pack i).1 (pack i).2 r
    · unfold along; rw [if_neg h]
      exact pOut (pack i).1 (pack i).2 (slotRev r)
  have headAdj (i : Fin cyc.length) : G.Adj (cyc.getVert i.1).1 (along i 0) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h, ← h]
      exact (nadj (pack i).1 (pack i).2).1
    · unfold along; rw [if_neg h, revLast]
      have hn : nbr (pack i).1 (pack i).2 = (cyc.getVert i.1).1 := (bwdSpec i h).2
      unfold nbr at hn
      exact (hn ▸ (nadj (pack i).1 (pack i).2).2.2).symm
  have midAdj (i : Fin cyc.length) (r : Fin 6) :
      G.Adj (along i r.castSucc) (along i r.succ) := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h, if_pos h]
      exact (nadj (pack i).1 (pack i).2).2.1 r
    · unfold along; rw [if_neg h, if_neg h]
      let t : Fin 6 := ⟨5 - r.1, by have := r.2; omega⟩
      have hcast : slotRev r.castSucc = t.succ := by
        apply Fin.ext
        simp only [slotRev, Fin.val_castSucc, Fin.val_succ, t]
        have := r.2
        omega
      have hsucc : slotRev r.succ = t.castSucc := by
        apply Fin.ext
        simp only [slotRev, Fin.val_succ, Fin.val_castSucc, t]
        have := r.2
        omega
      rw [hcast, hsucc]
      exact ((nadj (pack i).1 (pack i).2).2.1 t).symm
  have tailAdj (i : Fin cyc.length) :
      G.Adj (along i 6) (cyc.getVert (i.1 + 1)).1 := by
    by_cases h : (pack i).1 = cyc.getVert i.1
    · unfold along; rw [if_pos h]
      exact fwdSpec i h ▸ (nadj (pack i).1 (pack i).2).2.2
    · unfold along; rw [if_neg h, revFirst, ← (bwdSpec i h).1]
      exact (nadj (pack i).1 (pack i).2).1.symm
  let m := 8 * cyc.length
  have hm : 3 ≤ m := by
    simp [m]
    omega
  have b_of (j : ℕ) (hj : j < m) : j / 8 < cyc.length :=
    Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin cyc.length := ⟨j.1 / 8, b_of j.1 j.2⟩
  let slot (j : Fin m) : Fin 8 := ⟨j.1 % 8, Nat.mod_lt j.1 (by decide : 0 < 8)⟩
  let raw (j : Fin m) : Fin 7 := ⟨j.1 % 8 - 1, by
    have := Nat.mod_lt j.1 (by decide : 0 < 8)
    omega⟩
  let img : Fin m → V := fun j =>
    if (slot j).1 = 0 then (cyc.getVert (block j).1).1 else along (block j) (raw j)
  have imgCore (j : Fin m) (h : (slot j).1 = 0) :
      img j = (cyc.getVert (block j).1).1 := by
    unfold img
    rw [if_pos h]
  have imgAlong (j : Fin m) (h : (slot j).1 ≠ 0) :
      img j = along (block j) (raw j) := by
    unfold img
    rw [if_neg h]
  have idx_form (i : ℕ) : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  have mod_step (i r : ℕ) (hr : i % 8 = r) (hr7 : r < 7) :
      (i + 1) % 8 = r + 1 ∧ (i + 1) / 8 = i / 8 := by
    have hform : i + 1 = 8 * (i / 8) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 8)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 8) (by decide : 0 < 8),
        Nat.div_eq_of_lt (by omega : r + 1 < 8), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 8 = 7) :
      (i + 1) % 8 = 0 ∧ (i + 1) / 8 = i / 8 + 1 := by
    have hform : i + 1 = 8 * (i / 8 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have fin8 (r : ℕ) (hr : r < 8) : ((⟨r, hr⟩ : Fin 8).1) = r := rfl
  have one_val : ((1 : Fin cyc.length).1) = 1 := Nat.mod_eq_of_lt h1n
  have hadj (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hi0 : i < m := Nat.lt_of_succ_lt hi
    by_cases h0 : i % 8 = 0
    · have hnext := (mod_step i 0 h0 (by decide)).1
      have hdiv := (mod_step i 0 h0 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 0 := by
        apply Fin.ext
        simp [slot, h0, Fin.val_zero]
      have hsR : slot ⟨i + 1, hi⟩ = 1 := by
        apply Fin.ext
        simp [slot, hnext, fin8 1 (by decide : 1 < 8)]
      have hL := imgCore ⟨i, hi0⟩ (by rw [hsL]; rfl)
      have hneR : (slot ⟨i + 1, hi⟩).1 ≠ 0 := by rw [hsR]; decide
      have hR := imgAlong ⟨i + 1, hi⟩ hneR
      have hraw : raw ⟨i + 1, hi⟩ = 0 := by
        apply Fin.ext
        simp only [raw]
        have hs : (i + 1) % 8 = 1 := by
          have : (slot ⟨i + 1, hi⟩).1 = (i + 1) % 8 := rfl
          rw [← this, hsR]
          rfl
        rw [hs]
        decide
      rw [hL, hR, hraw, hb]
      exact headAdj (block ⟨i, hi0⟩)
    · by_cases h7 : i % 8 = 7
      · have hnext := (mod_carry i h7).1
        have hdiv := (mod_carry i h7).2
        have hq : i / 8 + 1 < cyc.length := by
          have hlt : (i + 1) / 8 < cyc.length := b_of (i + 1) hi
          rw [hdiv] at hlt
          exact hlt
        have hblock : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ + 1 := by
          apply Fin.ext
          rw [Fin.val_add, one_val]
          simp [block, hdiv, Nat.mod_eq_of_lt hq]
        have hsL : slot ⟨i, hi0⟩ = 7 := by
          apply Fin.ext
          simp [slot, h7, fin8 7 (by decide : 7 < 8)]
        have hsR : slot ⟨i + 1, hi⟩ = 0 := by
          apply Fin.ext
          simp [slot, hnext, Fin.val_zero]
        have hneL : (slot ⟨i, hi0⟩).1 ≠ 0 := by rw [hsL]; decide
        have hL := imgAlong ⟨i, hi0⟩ hneL
        have hraw : raw ⟨i, hi0⟩ = 6 := by
          apply Fin.ext
          simp only [raw]
          have hs : i % 8 = 7 := by
            have : (slot ⟨i, hi0⟩).1 = i % 8 := rfl
            rw [← this, hsL]
            rfl
          rw [hs]
          decide
        have hR := imgCore ⟨i + 1, hi⟩ (by rw [hsR]; rfl)
        rw [hL, hraw, hR, hblock]
        have htail := tailAdj (block ⟨i, hi0⟩)
        have hval : (block ⟨i, hi0⟩ + 1).1 = (block ⟨i, hi0⟩).1 + 1 := by
          rw [Fin.val_add, one_val, Nat.mod_eq_of_lt hq]
        rw [← hval] at htail
        exact htail
      · have hr7 : i % 8 < 7 := by
          have := Nat.mod_lt i (by decide : 0 < 8)
          omega
        have hpos : 1 ≤ i % 8 := (Nat.one_le_iff_ne_zero).mpr h0
        have hnext := (mod_step i (i % 8) rfl hr7).1
        have hdiv := (mod_step i (i % 8) rfl hr7).2
        have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
        let r : Fin 6 := ⟨i % 8 - 1, by omega⟩
        have hsL : slot ⟨i, hi0⟩ = r.castSucc.succ := by
          apply Fin.ext
          simp only [slot, Fin.val_succ, Fin.val_castSucc, r]
          omega
        have hneL : (slot ⟨i, hi0⟩).1 ≠ 0 := by
          have : (slot ⟨i, hi0⟩).1 = i % 8 := rfl
          rw [this]
          exact h0
        have hneR : (slot ⟨i + 1, hi⟩).1 ≠ 0 := by
          have hval : (slot ⟨i + 1, hi⟩).1 = (i + 1) % 8 := rfl
          rw [hval, hnext]
          omega
        have hL := imgAlong ⟨i, hi0⟩ hneL
        have hR := imgAlong ⟨i + 1, hi⟩ hneR
        have hrawL : raw ⟨i, hi0⟩ = r.castSucc := by
          apply Fin.ext
          simp only [raw, Fin.val_castSucc, r]
        have hrawR : raw ⟨i + 1, hi⟩ = r.succ := by
          apply Fin.ext
          simp only [raw, Fin.val_succ, r]
          rw [hnext]
          omega
        rw [hL, hR, hrawL, hrawR, hb]
        exact midAdj (block ⟨i, hi0⟩) r
  have hlastMod : (m - 1) % 8 = 7 := by
    have hform : m - 1 = 8 * (cyc.length - 1) + 7 := by
      simp [m]
      omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 7 < 8)]
  have hlastDiv : (m - 1) / 8 = cyc.length - 1 := by
    have hform : m - 1 = 8 * (cyc.length - 1) + 7 := by
      simp [m]
      omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 7 (cyc.length - 1) (by decide : 0 < 8),
      Nat.div_eq_of_lt (by decide : 7 < 8), Nat.zero_add]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hsL : slot ⟨m - 1, by omega⟩ = 7 := by
      apply Fin.ext
      simp [slot, hlastMod, fin8 7 (by decide : 7 < 8)]
    have hbL : block ⟨m - 1, by omega⟩ = ⟨cyc.length - 1, by omega⟩ := by
      apply Fin.ext
      simp [block, hlastDiv]
    have hsR : slot ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [slot, Fin.val_zero]
    have hbR : block ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [block, Fin.val_zero]
    have hneL : (slot ⟨m - 1, by omega⟩).1 ≠ 0 := by rw [hsL]; decide
    have hL := imgAlong ⟨m - 1, by omega⟩ hneL
    have hraw : raw ⟨m - 1, by omega⟩ = 6 := by
      apply Fin.ext
      simp only [raw]
      have hs : (m - 1) % 8 = 7 := by
        have : (slot ⟨m - 1, by omega⟩).1 = (m - 1) % 8 := rfl
        rw [← this, hsL]
        rfl
      rw [hs]
      decide
    have hR := imgCore ⟨0, by omega⟩ (by rw [hsR]; rfl)
    rw [hL, hraw, hbL, hR, hbR]
    have hlastEdge := tailAdj ⟨cyc.length - 1, by omega⟩
    have hidx : cyc.length - 1 + 1 = cyc.length := by omega
    rw [hidx, cyc.getVert_length] at hlastEdge
    have hsrc : (cyc.getVert 0).1 = _w0.1 := congrArg Subtype.val cyc.getVert_zero
    exact hsrc.symm ▸ hlastEdge
  have hinjImg : Function.Injective img := by
    intro a b heq
    by_cases ha : (slot a).1 = 0 <;> by_cases hb : (slot b).1 = 0
    · have hverts : cyc.getVert (block a).1 = cyc.getVert (block b).1 := by
        apply Subtype.ext
        rw [← imgCore a ha, ← imgCore b hb]
        exact heq
      have hi := injGet (i := (block a).1) (j := (block b).1) (block a).2 (block b).2 hverts
      have hblock : block a = block b := Fin.ext hi
      have hslotEq : slot a = slot b := by
        apply Fin.ext
        rw [ha, hb]
      apply Fin.ext
      have hv1 : a.1 / 8 = b.1 / 8 := by simpa [block] using congrArg Fin.val hblock
      have hv2 : a.1 % 8 = b.1 % 8 := by simpa [slot] using congrArg Fin.val hslotEq
      have recon (t : ℕ) : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
      rw [recon a.1, recon b.1, hv1, hv2]
    · have hS : img b ∈ S := by
        rw [← heq]
        rw [imgCore a ha]
        exact (cyc.getVert (block a).1).2
      have hlow : img b ∉ S := by
        rw [imgAlong b hb]
        exact alongOut (block b) (raw b)
      exact (hlow hS).elim
    · have hS : img a ∈ S := by
        rw [heq]
        rw [imgCore b hb]
        exact (cyc.getVert (block b).1).2
      have hlow : img a ∉ S := by
        rw [imgAlong a ha]
        exact alongOut (block a) (raw a)
      exact (hlow hS).elim
    · have hpeq : along (block a) (raw a) = along (block b) (raw b) := by
        rw [← imgAlong a ha, ← imgAlong b hb]
        exact heq
      have fromKeys {i j : Fin cyc.length} {s t : Fin 7}
          (h : p (pack i).1.1 (pack i).2 s = p (pack j).1.1 (pack j).2 t) :
          pack i = pack j ∧ s = t := by
        have hkeys := hinjP (pack i).1.1 (pack j).1.1 (pack i).1.2 (pack j).1.2
          (pack i).2 (pack j).2 s t h
        exact ⟨Prod.ext (Subtype.ext hkeys.1) hkeys.2.1, hkeys.2.2⟩
      have slotsOfRaw (h : raw a = raw b) : slot a = slot b := by
        apply Fin.ext
        simp only [slot]
        have hsub : a.1 % 8 - 1 = b.1 % 8 - 1 := by
          have hv := congrArg Fin.val h
          simpa [raw] using hv
        have ha1 : 1 ≤ a.1 % 8 := by
          have hne : a.1 % 8 ≠ 0 := by
            have : (slot a).1 = a.1 % 8 := rfl
            exact this ▸ ha
          exact (Nat.one_le_iff_ne_zero).mpr hne
        have hb1 : 1 ≤ b.1 % 8 := by
          have hne : b.1 % 8 ≠ 0 := by
            have : (slot b).1 = b.1 % 8 := rfl
            exact this ▸ hb
          exact (Nat.one_le_iff_ne_zero).mpr hne
        rw [← Nat.sub_add_cancel ha1, ← Nat.sub_add_cancel hb1, hsub]
      have finish (hblock : block a = block b) (hslotEq : slot a = slot b) : a = b := by
        apply Fin.ext
        have hv1 : a.1 / 8 = b.1 / 8 := by simpa [block] using congrArg Fin.val hblock
        have hv2 : a.1 % 8 = b.1 % 8 := by simpa [slot] using congrArg Fin.val hslotEq
        have recon (t : ℕ) : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
        rw [recon a.1, recon b.1, hv1, hv2]
      by_cases hfa : (pack (block a)).1 = cyc.getVert (block a).1 <;>
        by_cases hfb : (pack (block b)).1 = cyc.getVert (block b).1
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (raw a) := by
          unfold along; rw [if_pos hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (raw b) := by
          unfold along; rw [if_pos hfb]
        have ⟨hpack, hst⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        exact finish (packSame (block a) (block b) hpack) (slotsOfRaw hst)
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (raw a) := by
          unfold along; rw [if_pos hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (slotRev (raw b)) := by
          unfold along; rw [if_neg hfb]
        have ⟨hpack, _⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hidx := packSame (block a) (block b) hpack
        rw [hpack, hidx] at hfa
        exact (hfb hfa).elim
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (slotRev (raw a)) := by
          unfold along; rw [if_neg hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (raw b) := by
          unfold along; rw [if_pos hfb]
        have ⟨hpack, _⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hidx := packSame (block a) (block b) hpack
        rw [hpack, hidx] at hfa
        exact (hfa hfb).elim
      · have hL : along (block a) (raw a) =
            p (pack (block a)).1.1 (pack (block a)).2 (slotRev (raw a)) := by
          unfold along; rw [if_neg hfa]
        have hR : along (block b) (raw b) =
            p (pack (block b)).1.1 (pack (block b)).2 (slotRev (raw b)) := by
          unfold along; rw [if_neg hfb]
        have ⟨hpack, hst⟩ := fromKeys ((hL.symm.trans hpeq).trans hR)
        have hraw : raw a = raw b := revInj (raw a) (raw b) hst
        exact finish (packSame (block a) (block b) hpack) (slotsOfRaw hraw)

  let l := List.ofFn img
  have hne : l ≠ [] := by
    intro hempty
    have := List.ofFn_eq_nil_iff.mp hempty
    omega
  have nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hinjImg
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa using hadj i hi
  have hlong : 3 ≤ l.length := by simp [l, hm]
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = img ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using hcloseImg
  obtain ⟨path, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
  refine ⟨k + 3, l.head hne, path, by omega, hp, ?_⟩
  rw [hpl, List.length_ofFn]
  simp only [m]
  rw [hl]
  have h8 : (8 : ℕ) = 2 ^ 3 := by decide
  rw [h8, ← Nat.pow_add, Nat.add_comm]

/-- A cycle of length 2^k, k at least 4, whose successive vertices are joined by a
vertex off the cycle with no other neighbor on the cycle, doubles to length 2^(k+1). -/
theorem dyadic_of_private_cycle
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (cycle : ∃ k : ℕ, 4 ≤ k ∧ ∃ w : (Fin (2 ^ k) → V),
      (∀ i j, i ≠ j → w i ≠ w j) ∧
      ∀ i, ∃ u, (∀ j, u ≠ w j ∧ (G.Adj u (w j) → j = i ∨ j = i + 1)) ∧
        G.Adj (w i) u ∧ G.Adj (w (i + 1)) u) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨k, hk, rest⟩ := cycle
  obtain ⟨w, hinjW, hstep⟩ := rest
  let n := 2 ^ k
  have h16 : 16 ≤ n := by
    have hpow : (16 : ℕ) = 2 ^ 4 := by decide
    simpa [n, hpow] using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
  haveI : NeZero n := ⟨by omega⟩
  have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have succ_ne (i : Fin n) : i ≠ i + 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, one_val] at hv
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq : i.1 + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self] at hv
      omega
  have ends (i : Fin n) : w i ≠ w (i + 1) := hinjW i (i + 1) (succ_ne i)
  have no_swap (i j : Fin n) (hj : j = i + 1) (hback : j + 1 = i) : False := by
    have hv := congrArg Fin.val hback
    rw [hj, Fin.val_add, Fin.val_add, one_val] at hv
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      by_cases hlt2 : i.1 + 1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt2] at hv
        omega
      · have heq : i.1 + 2 = n := by omega
        rw [heq, Nat.mod_self] at hv
        omega
    · have heq : i.1 + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
  let wit (i : Fin n) : V := Classical.choose (hstep i)
  have wspec (i : Fin n) :
      (∀ j, wit i ≠ w j) ∧
      (∀ j, G.Adj (wit i) (w j) → j = i ∨ j = i + 1) ∧
      G.Adj (wit i) (w i) ∧ G.Adj (wit i) (w (i + 1)) := by
    have h := Classical.choose_spec (hstep i)
    exact ⟨fun j => (h.1 j).1, fun j hadj => (h.1 j).2 hadj, h.2.1.symm, h.2.2.symm⟩
  have wit_index (i j : Fin n) (hu : wit i = wit j) : i = j := by
    have hx : G.Adj (wit j) (w i) := by rw [← hu]; exact (wspec i).2.2.1
    have hy : G.Adj (wit j) (w (i + 1)) := by rw [← hu]; exact (wspec i).2.2.2
    have hj1 := (wspec j).2.1 i hx
    have hj2 := (wspec j).2.1 (i + 1) hy
    rcases hj1 with hj1 | hj1 <;> rcases hj2 with hj2 | hj2
    · exact (succ_ne i (hj1.trans hj2.symm)).elim
    · exact hj1
    · exact (no_swap i j hj2.symm hj1.symm).elim
    · exact (succ_ne i (hj1.trans hj2.symm)).elim
  let m := 2 * n
  have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
    have hmod := Nat.div_add_mod i 2
    rw [h, Nat.add_zero] at hmod
    exact hmod.symm
  have odd_mul (i : ℕ) (h : i % 2 = 1) : i = 2 * (i / 2) + 1 := by
    have hmod := Nat.div_add_mod i 2
    rw [h] at hmod
    exact hmod.symm
  have even_form (i : ℕ) (h : i % 2 = 0) : i + 1 = 1 + 2 * (i / 2) := by
    have hi := even_mul i h
    conv_lhs => rw [hi]
    exact Nat.add_comm _ _
  have odd_form (i : ℕ) (h : i % 2 = 1) : i + 1 = 2 * (i / 2 + 1) := by
    have hi := odd_mul i h
    conv_lhs => rw [hi]
    calc 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 := by omega
      _ = 2 * (i / 2) + 2 * 1 := by omega
      _ = 2 * (i / 2 + 1) := by rw [← Nat.mul_add]
  have even_succ (i : ℕ) (h : i % 2 = 0) : (i + 1) / 2 = i / 2 := by
    rw [even_form i h, Nat.add_mul_div_left 1 (i / 2) (by decide : 0 < 2)]
    simp
  have odd_succ (i : ℕ) (h : i % 2 = 1) : (i + 1) / 2 = i / 2 + 1 := by
    rw [odd_form i h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have div_lt (i : ℕ) (hi : i < m) : i / 2 < n := by
    have hi' : i < 2 * n := by simpa [m] using hi
    exact Nat.div_lt_of_lt_mul hi'
  let half (j : Fin m) : Fin n := ⟨j.1 / 2, div_lt j.1 j.2⟩
  let img : Fin m → V := fun j =>
    if j.1 % 2 = 0 then w (half j) else wit (half j)
  have step_nat (i : Fin n) (hlt : i.1 + 1 < n) : i + 1 = ⟨i.1 + 1, hlt⟩ := by
    apply Fin.ext
    rw [Fin.val_add, one_val, Nat.mod_eq_of_lt hlt]
  have build {t : ℕ} (ht : 3 ≤ t) (f : Fin t → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < t) →
        G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
      (close : G.Adj (f ⟨t - 1, by omega⟩) (f ⟨0, by omega⟩))
      (inj : Function.Injective f) :
      ∃ (v0 : V) (p : G.Walk v0 v0), p.IsCycle ∧ p.length = t := by
    let l := List.ofFn f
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
    have hlong : 3 ≤ l.length := by simp [l, ht]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = f ⟨t - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = f ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  have hadjImg (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hmod : (i + 1) % 2 = 1 := by
        rw [even_form i h]
        simpa using (Nat.add_mul_mod_self_left 1 2 (i / 2))
      have hne : (i + 1) % 2 ≠ 0 := by rw [hmod]; decide
      have hdiv : (i + 1) / 2 = i / 2 := even_succ i h
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ = w ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_pos h]
      have hright : img ⟨i + 1, hi⟩ = wit ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_neg hne, hdiv]
      rw [hleft, hright]
      exact ((wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2.1).symm
    · have hmod : (i + 1) % 2 = 0 := by
        rw [odd_form i h, Nat.mul_mod_right]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := odd_succ i h
      have hlt : i / 2 + 1 < n := by
        rw [← hdiv]
        exact div_lt (i + 1) hi
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ =
          wit ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        have hne : i % 2 ≠ 0 := by rw [h]; decide
        simp [img, half, if_neg hne]
      have hright : img ⟨i + 1, hi⟩ = w ⟨i / 2 + 1, hlt⟩ := by
        simp [img, half, if_pos hmod, hdiv]
      have hfin : (⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ : Fin n) + 1 = ⟨i / 2 + 1, hlt⟩ :=
        step_nat ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ hlt
      rw [hleft, hright, ← hfin]
      exact (wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2.2
  have hlastOdd : (m - 1) % 2 = 1 := by
    have hm0 : m % 2 = 0 := by simp [m, Nat.mul_mod_right]
    have hpred : m = m - 1 + 1 := by omega
    have hmod : ((m - 1) % 2 + 1) % 2 = 0 := by
      have hsum' : ((m - 1) % 2 + 1 % 2) % 2 = (m - 1 + 1) % 2 := by
        rw [Nat.add_mod]
        simp
      rw [← hpred, hm0] at hsum'
      simpa using hsum'
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h
    · exfalso
      simp [h] at hmod
    · exact h
  have hhalfLast : (m - 1) / 2 = n - 1 := by
    have hform : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    have hm1 : m - 1 = 2 * (n - 1) + 1 := by simpa [m] using hform
    rw [hm1, Nat.add_comm, Nat.add_mul_div_left 1 (n - 1) (by decide : 0 < 2)]
    simp
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, one_val]
    have hlast : ((⟨n - 1, by omega⟩ : Fin n).1) = n - 1 := rfl
    rw [hlast]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self, Fin.val_zero]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hne : (m - 1) % 2 ≠ 0 := by rw [hlastOdd]; decide
    have hlast : img ⟨m - 1, by omega⟩ = wit ⟨n - 1, by omega⟩ := by
      have hhalf : half ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hhalfLast
      simp [img, if_neg hne, hhalf]
    have hhead : img ⟨0, by omega⟩ = w 0 := by
      have hzero : half ⟨0, by omega⟩ = 0 := by
        apply Fin.ext
        change (0 : ℕ) / 2 = 0
        decide
      simp [img, half, if_pos (by decide : (0 : ℕ) % 2 = 0), hzero]
    have hspec := (wspec ⟨n - 1, by omega⟩).2.2.2
    rw [hwrap] at hspec
    rw [hlast, hhead]
    exact hspec
  have hinj : Function.Injective img := by
    intro a b heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
    · have hverts : w (half a) = w (half b) := by
        have himga : img a = w (half a) := by
          unfold img
          rw [if_pos ha]
        have himgb : img b = w (half b) := by
          unfold img
          rw [if_pos hb]
        rw [← himga, ← himgb]
        exact heq
      have hhalf : half a = half b := by
        by_cases hne : half a = half b
        · exact hne
        · exact (hinjW (half a) (half b) hne hverts).elim
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hhalf
      rw [even_mul a.1 ha, even_mul b.1 hb, hdiv]
    · have hne : b.1 % 2 ≠ 0 := by rw [hb]; decide
      have himgB : img b = wit (half b) := by
        unfold img
        rw [if_neg hne]
      have himgA : img a = w (half a) := by
        unfold img
        rw [if_pos ha]
      have hdiff : img b ≠ img a := by
        rw [himgB, himgA]
        exact (wspec (half b)).1 (half a)
      exact (hdiff heq.symm).elim
    · have hne : a.1 % 2 ≠ 0 := by rw [ha]; decide
      have himgA : img a = wit (half a) := by
        unfold img
        rw [if_neg hne]
      have himgB : img b = w (half b) := by
        unfold img
        rw [if_pos hb]
      have hdiff : img a ≠ img b := by
        rw [himgA, himgB]
        exact (wspec (half a)).1 (half b)
      exact (hdiff heq).elim
    · have hneA : a.1 % 2 ≠ 0 := by rw [ha]; decide
      have hneB : b.1 % 2 ≠ 0 := by rw [hb]; decide
      have hu : wit (half a) = wit (half b) := by
        have himga : img a = wit (half a) := by
          unfold img
          rw [if_neg hneA]
        have himgb : img b = wit (half b) := by
          unfold img
          rw [if_neg hneB]
        rw [← himga, ← himgb]
        exact heq
      have hidx : half a = half b := wit_index (half a) (half b) hu
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hidx
      rw [odd_mul a.1 ha, odd_mul b.1 hb, hdiv]
  have hm3 : 3 ≤ m := by omega
  obtain ⟨v0, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
  refine ⟨k + 1, v0, path, by omega, hp, ?_⟩
  rw [hpl, show m = 2 * n by simp [m], show n = 2 ^ k by simp [n], Nat.pow_succ, Nat.mul_comm]

/-- A cycle of length 2^k, k at least 3, with each step expanded to a path of
length 4 on fresh vertices, is a cycle of length 2^(k+2). -/
theorem dyadic_of_quarter
    {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (quarter : ∃ k : ℕ, 3 ≤ k ∧ ∃ f : (Fin (2 ^ k) → Fin 4 → V),
      (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
      ∀ i, (∀ r : Fin 3, G.Adj (f i r.castSucc) (f i r.succ)) ∧
        G.Adj (f i 3) (f (i + 1) 0)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨k, hk, rest⟩ := quarter
  obtain ⟨f, hinj0, hstep0⟩ := rest
  have hinj : ∀ i j p q, i ≠ j ∨ p ≠ q → f i p ≠ f j q := by
    intro i j p q hne heq
    rcases hinj0 i j p q heq with ⟨hi, hp⟩
    rcases hne with hne | hne
    · exact hne hi
    · exact hne hp
  have hstep (i : Fin (2 ^ k)) :
      G.Adj (f i 0) (f i 1) ∧ G.Adj (f i 1) (f i 2) ∧
        G.Adj (f i 2) (f i 3) ∧ G.Adj (f i 3) (f (i + 1) 0) :=
    ⟨(hstep0 i).1 0, (hstep0 i).1 1, (hstep0 i).1 2, (hstep0 i).2⟩
  let n := 2 ^ k
  have h8 : 8 ≤ n := by
    have hpow : (8 : ℕ) = 2 ^ 3 := by decide
    simpa [n, hpow] using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
  haveI : NeZero n := ⟨by omega⟩
  have h1n : 1 < n := by omega
  let m := 4 * n
  have hm : 3 ≤ m := by simp [m, n]; omega
  have b_of (j : ℕ) (hj : j < m) : j / 4 < n :=
    Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin n := ⟨j.1 / 4, b_of j.1 j.2⟩
  let slot (j : Fin m) : Fin 4 := ⟨j.1 % 4, Nat.mod_lt j.1 (by decide : 0 < 4)⟩
  let img : Fin m → V := fun j => f (block j) (slot j)
  have idx_form (i : ℕ) : i = 4 * (i / 4) + i % 4 := (Nat.div_add_mod i 4).symm
  have mod_step (i r : ℕ) (hr : i % 4 = r) (hr3 : r < 3) :
      (i + 1) % 4 = r + 1 ∧ (i + 1) / 4 = i / 4 := by
    have hform : i + 1 = 4 * (i / 4) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 4)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 4) (by decide : 0 < 4),
        Nat.div_eq_of_lt (by omega : r + 1 < 4), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 4 = 3) :
      (i + 1) % 4 = 0 ∧ (i + 1) / 4 = i / 4 + 1 := by
    have hform : i + 1 = 4 * (i / 4 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 4)]
  have fin4 (r : ℕ) (hr : r < 4) : ((⟨r, hr⟩ : Fin 4).1) = r := rfl
  have hadj (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hi0 : i < m := Nat.lt_of_succ_lt hi
    have hslot : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by
      have := Nat.mod_lt i (by decide : 0 < 4)
      omega
    rcases hslot with h0 | h1 | h2 | h3
    · have hnext := (mod_step i 0 h0 (by decide)).1
      have hdiv := (mod_step i 0 h0 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 0 := by
        apply Fin.ext
        simp [slot, h0, Fin.val_zero]
      have hsR : slot ⟨i + 1, hi⟩ = 1 := by
        apply Fin.ext
        simp [slot, hnext, fin4 1 (by decide : 1 < 4)]
      unfold img
      rw [hsL, hsR, hb]
      exact (hstep (block ⟨i, hi0⟩)).1
    · have hnext := (mod_step i 1 h1 (by decide)).1
      have hdiv := (mod_step i 1 h1 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 1 := by
        apply Fin.ext
        simp [slot, h1, fin4 1 (by decide : 1 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 2 := by
        apply Fin.ext
        simp [slot, hnext, fin4 2 (by decide : 2 < 4)]
      unfold img
      rw [hsL, hsR, hb]
      exact (hstep (block ⟨i, hi0⟩)).2.1
    · have hnext := (mod_step i 2 h2 (by decide)).1
      have hdiv := (mod_step i 2 h2 (by decide)).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      have hsL : slot ⟨i, hi0⟩ = 2 := by
        apply Fin.ext
        simp [slot, h2, fin4 2 (by decide : 2 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 3 := by
        apply Fin.ext
        simp [slot, hnext, fin4 3 (by decide : 3 < 4)]
      unfold img
      rw [hsL, hsR, hb]
      exact (hstep (block ⟨i, hi0⟩)).2.2.1
    · have hnext := (mod_carry i h3).1
      have hdiv := (mod_carry i h3).2
      have hq : i / 4 + 1 < n := by
        have hlt : (i + 1) / 4 < n := b_of (i + 1) hi
        rw [hdiv] at hlt
        exact hlt
      have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
      have hblock : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add, one_val]
        simp [block, hdiv, Nat.mod_eq_of_lt hq]
      have hsL : slot ⟨i, hi0⟩ = 3 := by
        apply Fin.ext
        simp [slot, h3, fin4 3 (by decide : 3 < 4)]
      have hsR : slot ⟨i + 1, hi⟩ = 0 := by
        apply Fin.ext
        simp [slot, hnext, Fin.val_zero]
      unfold img
      rw [hsL, hsR, hblock]
      exact (hstep (block ⟨i, hi0⟩)).2.2.2
  have hlastMod : (m - 1) % 4 = 3 := by
    have hform : m - 1 = 4 * (n - 1) + 3 := by simp [m]; omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 3 < 4)]
  have hlastDiv : (m - 1) / 4 = n - 1 := by
    have hform : m - 1 = 4 * (n - 1) + 3 := by simp [m]; omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 3 (n - 1) (by decide : 0 < 4),
      Nat.div_eq_of_lt (by decide : 3 < 4), Nat.zero_add]
  have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, one_val]
    have hlast : ((⟨n - 1, by omega⟩ : Fin n).1) = n - 1 := rfl
    rw [hlast]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self, Fin.val_zero]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hsL : slot ⟨m - 1, by omega⟩ = 3 := by
      apply Fin.ext
      simp [slot, hlastMod, fin4 3 (by decide : 3 < 4)]
    have hbL : block ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      simp [block, hlastDiv]
    have hsR : slot ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [slot, Fin.val_zero]
    have hbR : block ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [block, Fin.val_zero]
    unfold img
    rw [hsL, hbL, hsR, hbR]
    have hlast : G.Adj (f ⟨n - 1, by omega⟩ 3) (f (⟨n - 1, by omega⟩ + 1) 0) :=
      (hstep ⟨n - 1, by omega⟩).2.2.2
    have hv : f (⟨n - 1, by omega⟩ + 1) 0 = f 0 0 := by rw [hwrap]
    exact hv ▸ hlast
  have hinjImg : Function.Injective img := by
    intro a b heq
    by_cases hb : block a = block b
    · by_cases hs : slot a = slot b
      · apply Fin.ext
        have hv1 : a.1 / 4 = b.1 / 4 := by simpa [block] using congrArg Fin.val hb
        have hv2 : a.1 % 4 = b.1 % 4 := by simpa [slot] using congrArg Fin.val hs
        have hrecon (t : ℕ) : t = 4 * (t / 4) + t % 4 := (Nat.div_add_mod t 4).symm
        rw [hrecon a.1, hrecon b.1, hv1, hv2]
      · exact (hinj (block a) (block b) (slot a) (slot b) (Or.inr hs) heq).elim
    · exact (hinj (block a) (block b) (slot a) (slot b) (Or.inl hb) heq).elim
  let l := List.ofFn img
  have hne : l ≠ [] := by
    intro hempty
    have := List.ofFn_eq_nil_iff.mp hempty
    omega
  have nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hinjImg
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa using hadj i hi
  have hlong : 3 ≤ l.length := by simp [l, hm]
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = img ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using hcloseImg
  obtain ⟨path, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
  refine ⟨k + 2, l.head hne, path, by omega, hp, ?_⟩
  rw [hpl, List.length_ofFn]
  simp only [m, n]
  have h4 : (4 : ℕ) = 2 ^ 2 := by decide
  rw [h4, ← Nat.pow_add, Nat.add_comm]

theorem dyadic_of_eighth
    {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (eighth : ∃ k : ℕ, 1 ≤ k ∧ ∃ f : (Fin (2 ^ k) → Fin 8 → V),
      (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
      ∀ i, (∀ r : Fin 7, G.Adj (f i r.castSucc) (f i r.succ)) ∧
        G.Adj (f i 7) (f (i + 1) 0)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨k, hk, rest⟩ := eighth
  obtain ⟨f, hinj, hstep⟩ := rest
  let n := 2 ^ k
  have h1n : 1 < n := by
    have h2 : (2 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
    have h2n : (2 : ℕ) ≤ n := by simpa [n] using h2
    omega
  haveI : NeZero n := ⟨by omega⟩
  let m := 8 * n
  have hm : 3 ≤ m := by simp [m, n]; omega
  have b_of (j : ℕ) (hj : j < m) : j / 8 < n :=
    Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin n := ⟨j.1 / 8, b_of j.1 j.2⟩
  let slot (j : Fin m) : Fin 8 := ⟨j.1 % 8, Nat.mod_lt j.1 (by decide : 0 < 8)⟩
  let img : Fin m → V := fun j => f (block j) (slot j)
  have idx_form (i : ℕ) : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
  have mod_step (i r : ℕ) (hr : i % 8 = r) (hr7 : r < 7) :
      (i + 1) % 8 = r + 1 ∧ (i + 1) / 8 = i / 8 := by
    have hform : i + 1 = 8 * (i / 8) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 8)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 8) (by decide : 0 < 8),
        Nat.div_eq_of_lt (by omega : r + 1 < 8), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 8 = 7) :
      (i + 1) % 8 = 0 ∧ (i + 1) / 8 = i / 8 + 1 := by
    have hform : i + 1 = 8 * (i / 8 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 8)]
  have fin8 (r : ℕ) (hr : r < 8) : ((⟨r, hr⟩ : Fin 8).1) = r := rfl
  have hadj (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hi0 : i < m := Nat.lt_of_succ_lt hi
    by_cases hcarry : i % 8 = 7
    · have hnext := (mod_carry i hcarry).1
      have hdiv := (mod_carry i hcarry).2
      have hq : i / 8 + 1 < n := by
        have hlt : (i + 1) / 8 < n := b_of (i + 1) hi
        rw [hdiv] at hlt
        exact hlt
      have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
      have hblock : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add, one_val]
        simp [block, hdiv, Nat.mod_eq_of_lt hq]
      have hsL : slot ⟨i, hi0⟩ = 7 := by
        apply Fin.ext
        simp [slot, hcarry, fin8 7 (by decide : 7 < 8)]
      have hsR : slot ⟨i + 1, hi⟩ = 0 := by
        apply Fin.ext
        simp [slot, hnext, Fin.val_zero]
      unfold img
      rw [hsL, hsR, hblock]
      exact (hstep (block ⟨i, hi0⟩)).2
    · have hr7 : i % 8 < 7 := by
        have := Nat.mod_lt i (by decide : 0 < 8)
        omega
      have hnext := (mod_step i (i % 8) rfl hr7).1
      have hdiv := (mod_step i (i % 8) rfl hr7).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      let r : Fin 7 := ⟨i % 8, hr7⟩
      have hsL : slot ⟨i, hi0⟩ = r.castSucc := by
        apply Fin.ext
        simp only [slot]
        rw [Fin.val_castSucc]
      have hsR : slot ⟨i + 1, hi⟩ = r.succ := by
        apply Fin.ext
        simp only [slot]
        rw [Fin.val_succ, hnext]
      unfold img
      rw [hsL, hsR, hb]
      exact (hstep (block ⟨i, hi0⟩)).1 r
  have hlastMod : (m - 1) % 8 = 7 := by
    have hform : m - 1 = 8 * (n - 1) + 7 := by simp [m]; omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 7 < 8)]
  have hlastDiv : (m - 1) / 8 = n - 1 := by
    have hform : m - 1 = 8 * (n - 1) + 7 := by simp [m]; omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 7 (n - 1) (by decide : 0 < 8),
      Nat.div_eq_of_lt (by decide : 7 < 8), Nat.zero_add]
  have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, one_val]
    have hlast : ((⟨n - 1, by omega⟩ : Fin n).1) = n - 1 := rfl
    rw [hlast]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self, Fin.val_zero]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hsL : slot ⟨m - 1, by omega⟩ = 7 := by
      apply Fin.ext
      simp [slot, hlastMod, fin8 7 (by decide : 7 < 8)]
    have hbL : block ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      simp [block, hlastDiv]
    have hsR : slot ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [slot, Fin.val_zero]
    have hbR : block ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [block, Fin.val_zero]
    unfold img
    rw [hsL, hbL, hsR, hbR]
    have hlast : G.Adj (f ⟨n - 1, by omega⟩ 7) (f (⟨n - 1, by omega⟩ + 1) 0) :=
      (hstep ⟨n - 1, by omega⟩).2
    have hv : f (⟨n - 1, by omega⟩ + 1) 0 = f 0 0 := by rw [hwrap]
    exact hv ▸ hlast
  have hinjImg : Function.Injective img := by
    intro a b heq
    have h := hinj (block a) (block b) (slot a) (slot b) heq
    apply Fin.ext
    have hv1 : a.1 / 8 = b.1 / 8 := by simpa [block] using congrArg Fin.val h.1
    have hv2 : a.1 % 8 = b.1 % 8 := by simpa [slot] using congrArg Fin.val h.2
    have hrecon (t : ℕ) : t = 8 * (t / 8) + t % 8 := (Nat.div_add_mod t 8).symm
    rw [hrecon a.1, hrecon b.1, hv1, hv2]
  let l := List.ofFn img
  have hne : l ≠ [] := by
    intro hempty
    have := List.ofFn_eq_nil_iff.mp hempty
    omega
  have nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hinjImg
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa using hadj i hi
  have hlong : 3 ≤ l.length := by simp [l, hm]
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = img ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using hcloseImg
  obtain ⟨path, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
  refine ⟨k + 3, l.head hne, path, by omega, hp, ?_⟩
  rw [hpl, List.length_ofFn]
  simp only [m, n]
  have h8 : (8 : ℕ) = 2 ^ 3 := by decide
  rw [h8, ← Nat.pow_add, Nat.add_comm]

theorem dyadic_of_sixteenth
    {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    (sixteenth : ∃ k : ℕ, 1 ≤ k ∧ ∃ f : (Fin (2 ^ k) → Fin 16 → V),
      (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
      ∀ i, (∀ r : Fin 15, G.Adj (f i r.castSucc) (f i r.succ)) ∧
        G.Adj (f i 15) (f (i + 1) 0)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨k, hk, rest⟩ := sixteenth
  obtain ⟨f, hinj, hstep⟩ := rest
  let n := 2 ^ k
  have h1n : 1 < n := by
    have h2 : (2 : ℕ) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
    have h2n : (2 : ℕ) ≤ n := by simpa [n] using h2
    omega
  haveI : NeZero n := ⟨by omega⟩
  let m := 16 * n
  have hm : 3 ≤ m := by simp [m, n]; omega
  have b_of (j : ℕ) (hj : j < m) : j / 16 < n :=
    Nat.div_lt_of_lt_mul (by simpa [m] using hj)
  let block (j : Fin m) : Fin n := ⟨j.1 / 16, b_of j.1 j.2⟩
  let slot (j : Fin m) : Fin 16 := ⟨j.1 % 16, Nat.mod_lt j.1 (by decide : 0 < 16)⟩
  let img : Fin m → V := fun j => f (block j) (slot j)
  have idx_form (i : ℕ) : i = 16 * (i / 16) + i % 16 := (Nat.div_add_mod i 16).symm
  have mod_step (i r : ℕ) (hr : i % 16 = r) (hr7 : r < 15) :
      (i + 1) % 16 = r + 1 ∧ (i + 1) / 16 = i / 16 := by
    have hform : i + 1 = 16 * (i / 16) + (r + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega : r + 1 < 16)]
    · rw [hform, Nat.add_comm, Nat.add_mul_div_left (r + 1) (i / 16) (by decide : 0 < 16),
        Nat.div_eq_of_lt (by omega : r + 1 < 16), Nat.zero_add]
  have mod_carry (i : ℕ) (hr : i % 16 = 15) :
      (i + 1) % 16 = 0 ∧ (i + 1) / 16 = i / 16 + 1 := by
    have hform : i + 1 = 16 * (i / 16 + 1) := by
      have h := idx_form i
      omega
    refine ⟨?_, ?_⟩
    · rw [hform, Nat.mul_mod_right]
    · rw [hform, Nat.mul_div_cancel_left _ (by decide : 0 < 16)]
  have fin16 (r : ℕ) (hr : r < 16) : ((⟨r, hr⟩ : Fin 16).1) = r := rfl
  have hadj (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    have hi0 : i < m := Nat.lt_of_succ_lt hi
    by_cases hcarry : i % 16 = 15
    · have hnext := (mod_carry i hcarry).1
      have hdiv := (mod_carry i hcarry).2
      have hq : i / 16 + 1 < n := by
        have hlt : (i + 1) / 16 < n := b_of (i + 1) hi
        rw [hdiv] at hlt
        exact hlt
      have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
      have hblock : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ + 1 := by
        apply Fin.ext
        rw [Fin.val_add, one_val]
        simp [block, hdiv, Nat.mod_eq_of_lt hq]
      have hsL : slot ⟨i, hi0⟩ = 15 := by
        apply Fin.ext
        simp [slot, hcarry, fin16 15 (by decide : 15 < 16)]
      have hsR : slot ⟨i + 1, hi⟩ = 0 := by
        apply Fin.ext
        simp [slot, hnext, Fin.val_zero]
      unfold img
      rw [hsL, hsR, hblock]
      exact (hstep (block ⟨i, hi0⟩)).2
    · have hr7 : i % 16 < 15 := by
        have := Nat.mod_lt i (by decide : 0 < 16)
        omega
      have hnext := (mod_step i (i % 16) rfl hr7).1
      have hdiv := (mod_step i (i % 16) rfl hr7).2
      have hb : block ⟨i + 1, hi⟩ = block ⟨i, hi0⟩ := Fin.ext (by simp [block, hdiv])
      let r : Fin 15 := ⟨i % 16, hr7⟩
      have hsL : slot ⟨i, hi0⟩ = r.castSucc := by
        apply Fin.ext
        simp only [slot]
        rw [Fin.val_castSucc]
      have hsR : slot ⟨i + 1, hi⟩ = r.succ := by
        apply Fin.ext
        simp only [slot]
        rw [Fin.val_succ, hnext]
      unfold img
      rw [hsL, hsR, hb]
      exact (hstep (block ⟨i, hi0⟩)).1 r
  have hlastMod : (m - 1) % 16 = 15 := by
    have hform : m - 1 = 16 * (n - 1) + 15 := by simp [m]; omega
    rw [hform, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by decide : 15 < 16)]
  have hlastDiv : (m - 1) / 16 = n - 1 := by
    have hform : m - 1 = 16 * (n - 1) + 15 := by simp [m]; omega
    rw [hform, Nat.add_comm, Nat.add_mul_div_left 15 (n - 1) (by decide : 0 < 16),
      Nat.div_eq_of_lt (by decide : 15 < 16), Nat.zero_add]
  have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt h1n
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, one_val]
    have hlast : ((⟨n - 1, by omega⟩ : Fin n).1) = n - 1 := rfl
    rw [hlast]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self, Fin.val_zero]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hsL : slot ⟨m - 1, by omega⟩ = 15 := by
      apply Fin.ext
      simp [slot, hlastMod, fin16 15 (by decide : 15 < 16)]
    have hbL : block ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := by
      apply Fin.ext
      simp [block, hlastDiv]
    have hsR : slot ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [slot, Fin.val_zero]
    have hbR : block ⟨0, by omega⟩ = 0 := by
      apply Fin.ext
      simp [block, Fin.val_zero]
    unfold img
    rw [hsL, hbL, hsR, hbR]
    have hlast : G.Adj (f ⟨n - 1, by omega⟩ 15) (f (⟨n - 1, by omega⟩ + 1) 0) :=
      (hstep ⟨n - 1, by omega⟩).2
    have hv : f (⟨n - 1, by omega⟩ + 1) 0 = f 0 0 := by rw [hwrap]
    exact hv ▸ hlast
  have hinjImg : Function.Injective img := by
    intro a b heq
    have h := hinj (block a) (block b) (slot a) (slot b) heq
    apply Fin.ext
    have hv1 : a.1 / 16 = b.1 / 16 := by simpa [block] using congrArg Fin.val h.1
    have hv2 : a.1 % 16 = b.1 % 16 := by simpa [slot] using congrArg Fin.val h.2
    have hrecon (t : ℕ) : t = 16 * (t / 16) + t % 16 := (Nat.div_add_mod t 16).symm
    rw [hrecon a.1, hrecon b.1, hv1, hv2]
  let l := List.ofFn img
  have hne : l ≠ [] := by
    intro hempty
    have := List.ofFn_eq_nil_iff.mp hempty
    omega
  have nodup : l.Nodup := by
    rw [List.nodup_ofFn]
    exact hinjImg
  have chain : l.IsChain G.Adj := by
    rw [List.isChain_ofFn]
    intro i hi
    simpa using hadj i hi
  have hlong : 3 ≤ l.length := by simp [l, hm]
  have hclose : G.Adj (l.getLast hne) (l.head hne) := by
    have hlast : l.getLast hne = img ⟨m - 1, by omega⟩ := by
      simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
    have hhead : l.head hne = img ⟨0, by omega⟩ := by
      simp [l, List.head_eq_getElem, List.getElem_ofFn]
    simpa [hlast, hhead] using hcloseImg
  obtain ⟨path, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
  refine ⟨k + 4, l.head hne, path, by omega, hp, ?_⟩
  rw [hpl, List.length_ofFn]
  simp only [m, n]
  have h8 : (16 : ℕ) = 2 ^ 4 := by decide
  rw [h8, ← Nat.pow_add, Nat.add_comm]

/-- Consecutive higher-degree vertices on a cycle of length 2^k, k at least 4,
joined by degree-three vertices, give a cycle of length 2^(k+1). -/
theorem dyadic_of_witness_cycle
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3)
    (cycle : ∃ k : ℕ, 4 ≤ k ∧ ∃ w : (Fin (2 ^ k) → V),
      (∀ i, 3 < G.degree (w i)) ∧ (∀ i j, i ≠ j → w i ≠ w j) ∧
      ∀ i, ∃ u, G.degree u = 3 ∧ G.Adj (w i) u ∧ G.Adj (w (i + 1)) u) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨k, hk, rest⟩ := cycle
  obtain ⟨w, hdeg, hinjW, hstep⟩ := rest
  let n := 2 ^ k
  have h16 : 16 ≤ n := by
    have hpow : (16 : ℕ) = 2 ^ 4 := by decide
    simpa [n, hpow] using Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hk
  haveI : NeZero n := ⟨by omega⟩
  have onlyTwo (u x y : V) (hu : G.degree u = 3)
      (hx : G.Adj u x) (hy : G.Adj u y) (hne : x ≠ y)
      (hxh : 3 < G.degree x) (hyh : 3 < G.degree y)
      (z : V) (hz : G.Adj u z) (hzh : 3 < G.degree z) : z = x ∨ z = y := by
    obtain ⟨p, hp, hpd⟩ := vertexCondition u
    have hpx : p ≠ x := by intro h; rw [h] at hpd; omega
    have hpy : p ≠ y := by intro h; rw [h] at hpd; omega
    have hpz : p ≠ z := by intro h; rw [h] at hpd; omega
    have hxmem : x ∈ G.neighborFinset u := (G.mem_neighborFinset u x).mpr hx
    have hymem : y ∈ G.neighborFinset u := (G.mem_neighborFinset u y).mpr hy
    have hpmem : p ∈ G.neighborFinset u := (G.mem_neighborFinset u p).mpr hp
    have hy_not : y ∉ ({p} : Finset V) := by
      intro h
      simp only [mem_singleton] at h
      exact hpy h.symm
    have hx_not : x ∉ ({y, p} : Finset V) := by
      intro h
      simp only [mem_insert, mem_singleton] at h
      rcases h with h | h
      · exact hne h
      · exact hpx h.symm
    have hcard : #({x, y, p} : Finset V) = 3 := by
      rw [card_insert_of_notMem hx_not, card_insert_of_notMem hy_not, card_singleton]
    have hsub : ({x, y, p} : Finset V) ⊆ G.neighborFinset u := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rcases ht with rfl | rfl | rfl
      · exact hxmem
      · exact hymem
      · exact hpmem
    have hN : #(G.neighborFinset u) = 3 := by
      rw [card_neighborFinset_eq_degree, hu]
    have hle3 : #(G.neighborFinset u) ≤ #({x, y, p} : Finset V) := by
      rw [hN, hcard]
    have heqSet : ({x, y, p} : Finset V) = G.neighborFinset u :=
      eq_of_subset_of_card_le hsub hle3
    have hzmem : z ∈ G.neighborFinset u := (G.mem_neighborFinset u z).mpr hz
    rw [← heqSet] at hzmem
    simp only [mem_insert, mem_singleton] at hzmem
    rcases hzmem with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (hpz rfl).elim
  have one_val : ((1 : Fin n).1) = 1 := Nat.mod_eq_of_lt (by omega : 1 < n)
  have succ_ne (i : Fin n) : i ≠ i + 1 := by
    intro h
    have hv := congrArg Fin.val h
    rw [Fin.val_add, one_val] at hv
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      omega
    · have heq : i.1 + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self] at hv
      omega
  have ends (i : Fin n) : w i ≠ w (i + 1) := hinjW i (i + 1) (succ_ne i)
  have no_swap (i j : Fin n) (hj : j = i + 1) (hback : j + 1 = i) : False := by
    have hv := congrArg Fin.val hback
    rw [hj, Fin.val_add, Fin.val_add, one_val] at hv
    by_cases hlt : i.1 + 1 < n
    · rw [Nat.mod_eq_of_lt hlt] at hv
      by_cases hlt2 : i.1 + 1 + 1 < n
      · rw [Nat.mod_eq_of_lt hlt2] at hv
        omega
      · have heq : i.1 + 2 = n := by omega
        rw [heq, Nat.mod_self] at hv
        omega
    · have heq : i.1 + 1 = n := by have := i.isLt; omega
      rw [heq, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < n)] at hv
      omega
  let wit (i : Fin n) : V := Classical.choose (hstep i)
  have wspec (i : Fin n) :
      G.degree (wit i) = 3 ∧ G.Adj (wit i) (w i) ∧ G.Adj (wit i) (w (i + 1)) := by
    have h := Classical.choose_spec (hstep i)
    exact ⟨h.1, h.2.1.symm, h.2.2.symm⟩
  have wit_index (i j : Fin n) (hu : wit i = wit j) : i = j := by
    have hx : G.Adj (wit j) (w i) := by rw [← hu]; exact (wspec i).2.1
    have hy : G.Adj (wit j) (w (i + 1)) := by rw [← hu]; exact (wspec i).2.2
    have hj1 := onlyTwo (wit j) (w i) (w (i + 1)) (wspec j).1 hx hy (ends i)
      (hdeg i) (hdeg (i + 1)) (w j) (wspec j).2.1 (hdeg j)
    have hj2 := onlyTwo (wit j) (w i) (w (i + 1)) (wspec j).1 hx hy (ends i)
      (hdeg i) (hdeg (i + 1)) (w (j + 1)) (wspec j).2.2 (hdeg (j + 1))
    have eq_of_w {a b : Fin n} (h : w a = w b) : a = b := by
      by_cases hab : a = b
      · exact hab
      · exact (hinjW a b hab h).elim
    rcases hj1 with hj1 | hj1 <;> rcases hj2 with hj2 | hj2
    · exact (ends j (hj1.trans hj2.symm)).elim
    · exact (eq_of_w hj1).symm
    · exact (no_swap i j (eq_of_w hj1) (eq_of_w hj2)).elim
    · exact (ends j (hj1.trans hj2.symm)).elim
  let m := 2 * n
  have even_mul (i : ℕ) (h : i % 2 = 0) : i = 2 * (i / 2) := by
    have hmod := Nat.div_add_mod i 2
    rw [h, Nat.add_zero] at hmod
    exact hmod.symm
  have odd_mul (i : ℕ) (h : i % 2 = 1) : i = 2 * (i / 2) + 1 := by
    have hmod := Nat.div_add_mod i 2
    rw [h] at hmod
    exact hmod.symm
  have even_form (i : ℕ) (h : i % 2 = 0) : i + 1 = 1 + 2 * (i / 2) := by
    have hi := even_mul i h
    conv_lhs => rw [hi]
    exact Nat.add_comm _ _
  have odd_form (i : ℕ) (h : i % 2 = 1) : i + 1 = 2 * (i / 2 + 1) := by
    have hi := odd_mul i h
    conv_lhs => rw [hi]
    calc 2 * (i / 2) + 1 + 1 = 2 * (i / 2) + 2 := by omega
      _ = 2 * (i / 2) + 2 * 1 := by omega
      _ = 2 * (i / 2 + 1) := by rw [← Nat.mul_add]
  have even_succ (i : ℕ) (h : i % 2 = 0) : (i + 1) / 2 = i / 2 := by
    rw [even_form i h, Nat.add_mul_div_left 1 (i / 2) (by decide : 0 < 2)]
    simp
  have odd_succ (i : ℕ) (h : i % 2 = 1) : (i + 1) / 2 = i / 2 + 1 := by
    rw [odd_form i h, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  have div_lt (i : ℕ) (hi : i < m) : i / 2 < n := by
    have hi' : i < 2 * n := by simpa [m] using hi
    exact Nat.div_lt_of_lt_mul hi'
  let half (j : Fin m) : Fin n := ⟨j.1 / 2, div_lt j.1 j.2⟩
  let img : Fin m → V := fun j =>
    if j.1 % 2 = 0 then w (half j) else wit (half j)
  have step_nat (i : Fin n) (hlt : i.1 + 1 < n) : i + 1 = ⟨i.1 + 1, hlt⟩ := by
    apply Fin.ext
    rw [Fin.val_add, one_val, Nat.mod_eq_of_lt hlt]
  have build {t : ℕ} (ht : 3 ≤ t) (f : Fin t → V)
      (adj : ∀ i : ℕ, (hi : i + 1 < t) →
        G.Adj (f ⟨i, Nat.lt_of_succ_lt hi⟩) (f ⟨i + 1, hi⟩))
      (close : G.Adj (f ⟨t - 1, by omega⟩) (f ⟨0, by omega⟩))
      (inj : Function.Injective f) :
      ∃ (v0 : V) (p : G.Walk v0 v0), p.IsCycle ∧ p.length = t := by
    let l := List.ofFn f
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
    have hlong : 3 ≤ l.length := by simp [l, ht]
    have hclose : G.Adj (l.getLast hne) (l.head hne) := by
      have hlast : l.getLast hne = f ⟨t - 1, by omega⟩ := by
        simp [l, List.getLast_eq_getElem, List.getElem_ofFn]
      have hhead : l.head hne = f ⟨0, by omega⟩ := by
        simp [l, List.head_eq_getElem, List.getElem_ofFn]
      simpa [hlast, hhead] using close
    obtain ⟨p, hp, hpl⟩ := cycle_of_chain l hne nodup chain hlong hclose
    refine ⟨l.head hne, p, hp, ?_⟩
    rw [hpl]
    simp [l]
  have hadjImg (i : ℕ) (hi : i + 1 < m) :
      G.Adj (img ⟨i, Nat.lt_of_succ_lt hi⟩) (img ⟨i + 1, hi⟩) := by
    rcases Nat.mod_two_eq_zero_or_one i with h | h
    · have hmod : (i + 1) % 2 = 1 := by
        rw [even_form i h]
        simpa using (Nat.add_mul_mod_self_left 1 2 (i / 2))
      have hne : (i + 1) % 2 ≠ 0 := by rw [hmod]; decide
      have hdiv : (i + 1) / 2 = i / 2 := even_succ i h
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ = w ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_pos h]
      have hright : img ⟨i + 1, hi⟩ = wit ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        simp [img, half, if_neg hne, hdiv]
      rw [hleft, hright]
      exact ((wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.1).symm
    · have hmod : (i + 1) % 2 = 0 := by
        rw [odd_form i h, Nat.mul_mod_right]
      have hdiv : (i + 1) / 2 = i / 2 + 1 := odd_succ i h
      have hlt : i / 2 + 1 < n := by
        rw [← hdiv]
        exact div_lt (i + 1) hi
      have hleft : img ⟨i, Nat.lt_of_succ_lt hi⟩ =
          wit ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ := by
        have hne : i % 2 ≠ 0 := by rw [h]; decide
        simp [img, half, if_neg hne]
      have hright : img ⟨i + 1, hi⟩ = w ⟨i / 2 + 1, hlt⟩ := by
        simp [img, half, if_pos hmod, hdiv]
      have hfin : (⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ : Fin n) + 1 = ⟨i / 2 + 1, hlt⟩ :=
        step_nat ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩ hlt
      rw [hleft, hright, ← hfin]
      exact (wspec ⟨i / 2, div_lt i (Nat.lt_of_succ_lt hi)⟩).2.2
  have hlastOdd : (m - 1) % 2 = 1 := by
    have hm0 : m % 2 = 0 := by simp [m, Nat.mul_mod_right]
    have hpred : m = m - 1 + 1 := by omega
    have hmod : ((m - 1) % 2 + 1) % 2 = 0 := by
      have hsum' : ((m - 1) % 2 + 1 % 2) % 2 = (m - 1 + 1) % 2 := by
        rw [Nat.add_mod]
        simp
      rw [← hpred, hm0] at hsum'
      simpa using hsum'
    rcases Nat.mod_two_eq_zero_or_one (m - 1) with h | h
    · exfalso
      simp [h] at hmod
    · exact h
  have hhalfLast : (m - 1) / 2 = n - 1 := by
    have hform : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    have hm1 : m - 1 = 2 * (n - 1) + 1 := by simpa [m] using hform
    rw [hm1, Nat.add_comm, Nat.add_mul_div_left 1 (n - 1) (by decide : 0 < 2)]
    simp
  have hwrap : (⟨n - 1, by omega⟩ : Fin n) + 1 = 0 := by
    apply Fin.ext
    rw [Fin.val_add, one_val]
    have hlast : ((⟨n - 1, by omega⟩ : Fin n).1) = n - 1 := rfl
    rw [hlast]
    have hsum : n - 1 + 1 = n := by omega
    rw [hsum, Nat.mod_self, Fin.val_zero]
  have hcloseImg : G.Adj (img ⟨m - 1, by omega⟩) (img ⟨0, by omega⟩) := by
    have hne : (m - 1) % 2 ≠ 0 := by rw [hlastOdd]; decide
    have hlast : img ⟨m - 1, by omega⟩ = wit ⟨n - 1, by omega⟩ := by
      have hhalf : half ⟨m - 1, by omega⟩ = ⟨n - 1, by omega⟩ := Fin.ext hhalfLast
      simp [img, if_neg hne, hhalf]
    have hhead : img ⟨0, by omega⟩ = w 0 := by
      have hzero : half ⟨0, by omega⟩ = 0 := by
        apply Fin.ext
        change (0 : ℕ) / 2 = 0
        decide
      simp [img, half, if_pos (by decide : (0 : ℕ) % 2 = 0), hzero]
    have hspec := (wspec ⟨n - 1, by omega⟩).2.2
    rw [hwrap] at hspec
    rw [hlast, hhead]
    exact hspec
  have hinj : Function.Injective img := by
    intro a b heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with ha | ha <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with hb | hb
    · have hverts : w (half a) = w (half b) := by
        have himga : img a = w (half a) := by
          unfold img
          rw [if_pos ha]
        have himgb : img b = w (half b) := by
          unfold img
          rw [if_pos hb]
        rw [← himga, ← himgb]
        exact heq
      have hhalf : half a = half b := by
        by_cases hne : half a = half b
        · exact hne
        · exact (hinjW (half a) (half b) hne hverts).elim
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hhalf
      rw [even_mul a.1 ha, even_mul b.1 hb, hdiv]
    · have hhighA : 3 < G.degree (img a) := by
        have himg : img a = w (half a) := by
          unfold img
          rw [if_pos ha]
        rw [himg]
        exact hdeg (half a)
      have hlow : G.degree (img b) = 3 := by
        have hne : b.1 % 2 ≠ 0 := by rw [hb]; decide
        have himg : img b = wit (half b) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half b)).1
      rw [heq] at hhighA
      omega
    · have hlow : G.degree (img a) = 3 := by
        have hne : a.1 % 2 ≠ 0 := by rw [ha]; decide
        have himg : img a = wit (half a) := by
          unfold img
          rw [if_neg hne]
        rw [himg]
        exact (wspec (half a)).1
      have hhighB : 3 < G.degree (img b) := by
        have himg : img b = w (half b) := by
          unfold img
          rw [if_pos hb]
        rw [himg]
        exact hdeg (half b)
      rw [heq] at hlow
      omega
    · have hneA : a.1 % 2 ≠ 0 := by rw [ha]; decide
      have hneB : b.1 % 2 ≠ 0 := by rw [hb]; decide
      have hu : wit (half a) = wit (half b) := by
        have himga : img a = wit (half a) := by
          unfold img
          rw [if_neg hneA]
        have himgb : img b = wit (half b) := by
          unfold img
          rw [if_neg hneB]
        rw [← himga, ← himgb]
        exact heq
      have hidx : half a = half b := wit_index (half a) (half b) hu
      apply Fin.ext
      have hdiv : a.1 / 2 = b.1 / 2 := congrArg Fin.val hidx
      rw [odd_mul a.1 ha, odd_mul b.1 hb, hdiv]
  have hm3 : 3 ≤ m := by omega
  obtain ⟨v0, path, hp, hpl⟩ := build hm3 img hadjImg hcloseImg hinj
  refine ⟨k + 1, v0, path, by omega, hp, ?_⟩
  rw [hpl, show m = 2 * n by simp [m], show n = 2 ^ k by simp [n], Nat.pow_succ, Nat.mul_comm]

/-- A proper induced subgraph of minimum degree at least three is strictly smaller,
so a dyadic cycle there is a dyadic cycle of the original graph. -/
theorem dyadic_of_induced_core {n : ℕ}
    (ih : ∀ m < n, ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj],
      Fintype.card W + H.edgeFinset.card = m → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (w : W) (c : H.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (measure : Fintype.card V + G.edgeFinset.card = n)
    (core : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
      ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨S, hsome, hother, hdeg⟩ := core
  obtain ⟨x0, hx0⟩ := hsome
  obtain ⟨z, hz⟩ := hother
  let T : Set V := S
  let H := G.induce T
  haveI : Nonempty T := ⟨⟨x0, hx0⟩⟩
  have minimumH : 3 ≤ H.minDegree := by
    apply H.le_minDegree_of_forall_le_degree
    intro x
    obtain ⟨a, b, c, hab, hac, hbc, hxa, hxb, hxc, ha, hb, hc⟩ := hdeg x.1 x.2
    have hb_not : (⟨b, hb⟩ : T) ∉ ({⟨c, hc⟩} : Finset T) := by
      intro hmem
      simp only [mem_singleton] at hmem
      exact hbc (congrArg Subtype.val hmem)
    have ha_not : (⟨a, ha⟩ : T) ∉ ({⟨b, hb⟩, ⟨c, hc⟩} : Finset T) := by
      intro hmem
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with hmem | hmem
      · exact hab (congrArg Subtype.val hmem)
      · exact hac (congrArg Subtype.val hmem)
    have hcard : #({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset T) = 3 := by
      rw [card_insert_of_notMem ha_not, card_insert_of_notMem hb_not, card_singleton]
    have hsub : ({⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩} : Finset T) ⊆ H.neighborFinset x := by
      intro t ht
      simp only [mem_insert, mem_singleton] at ht
      rw [mem_neighborFinset]
      rcases ht with rfl | rfl | rfl
      · exact hxa
      · exact hxb
      · exact hxc
    have hle : 3 ≤ #(H.neighborFinset x) := by
      rw [← hcard]
      exact card_le_card hsub
    rwa [card_neighborFinset_eq_degree] at hle
  have hv : Fintype.card T < Fintype.card V :=
    Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
      (b := z) (fun ⟨x, eq⟩ => hz (eq ▸ x.property))
  have he : H.edgeFinset.card ≤ G.edgeFinset.card := by
    refine Finset.card_le_card_of_injOn (fun e => Sym2.map Subtype.val e) ?_ ?_
    · intro e hemem
      rw [Finset.mem_coe, SimpleGraph.mem_edgeFinset] at hemem ⊢
      exact Sym2.inductionOn
        (f := fun e => e ∈ H.edgeSet → Sym2.map Subtype.val e ∈ G.edgeSet) e
        (fun x y hxy => by
          rw [Sym2.map_mk, SimpleGraph.mem_edgeSet]
          exact induce_adj.mp hxy) hemem
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
  have smaller : Fintype.card T + H.edgeFinset.card < n := by
    have hsum : Fintype.card T + H.edgeFinset.card < Fintype.card V + G.edgeFinset.card := by
      omega
    rwa [measure] at hsum
  obtain ⟨k, v, c, hk, hc, hl⟩ := ih _ smaller T H rfl minimumH
  let lift : H →g G := ⟨Subtype.val, fun h => h⟩
  exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩

theorem solve_restricted (cubic : H1) (mixed : H2) (triangleCase : H3) (n : ℕ) :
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
                · by_cases sharedArc : ∃ (m a b k : ℕ) (u : V) (c1 c2 : G.Walk u u),
                      1 ≤ m ∧ 1 ≤ a ∧ 1 ≤ b ∧ 2 ≤ k ∧ a+b = 2^k ∧
                      c1.IsCycle ∧ c2.IsCycle ∧
                      c1.length = a+m ∧ c2.length = b+m ∧
                      c1.getVert m = c2.getVert m ∧
                      (c1.drop m).support.tail.Disjoint (c2.drop m).reverse.support.tail
                  · obtain ⟨m, a, b, k, u, c1, c2, hm, ha, hb, hk, hab, hc1, hc2, h1, h2, hvert,
                      hdisj⟩ := sharedArc
                    obtain ⟨w, p, hp, hl⟩ :=
                      dyadic_of_shared_arc hc1 hc2 m a b k hm ha hb hk hab h1 h2 hvert hdisj
                    refine ⟨k, w, p, hk, hp, hl⟩
                  · by_cases uniform : ∀ v, G.degree v = 3
                    · by_cases covered : ∀ v, ∃ a b, G.Adj v a ∧ G.Adj v b ∧ G.Adj a b
                      · haveI : DecidableEq V := Classical.decEq V
                        exact dyadic_of_triangle_cover ih G measure minimum uniform square covered
                      · by_cases privateCore : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                            ∀ x ∈ S, ∃ a : Fin 3 → V,
                              (∀ i j, i ≠ j → a i ≠ a j) ∧
                              (∀ i, a i ≠ x ∧ a i ∈ S) ∧
                              ∃ u : Fin 3 → V,
                                ∀ i, u i ∉ S ∧
                                  (∀ z ∈ S, G.Adj (u i) z → z = x ∨ z = a i) ∧
                                  G.Adj x (u i) ∧ G.Adj (a i) (u i)
                        · haveI : DecidableEq V := Classical.decEq V
                          have privateOld : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                              ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                                a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
                                (∃ u, u ∉ S ∧ (∀ z ∈ S, G.Adj u z → z = x ∨ z = a) ∧
                                  G.Adj x u ∧ G.Adj a u) ∧
                                (∃ v, v ∉ S ∧ (∀ z ∈ S, G.Adj v z → z = x ∨ z = b) ∧
                                  G.Adj x v ∧ G.Adj b v) ∧
                                (∃ w, w ∉ S ∧ (∀ z ∈ S, G.Adj w z → z = x ∨ z = c) ∧
                                  G.Adj x w ∧ G.Adj c w) := by
                            obtain ⟨S, hsome, hother, hcore⟩ := privateCore
                            refine ⟨S, hsome, hother, ?_⟩
                            intro x hx
                            obtain ⟨a, hdist, hmem, u, hspec⟩ := hcore x hx
                            exact ⟨a 0, a 1, a 2,
                              hdist 0 1 (by decide), hdist 0 2 (by decide),
                              hdist 1 2 (by decide),
                              (hmem 0).1, (hmem 1).1, (hmem 2).1,
                              (hmem 0).2, (hmem 1).2, (hmem 2).2,
                              ⟨u 0, hspec 0⟩, ⟨u 1, hspec 1⟩, ⟨u 2, hspec 2⟩⟩
                          exact dyadic_of_private_core ih G measure minimum privateOld
                        · by_cases privateCycle : ∃ k : ℕ, 4 ≤ k ∧
                              ∃ w : (Fin (2^k) → V), (∀ i j, i ≠ j → w i ≠ w j) ∧
                              ∀ i, ∃ u, (∀ j, u ≠ w j ∧ (G.Adj u (w j) → j = i ∨ j = i + 1)) ∧
                                G.Adj (w i) u ∧ G.Adj (w (i+1)) u
                          · haveI : DecidableEq V := Classical.decEq V
                            exact dyadic_of_private_cycle G privateCycle
                          · by_cases quarter : ∃ k : ℕ, 3 ≤ k ∧
                                ∃ f : (Fin (2 ^ k) → Fin 4 → V),
                                  (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
                                  ∀ i, (∀ r : Fin 3, G.Adj (f i r.castSucc) (f i r.succ)) ∧
                                    G.Adj (f i 3) (f (i + 1) 0)
                            · exact dyadic_of_quarter G quarter
                            · by_cases path4 : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                                  ∃ p : V → Fin 3 → Fin 3 → V,
                                    (∀ x y, x ∈ S → y ∈ S → ∀ i j r s,
                                      p x i r = p y j s → x = y ∧ i = j ∧ r = s) ∧
                                    ∀ x ∈ S, ∃ a : Fin 3 → V,
                                      (∀ i j, i ≠ j → a i ≠ a j) ∧
                                      (∀ i, a i ≠ x ∧ a i ∈ S ∧ ∀ r : Fin 3, p x i r ∉ S) ∧
                                      (∀ i, G.Adj x (p x i 0) ∧ G.Adj (p x i 0) (p x i 1) ∧
                                        G.Adj (p x i 1) (p x i 2) ∧ G.Adj (p x i 2) (a i))
                              · haveI : DecidableEq V := Classical.decEq V
                                exact dyadic_of_path4_core ih G measure minimum path4
                              · by_cases c32 : ∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ c.length = 32
                                · obtain ⟨v, c, hc, hl⟩ := c32
                                  refine ⟨5, v, c, by decide, hc, ?_⟩
                                  rw [hl]
                                  decide
                                · by_cases eighth : ∃ k : ℕ, 1 ≤ k ∧
                                      ∃ f : (Fin (2 ^ k) → Fin 8 → V),
                                        (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
                                        ∀ i, (∀ r : Fin 7, G.Adj (f i r.castSucc) (f i r.succ)) ∧
                                          G.Adj (f i 7) (f (i + 1) 0)
                                  · exact dyadic_of_eighth G eighth
                                  · by_cases sixteenth : ∃ k : ℕ, 1 ≤ k ∧
                                        ∃ f : (Fin (2 ^ k) → Fin 16 → V),
                                          (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
                                          ∀ i, (∀ r : Fin 15,
                                            G.Adj (f i r.castSucc) (f i r.succ)) ∧
                                            G.Adj (f i 15) (f (i + 1) 0)
                                    · exact dyadic_of_sixteenth G sixteenth
                                    · have noSmall : ¬∃ k : ℕ, 3 ≤ k ∧ k ≤ 5 ∧
                                          ∃ (v : V) (c : G.Walk v v),
                                            c.IsCycle ∧ c.length = 2 ^ k := by
                                        intro hex
                                        obtain ⟨k, hk3, hk5, v, c, hc, hl⟩ := hex
                                        interval_cases k
                                        · exact c8 ⟨v, c, hc, by rw [hl]; decide⟩
                                        · exact c16 ⟨v, c, hc, by rw [hl]; decide⟩
                                        · exact c32 ⟨v, c, hc, by rw [hl]; decide⟩
                                      exact if path8 : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                                          ∃ p : V → Fin 3 → Fin 7 → V,
                                            (∀ x y, x ∈ S → y ∈ S → ∀ i j r s,
                                              p x i r = p y j s → x = y ∧ i = j ∧ r = s) ∧
                                            ∀ x ∈ S, ∃ a : Fin 3 → V,
                                              (∀ i j, i ≠ j → a i ≠ a j) ∧
                                              (∀ i, a i ≠ x ∧ a i ∈ S ∧
                                                ∀ r : Fin 7, p x i r ∉ S) ∧
                                              (∀ i, G.Adj x (p x i 0) ∧
                                                (∀ r : Fin 6,
                                                  G.Adj (p x i r.castSucc) (p x i r.succ)) ∧
                                                G.Adj (p x i 6) (a i)) then
                                        by
                                          haveI : DecidableEq V := Classical.decEq V
                                          exact dyadic_of_path8_core ih G measure minimum path8
                                      else if triangle : ∃ a b c,
                                          G.Adj a b ∧ G.Adj b c ∧ G.Adj c a then
                                        triangleCase V G inferInstance uniform square triangle split
                                          linked sharedArc covered noSmall hpre hbridge privateCore
                                          privateCycle quarter path4 path8
                                      else
                                        cubic V G inferInstance uniform square split linked sharedArc
                                          covered noSmall hpre hbridge privateCore privateCycle
                                          quarter path4 triangle path8
                    have mixedDegrees : ∃ v, 3 < G.degree v := by
                      rw [not_forall] at uniform
                      obtain ⟨v, hv⟩ := uniform
                      have lower := minimum.trans (G.minDegree_le_degree v)
                      exact ⟨v, by omega⟩
                    by_cases edgeCondition : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3
                    · by_cases vertexCondition : ∀ a, ∃ b, G.Adj a b ∧ G.degree b = 3
                      · by_cases matched : ∀ a, G.degree a = 3 →
                            ∃ b, G.Adj a b ∧ G.degree b = 3 ∧
                              ∀ c, G.Adj a c → G.degree c = 3 → c = b
                        · haveI : DecidableEq V := Classical.decEq V
                          exact dyadic_of_cubic_matching ih G measure minimum edgeCondition matched
                        · by_cases lowTri : ∀ a, G.degree a = 3 →
                              ∃ b c h, b ≠ c ∧ G.Adj a b ∧ G.Adj a c ∧ G.Adj b c ∧
                                G.degree b = 3 ∧ G.degree c = 3 ∧
                                G.Adj a h ∧ 3 < G.degree h ∧
                                ∀ u, G.Adj a u ↔ u = b ∨ u = c ∨ u = h
                          · haveI : DecidableEq V := Classical.decEq V
                            exact dyadic_of_low_triangles ih G measure minimum edgeCondition
                              square lowTri
                          · by_cases dense : ∃ S : Finset V,
                                (∀ x ∈ S, 3 < G.degree x) ∧ (∃ x, x ∈ S) ∧
                                ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                                  a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
                                  a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
                                  (∃ u, G.degree u = 3 ∧ G.Adj x u ∧ G.Adj a u) ∧
                                  (∃ v, G.degree v = 3 ∧ G.Adj x v ∧ G.Adj b v) ∧
                                  (∃ w, G.degree w = 3 ∧ G.Adj x w ∧ G.Adj c w)
                            · haveI : DecidableEq V := Classical.decEq V
                              exact dyadic_of_witness_core ih G measure minimum
                                vertexCondition dense
                            · by_cases longCycle : ∃ k : ℕ, 4 ≤ k ∧ ∃ w : (Fin (2 ^ k) → V),
                                  (∀ i, 3 < G.degree (w i)) ∧ (∀ i j, i ≠ j → w i ≠ w j) ∧
                                  ∀ i, ∃ u, G.degree u = 3 ∧ G.Adj (w i) u ∧
                                    G.Adj (w (i + 1)) u
                              · haveI : DecidableEq V := Classical.decEq V
                                exact dyadic_of_witness_cycle G vertexCondition longCycle
                              · by_cases induced : ∃ S : Finset V, (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                                    ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                                      G.Adj x a ∧ G.Adj x b ∧ G.Adj x c ∧
                                      a ∈ S ∧ b ∈ S ∧ c ∈ S
                                · haveI : DecidableEq V := Classical.decEq V
                                  exact dyadic_of_induced_core ih G measure induced
                                · by_cases privateCore : ∃ S : Finset V,
                                      (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                                      ∀ x ∈ S, ∃ a : Fin 3 → V,
                                        (∀ i j, i ≠ j → a i ≠ a j) ∧
                                        (∀ i, a i ≠ x ∧ a i ∈ S) ∧
                                        ∃ u : Fin 3 → V,
                                          ∀ i, u i ∉ S ∧
                                            (∀ z ∈ S, G.Adj (u i) z → z = x ∨ z = a i) ∧
                                            G.Adj x (u i) ∧ G.Adj (a i) (u i)
                                  · haveI : DecidableEq V := Classical.decEq V
                                    have privateOld : ∃ S : Finset V,
                                        (∃ x, x ∈ S) ∧ (∃ x, x ∉ S) ∧
                                        ∀ x ∈ S, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
                                          a ≠ x ∧ b ≠ x ∧ c ≠ x ∧
                                          a ∈ S ∧ b ∈ S ∧ c ∈ S ∧
                                          (∃ u, u ∉ S ∧ (∀ z ∈ S, G.Adj u z → z = x ∨ z = a) ∧
                                            G.Adj x u ∧ G.Adj a u) ∧
                                          (∃ v, v ∉ S ∧ (∀ z ∈ S, G.Adj v z → z = x ∨ z = b) ∧
                                            G.Adj x v ∧ G.Adj b v) ∧
                                          (∃ w, w ∉ S ∧ (∀ z ∈ S, G.Adj w z → z = x ∨ z = c) ∧
                                            G.Adj x w ∧ G.Adj c w) := by
                                      obtain ⟨S, hsome, hother, hcore⟩ := privateCore
                                      refine ⟨S, hsome, hother, ?_⟩
                                      intro x hx
                                      obtain ⟨a, hdist, hmem, u, hspec⟩ := hcore x hx
                                      exact ⟨a 0, a 1, a 2,
                                        hdist 0 1 (by decide), hdist 0 2 (by decide),
                                        hdist 1 2 (by decide),
                                        (hmem 0).1, (hmem 1).1, (hmem 2).1,
                                        (hmem 0).2, (hmem 1).2, (hmem 2).2,
                                        ⟨u 0, hspec 0⟩, ⟨u 1, hspec 1⟩, ⟨u 2, hspec 2⟩⟩
                                    exact dyadic_of_private_core ih G measure minimum privateOld
                                  · by_cases privateCycle : ∃ k : ℕ, 4 ≤ k ∧
                                        ∃ w : (Fin (2^k) → V), (∀ i j, i ≠ j → w i ≠ w j) ∧
                                        ∀ i, ∃ u, (∀ j, u ≠ w j ∧
                                          (G.Adj u (w j) → j = i ∨ j = i + 1)) ∧
                                          G.Adj (w i) u ∧ G.Adj (w (i + 1)) u
                                    · haveI : DecidableEq V := Classical.decEq V
                                      exact dyadic_of_private_cycle G privateCycle
                                    · by_cases quarter : ∃ k : ℕ, 3 ≤ k ∧
                                          ∃ f : (Fin (2 ^ k) → Fin 4 → V),
                                          (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
                                          ∀ i, (∀ r : Fin 3, G.Adj (f i r.castSucc) (f i r.succ)) ∧
                                            G.Adj (f i 3) (f (i + 1) 0)
                                      · exact dyadic_of_quarter G quarter
                                      · by_cases eighth : ∃ k : ℕ, 1 ≤ k ∧
                                            ∃ f : (Fin (2 ^ k) → Fin 8 → V),
                                              (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
                                              ∀ i, (∀ r : Fin 7,
                                                G.Adj (f i r.castSucc) (f i r.succ)) ∧
                                                G.Adj (f i 7) (f (i + 1) 0)
                                        · exact dyadic_of_eighth G eighth
                                        · exact mixed V G minimum mixedDegrees edgeCondition
                                              vertexCondition linked c8 c16 hpre hbridge matched lowTri
                                              dense longCycle induced sharedArc privateCycle quarter
                                              privateCore eighth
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


theorem main : H1 → H2 → H3 → type_of% @Erdos64.erdos_64 := by
  intro cubic mixed triangleCase V G finite dec minimum
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  have minimumH : 3 ≤ H.minDegree := i.minDegree_eq ▸ minimum
  obtain ⟨k, v, c, hk, hc, hl⟩ := solve_restricted cubic mixed triangleCase _ _ H rfl minimumH
  exact ⟨k, i v, c.map i.toHom, hk, hc.map i.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R9
