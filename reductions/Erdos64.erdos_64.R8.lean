import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- Reduction Erdos64.erdos_64.R8 of Erdős Problem 64
-- Credit: @jordanbgeach
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Reduce to two kinds of graph: cubic graphs in which every two distinct vertices are joined by
a simple path of length 2^k with k at least 2, and graphs with exactly one vertex of degree
two.  Both kinds have no 4-cycle and satisfy the path, odd-set and subdivision conditions
described below.

The induction is on the statement with a root used in R3.  Call a graph rooted at r
admissible when it has a vertex other than r and every vertex other than r has degree at
least three; the root may have any degree.  A graph of minimum degree at least three is
admissible at each of its vertices, so it is enough to find a cycle of length 2^k, k at
least 2, in every admissible graph.  Take an admissible graph without such a cycle with the
fewest vertices and, among those, the fewest edges.  The root may be moved between the
steps, as in R3.H2.R2.

Deletions.  These are the ones of R3.H2.R2.  A root of degree at most one is deleted, and the
rest is rooted at its neighbour, if it has one.  If every vertex has degree at least three
and some vertex a has degree at least four, delete an edge ab and root the result at b; so
in that case the graph is cubic.  If the root has degree two, an edge between two vertices
of degree at least four, or between the root and a vertex of degree at least four, can be
deleted without moving the root, and so can a vertex other than the root with no neighbour
of degree three.

Identification.  Merge y into x.  Without a 4-cycle they have at most one common neighbour,
and it is the only vertex that loses degree, so it can serve as the new root; the merged
vertex has degree at least three, or is itself taken as the root.  A cycle of the quotient
lifts to a cycle of the same length or to a simple x-y path of that length.  When every
vertex has degree at least three this joins every two distinct vertices; when the root has
degree two it joins the pairs listed in H2.  In the cubic case, if x and y have no common
neighbour, an edge xz with z other than y can be deleted first and the quotient rooted at
z, so the path can be chosen not to use the edge xz.

Suppression.  Let v have exactly three neighbours a, b, c with a and b not adjacent.  Delete
the edge vc and merge v into a: this removes v and joins a to b, and c is the only vertex
that loses degree.  In the cubic case c becomes the root; when the root r has degree two
this needs c = r or c of degree at least four.  The lift of a cycle of the quotient is a
cycle of the graph or a simple a-v path of length 2^k ending with the edge bv.  So a and b
are joined by a simple path of length 2^k - 1 that avoids v, and the path a, v, b lies on a
cycle of length 2^k + 1.

Projection.  Let S be a nonempty independent set such that no vertex has exactly one or at
least three neighbours in S.  Join two vertices of S when they have a common neighbour.
Without a 4-cycle every vertex of S has at least the degree it has in the graph, so the
graph on S is admissible, and each of its cycles, of length L, lifts through the midpoints
to a cycle of length 2L.

Subdivision.  Let T be a proper set of vertices, K an admissible graph on T, and suppose
every edge of K is realised by a path of the same length 2^j, these paths meeting T only in
their ends and meeting each other only in T.  Then a cycle of length 2^k in K lifts to a
cycle of length 2^(j+k).  With paths of length one this says that every subgraph on a proper
vertex subset with at least two vertices has two vertices of degree below three, so the
graph has no cut vertex.

Connectedness in H1 follows from the linkage and is stated only so that the vertex set is
nonempty.  The identification argument for graphs of minimum degree three was written,
without Lean, in a team note on this problem dated 2026-11-29.
-/

namespace OMA.R_Erdos64_erdos_64_R8

open SimpleGraph

-- No vertex of degree below three: the graph is cubic and every two vertices are linked.
def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → G.Connected →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y → ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ x y z : V, x ≠ y → G.Adj x z → z ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k ∧ s(x, z) ∉ p.edges) →
    (∀ v a b : V, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b →
      ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ v ∉ p.support ∧ p.length + 1 = 2 ^ k) →
    (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) →
    (∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1)
        (t : T), (∃ a : T, a ≠ t) → T ≠ Set.univ →
      (∀ a : T, a ≠ t →
        ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

-- Exactly one vertex of degree below three, and it has degree two.
def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
    G.degree r = 2 → (∀ x, x ≠ r → 3 ≤ G.degree x) →
    (∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3) →
    (∀ a, G.Adj r a → G.degree a = 3) → (∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3) →
    (∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) →
    (∀ x y : V, x ≠ y →
      (x ≠ r → y ≠ r → ∀ w, G.Adj x w → G.Adj y w → w = r ∨ 3 < G.degree w) →
      ((x = r ∨ y = r) → G.Adj x y → ∀ w, G.Adj x w → ¬ G.Adj y w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ v a b c : V, G.degree v = 3 → G.Adj v a → G.Adj v b → G.Adj v c → a ≠ b → c ≠ a →
      c ≠ b → ¬ G.Adj a b → (c = r ∨ 3 < G.degree c) →
      ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ v ∉ p.support ∧ p.length + 1 = 2 ^ k) →
    (∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
      ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
        ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.Adj v a ∧ G.Adj v b ∧ G.Adj v c) →
    (∀ (T : Set V) (K : SimpleGraph T) (j : ℕ) (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1)
        (t : T), (∃ a : T, a ≠ t) → T ≠ Set.univ →
      (∀ a : T, a ≠ t →
        ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
      (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
      (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
      (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
        ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

theorem nonempty_of_min_degree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (minimum : 3 ≤ G.minDegree) : Nonempty V := by
  rcases isEmpty_or_nonempty V with hv | hv
  · have := hv
    have hz := G.minDegree_of_subsingleton
    omega
  · exact hv

/-- Deleting an edge lowers the degree of each of its ends by at most one and leaves the other
degrees unchanged. -/
theorem delete_edge_loss {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b x : V) :
    G.degree x ≤ (G.deleteEdges {s(a, b)}).degree x + (if x = a ∨ x = b then 1 else 0) := by
  let H := G.deleteEdges {s(a, b)}
  change G.degree x ≤ H.degree x + _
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
  · rw [if_pos endpoints]
    omega
  · have noLoss : removed.card = 0 := by simp [removed, (not_or.mp endpoints).1,
      (not_or.mp endpoints).2]
    rw [if_neg endpoints]
    omega

/-- Deleting an edge keeps the degree of `x` at least three when `x` is not an end of the
edge, or has degree at least four. -/
theorem delete_edge_degree {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (a b x : V) (hdeg : 3 ≤ G.degree x)
    (ha : x = a → 3 < G.degree x) (hb : x = b → 3 < G.degree x) :
    3 ≤ (G.deleteEdges {s(a, b)}).degree x := by
  have h := delete_edge_loss G a b x
  by_cases endpoints : x = a ∨ x = b
  · rw [if_pos endpoints] at h
    have larger : 3 < G.degree x := endpoints.elim ha hb
    omega
  · rw [if_neg endpoints] at h
    omega

/-- A vertex of degree at least two has a neighbour other than any given vertex. -/
theorem exists_adj_ne {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (h : 2 ≤ G.degree x) : ∃ u, G.Adj x u ∧ u ≠ y := by
  classical
  have h1 : 0 < ((G.neighborFinset x).erase y).card := by
    have h2 := Finset.pred_card_le_card_erase (s := G.neighborFinset x) (a := y)
    rw [card_neighborFinset_eq_degree] at h2
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp h1
  rw [Finset.mem_erase, mem_neighborFinset] at hu
  exact ⟨u, hu.2, hu.1⟩

/-- A walk of the quotient that avoids the merged vertex is a walk of the original graph. -/
theorem lift_walk {V : Type} (G : SimpleGraph V) (x y : V) (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {a b : {v // v ≠ y}} (q : G'.Walk a b) (hx : ∀ v ∈ q.support, v.1 ≠ x) :
    ∃ q2 : G.Walk a.1 b.1, q2.support = q.support.map Subtype.val ∧
      q2.edges = q.edges.map (Sym2.map Subtype.val) := by
  induction q with
  | nil => exact ⟨Walk.nil, by simp, by simp⟩
  | @cons a m b h q ih =>
    obtain ⟨q2, hs, he⟩ := ih (fun v hv => hx v (by simp [hv]))
    have hadj : G.Adj a.1 m.1 := by
      rcases hG' _ _ h with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exact absurd h1 (hx _ (by simp))
      · exact absurd h1 (hx _ (by simp))
    exact ⟨Walk.cons hadj q2, by simp [hs], by simp [he]⟩

/-- Closing a path through an outside vertex adjacent to both ends gives a cycle. -/
theorem close_cycle {V : Type} (G : SimpleGraph V) {z a b : V} (q : G.Walk a b)
    (hq : q.IsPath) (hz : z ∉ q.support) (h1 : G.Adj z a) (h2 : G.Adj b z) (hab : a ≠ b) :
    (Walk.cons h1 (q.concat h2)).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hq.concat hz h2, ?_⟩
  rw [Walk.edges_concat, List.concat_eq_append]
  intro hmem
  rcases List.mem_append.mp hmem with h | h
  · exact hz (q.fst_mem_support_of_mem_edges h)
  · rw [List.mem_singleton] at h
    rcases Sym2.eq_iff.mp h with ⟨hzb, _⟩ | ⟨_, hab'⟩
    · exact hz (hzb ▸ q.end_mem_support)
    · exact hab hab'

/-- A cycle of the quotient through the merged vertex lifts to a cycle of the same length,
or splits into a simple path between the two merged vertices of that length. -/
theorem lift_cycle_at {V : Type} (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {x' : {v // v ≠ y}} (hx' : x'.1 = x) (C : G'.Walk x' x') (hC : C.IsCycle) :
    (∃ (v2 : V) (C2 : G.Walk v2 v2), C2.IsCycle ∧ C2.length = C.length) ∨
    (∃ p : G.Walk x y, p.IsPath ∧ p.length = C.length) := by
  cases C with
  | nil => exact absurd hC (by simp)
  | @cons _ u _ h p =>
    rw [Walk.cons_isCycle_iff] at hC
    obtain ⟨hp, hedge⟩ := hC
    have hr : p.reverse.IsPath := hp.reverse
    have hredges : p.reverse.edges = p.edges.reverse := p.edges_reverse
    have hrlen : p.reverse.length = p.length := p.length_reverse
    generalize p.reverse = r at hr hredges hrlen
    cases r with
    | nil => exact absurd h (G'.irrefl)
    | @cons _ w _ h' q =>
      rw [Walk.cons_isPath_iff] at hr
      obtain ⟨hqpath, hxq⟩ := hr
      have hwu' : w ≠ u := by
        intro e
        subst e
        apply hedge
        have : s(x', w) ∈ (Walk.cons h' q).edges := by simp
        rw [hredges] at this
        exact List.mem_reverse.mp this
      have hq_avoid : ∀ v ∈ q.support, v.1 ≠ x := by
        intro v hv hvx
        have : v = x' := Subtype.ext (hvx.trans hx'.symm)
        exact hxq (this ▸ hv)
      obtain ⟨q2, hs, he⟩ := lift_walk G x y G' hG' q hq_avoid
      have hq2path : q2.IsPath := by
        rw [Walk.isPath_def, hs]
        exact List.Nodup.map Subtype.val_injective (q.isPath_def.mp hqpath)
      have hq2len : q2.length = q.length := by
        have h1 := q2.length_support
        have h2 := q.length_support
        rw [hs, List.length_map] at h1
        omega
      have hxq2 : x ∉ q2.support := by
        rw [hs]
        intro hmem
        obtain ⟨v, hv, hvx⟩ := List.mem_map.mp hmem
        exact hq_avoid v hv hvx
      have hyq2 : y ∉ q2.support := by
        rw [hs]
        intro hmem
        obtain ⟨v, _, hvy⟩ := List.mem_map.mp hmem
        exact v.2 hvy
      have hwu : w.1 ≠ u.1 := fun e => hwu' (Subtype.ext e)
      have hu : G.Adj x u.1 ∨ G.Adj y u.1 := by
        rcases hG' _ _ h with h1 | ⟨_, h1⟩ | ⟨h1, _⟩
        · left
          rw [← hx']
          exact h1
        · right
          exact h1
        · exact absurd h1 (hq_avoid u q.end_mem_support)
      have hw : G.Adj x w.1 ∨ G.Adj y w.1 := by
        rcases hG' _ _ h' with h1 | ⟨_, h1⟩ | ⟨h1, _⟩
        · left
          rw [← hx']
          exact h1
        · right
          exact h1
        · exact absurd h1 (hq_avoid w q.start_mem_support)
      have hlen : (Walk.cons h p).length = q2.length + 2 := by
        simp only [Walk.length_cons] at hrlen ⊢
        omega
      rcases hw with hw | hw <;> rcases hu with hu | hu
      · left
        refine ⟨x, Walk.cons hw (q2.concat hu.symm),
          close_cycle G q2 hq2path hxq2 hw hu.symm hwu, ?_⟩
        rw [hlen]
        simp [Walk.length_concat]
      · right
        refine ⟨Walk.cons hw (q2.concat hu.symm), ?_, ?_⟩
        · rw [Walk.cons_isPath_iff]
          refine ⟨hq2path.concat hyq2 hu.symm, ?_⟩
          rw [Walk.support_concat]
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact hxq2 h1
          · exact hxy (List.mem_singleton.mp h1)
        · rw [hlen]
          simp [Walk.length_concat]
      · right
        refine ⟨(Walk.cons hw (q2.concat hu.symm)).reverse, ?_, ?_⟩
        · apply Walk.IsPath.reverse
          rw [Walk.cons_isPath_iff]
          refine ⟨hq2path.concat hxq2 hu.symm, ?_⟩
          rw [Walk.support_concat]
          intro hmem
          rcases List.mem_append.mp hmem with h1 | h1
          · exact hyq2 h1
          · exact hxy (List.mem_singleton.mp h1).symm
        · rw [hlen]
          simp
      · left
        refine ⟨y, Walk.cons hw (q2.concat hu.symm),
          close_cycle G q2 hq2path hyq2 hw hu.symm hwu, ?_⟩
        rw [hlen]
        simp [Walk.length_concat]

/-- Every cycle of the quotient lifts to a cycle of the same length, or splits into a simple
path between the two merged vertices of that length. -/
theorem lift_cycle {V : Type} (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y})
    (hG' : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1))
    {v : {v // v ≠ y}} (C : G'.Walk v v) (hC : C.IsCycle) :
    (∃ (v2 : V) (C2 : G.Walk v2 v2), C2.IsCycle ∧ C2.length = C.length) ∨
    (∃ p : G.Walk x y, p.IsPath ∧ p.length = C.length) := by
  classical
  by_cases hx : ∀ u ∈ C.support, u.1 ≠ x
  · left
    obtain ⟨C2, hs, he⟩ := lift_walk G x y G' hG' C hx
    have hlen : C2.length = C.length := by
      have h1 := C2.length_support
      have h2 := C.length_support
      rw [hs, List.length_map] at h1
      omega
    have h3 := hC.three_le_length
    refine ⟨v.1, C2, ?_, hlen⟩
    rw [Walk.isCycle_def] at hC ⊢
    refine ⟨?_, ?_, ?_⟩
    · rw [Walk.isTrail_def, he]
      exact List.Nodup.map (Sym2.map.injective Subtype.val_injective)
        ((Walk.isTrail_def _).mp hC.1)
    · intro hnil
      rw [hnil] at hlen
      simp at hlen
      omega
    · rw [hs, ← List.map_tail]
      exact List.Nodup.map Subtype.val_injective hC.2.2
  · push Not at hx
    obtain ⟨x', hx'mem, hx'val⟩ := hx
    have key := lift_cycle_at G x y hxy G' hG' hx'val (C.rotate x' hx'mem) (hC.rotate hx'mem)
    simpa using key

/-- The number of vertices other than `x` and `y` adjacent to `x` or `y`, when they have at
most one common neighbour. -/
theorem merged_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V)
    (hunique : ∀ w1 w2, G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 → w1 = w2) :
    G.degree x + G.degree y ≤
        ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card + 3 ∧
      (¬ G.Adj x y → G.degree x + G.degree y ≤
        ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card + 1) ∧
      ((∀ w, G.Adj x w → ¬ G.Adj y w) → G.degree x + G.degree y ≤
        ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card + 2) := by
  have hinter : (G.neighborFinset x ∩ G.neighborFinset y).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at ha hb
    exact hunique a b ha.1 ha.2 hb.1 hb.2
  have hsum := Finset.card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
  rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hsum
  have h1 := Finset.le_card_sdiff ({x, y} : Finset V)
    (G.neighborFinset x ∪ G.neighborFinset y)
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  refine ⟨by omega, ?_, ?_⟩
  swap
  · intro hnc
    have hI : (G.neighborFinset x ∩ G.neighborFinset y).card = 0 := by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw
      exact hnc w hw.1 hw.2
    omega
  · intro hna
    have hsd : (G.neighborFinset x ∪ G.neighborFinset y) \ {x, y} =
        G.neighborFinset x ∪ G.neighborFinset y := by
      apply Finset.sdiff_eq_self_of_disjoint
      rw [Finset.disjoint_left]
      intro w hw hw2
      rw [Finset.mem_union, mem_neighborFinset, mem_neighborFinset] at hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with e | e
      · subst e
        rcases hw with h | h
        · exact G.irrefl h
        · exact hna h.symm
      · subst e
        rcases hw with h | h
        · exact hna h
        · exact G.irrefl h
    rw [hsd]
    omega

/-- The degree of the merged vertex in the quotient. -/
theorem merged_degree_at {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y}) [Fintype {v // v ≠ y}] [DecidableRel G'.Adj]
    (hG' : ∀ u w : {v // v ≠ y}, u ≠ w →
      (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1)) → G'.Adj u w)
    (u : {v // v ≠ y}) (hux : u.1 = x) :
    ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card ≤ G'.degree u := by
  let g : V → {v // v ≠ y} := fun w => if h : w = y then ⟨x, hxy⟩ else ⟨w, h⟩
  have gne : ∀ w (h : w ≠ y), g w = ⟨w, h⟩ := by
    intro w h
    simp [g, h]
  let T : Finset V := (G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}
  have hT : ∀ w ∈ T, (G.Adj x w ∨ G.Adj y w) ∧ w ≠ x ∧ w ≠ y := by
    intro w hw
    simpa [T] using hw
  have hle : T.card ≤ (G'.neighborFinset u).card := by
    apply Finset.card_le_card_of_injOn g
    · intro w hw
      obtain ⟨hadj, hwx, hwy⟩ := hT w hw
      rw [Finset.mem_coe, mem_neighborFinset, gne w hwy]
      apply hG'
      · intro e
        exact hwx (by rw [← hux, e])
      · rcases hadj with h | h
        · left
          rw [hux]
          exact h
        · right
          left
          exact ⟨hux, h⟩
    · intro w1 hw1 w2 hw2 e
      have a1 := (hT w1 hw1).2.2
      have a2 := (hT w2 hw2).2.2
      rw [gne w1 a1, gne w2 a2] at e
      exact congrArg Subtype.val e
  rw [← card_neighborFinset_eq_degree]
  exact hle

/-- A vertex of the quotient other than the merged one keeps degree at least three, unless
it is a common neighbour of the two merged vertices of degree exactly three. -/
theorem merged_degree_off {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y)
    (G' : SimpleGraph {v // v ≠ y}) [Fintype {v // v ≠ y}] [DecidableRel G'.Adj]
    (hG' : ∀ u w : {v // v ≠ y}, u ≠ w →
      (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1)) → G'.Adj u w)
    (u : {v // v ≠ y}) (hux : u.1 ≠ x) (hu : 3 ≤ G.degree u.1)
    (hno : G.Adj x u.1 → G.Adj y u.1 → 3 < G.degree u.1) : 3 ≤ G'.degree u := by
  let g : V → {v // v ≠ y} := fun w => if h : w = y then ⟨x, hxy⟩ else ⟨w, h⟩
  have gy : g y = ⟨x, hxy⟩ := by simp [g]
  have gne : ∀ w (h : w ≠ y), g w = ⟨w, h⟩ := by
    intro w h
    simp [g, h]
  have hmaps : ∀ w, G.Adj u.1 w → G'.Adj u (g w) := by
    intro w hadj
    by_cases hwy : w = y
    · rw [hwy, gy]
      apply hG'
      · intro e
        exact hux (congrArg Subtype.val e)
      · right
        right
        exact ⟨rfl, hwy ▸ hadj.symm⟩
    · rw [gne w hwy]
      apply hG'
      · intro e
        exact hadj.ne (congrArg Subtype.val e)
      · left
        exact hadj
  by_cases hboth : G.Adj x u.1 ∧ G.Adj y u.1
  · have hbig := hno hboth.1 hboth.2
    have hle : ((G.neighborFinset u.1).erase y).card ≤ (G'.neighborFinset u).card := by
      apply Finset.card_le_card_of_injOn g
      · intro w hw
        rw [Finset.mem_coe, Finset.mem_erase, mem_neighborFinset] at hw
        rw [Finset.mem_coe, mem_neighborFinset]
        exact hmaps w hw.2
      · intro w1 hw1 w2 hw2 e
        rw [Finset.mem_coe, Finset.mem_erase] at hw1 hw2
        rw [gne w1 hw1.1, gne w2 hw2.1] at e
        exact congrArg Subtype.val e
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u.1 y).mpr hboth.2.symm),
      card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hle
    omega
  · have hle : (G.neighborFinset u.1).card ≤ (G'.neighborFinset u).card := by
      apply Finset.card_le_card_of_injOn g
      · intro w hw
        rw [Finset.mem_coe, mem_neighborFinset] at hw ⊢
        exact hmaps w hw
      · intro w1 hw1 w2 hw2 e
        have a1 : G.Adj u.1 w1 := (G.mem_neighborFinset u.1 w1).mp hw1
        have a2 : G.Adj u.1 w2 := (G.mem_neighborFinset u.1 w2).mp hw2
        by_cases h1 : w1 = y <;> by_cases h2 : w2 = y
        · rw [h1, h2]
        · exfalso
          rw [h1, gy, gne w2 h2] at e
          have hw2x : x = w2 := congrArg Subtype.val e
          exact hboth ⟨hw2x ▸ a2.symm, h1 ▸ a1.symm⟩
        · exfalso
          rw [h2, gy, gne w1 h1] at e
          have hw1x : w1 = x := congrArg Subtype.val e
          exact hboth ⟨hw1x ▸ a1.symm, h2 ▸ a2.symm⟩
        · rw [gne w1 h1, gne w2 h2] at e
          exact congrArg Subtype.val e
    rw [← card_neighborFinset_eq_degree] at hu ⊢
    omega

/-- The identification step with a root.  Merge `y` into `x` and root the quotient at `r'`.
If every other vertex of the quotient has degree at least three, then either the two vertices
are joined by a simple path of length a power of two, or the graph has a cycle of such a
length (given the rooted statement for all graphs on fewer vertices). -/
theorem merge_step_rooted {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y : V) (hxy : x ≠ y) (r' : V) (hr' : r' ≠ y)
    (hex : ∃ u, u ≠ y ∧ u ≠ r')
    (hx : x ≠ r' → 3 ≤ ((G.neighborFinset x ∪ G.neighborFinset y) \ {x, y}).card)
    (hoff : ∀ u, u ≠ x → u ≠ y → u ≠ r' →
      3 ≤ G.degree u ∧ (G.Adj x u → G.Adj y u → 3 < G.degree u))
    (ih : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
      Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ H.degree x) →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    (∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) := by
  classical
  let G' : SimpleGraph {v // v ≠ y} := SimpleGraph.fromRel
    (fun u w => G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1))
  have hG'1 : ∀ u w : {v // v ≠ y}, G'.Adj u w →
      G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1) := by
    intro u w h
    rcases h.2 with (h | h) | (h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)
  have hG'2 : ∀ u w : {v // v ≠ y}, u ≠ w →
      (G.Adj u.1 w.1 ∨ (u.1 = x ∧ G.Adj y w.1) ∨ (w.1 = x ∧ G.Adj y u.1)) → G'.Adj u w := by
    intro u w hne h
    refine ⟨hne, ?_⟩
    rcases h with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  obtain ⟨u0, hu0y, hu0r⟩ := hex
  have hexG' : ∃ u : {v // v ≠ y}, u ≠ ⟨r', hr'⟩ :=
    ⟨⟨u0, hu0y⟩, fun e => hu0r (congrArg Subtype.val e)⟩
  have hdegG' : ∀ u : {v // v ≠ y}, u ≠ ⟨r', hr'⟩ → 3 ≤ G'.degree u := by
    intro u hu
    have hur : u.1 ≠ r' := fun e => hu (Subtype.ext e)
    by_cases hux : u.1 = x
    · exact (hx (fun e => hur (hux.trans e))).trans
        (merged_degree_at G x y hxy G' hG'2 u hux)
    · obtain ⟨h1, h2⟩ := hoff u.1 hux u.2 hur
      exact merged_degree_off G x y hxy G' hG'2 u hux h1 h2
  have smaller : Fintype.card {v // v ≠ y} < Fintype.card V :=
    Fintype.card_subtype_lt (x := y) (fun h => h rfl)
  obtain ⟨k, v, C, hk, hC, hl⟩ := ih _ G' ⟨r', hr'⟩ smaller hexG' hdegG'
  rcases lift_cycle G x y hxy G' hG'1 C hC with ⟨v2, C2, hC2, hl2⟩ | ⟨p, hp, hl2⟩
  · exact Or.inl ⟨k, v2, C2, hk, hC2, hl2.trans hl⟩
  · exact Or.inr ⟨k, p, hk, hp, hl2.trans hl⟩

/-- The neighbours of a vertex of degree three, two of which are given. -/
theorem three_neighbours {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v a b : V) (hdeg : G.degree v = 3) (hva : G.Adj v a)
    (hvb : G.Adj v b) (hab : a ≠ b) :
    ∃ c, G.Adj v c ∧ c ≠ a ∧ c ≠ b ∧ ∀ u, G.Adj v u → u = a ∨ u = b ∨ u = c := by
  have hsub : ({a, b} : Finset V) ⊆ G.neighborFinset v := by
    intro u hu
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rw [mem_neighborFinset]
    rcases hu with e | e
    · rw [e]
      exact hva
    · rw [e]
      exact hvb
  have hcard : (G.neighborFinset v \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, card_neighborFinset_eq_degree, hdeg,
      Finset.card_pair hab]
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hcard
  have hmem : ∀ u, u ∈ G.neighborFinset v \ {a, b} ↔ G.Adj v u ∧ ¬ (u = a ∨ u = b) := by
    intro u
    rw [Finset.mem_sdiff, mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
  have hcmem := (hmem c).mp (by rw [hc]; exact Finset.mem_singleton_self c)
  refine ⟨c, hcmem.1, fun e => hcmem.2 (Or.inl e), fun e => hcmem.2 (Or.inr e), ?_⟩
  intro u hu
  by_cases h : u = a ∨ u = b
  · rcases h with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  · have hin := (hmem u).mpr ⟨hu, h⟩
    rw [hc, Finset.mem_singleton] at hin
    exact Or.inr (Or.inr hin)

/-- The suppression step.  Let `v` be adjacent to `a` and `b` and to no vertex other than
`a`, `b`, `c`, with `a` and `b` not adjacent, let every vertex other than `r'` have degree
at least three, and let `c` be `r'` or have degree at least four.  Deleting the edge `vc`
and merging `v` into `a` removes `v` and joins `a` to `b`; the result is rooted at `r'`.  So
either the graph has a cycle of length a power of two, or `a` and `b` are joined by a simple
path avoiding `v` whose length is one less than a power of two. -/
theorem suppress_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v a b c r' : V) (hva : G.Adj v a) (hvb : G.Adj v b)
    (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) (hnab : ¬ G.Adj a b)
    (honly : ∀ u, G.Adj v u → u = a ∨ u = b ∨ u = c) (hr'v : r' ≠ v)
    (hdeg : ∀ u, u ≠ r' → 3 ≤ G.degree u) (hc : c ≠ r' → 3 < G.degree c)
    (ih : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
      Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ H.degree x) →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    (∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ v ∉ p.support ∧
      p.length + 1 = 2 ^ k) := by
  let G₁ := G.deleteEdges {s(v, c)}
  have hle : G₁ ≤ G := G.deleteEdges_le _
  have adj1 : ∀ u w, G₁.Adj u w ↔ G.Adj u w ∧ s(u, w) ≠ s(v, c) := by
    intro u w
    simp [G₁, deleteEdges_adj]
  have hv1 : ∀ u, G₁.Adj v u → u = a ∨ u = b := by
    intro u h
    have h' := (adj1 v u).mp h
    rcases honly u h'.1 with e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · exact absurd (by rw [e]) h'.2
  have ha1 : G₁.Adj a v := by
    refine (adj1 a v).mpr ⟨hva.symm, fun e => ?_⟩
    rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hva.ne e1.symm
    · exact hca e1.symm
  have hb1 : G₁.Adj b v := by
    refine (adj1 b v).mpr ⟨hvb.symm, fun e => ?_⟩
    rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨e1, _⟩
    · exact hvb.ne e1.symm
    · exact hcb e1.symm
  have hdeg1 : ∀ u, u ≠ v → u ≠ r' → 3 ≤ G₁.degree u := fun u h1 h2 =>
    delete_edge_degree G v c u (hdeg u h2) (fun e => absurd e h1)
      (fun e => by rw [e]; exact hc (fun e' => h2 (e.trans e')))
  have hdegv : 2 ≤ G₁.degree v := by
    rw [← card_neighborFinset_eq_degree]
    exact Finset.one_lt_card.mpr ⟨a, (G₁.mem_neighborFinset v a).mpr ha1.symm, b,
      (G₁.mem_neighborFinset v b).mpr hb1.symm, hab⟩
  have hnocommon : ∀ w, G₁.Adj a w → ¬ G₁.Adj v w := by
    intro w h1 h2
    rcases hv1 w h2 with e | e
    · rw [e] at h1
      exact G₁.irrefl h1
    · rw [e] at h1
      exact hnab (hle h1)
  have hcard := (merged_card G₁ a v
    (fun w1 w2 h1 h2 _ _ => absurd h2 (hnocommon w1 h1))).2.2 hnocommon
  have hex : ∃ u, u ≠ v ∧ u ≠ r' := by
    by_cases h : a = r'
    · exact ⟨b, hvb.ne.symm, fun e => hab (h.trans e.symm)⟩
    · exact ⟨a, hva.ne.symm, h⟩
  have step := merge_step_rooted G₁ a v hva.ne.symm r' hr'v hex
    (fun h => by have := hdeg1 a hva.ne.symm h; omega)
    (fun u _ huv hur => ⟨hdeg1 u huv hur, fun h1 h2 => absurd h2 (hnocommon u h1)⟩) ih
  rcases step with ⟨k, v', C, hk, hC, hl⟩ | ⟨k, p, hk, hp, hl⟩
  · exact Or.inl ⟨k, v', C.mapLe hle, hk, hC.mapLe hle, by simpa using hl⟩
  · right
    have hr : p.reverse.IsPath := hp.reverse
    have hrl : p.reverse.length = 2 ^ k := by
      rw [Walk.length_reverse]
      exact hl
    have hfour : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    generalize p.reverse = q at hr hrl
    cases q with
    | nil => exact absurd hva G.irrefl
    | @cons _ m _ h q' =>
      rw [Walk.cons_isPath_iff] at hr
      obtain ⟨hq', hvq'⟩ := hr
      rw [Walk.length_cons] at hrl
      rcases hv1 m h with e | e
      · exfalso
        subst e
        cases q' with
        | nil =>
          rw [Walk.length_nil] at hrl
          omega
        | cons h2 q'' =>
          rw [Walk.cons_isPath_iff] at hq'
          exact hq'.2 q''.end_mem_support
      · subst e
        refine ⟨k, (q'.mapLe hle).reverse, hk, (hq'.mapLe hle).reverse, ?_, ?_⟩
        · simpa using hvq'
        · simpa using hrl

/-- Identification after deleting an edge at `x`.  Let every vertex have degree at least three
and let `x` and `y` have no common neighbour.  Deleting an edge `xz` with `z` other than `y`
and merging `y` into `x` gives a graph rooted at `z`.  So either the graph has a cycle of
length a power of two, or `x` and `y` are joined by a simple path of such a length that does
not use the edge `xz`. -/
theorem merge_avoid_step {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x y z : V) (hxy : x ≠ y) (hxz : G.Adj x z) (hzy : z ≠ y)
    (hnc : ∀ w, G.Adj x w → ¬ G.Adj y w) (hdeg : ∀ u, 3 ≤ G.degree u)
    (ih : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
      Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ H.degree x) →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    (∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) ∨
    (∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k ∧
      s(x, z) ∉ p.edges) := by
  let G₁ := G.deleteEdges {s(x, z)}
  have hle : G₁ ≤ G := G.deleteEdges_le _
  have hnot : ¬ G₁.Adj x z := by
    simp [G₁, deleteEdges_adj]
  have hnc1 : ∀ w, G₁.Adj x w → ¬ G₁.Adj y w := fun w h1 h2 => hnc w (hle h1) (hle h2)
  have hdeg1 : ∀ u, u ≠ x → u ≠ z → 3 ≤ G₁.degree u := fun u h1 h2 =>
    delete_edge_degree G x z u (hdeg u) (fun e => absurd e h1) (fun e => absurd e h2)
  have hdx : 2 ≤ G₁.degree x := by
    have h1 : G.degree x ≤ G₁.degree x + 1 := by
      have h := delete_edge_loss G x z x
      rw [if_pos (Or.inl rfl)] at h
      exact h
    have h2 := hdeg x
    omega
  have hdy := hdeg1 y hxy.symm hzy.symm
  have hcard := (merged_card G₁ x y
    (fun w1 w2 h1 h2 _ _ => absurd h2 (hnc1 w1 h1))).2.2 hnc1
  have step := merge_step_rooted G₁ x y hxy z hzy ⟨x, hxy, hxz.ne⟩ (fun _ => by omega)
    (fun u hux _ huz => ⟨hdeg1 u hux huz, fun h1 h2 => absurd h2 (hnc1 u h1)⟩) ih
  rcases step with ⟨k, v', C, hk, hC, hl⟩ | ⟨k, p, hk, hp, hl⟩
  · exact Or.inl ⟨k, v', C.mapLe hle, hk, hC.mapLe hle, by simpa using hl⟩
  · refine Or.inr ⟨k, p.mapLe hle, hk, hp.mapLe hle, by simpa using hl, ?_⟩
    intro hmem
    have hmem' : s(x, z) ∈ p.edges := by simpa using hmem
    exact hnot (p.adj_of_mem_edges hmem')

/-- Two distinct vertices with two common neighbours lie on a cycle of length four. -/
theorem four_cycle {V : Type} (G : SimpleGraph V) {x y w1 w2 : V} (hxy : x ≠ y)
    (hw : w1 ≠ w2) (h1 : G.Adj x w1) (h2 : G.Adj y w1) (h3 : G.Adj x w2) (h4 : G.Adj y w2) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have hq : (Walk.cons h2.symm Walk.nil : G.Walk w1 y).IsPath := by
    simp [Walk.cons_isPath_iff, h2.ne.symm]
  have hz : x ∉ (Walk.cons h2.symm Walk.nil : G.Walk w1 y).support := by
    simp [h1.ne, hxy]
  have hc := close_cycle G ((Walk.cons h2.symm Walk.nil : G.Walk w1 y).concat h4) ?_ ?_ h1
    h3.symm hw
  · exact ⟨2, x, _, le_refl 2, hc, by simp [Walk.length_concat]⟩
  · exact hq.concat (by simp [hw.symm, h4.ne.symm]) h4
  · rw [Walk.support_concat]
    intro hmem
    rcases List.mem_append.mp hmem with h | h
    · exact hz h
    · exact h3.ne (List.mem_singleton.mp h)

/-- A path of the projection lifts to a path of twice its length, alternating between
vertices of `S` and midpoints outside `S`. -/
theorem lift_path {V : Type} (G : SimpleGraph V) (S : Set V)
    (indep : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (three : ∀ m a b c, a ∈ S → b ∈ S → c ∈ S → G.Adj m a → G.Adj m b → G.Adj m c →
      a = b ∨ a = c ∨ b = c)
    (H : SimpleGraph {v // v ∈ S})
    (hH : ∀ a b : {v // v ∈ S}, H.Adj a b → ∃ m, G.Adj a.1 m ∧ G.Adj b.1 m)
    {u a : {v // v ∈ S}} (p : H.Walk u a) (hp : p.IsPath) :
    ∃ lp : G.Walk u.1 a.1, lp.IsPath ∧ lp.length = 2 * p.length ∧
      ∀ x ∈ lp.support, (∃ h : x ∈ S, (⟨x, h⟩ : {v // v ∈ S}) ∈ p.support) ∨
        (x ∉ S ∧ ∃ b c : {v // v ∈ S}, s(b, c) ∈ p.edges ∧ G.Adj x b.1 ∧ G.Adj x c.1) := by
  induction p with
  | nil =>
    refine ⟨Walk.nil, Walk.IsPath.nil, rfl, ?_⟩
    intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    exact Or.inl ⟨Subtype.property _, by simp⟩
  | @cons u w a h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨hq, huq⟩ := hp
    obtain ⟨lq, hlq, hlen, hsup⟩ := ih hq
    obtain ⟨m, hum, hwm⟩ := hH u w h
    have hmS : m ∉ S := fun hm => indep u.1 u.2 m hm hum
    have hmlq : m ∉ lq.support := by
      intro hm
      rcases hsup m hm with ⟨hmS', _⟩ | ⟨_, b, c, hbc, hmb, hmc⟩
      · exact hmS hmS'
      · have hbne : b ≠ c := (q.adj_of_mem_edges hbc).ne
        have hb : b ∈ q.support := q.fst_mem_support_of_mem_edges hbc
        have hc : c ∈ q.support := q.snd_mem_support_of_mem_edges hbc
        have hub : u ≠ b := fun e => huq (e ▸ hb)
        have huc : u ≠ c := fun e => huq (e ▸ hc)
        have huw : u ≠ w := h.ne
        have e1 := three m u.1 w.1 b.1 u.2 w.2 b.2 hum.symm hwm.symm hmb
        have e2 := three m u.1 w.1 c.1 u.2 w.2 c.2 hum.symm hwm.symm hmc
        have hwb : w = b := by
          rcases e1 with e | e | e
          · exact absurd (Subtype.ext e) huw
          · exact absurd (Subtype.ext e) hub
          · exact Subtype.ext e
        have hwc : w = c := by
          rcases e2 with e | e | e
          · exact absurd (Subtype.ext e) huw
          · exact absurd (Subtype.ext e) huc
          · exact Subtype.ext e
        exact hbne (hwb.symm.trans hwc)
    have hulq : u.1 ∉ lq.support := by
      intro hu
      rcases hsup u.1 hu with ⟨_, hmem⟩ | ⟨hnot, _⟩
      · exact huq hmem
      · exact hnot u.2
    refine ⟨Walk.cons hum (Walk.cons hwm.symm lq), ?_, ?_, ?_⟩
    · rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff, Walk.support_cons]
      refine ⟨⟨hlq, hmlq⟩, ?_⟩
      intro hmem
      rcases List.mem_cons.mp hmem with e | e
      · exact hmS (e ▸ u.2)
      · exact hulq e
    · simp only [Walk.length_cons]
      omega
    · intro x hx
      rw [Walk.support_cons, Walk.support_cons] at hx
      rcases List.mem_cons.mp hx with e | hx
      · subst e
        exact Or.inl ⟨u.2, by simp⟩
      rcases List.mem_cons.mp hx with e | hx
      · subst e
        exact Or.inr ⟨hmS, u, w, by simp, hum.symm, hwm.symm⟩
      · rcases hsup x hx with ⟨hxS, hmem⟩ | ⟨hxS, b, c, hbc, hxb, hxc⟩
        · exact Or.inl ⟨hxS, by simp [hmem]⟩
        · exact Or.inr ⟨hxS, b, c, by simp [hbc], hxb, hxc⟩

/-- A cycle of the projection lifts to a cycle of twice its length. -/
theorem lift_proj_cycle {V : Type} (G : SimpleGraph V) (S : Set V)
    (indep : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (three : ∀ m a b c, a ∈ S → b ∈ S → c ∈ S → G.Adj m a → G.Adj m b → G.Adj m c →
      a = b ∨ a = c ∨ b = c)
    (H : SimpleGraph {v // v ∈ S})
    (hH : ∀ a b : {v // v ∈ S}, H.Adj a b → ∃ m, G.Adj a.1 m ∧ G.Adj b.1 m)
    {a : {v // v ∈ S}} (C : H.Walk a a) (hC : C.IsCycle) :
    ∃ (v : V) (C2 : G.Walk v v), C2.IsCycle ∧ C2.length = 2 * C.length := by
  cases C with
  | nil => exact absurd hC (by simp)
  | @cons _ u _ h p =>
    rw [Walk.cons_isCycle_iff] at hC
    obtain ⟨hp, hedge⟩ := hC
    obtain ⟨lp, hlp, hlen, hsup⟩ := lift_path G S indep three H hH p hp
    obtain ⟨m, ham, hum⟩ := hH a u h
    have hmS : m ∉ S := fun hm => indep a.1 a.2 m hm ham
    have hau : a ≠ u := h.ne
    have hmlp : m ∉ lp.support := by
      intro hm
      rcases hsup m hm with ⟨hmS', _⟩ | ⟨_, b, c, hbc, hmb, hmc⟩
      · exact hmS hmS'
      · have hbne : b ≠ c := (p.adj_of_mem_edges hbc).ne
        have e1 := three m a.1 u.1 b.1 a.2 u.2 b.2 ham.symm hum.symm hmb
        have e2 := three m a.1 u.1 c.1 a.2 u.2 c.2 ham.symm hum.symm hmc
        have hb : a = b ∨ u = b := by
          rcases e1 with e | e | e
          · exact absurd (Subtype.ext e) hau
          · exact Or.inl (Subtype.ext e)
          · exact Or.inr (Subtype.ext e)
        have hc : a = c ∨ u = c := by
          rcases e2 with e | e | e
          · exact absurd (Subtype.ext e) hau
          · exact Or.inl (Subtype.ext e)
          · exact Or.inr (Subtype.ext e)
        rcases hb with hb | hb <;> rcases hc with hc | hc
        · exact hbne (hb.symm.trans hc)
        · subst hb hc
          exact hedge hbc
        · subst hb hc
          apply hedge
          rw [Sym2.eq_swap]
          exact hbc
        · exact hbne (hb.symm.trans hc)
    refine ⟨a.1, Walk.cons ham (Walk.cons hum.symm lp), ?_, ?_⟩
    · rw [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]
      refine ⟨⟨hlp, hmlp⟩, ?_⟩
      rw [Walk.edges_cons]
      intro hmem
      rcases List.mem_cons.mp hmem with e | e
      · rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨e1, _⟩
        · exact hmS (e1 ▸ a.2)
        · exact hau (Subtype.ext e1)
      · exact hmlp (lp.snd_mem_support_of_mem_edges e)
    · simp only [Walk.length_cons]
      omega

/-- The projection step with a root: a nonempty independent set `S` such that no vertex has
exactly one or at least three neighbours in `S` gives a graph on `S` in which every vertex
has at least the degree it has in `G`, and whose cycles lift to cycles of twice their
length. -/
theorem project_step_rooted {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (r : V) (hdeg : ∀ x, x ≠ r → 3 ≤ G.degree x) (hpos : ∀ x, 0 < G.degree x)
    (square : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 → G.Adj y w2 →
      w1 = w2)
    (S : Set V) (hS : S.Nonempty) (indep : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (other : ∀ v a, a ∈ S → G.Adj v a → ∃ b ∈ S, b ≠ a ∧ G.Adj v b)
    (three : ∀ m a b c, a ∈ S → b ∈ S → c ∈ S → G.Adj m a → G.Adj m b → G.Adj m c →
      a = b ∨ a = c ∨ b = c)
    (ih : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
      Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ H.degree x) →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have other' : ∀ (a : {v // v ∈ S}) (m : V), G.Adj a.1 m →
      ∃ b : {v // v ∈ S}, b ≠ a ∧ G.Adj m b.1 := by
    intro a m ham
    obtain ⟨b, hb, hne, hmb⟩ := other m a.1 a.2 ham.symm
    exact ⟨⟨b, hb⟩, fun e => hne (congrArg Subtype.val e), hmb⟩
  let H : SimpleGraph {v // v ∈ S} := SimpleGraph.fromRel
    (fun a b => ∃ m, G.Adj a.1 m ∧ G.Adj b.1 m)
  have hH : ∀ a b : {v // v ∈ S}, H.Adj a b → ∃ m, G.Adj a.1 m ∧ G.Adj b.1 m := by
    intro a b h
    rcases h.2 with ⟨m, h1, h2⟩ | ⟨m, h1, h2⟩
    · exact ⟨m, h1, h2⟩
    · exact ⟨m, h2, h1⟩
  have hH2 : ∀ a b : {v // v ∈ S}, a ≠ b → (∃ m, G.Adj a.1 m ∧ G.Adj b.1 m) → H.Adj a b :=
    fun a b hne h => ⟨hne, Or.inl h⟩
  have hdegH : ∀ a : {v // v ∈ S}, G.degree a.1 ≤ H.degree a := by
    intro a
    let g : V → {v // v ∈ S} := fun m =>
      if h : ∃ b : {v // v ∈ S}, b ≠ a ∧ G.Adj m b.1 then Classical.choose h else a
    have gspec : ∀ m, G.Adj a.1 m → g m ≠ a ∧ G.Adj m (g m).1 := by
      intro m ham
      have h := other' a m ham
      have hg : g m = Classical.choose h := dif_pos h
      rw [hg]
      exact Classical.choose_spec h
    have hle : (G.neighborFinset a.1).card ≤ (H.neighborFinset a).card := by
      apply Finset.card_le_card_of_injOn g
      · intro m hm
        rw [Finset.mem_coe, mem_neighborFinset] at hm ⊢
        exact hH2 a (g m) (gspec m hm).1.symm ⟨m, hm, (gspec m hm).2.symm⟩
      · intro m1 hm1 m2 hm2 e
        rw [Finset.mem_coe, mem_neighborFinset] at hm1 hm2
        have h1 := gspec m1 hm1
        have h2 := gspec m2 hm2
        rw [← e] at h2
        exact square a.1 (g m1).1 m1 m2 (fun e' => h1.1 (Subtype.ext e').symm) hm1 h1.2.symm
          hm2 h2.2.symm
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact hle
  obtain ⟨s0, hs0⟩ := hS
  obtain ⟨rS, hrS⟩ : ∃ rS : {v // v ∈ S}, ∀ a : {v // v ∈ S}, a ≠ rS → a.1 ≠ r := by
    by_cases h : r ∈ S
    · exact ⟨⟨r, h⟩, fun a ha e => ha (Subtype.ext e)⟩
    · exact ⟨⟨s0, hs0⟩, fun a _ e => h (e ▸ a.2)⟩
  obtain ⟨t, ht⟩ := (G.degree_pos_iff_exists_adj rS.1).mp (hpos rS.1)
  obtain ⟨b, hb, _⟩ := other' rS t ht
  have smaller : Fintype.card {v // v ∈ S} < Fintype.card V :=
    Fintype.card_subtype_lt (x := t) (fun h => indep rS.1 rS.2 t h ht)
  obtain ⟨k, v, C, hk, hC, hl⟩ := ih _ H rS smaller ⟨b, hb⟩
    (fun a ha => (hdeg a.1 (hrS a ha)).trans (hdegH a))
  obtain ⟨v2, C2, hC2, hl2⟩ := lift_proj_cycle G S indep three H hH C hC
  exact ⟨k + 1, v2, C2, by omega, hC2, by rw [hl2, hl, pow_succ, mul_comm]⟩

/-- Two paths that meet only at their common endpoint concatenate to a path. -/
theorem append_isPath {V : Type} (G : SimpleGraph V) {a b c : V} (p : G.Walk a b)
    (q : G.Walk b c) (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ x ∈ p.support, x ∈ q.support → x = b) : (p.append q).IsPath := by
  induction p with
  | nil => simpa using hq
  | @cons a a' b e p' ih =>
    rw [Walk.cons_isPath_iff] at hp
    rw [Walk.cons_append, Walk.cons_isPath_iff]
    refine ⟨ih q hp.1 hq (fun x hx hxq => h x (by simp [hx]) hxq), ?_⟩
    rw [Walk.mem_support_append_iff]
    rintro (h1 | h2)
    · exact hp.2 h1
    · have hab : a = b := h a (by simp) h2
      apply hp.2
      rw [hab]
      exact p'.end_mem_support

/-- A path of length at least two and a return path that meets it only at the two ends
close up to a cycle. -/
theorem close_append {V : Type} (G : SimpleGraph V) {x y : V} (w : G.Walk x y)
    (lp : G.Walk y x) (hw : w.IsPath) (hlp : lp.IsPath) (hlen : 2 ≤ w.length)
    (hint : ∀ z ∈ w.support, z ∈ lp.support → z = x ∨ z = y) : (w.append lp).IsCycle := by
  cases w with
  | nil => simp at hlen
  | @cons _ x1 _ e w' =>
    rw [Walk.cons_isPath_iff] at hw
    rw [Walk.cons_append, Walk.cons_isCycle_iff]
    constructor
    · apply append_isPath G w' lp hw.1 hlp
      intro z hz hzl
      rcases hint z (by simp [hz]) hzl with h | h
      · exact absurd (h ▸ hz) hw.2
      · exact h
    · rw [Walk.edges_append]
      intro hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hw.2 (w'.fst_mem_support_of_mem_edges h)
      · have hx1 : x1 ∈ lp.support := lp.snd_mem_support_of_mem_edges h
        rcases hint x1 (by simp) hx1 with h1 | h1
        · exact e.ne h1.symm
        · subst h1
          cases w' with
          | nil => simp at hlen
          | cons e' w'' =>
            have hw1 := hw.1
            rw [Walk.cons_isPath_iff] at hw1
            exact hw1.2 w''.end_mem_support

/-- In a subdivision whose edges are paths of a common length `L`, a path of the underlying
graph lifts to a path `L` times as long. -/
theorem lift_sub_path {V : Type} (G : SimpleGraph V) (T : Set V) (H : SimpleGraph T) (L : ℕ)
    (P : ∀ a b : T, H.Adj a b → G.Walk a.1 b.1)
    (hP : ∀ a b (h : H.Adj a b), (P a b h).IsPath ∧ (P a b h).length = L)
    (branch : ∀ a b (h : H.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b)
    (disj : ∀ a b (h : H.Adj a b) c d (h' : H.Adj c d), s(a, b) ≠ s(c, d) →
      ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T)
    {u a : T} (p : H.Walk u a) (hp : p.IsPath) :
    ∃ lp : G.Walk u.1 a.1, lp.IsPath ∧ lp.length = L * p.length ∧
      ∀ x ∈ lp.support, x = a.1 ∨
        ∃ b c, ∃ h : H.Adj b c, s(b, c) ∈ p.edges ∧ x ∈ (P b c h).support := by
  induction p with
  | nil => exact ⟨Walk.nil, Walk.IsPath.nil, by simp, fun x hx => Or.inl (by simpa using hx)⟩
  | @cons u w a h q ih =>
    rw [Walk.cons_isPath_iff] at hp
    obtain ⟨hq, huq⟩ := hp
    obtain ⟨lq, hlq, hlen, hsup⟩ := ih hq
    obtain ⟨hPp, hPl⟩ := hP u w h
    have hmeet : ∀ x ∈ (P u w h).support, x ∈ lq.support → x = w.1 := by
      intro x hx1 hx2
      have key : ∀ c : T, c.1 = x → c ∈ q.support → x = w.1 := by
        intro c hcx hcq
        rcases branch u w h c (by rw [hcx]; exact hx1) with e | e
        · exact absurd (e ▸ hcq) huq
        · rw [← hcx, e]
      rcases hsup x hx2 with e | ⟨b, c, hbc, hmem, hx3⟩
      · exact key a e.symm q.end_mem_support
      · have hb : b ∈ q.support := q.fst_mem_support_of_mem_edges hmem
        have hc : c ∈ q.support := q.snd_mem_support_of_mem_edges hmem
        have hne : s(u, w) ≠ s(b, c) := by
          intro e
          rcases Sym2.eq_iff.mp e with ⟨e1, _⟩ | ⟨e1, _⟩
          · exact huq (e1 ▸ hb)
          · exact huq (e1 ▸ hc)
        have hxT : x ∈ T := disj u w h b c hbc hne x hx1 hx3
        rcases branch b c hbc ⟨x, hxT⟩ hx3 with e | e
        · exact key ⟨x, hxT⟩ rfl (by rw [e]; exact hb)
        · exact key ⟨x, hxT⟩ rfl (by rw [e]; exact hc)
    refine ⟨(P u w h).append lq, append_isPath G _ _ hPp hlq hmeet, ?_, ?_⟩
    · rw [Walk.length_append, hPl, hlen, Walk.length_cons]
      ring
    · intro x hx
      rw [Walk.mem_support_append_iff] at hx
      rcases hx with hx | hx
      · exact Or.inr ⟨u, w, h, by simp, hx⟩
      · rcases hsup x hx with e | ⟨b, c, hbc, hmem, hx3⟩
        · exact Or.inl e
        · exact Or.inr ⟨b, c, hbc, by simp [hmem], hx3⟩

/-- In a subdivision whose edges are paths of a common length `L ≥ 2`, a cycle of the
underlying graph lifts to a cycle `L` times as long. -/
theorem lift_sub_cycle {V : Type} (G : SimpleGraph V) (T : Set V) (H : SimpleGraph T) (L : ℕ)
    (hL : 2 ≤ L) (P : ∀ a b : T, H.Adj a b → G.Walk a.1 b.1)
    (hP : ∀ a b (h : H.Adj a b), (P a b h).IsPath ∧ (P a b h).length = L)
    (branch : ∀ a b (h : H.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b)
    (disj : ∀ a b (h : H.Adj a b) c d (h' : H.Adj c d), s(a, b) ≠ s(c, d) →
      ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T)
    {a : T} (C : H.Walk a a) (hC : C.IsCycle) :
    ∃ (v : V) (C2 : G.Walk v v), C2.IsCycle ∧ C2.length = L * C.length := by
  cases C with
  | nil => exact absurd hC (by simp)
  | @cons _ u _ h p =>
    rw [Walk.cons_isCycle_iff] at hC
    obtain ⟨hp, hedge⟩ := hC
    obtain ⟨lp, hlp, hlen, hsup⟩ := lift_sub_path G T H L P hP branch disj p hp
    obtain ⟨hPp, hPl⟩ := hP a u h
    refine ⟨a.1, (P a u h).append lp, close_append G _ lp hPp hlp (by omega) ?_, ?_⟩
    · intro z hz1 hz2
      rcases hsup z hz2 with e | ⟨b, c, hbc, hmem, hz3⟩
      · exact Or.inl e
      · have hne : s(a, u) ≠ s(b, c) := fun e => hedge (e ▸ hmem)
        have hzT : z ∈ T := disj a u h b c hbc hne z hz1 hz3
        rcases branch a u h ⟨z, hzT⟩ hz1 with e | e
        · exact Or.inl (congrArg Subtype.val e)
        · exact Or.inr (congrArg Subtype.val e)
    · rw [Walk.length_append, hPl, hlen, Walk.length_cons]
      ring

/-- The subdivision step with a root: if the graph contains, on a proper vertex subset `T`, a
subdivision of a graph `H` in which every vertex other than `t` has degree at least three
and every edge of `H` is a path of the same length `2 ^ j`, then it has a cycle of length a
power of two (given the rooted statement for all graphs on fewer vertices). -/
theorem subdivision_step_rooted {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (T : Set V) (H : SimpleGraph T) (j : ℕ)
    (P : ∀ a b : T, H.Adj a b → G.Walk a.1 b.1) (t : T) (hT : ∃ a : T, a ≠ t)
    (proper : T ≠ Set.univ)
    (deg3 : ∀ a : T, a ≠ t →
      ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ H.Adj a b ∧ H.Adj a c ∧ H.Adj a d)
    (hP : ∀ a b (h : H.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j)
    (branch : ∀ a b (h : H.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b)
    (disj : ∀ a b (h : H.Adj a b) c d (h' : H.Adj c d), s(a, b) ≠ s(c, d) →
      ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T)
    (ih : ∀ (W : Type) (K : SimpleGraph W) [Fintype W] [DecidableRel K.Adj] (r : W),
      Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ K.degree x) →
      ∃ (k : ℕ) (v : W) (c : K.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have hdegH : ∀ a : T, a ≠ t → 3 ≤ H.degree a := by
    intro a ha
    obtain ⟨b, c, d, hbc, hbd, hcd, hab, hac, had⟩ := deg3 a ha
    rw [← card_neighborFinset_eq_degree]
    exact Finset.two_lt_card.mpr ⟨b, by simpa using hab, c, by simpa using hac, d,
      by simpa using had, hbc, hbd, hcd⟩
  have smaller : Fintype.card T < Fintype.card V := by
    have hex : ∃ x, x ∉ T := by
      by_contra hall
      push Not at hall
      exact proper (Set.eq_univ_of_forall hall)
    obtain ⟨x, hx⟩ := hex
    exact Fintype.card_subtype_lt (x := x) hx
  obtain ⟨k, v, C, hk, hC, hl⟩ := ih _ H t smaller hT hdegH
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    let φ : H →g G := ⟨Subtype.val, fun {a b} h =>
      Walk.adj_of_length_eq_one (by simpa using (hP a b h).2)⟩
    exact ⟨k, v.1, C.map φ, hk, hC.map Subtype.val_injective, by simpa using hl⟩
  · have hL : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj
    obtain ⟨v2, C2, hC2, hl2⟩ := lift_sub_cycle G T H (2 ^ j) hL P hP branch disj C hC
    exact ⟨j + k, v2, C2, by omega, hC2, by rw [hl2, hl, pow_add]⟩

theorem solve_rooted (cubic : H1) (deficient : H2) (n : ℕ) :
    ∀ (m : ℕ) (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] (r : V),
      Fintype.card V = n → G.edgeFinset.card = m → (∃ x, x ≠ r) →
      (∀ x, x ≠ r → 3 ≤ G.degree x) →
      ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  induction n using Nat.strong_induction_on with
  | h n ihV =>
    intro m
    induction m using Nat.strong_induction_on with
    | h m ihE =>
      intro V G finite dec r hn hm hex hdeg
      classical
      have ihR : ∀ (W : Type) (H : SimpleGraph W) [Fintype W] [DecidableRel H.Adj] (r : W),
          Fintype.card W < Fintype.card V → (∃ x, x ≠ r) → (∀ x, x ≠ r → 3 ≤ H.degree x) →
          ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
        fun W H _ _ r hlt hex hdeg => ihV _ (hn ▸ hlt) _ W H r rfl rfl hex hdeg
      -- Deleting an edge and rooting the result at `r'`.
      have delete : ∀ a b r' : V, G.Adj a b → (∃ x, x ≠ r') →
          (∀ x, x ≠ r' →
            3 ≤ G.degree x ∧ (x = a → 3 < G.degree x) ∧ (x = b → 3 < G.degree x)) →
          ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
        intro a b r' hadj hex' h
        let H := G.deleteEdges {s(a, b)}
        have hdegH : ∀ x, x ≠ r' → 3 ≤ H.degree x := fun x hx =>
          delete_edge_degree G a b x (h x hx).1 (h x hx).2.1 (h x hx).2.2
        have reduced : H.edgeFinset = G.edgeFinset.erase s(a, b) := by
          ext e
          simp [H, edgeSet_deleteEdges, and_comm]
        have edgeOf : s(a, b) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hadj
        have strict : H.edgeFinset.card < G.edgeFinset.card := by
          rw [reduced]
          exact Finset.card_erase_lt_of_mem edgeOf
        obtain ⟨k, v, c, hk, hc, hl⟩ := ihE _ (hm ▸ strict) V H r' hn rfl hex' hdegH
        let leG : H ≤ G := G.deleteEdges_le _
        exact ⟨k, v, c.mapLe leG, hk, hc.mapLe leG, by simpa using hl⟩
      -- A root of degree at most one is deleted.
      by_cases hr2 : 2 ≤ G.degree r
      swap
      · have hone : ∀ a b, G.Adj r a → G.Adj r b → a = b := by
          have hc : (G.neighborFinset r).card ≤ 1 := by
            rw [card_neighborFinset_eq_degree]
            omega
          rw [Finset.card_le_one] at hc
          intro a b ha hb
          exact hc a ((G.mem_neighborFinset r a).mpr ha) b ((G.mem_neighborFinset r b).mpr hb)
        obtain ⟨x0, hx0⟩ := hex
        obtain ⟨r1, hr1, hr1adj⟩ : ∃ r1, r1 ≠ r ∧ ∀ a, G.Adj r a → a = r1 := by
          by_cases h : ∃ a, G.Adj r a
          · obtain ⟨a, ha⟩ := h
            exact ⟨a, ha.ne.symm, fun b hb => hone b a hb ha⟩
          · push Not at h
            exact ⟨x0, hx0, fun a ha => absurd ha (h a)⟩
        let S : Set V := {v | v ≠ r}
        let H := G.induce S
        obtain ⟨c, hc1, hc2⟩ := exists_adj_ne G r1 r (by have := hdeg r1 hr1; omega)
        have hexH : ∃ u : S, u ≠ ⟨r1, hr1⟩ :=
          ⟨⟨c, hc2⟩, fun e => hc1.ne (congrArg Subtype.val e).symm⟩
        have hdegH : ∀ u : S, u ≠ ⟨r1, hr1⟩ → 3 ≤ H.degree u := by
          intro u hu
          have unchanged : H.degree u = G.degree u.val :=
            SimpleGraph.degree_induce_of_neighborSet_subset
              (fun y hy eq => hu (Subtype.ext (hr1adj u.val (eq ▸ hy).symm)))
          have := hdeg u.val u.property
          omega
        have hv : Fintype.card S < Fintype.card V :=
          Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
            (b := r) (fun ⟨x, eq⟩ => x.property eq)
        obtain ⟨k, v, c, hk, hc, hl⟩ :=
          ihV _ (hn ▸ hv) _ S H ⟨r1, hr1⟩ rfl rfl hexH hdegH
        let lift : H →g G := ⟨Subtype.val, fun h => h⟩
        exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩
      have hpos : ∀ v, 0 < G.degree v := by
        intro v
        by_cases hv : v = r
        · rw [hv]
          omega
        · have := hdeg v hv
          omega
      by_cases hcyc : ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k
      · exact hcyc
      have square : ∀ x y w1 w2 : V, x ≠ y → G.Adj x w1 → G.Adj y w1 → G.Adj x w2 →
          G.Adj y w2 → w1 = w2 := by
        intro x y w1 w2 hxy h1 h2 h3 h4
        by_contra hw
        exact hcyc (four_cycle G hxy hw h1 h2 h3 h4)
      have odd_set : ∀ S : Set V, S.Nonempty → (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) →
          ∃ v, (∃ a ∈ S, G.Adj v a ∧ ∀ b ∈ S, G.Adj v b → b = a) ∨
            ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
              G.Adj v a ∧ G.Adj v b ∧ G.Adj v c := by
        intro S hS indep
        by_contra hneg
        apply hcyc
        refine project_step_rooted G r hdeg hpos square S hS indep ?_ ?_ ihR
        · intro v a ha hva
          by_contra hc
          exact hneg ⟨v, Or.inl ⟨a, ha, hva, fun b hb hvb => by
            by_contra hne
            exact hc ⟨b, hb, hne, hvb⟩⟩⟩
        · intro m a b c ha hb hc hma hmb hmc
          by_contra hne
          push Not at hne
          exact hneg ⟨m, Or.inr ⟨a, ha, b, hb, c, hc, hne.1, hne.2.1, hne.2.2, hma, hmb, hmc⟩⟩
      have no_sub : ∀ (T : Set V) (K : SimpleGraph T) (j : ℕ)
          (P : ∀ a b : T, K.Adj a b → G.Walk a.1 b.1) (t : T), (∃ a : T, a ≠ t) →
          T ≠ Set.univ →
          (∀ a : T, a ≠ t →
            ∃ b c d : T, b ≠ c ∧ b ≠ d ∧ c ≠ d ∧ K.Adj a b ∧ K.Adj a c ∧ K.Adj a d) →
          (∀ a b (h : K.Adj a b), (P a b h).IsPath ∧ (P a b h).length = 2 ^ j) →
          (∀ a b (h : K.Adj a b) (c : T), c.1 ∈ (P a b h).support → c = a ∨ c = b) →
          (∀ a b (h : K.Adj a b) c d (h' : K.Adj c d), s(a, b) ≠ s(c, d) →
            ∀ x ∈ (P a b h).support, x ∈ (P c d h').support → x ∈ T) → False :=
        fun T K j P t hT proper deg3 hP branch disj =>
          hcyc (subdivision_step_rooted G T K j P t hT proper deg3 hP branch disj ihR)
      by_cases hr3 : 3 ≤ G.degree r
      · -- Every vertex has degree at least three.
        have hall : ∀ v, 3 ≤ G.degree v := by
          intro v
          by_cases hv : v = r
          · rw [hv]
            exact hr3
          · exact hdeg v hv
        have linked : ∀ x y : V, x ≠ y →
            ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
          intro x y hxy
          have hcard := (merged_card G x y (fun w1 w2 => square x y w1 w2 hxy)).1
          have hdx := hall x
          have hdy := hall y
          refine Or.resolve_left ?_ hcyc
          by_cases hc : ∃ w, G.Adj x w ∧ G.Adj y w
          · obtain ⟨w, hw1, hw2⟩ := hc
            refine merge_step_rooted G x y hxy w hw2.ne.symm ⟨x, hxy, hw1.ne⟩
              (fun _ => by omega) ?_ ihR
            intro u _ _ huw
            exact ⟨hall u, fun h1 h2 => absurd (square x y u w hxy h1 h2 hw1 hw2) huw⟩
          · push Not at hc
            obtain ⟨u0, hu0, hu0y⟩ := exists_adj_ne G x y (by omega)
            refine merge_step_rooted G x y hxy x hxy ⟨u0, hu0y, hu0.ne.symm⟩
              (fun h => absurd rfl h) ?_ ihR
            intro u _ _ _
            exact ⟨hall u, fun h1 h2 => absurd h2 (hc u h1)⟩
        have avoid : ∀ x y z : V, x ≠ y → G.Adj x z → z ≠ y → (∀ w, G.Adj x w → ¬ G.Adj y w) →
            ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k ∧
              s(x, z) ∉ p.edges :=
          fun x y z hxy hxz hzy hnc =>
            (merge_avoid_step G x y z hxy hxz hzy hnc hall ihR).resolve_left hcyc
        have connected : G.Connected := by
          have : Nonempty V := ⟨r⟩
          refine ⟨fun x y => ?_⟩
          by_cases hxy : x = y
          · rw [hxy]
          · obtain ⟨_, p, _⟩ := linked x y hxy
            exact ⟨p⟩
        by_cases uniform : ∀ v, G.degree v = 3
        · have closure : ∀ v a b : V, G.Adj v a → G.Adj v b → a ≠ b → ¬ G.Adj a b →
              ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ v ∉ p.support ∧
                p.length + 1 = 2 ^ k := by
            intro v a b hva hvb hab hnab
            obtain ⟨c, hvc, hca, hcb, honly⟩ :=
              three_neighbours G v a b (uniform v) hva hvb hab
            exact (suppress_step G v a b c c hva hvb hab hca hcb hnab honly hvc.ne.symm
              (fun u _ => hall u) (fun h => absurd rfl h) ihR).resolve_left hcyc
          exact cubic V G uniform connected square linked avoid closure odd_set no_sub
        · rw [not_forall] at uniform
          obtain ⟨a, ha⟩ := uniform
          have ha4 : 3 < G.degree a := by
            have := hall a
            omega
          obtain ⟨b, hab⟩ := (G.degree_pos_iff_exists_adj a).mp (hpos a)
          refine delete a b b hab ⟨a, hab.ne⟩ ?_
          intro x hx
          exact ⟨hall x, fun e => by rw [e]; exact ha4, fun e => absurd e hx⟩
      · -- The root has degree two.
        have hr : G.degree r = 2 := by omega
        have edge : ∀ a b, G.Adj a b → G.degree a ≤ 3 ∨ G.degree b ≤ 3 := by
          intro a b hab
          by_contra hne
          push Not at hne
          apply hcyc
          refine delete a b r hab hex ?_
          intro x hx
          exact ⟨hdeg x hx, fun e => by rw [e]; exact hne.1, fun e => by rw [e]; exact hne.2⟩
        have nbr : ∀ a, G.Adj r a → G.degree a = 3 := by
          intro a hra
          by_contra hne
          have h3 := hdeg a hra.ne.symm
          apply hcyc
          refine delete r a r hra hex ?_
          intro x hx
          exact ⟨hdeg x hx, fun e => absurd e hx, fun e => by rw [e]; omega⟩
        have cubicNbr : ∀ w, w ≠ r → ∃ x, G.Adj w x ∧ G.degree x = 3 := by
          intro w hw
          by_contra bad
          push Not at bad
          apply hcyc
          let S : Set V := {v | v ≠ w}
          let H := G.induce S
          obtain ⟨c, hc1, hc2⟩ := exists_adj_ne G w r (by have := hdeg w hw; omega)
          have hexH : ∃ u : S, u ≠ ⟨r, Ne.symm hw⟩ :=
            ⟨⟨c, hc1.ne.symm⟩, fun e => hc2 (congrArg Subtype.val e)⟩
          have hdegH : ∀ u : S, u ≠ ⟨r, Ne.symm hw⟩ → 3 ≤ H.degree u := by
            intro u hu
            have hur : u.val ≠ r := fun e => hu (Subtype.ext e)
            have lower := hdeg u.val hur
            by_cases hx : G.Adj u.val w
            · have higher : 3 < G.degree u.val := by
                have ne := bad u.val hx.symm
                omega
              have erased : (H.neighborFinset u).map (.subtype (· ∈ S)) =
                  (G.neighborFinset u.val).erase w := by
                rw [SimpleGraph.map_neighborFinset_induce]
                ext y
                simp [S, and_comm]
              have cards := congrArg Finset.card erased
              rw [Finset.card_map, card_neighborFinset_eq_degree,
                Finset.card_erase_of_mem ((G.mem_neighborFinset u.val w).mpr hx),
                card_neighborFinset_eq_degree] at cards
              omega
            · have unchanged : H.degree u = G.degree u.val :=
                SimpleGraph.degree_induce_of_neighborSet_subset
                  (fun y hy eq => hx (eq ▸ hy))
              omega
          have hv : Fintype.card S < Fintype.card V :=
            Fintype.card_lt_of_injective_of_notMem Subtype.val Subtype.val_injective
              (b := w) (fun ⟨x, eq⟩ => x.property eq)
          obtain ⟨k, v, c, hk, hc, hl⟩ := ihR S H ⟨r, Ne.symm hw⟩ hv hexH hdegH
          let lift : H →g G := ⟨Subtype.val, fun h => h⟩
          exact ⟨k, v.val, c.map lift, hk, hc.map Subtype.val_injective, by simpa using hl⟩
        -- Pairs containing the root.
        have keyR : ∀ y : V, y ≠ r → (G.Adj r y → ∀ w, G.Adj r w → ¬ G.Adj y w) →
            ∃ (k : ℕ) (p : G.Walk r y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
          intro y hy hβ
          have hdy := hdeg y hy
          refine Or.resolve_left ?_ hcyc
          by_cases hc : ∃ w, G.Adj r w ∧ G.Adj y w
          · obtain ⟨w, hw1, hw2⟩ := hc
            have hna : ¬ G.Adj r y := fun h => hβ h w hw1 hw2
            have hcard := (merged_card G r y (fun w1 w2 => square r y w1 w2 hy.symm)).2.1 hna
            refine merge_step_rooted G r y hy.symm w hw2.ne.symm ⟨r, hy.symm, hw1.ne⟩
              (fun _ => by omega) ?_ ihR
            intro u hur _ huw
            exact ⟨hdeg u hur,
              fun h1 h2 => absurd (square r y u w hy.symm h1 h2 hw1 hw2) huw⟩
          · push Not at hc
            obtain ⟨u0, hu0, hu0r⟩ := exists_adj_ne G y r (by omega)
            refine merge_step_rooted G r y hy.symm r hy.symm ⟨u0, hu0.ne.symm, hu0r⟩
              (fun h => absurd rfl h) ?_ ihR
            intro u hur _ _
            exact ⟨hdeg u hur, fun h1 h2 => absurd h2 (hc u h1)⟩
        have linked : ∀ x y : V, x ≠ y →
            (x ≠ r → y ≠ r → ∀ w, G.Adj x w → G.Adj y w → w = r ∨ 3 < G.degree w) →
            ((x = r ∨ y = r) → G.Adj x y → ∀ w, G.Adj x w → ¬ G.Adj y w) →
            ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
          intro x y hxy hα hβ
          by_cases hxr : x = r
          · have hy : y ≠ r := fun e => hxy (hxr.trans e.symm)
            have hβ' := hβ (Or.inl hxr)
            rw [hxr] at hβ'
            have h := keyR y hy hβ'
            rw [← hxr] at h
            exact h
          by_cases hyr : y = r
          · have hβ' : G.Adj r x → ∀ w, G.Adj r w → ¬ G.Adj x w := by
              intro hadj w h1 h2
              rw [← hyr] at hadj h1
              exact hβ (Or.inr hyr) hadj.symm w h2 h1
            have h := keyR x hxr hβ'
            rw [← hyr] at h
            obtain ⟨k, p, hk, hp, hl⟩ := h
            exact ⟨k, p.reverse, hk, hp.reverse, by rw [Walk.length_reverse]; exact hl⟩
          have hcard := (merged_card G x y (fun w1 w2 => square x y w1 w2 hxy)).1
          have hdx := hdeg x hxr
          have hdy := hdeg y hyr
          refine Or.resolve_left ?_ hcyc
          refine merge_step_rooted G x y hxy r (Ne.symm hyr) ⟨x, hxy, hxr⟩
            (fun _ => by omega) ?_ ihR
          intro u _ _ hur
          refine ⟨hdeg u hur, fun h1 h2 => ?_⟩
          rcases hα hxr hyr u h1 h2 with e | e
          · exact absurd e hur
          · exact e
        have closure : ∀ v a b c : V, G.degree v = 3 → G.Adj v a → G.Adj v b → G.Adj v c →
            a ≠ b → c ≠ a → c ≠ b → ¬ G.Adj a b → (c = r ∨ 3 < G.degree c) →
            ∃ (k : ℕ) (p : G.Walk a b), 2 ≤ k ∧ p.IsPath ∧ v ∉ p.support ∧
              p.length + 1 = 2 ^ k := by
          intro v a b c hv3 hva hvb hvc hab hca hcb hnab hcr
          have hrv : r ≠ v := by
            intro e
            rw [← e] at hv3
            omega
          obtain ⟨c', _, _, _, honly'⟩ := three_neighbours G v a b hv3 hva hvb hab
          have honly : ∀ u, G.Adj v u → u = a ∨ u = b ∨ u = c := by
            intro u hu
            rcases honly' u hu with e | e | e
            · exact Or.inl e
            · exact Or.inr (Or.inl e)
            · rcases honly' c hvc with e2 | e2 | e2
              · exact absurd e2 hca
              · exact absurd e2 hcb
              · exact Or.inr (Or.inr (e.trans e2.symm))
          exact (suppress_step G v a b c r hva hvb hab hca hcb hnab honly hrv hdeg
            (fun h => hcr.resolve_left h) ihR).resolve_left hcyc
        exact deficient V G r hr hdeg edge nbr cubicNbr square linked closure odd_set no_sub

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro cubic deficient V G finite dec minimum
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let i : H ≃g G := SimpleGraph.Iso.comap e G
  have minimumH : 3 ≤ H.minDegree := i.minDegree_eq ▸ minimum
  obtain ⟨r⟩ := nonempty_of_min_degree H minimumH
  have hdeg : ∀ x, 3 ≤ H.degree x := fun x => minimumH.trans (H.minDegree_le_degree x)
  obtain ⟨x, hx⟩ := (H.degree_pos_iff_exists_adj r).mp
    (Nat.lt_of_lt_of_le (by decide) (hdeg r))
  obtain ⟨k, v, c, hk, hc, hl⟩ :=
    solve_rooted cubic deficient _ _ _ H r rfl rfl ⟨x, hx.ne.symm⟩ (fun x _ => hdeg x)
  exact ⟨k, i v, c.map i.toHom, hk, hc.map i.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R8
