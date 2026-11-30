import FormalConjectures.ErdosProblems.«64»
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

-- uses note #533189
/-!
Global vertex-and-edge-minimal counterexample reduction for Erdos Problem 64:
1. Eliminates all bipartite graphs (not Colorable 2) via edge identification and 2-coloring parity.
2. Establishes universal dyadic (2^k)-paths between distinct vertices without a degree-3 common
   neighbor, and (2^k + 1)-cycle coverage (k >= 2) of all triangle-free edges.
3. Eliminates disconnected graphs and bridges (2-edge-connectivity) via folded double-copy gluing.
4. Splits into girth >= 5 non-bipartite critical graphs of order >= 10 (H1) and triangle-containing
   diamond-free non-bipartite critical graphs of order >= 8 (H2).
-/

namespace OMA.R_Erdos64_erdos_64_R7

open SimpleGraph

lemma rotate_length {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v u : V}
    (c : G.Walk v v) (hu : u ∈ c.support) :
    (c.rotate u hu).length = c.length := by
  have hspec := congrArg Walk.length (Walk.take_spec c hu)
  rw [Walk.length_append] at hspec
  dsimp [Walk.rotate]
  rw [Walk.length_append]
  omega

lemma path_self_eq_nil {V : Type*} {G : SimpleGraph V} {u : V}
    (p : G.Walk u u) (hp : p.IsPath) : p = Walk.nil := by
  cases p with
  | nil => rfl
  | cons h q =>
    rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons] at hp
    exact False.elim (hp.1 (Walk.end_mem_support q))

lemma path_cons_isCycle {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk v u) (hp : p.IsPath) (hlen : 2 ≤ p.length) (h : G.Adj u v) :
    (Walk.cons h p).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨hp, ?_⟩
  cases p with
  | nil =>
    simp at hlen
  | cons h1 q =>
    rename_i w
    have hnodup : (v :: q.support).Nodup := by
      simpa [Walk.isPath_def] using hp
    have hv_not : v ∉ q.support := (List.nodup_cons.mp hnodup).1
    have hq_path : q.IsPath := hp.of_cons
    intro hmem
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem_q
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · exact G.loopless.irrefl u h
      · have hq_nil : q = Walk.nil := path_self_eq_nil q hq_path
        subst hq_nil
        simp at hlen
    · exact hv_not (Walk.snd_mem_support_of_mem_edges q hmem_q)

lemma concat_isPath_of_notMem {V : Type*} {G : SimpleGraph V} {u v w : V}
    (p : G.Walk u v) (hp : p.IsPath) (h : G.Adj v w) (hw : w ∉ p.support) :
    (p.concat h).IsPath := by
  rw [Walk.isPath_def, Walk.support_concat]
  rw [Walk.isPath_def] at hp
  exact List.Nodup.append hp (List.nodup_singleton w) (by
    intro z hz1 hz2
    rw [List.mem_singleton] at hz2
    subst hz2
    exact hw hz1)

lemma cons_concat_isPath {V : Type*} {G : SimpleGraph V} {x u1 u2 y : V}
    (q : G.Walk u1 u2) (hq : q.IsPath)
    (hx1 : G.Adj x u1) (hy2 : G.Adj u2 y)
    (hx : x ∉ q.support) (hy : y ∉ q.support) (hxy : x ≠ y) :
    (Walk.cons hx1 (q.concat hy2)).IsPath := by
  have hcat : (q.concat hy2).IsPath := concat_isPath_of_notMem q hq hy2 hy
  rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
  refine ⟨?_, (Walk.isPath_def _).mp hcat⟩
  rw [Walk.support_concat, List.mem_append, List.mem_singleton]
  rintro (hmem | rfl)
  · exact hx hmem
  · exact hxy rfl

lemma peel_cycle_at {V : Type*} {G : SimpleGraph V} {x : V}
    (c : G.Walk x x) (hc : c.IsCycle) (hlen : 4 ≤ c.length) :
    ∃ (u1 u2 : V), G.Adj x u1 ∧ G.Adj x u2 ∧
      ∃ (q : G.Walk u1 u2), q.IsPath ∧ q.length + 2 = c.length ∧ x ∉ q.support := by
  cases c with
  | nil =>
    simp at hlen
  | cons h1 p_tail =>
    rename_i u1
    have hp_path : p_tail.IsPath := ((Walk.cons_isCycle_iff p_tail h1).mp hc).1
    have hp_len : 3 ≤ p_tail.length := by
      simp only [Walk.length_cons] at hlen
      omega
    have hrev_path : p_tail.reverse.IsPath := hp_path.reverse
    have hrev_len : 3 ≤ p_tail.reverse.length := by
      simpa using hp_len
    generalize hr_eq : p_tail.reverse = r
    rw [hr_eq] at hrev_path hrev_len
    cases r with
    | nil =>
      simp at hrev_len
    | cons h2 q_rev =>
      rename_i u2
      have hnodup : (x :: q_rev.support).Nodup := by
        simpa [Walk.isPath_def] using hrev_path
      have hx_not_rev : x ∉ q_rev.support := (List.nodup_cons.mp hnodup).1
      have hq_rev_path : q_rev.IsPath := hrev_path.of_cons
      refine ⟨u1, u2, h1, h2, q_rev.reverse, hq_rev_path.reverse, ?_, ?_⟩
      · have hl1 : p_tail.reverse.length = p_tail.length := Walk.length_reverse p_tail
        rw [hr_eq, Walk.length_cons] at hl1
        simp only [Walk.length_reverse, Walk.length_cons]
        omega
      · rw [Walk.support_reverse, List.mem_reverse]
        exact hx_not_rev

lemma common_neighbors_le_one {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {u v : Fin n} (huv : u ≠ v) :
    (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 := by
  by_contra hgt
  have hcard : 1 < (G.neighborFinset u ∩ G.neighborFinset v).card := by omega
  rw [Finset.one_lt_card_iff] at hcard
  rcases hcard with ⟨w1, w2, hw1, hw2, hw12⟩
  rw [Finset.mem_inter, mem_neighborFinset, mem_neighborFinset] at hw1 hw2
  have huw1 : u ≠ w1 := G.ne_of_adj hw1.1
  have hvw1 : v ≠ w1 := G.ne_of_adj hw1.2
  have huw2 : u ≠ w2 := G.ne_of_adj hw2.1
  have hvw2 : v ≠ w2 := G.ne_of_adj hw2.2
  let p : G.Walk w1 u := Walk.cons hw1.2.symm (Walk.cons hw2.2 (Walk.cons hw2.1.symm Walk.nil))
  have hp_path : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hw12, hvw1.symm, huw1.symm, hvw2, huv.symm, huw2.symm]
  have hc : (Walk.cons hw1.1 p).IsCycle := path_cons_isCycle p hp_path (by simp [p]) hw1.1
  exact hno ⟨2, u, Walk.cons hw1.1 p, le_rfl, hc, by simp [p]⟩

lemma lift_walk_avoiding {n : ℕ} (G : SimpleGraph (Fin n))
    {x y : Fin n} (hxy : x ≠ y)
    (Q : SimpleGraph {v : Fin n // v ≠ y})
    (hadj_outside : ∀ (a b : {v : Fin n // v ≠ y}),
      a ≠ ⟨x, hxy⟩ → b ≠ ⟨x, hxy⟩ → Q.Adj a b → G.Adj a.1 b.1) :
    ∀ {a b : {v : Fin n // v ≠ y}} (w : Q.Walk a b),
      (⟨x, hxy⟩ : {v : Fin n // v ≠ y}) ∉ w.support →
      ∃ wG : G.Walk a.1 b.1, wG.length = w.length ∧ wG.support = w.support.map Subtype.val := by
  intro a b w
  induction w with
  | nil =>
    intro _
    exact ⟨Walk.nil, rfl, rfl⟩
  | cons h rest ih =>
    rename_i u v z
    intro hx_not
    rw [Walk.support_cons, List.mem_cons, not_or] at hx_not
    have hv_ne : v ≠ ⟨x, hxy⟩ := by
      intro hv_eq
      exact hx_not.2 (hv_eq ▸ Walk.start_mem_support rest)
    have hG : G.Adj u.1 v.1 := hadj_outside u v (Ne.symm hx_not.1) hv_ne h
    rcases ih hx_not.2 with ⟨restG, hlen, hsup⟩
    exact ⟨Walk.cons hG restG, by simp [hlen], by simp [hsup]⟩

lemma quotient_dyadic_outcome {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {x y : Fin n} (hxy : x ≠ y)
    (hno_deg3_cn : ∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w) :
    ∃ (k : ℕ) (u1 u2 : Fin n) (qG : G.Walk u1 u2),
      2 ≤ k ∧ qG.IsPath ∧ qG.length + 2 = 2 ^ k ∧
      x ∉ qG.support ∧ y ∉ qG.support ∧
      ((G.Adj x u1 ∧ G.Adj y u2) ∨ (G.Adj y u1 ∧ G.Adj x u2)) := by
  classical
  let xQ : {v : Fin n // v ≠ y} := ⟨x, hxy⟩
  let Q : SimpleGraph {v : Fin n // v ≠ y} :=
    { Adj := fun a b => a ≠ b ∧
        (G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj y b.1) ∨ (b.1 = x ∧ G.Adj y a.1))
      symm := ⟨by
        intro a b ⟨hab, h⟩
        refine ⟨hab.symm, ?_⟩
        rcases h with h1 | h2 | h3
        · exact Or.inl h1.symm
        · exact Or.inr (Or.inr h2)
        · exact Or.inr (Or.inl h3)⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hcardQ : Fintype.card {v : Fin n // v ≠ y} < n := by
    have hlt := Fintype.card_lt_of_injective_of_notMem
      (Subtype.val : {v : Fin n // v ≠ y} → Fin n) Subtype.val_injective
      (b := y) (fun ⟨z, hz⟩ => z.2 hz)
    simpa using hlt
  have : Nonempty {v : Fin n // v ≠ y} := ⟨xQ⟩
  have hdegQ : ∀ u : {v : Fin n // v ≠ y}, 3 ≤ Q.degree u := by
    intro u
    let emb : {v : Fin n // v ≠ y} ↪ Fin n := Function.Embedding.subtype _
    let T : Finset (Fin n) := (Q.neighborFinset u).map emb
    have hT_card : T.card = Q.degree u := by
      simp [T, card_neighborFinset_eq_degree]
    have hT_mem : ∀ z : Fin n, ∀ hz : z ≠ y,
        z ∈ T ↔ Q.Adj u ⟨z, hz⟩ := by
      intro z hz
      simp only [T, Finset.mem_map, mem_neighborFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact hw
      · intro hw
        exact ⟨⟨z, hz⟩, hw, rfl⟩
    by_cases hux : u = xQ
    · subst hux
      let Nx : Finset (Fin n) := (G.neighborFinset x).erase y
      let Ny : Finset (Fin n) := (G.neighborFinset y).erase x
      have hsub : Nx ∪ Ny ⊆ T := by
        intro z hz
        rcases Finset.mem_union.mp hz with hzx | hzy
        · rw [Finset.mem_erase, mem_neighborFinset] at hzx
          have hzx_ne : z ≠ x := (G.ne_of_adj hzx.2).symm
          rw [hT_mem z hzx.1]
          refine ⟨fun heq => hzx_ne (congrArg Subtype.val heq).symm, Or.inl hzx.2⟩
        · rw [Finset.mem_erase, mem_neighborFinset] at hzy
          have hzy_ne : z ≠ y := (G.ne_of_adj hzy.2).symm
          rw [hT_mem z hzy_ne]
          refine ⟨fun heq => hzy.1 (congrArg Subtype.val heq).symm,
            Or.inr (Or.inl ⟨rfl, hzy.2⟩)⟩
      have hinter_sub : Nx ∩ Ny ⊆ G.neighborFinset x ∩ G.neighborFinset y :=
        Finset.inter_subset_inter (Finset.erase_subset y _) (Finset.erase_subset x _)
      have hinter_le : (Nx ∩ Ny).card ≤ 1 :=
        (Finset.card_le_card hinter_sub).trans (common_neighbors_le_one G hno hxy)
      have hdx : 3 ≤ G.degree x := hmin.trans (G.minDegree_le_degree x)
      have hdy : 3 ≤ G.degree y := hmin.trans (G.minDegree_le_degree y)
      have hNx_card : 2 ≤ Nx.card := by
        dsimp [Nx]
        by_cases hxy_adj : y ∈ G.neighborFinset x
        · rw [Finset.card_erase_of_mem hxy_adj, card_neighborFinset_eq_degree]
          omega
        · rw [Finset.erase_eq_of_notMem hxy_adj, card_neighborFinset_eq_degree]
          omega
      have hNy_card : 2 ≤ Ny.card := by
        dsimp [Ny]
        by_cases hyx_adj : x ∈ G.neighborFinset y
        · rw [Finset.card_erase_of_mem hyx_adj, card_neighborFinset_eq_degree]
          omega
        · rw [Finset.erase_eq_of_notMem hyx_adj, card_neighborFinset_eq_degree]
          omega
      have hunion_eq := Finset.card_union_add_card_inter Nx Ny
      have hle_T : (Nx ∪ Ny).card ≤ T.card := Finset.card_le_card hsub
      omega
    · have hdu : 3 ≤ G.degree u.1 := hmin.trans (G.minDegree_le_degree u.1)
      let Nu : Finset (Fin n) := (G.neighborFinset u.1).erase y
      have hNu_sub : Nu ⊆ T := by
        intro z hz
        rw [Finset.mem_erase, mem_neighborFinset] at hz
        have hzu : z ≠ u.1 := (G.ne_of_adj hz.2).symm
        rw [hT_mem z hz.1]
        exact ⟨fun heq => hzu (congrArg Subtype.val heq).symm, Or.inl hz.2⟩
      by_cases huy : G.Adj u.1 y
      · have hy_mem : y ∈ G.neighborFinset u.1 := (mem_neighborFinset G u.1 y).mpr huy
        have hNu_card : Nu.card + 1 = G.degree u.1 := by
          dsimp [Nu]
          rw [Finset.card_erase_of_mem hy_mem, card_neighborFinset_eq_degree]
          omega
        by_cases hux_adj : G.Adj u.1 x
        · have hdu4 : 4 ≤ G.degree u.1 := hno_deg3_cn u.1 hux_adj.symm huy.symm
          have hle_T : Nu.card ≤ T.card := Finset.card_le_card hNu_sub
          omega
        · have hx_not_Nu : x ∉ Nu := by
            simp [Nu, mem_neighborFinset, hux_adj]
          have hx_mem_T : x ∈ T := by
            rw [hT_mem x hxy]
            exact ⟨hux, Or.inr (Or.inr ⟨rfl, huy.symm⟩)⟩
          have hins_sub : insert x Nu ⊆ T := Finset.insert_subset hx_mem_T hNu_sub
          have hins_card : (insert x Nu).card = Nu.card + 1 := Finset.card_insert_of_notMem hx_not_Nu
          have hle_T : (insert x Nu).card ≤ T.card := Finset.card_le_card hins_sub
          omega
      · have hy_not : y ∉ G.neighborFinset u.1 := by
          simpa [mem_neighborFinset] using huy
        have hNu_card : Nu.card = G.degree u.1 := by
          dsimp [Nu]
          rw [Finset.erase_eq_of_notMem hy_not, card_neighborFinset_eq_degree]
        have hle_T : Nu.card ≤ T.card := Finset.card_le_card hNu_sub
        omega
  have hminQ : 3 ≤ Q.minDegree := Q.le_minDegree_of_forall_le_degree 3 hdegQ
  obtain ⟨k, v0, cQ, hk, hcQ, hlenQ⟩ := hsmall _ Q hcardQ hminQ
  have hpow4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hadj_out : ∀ (a b : {v : Fin n // v ≠ y}),
      a ≠ xQ → b ≠ xQ → Q.Adj a b → G.Adj a.1 b.1 := by
    intro a b ha hb hQ
    have ha1 : a.1 ≠ x := fun heq => ha (Subtype.ext heq)
    have hb1 : b.1 ≠ x := fun heq => hb (Subtype.ext heq)
    rcases hQ.2 with hG | ⟨hax, _⟩ | ⟨hbx, _⟩
    · exact hG
    · exact False.elim (ha1 hax)
    · exact False.elim (hb1 hbx)
  by_cases hx_in : xQ ∈ cQ.support
  · let cR : Q.Walk xQ xQ := cQ.rotate xQ hx_in
    have hcR : cR.IsCycle := hcQ.rotate hx_in
    have hlenR : cR.length = 2 ^ k := by
      dsimp [cR]
      rw [rotate_length]
      exact hlenQ
    obtain ⟨u1, u2, h1Q, h2Q, qQ, hqQ_path, hqQ_len, hx_not_qQ⟩ :=
      peel_cycle_at cR hcR (by omega)
    obtain ⟨qG, hqG_len, hqG_sup⟩ := lift_walk_avoiding G hxy Q hadj_out qQ hx_not_qQ
    have hqG_path : qG.IsPath := by
      rw [Walk.isPath_def, hqG_sup, List.nodup_map_iff Subtype.val_injective]
      exact (Walk.isPath_def _).mp hqQ_path
    have hx_not_qG : x ∉ qG.support := by
      rw [hqG_sup, List.mem_map]
      rintro ⟨w, hw, hw_eq⟩
      have hw_xQ : w = xQ := Subtype.ext hw_eq
      exact hx_not_qQ (hw_xQ ▸ hw)
    have hy_not_qG : y ∉ qG.support := by
      rw [hqG_sup, List.mem_map]
      rintro ⟨w, _, hw_eq⟩
      exact w.2 hw_eq
    have hu1_ne : u1 ≠ xQ := fun heq => hx_not_qQ (heq ▸ Walk.start_mem_support qQ)
    have hu2_ne : u2 ≠ xQ := fun heq => hx_not_qQ (heq ▸ Walk.end_mem_support qQ)
    have hu1_opts : G.Adj x u1.1 ∨ G.Adj y u1.1 := by
      have hu1_val : u1.1 ≠ x := fun heq => hu1_ne (Subtype.ext heq)
      rcases h1Q.2 with hG | ⟨_, hy1⟩ | ⟨hu1x, _⟩
      · exact Or.inl hG
      · exact Or.inr hy1
      · exact False.elim (hu1_val hu1x)
    have hu2_opts : G.Adj x u2.1 ∨ G.Adj y u2.1 := by
      have hu2_val : u2.1 ≠ x := fun heq => hu2_ne (Subtype.ext heq)
      rcases h2Q.2 with hG | ⟨_, hy2⟩ | ⟨hu2x, _⟩
      · exact Or.inl hG
      · exact Or.inr hy2
      · exact False.elim (hu2_val hu2x)
    rcases hu1_opts with hx1 | hy1 <;> rcases hu2_opts with hx2 | hy2
    · let p : G.Walk u1.1 x := qG.concat hx2.symm
      have hp : p.IsPath := concat_isPath_of_notMem qG hqG_path hx2.symm hx_not_qG
      have hp_len : 2 ≤ p.length := by
        simp only [p, Walk.length_concat]
        omega
      have hcG : (Walk.cons hx1 p).IsCycle := path_cons_isCycle p hp hp_len hx1
      exact False.elim (hno ⟨k, x, Walk.cons hx1 p, hk, hcG, by simp [p]; omega⟩)
    · exact ⟨k, u1.1, u2.1, qG, hk, hqG_path, by omega,
        hx_not_qG, hy_not_qG, Or.inl ⟨hx1, hy2⟩⟩
    · exact ⟨k, u1.1, u2.1, qG, hk, hqG_path, by omega,
        hx_not_qG, hy_not_qG, Or.inr ⟨hy1, hx2⟩⟩
    · let p : G.Walk u1.1 y := qG.concat hy2.symm
      have hp : p.IsPath := concat_isPath_of_notMem qG hqG_path hy2.symm hy_not_qG
      have hp_len : 2 ≤ p.length := by
        simp only [p, Walk.length_concat]
        omega
      have hcG : (Walk.cons hy1 p).IsCycle := path_cons_isCycle p hp hp_len hy1
      exact False.elim (hno ⟨k, y, Walk.cons hy1 p, hk, hcG, by simp [p]; omega⟩)
  · cases cQ with
    | nil =>
      simp at hlenQ
      omega
    | cons h1Q pQ =>
      rename_i w1
      have hpQ_path : pQ.IsPath := ((Walk.cons_isCycle_iff pQ h1Q).mp hcQ).1
      rw [Walk.support_cons, List.mem_cons, not_or] at hx_in
      have hw1_ne : w1 ≠ xQ := fun heq => hx_in.2 (heq ▸ Walk.start_mem_support pQ)
      have h1G : G.Adj v0.1 w1.1 := hadj_out v0 w1 (Ne.symm hx_in.1) hw1_ne h1Q
      obtain ⟨pG, hpG_len, hpG_sup⟩ := lift_walk_avoiding G hxy Q hadj_out pQ hx_in.2
      have hpG_path : pG.IsPath := by
        rw [Walk.isPath_def, hpG_sup, List.nodup_map_iff Subtype.val_injective]
        exact (Walk.isPath_def _).mp hpQ_path
      have hpG_ge2 : 2 ≤ pG.length := by
        simp only [Walk.length_cons] at hlenQ
        omega
      have hcG : (Walk.cons h1G pG).IsCycle := path_cons_isCycle pG hpG_path hpG_ge2 h1G
      exact False.elim (hno ⟨k, v0.1, Walk.cons h1G pG, hk, hcG, by
        simp only [Walk.length_cons] at hlenQ ⊢
        omega⟩)

lemma coloring2_walk_parity {V : Type*} {G : SimpleGraph V} (C : G.Coloring ℕ)
    (hC : ∀ v, C v < 2) :
    ∀ {a b : V} (w : G.Walk a b), (C a + C b + w.length) % 2 = 0 := by
  intro a b w
  induction w with
  | nil =>
    rename_i u
    have := hC u
    simp only [Walk.length_nil]
    omega
  | cons h rest ih =>
    rename_i u v z
    have huv : C u ≠ C v := C.valid h
    have bu := hC u
    have bv := hC v
    simp only [Walk.length_cons]
    omega

lemma pos_of_minDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) : 0 < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have hz := G.minDegree_of_subsingleton
    omega
  · exact hpos

lemma not_bipartite_of_min {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    ¬ G.Colorable 2 := by
  intro hcol
  rw [G.colorable_iff_exists_bdd_nat_coloring 2] at hcol
  rcases hcol with ⟨C, hC⟩
  have hn_pos : 0 < n := pos_of_minDegree G hmin
  let x : Fin n := ⟨0, hn_pos⟩
  have hdx : 3 ≤ G.degree x := hmin.trans (G.minDegree_le_degree x)
  have hNx_ne : (G.neighborFinset x).Nonempty :=
    Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega)
  rcases hNx_ne with ⟨y, hy_mem⟩
  have hxy_adj : G.Adj x y := (mem_neighborFinset G x y).mp hy_mem
  have hxy : x ≠ y := G.ne_of_adj hxy_adj
  have hno_cn : ∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w := by
    intro w hxw hyw
    have h1 := C.valid hxy_adj
    have h2 := C.valid hxw
    have h3 := C.valid hyw
    have b1 := hC x
    have b2 := hC y
    have b3 := hC w
    omega
  obtain ⟨k, u1, u2, qG, hk, _, hq_len, _, _, hends⟩ :=
    quotient_dyadic_outcome G hmin hno hsmall hxy hno_cn
  have hpar := coloring2_walk_parity C hC qG
  obtain ⟨m, hm⟩ : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  have hcx := hC x
  have hcy := hC y
  have hcu1 := hC u1
  have hcu2 := hC u2
  have hexy := C.valid hxy_adj
  rcases hends with ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
  · have h1 := C.valid hx1
    have h2 := C.valid hy2
    omega
  · have h1 := C.valid hy1
    have h2 := C.valid hx2
    omega

lemma dyadic_path_of_no_deg3_cn {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {x y : Fin n} (hxy : x ≠ y)
    (hno_deg3_cn : ∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w) :
    ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k := by
  obtain ⟨k, u1, u2, qG, hk, hq_path, hq_len, hx_not, hy_not, hends⟩ :=
    quotient_dyadic_outcome G hmin hno hsmall hxy hno_deg3_cn
  rcases hends with ⟨hx1, hy2⟩ | ⟨hy1, hx2⟩
  · refine ⟨k, Walk.cons hx1 (qG.concat hy2.symm), hk,
      cons_concat_isPath qG hq_path hx1 hy2.symm hx_not hy_not hxy, ?_⟩
    simp only [Walk.length_cons, Walk.length_concat]
    omega
  · have hx_rev : x ∉ qG.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hx_not
    have hy_rev : y ∉ qG.reverse.support := by
      rw [Walk.support_reverse, List.mem_reverse]
      exact hy_not
    refine ⟨k, Walk.cons hx2 (qG.reverse.concat hy1.symm), hk,
      cons_concat_isPath qG.reverse hq_path.reverse hx2 hy1.symm hx_rev hy_rev hxy, ?_⟩
    simp only [Walk.length_cons, Walk.length_concat, Walk.length_reverse]
    omega

lemma dyadic_plus_one_cycle_of_edge {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {x y : Fin n} (hxy_adj : G.Adj x y)
    (hno_deg3_tri : ∀ w : Fin n, ¬ (G.Adj x w ∧ G.Adj y w ∧ G.degree w = 3)) :
    ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(x, y) ∈ c.edges := by
  have hno_cn : ∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w := by
    intro w hxw hyw
    have hdw : 3 ≤ G.degree w := hmin.trans (G.minDegree_le_degree w)
    have hne3 : G.degree w ≠ 3 := fun heq => hno_deg3_tri w ⟨hxw, hyw, heq⟩
    omega
  obtain ⟨k, p, hk, hp_path, hp_len⟩ :=
    dyadic_path_of_no_deg3_cn G hmin hno hsmall (G.ne_of_adj hxy_adj) hno_cn
  have hpow4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  have hc : (Walk.cons hxy_adj p.reverse).IsCycle :=
    path_cons_isCycle p.reverse hp_path.reverse (by simp [hp_len]; omega) hxy_adj
  refine ⟨k, Walk.cons hxy_adj p.reverse, hk, hc, ?_, ?_⟩
  · simp [hp_len, Nat.add_comm]
  · simp

lemma proper_induced_low_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (S : Finset (Fin n)) (hS_ne : S.Nonempty) (hS_proper : S ≠ Finset.univ) :
    ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ 2 := by
  by_contra hall
  push Not at hall
  classical
  let H : SimpleGraph {v : Fin n // v ∈ S} := G.induce (↑S : Set (Fin n))
  rcases hS_ne with ⟨u0, hu0⟩
  have : Nonempty {v : Fin n // v ∈ S} := ⟨⟨u0, hu0⟩⟩
  have hcardS : Fintype.card {v : Fin n // v ∈ S} < n := by
    rw [Fintype.card_coe]
    have hlt : S.card < (Finset.univ : Finset (Fin n)).card :=
      Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hS_proper)
    simpa using hlt
  have hdegH : ∀ u : {v : Fin n // v ∈ S}, 3 ≤ H.degree u := by
    intro u
    have h3 : 3 ≤ (S.filter (G.Adj u.1)).card := hall u.1 u.2
    let emb : {v : Fin n // v ∈ S} ↪ Fin n := Function.Embedding.subtype _
    have hsub : S.filter (G.Adj u.1) ⊆ (H.neighborFinset u).map emb := by
      intro z hz
      rw [Finset.mem_filter] at hz
      rw [Finset.mem_map]
      exact ⟨⟨z, hz.1⟩, (mem_neighborFinset H u ⟨z, hz.1⟩).mpr hz.2, rfl⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_map, card_neighborFinset_eq_degree] at hle
    omega
  have hminH : 3 ≤ H.minDegree := H.le_minDegree_of_forall_le_degree 3 hdegH
  obtain ⟨k, v0, cH, hk, hcH, hlenH⟩ := hsmall _ H hcardS hminH
  let lift : H →g G := ⟨Subtype.val, fun h => h⟩
  exact hno ⟨k, v0.1, cH.map lift, hk, hcH.map Subtype.val_injective, by simpa using hlenH⟩

lemma connected_of_min {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k) :
    G.Connected := by
  have hn_pos : 0 < n := pos_of_minDegree G hmin
  let v0 : Fin n := ⟨0, hn_pos⟩
  have : Nonempty (Fin n) := ⟨v0⟩
  let S : Finset (Fin n) := Finset.univ.filter (fun u => G.Reachable v0 u)
  have hv0 : v0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v0, Reachable.refl v0⟩
  have hS_univ : S = Finset.univ := by
    by_contra hne
    obtain ⟨u, huS, hlow⟩ := proper_induced_low_deg G hno hsmall S ⟨v0, hv0⟩ hne
    have hru : G.Reachable v0 u := (Finset.mem_filter.mp huS).2
    have hsub : G.neighborFinset u ⊆ S.filter (G.Adj u) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ z, hru.trans hz.reachable⟩, hz⟩
    have hdu : 3 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    omega
  refine Connected.mk ?_
  intro a b
  have ha : G.Reachable v0 a := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ a)).2
  have hb : G.Reachable v0 b := (Finset.mem_filter.mp (hS_univ ▸ Finset.mem_univ b)).2
  exact ha.symm.trans hb

lemma no_half_side_cut {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (S : Finset (Fin n)) (r : Fin n) (hr : r ∈ S) (h2S : 2 * S.card ≤ n)
    (hdeg_other : ∀ u ∈ S, u ≠ r → 3 ≤ (S.filter (G.Adj u)).card)
    (hdeg_r : 2 ≤ (S.filter (G.Adj r)).card) : False := by
  let Sr : Finset (Fin n) := S.erase r
  have hSr_card : Sr.card + 1 = S.card := Finset.card_erase_add_one hr
  classical
  let K : SimpleGraph (Option (Bool × {u : Fin n // u ∈ Sr})) :=
    { Adj := fun w1 w2 => match w1, w2 with
        | none, none => False
        | none, some (_, u) => G.Adj r u.1
        | some (_, u), none => G.Adj u.1 r
        | some (b1, u1), some (b2, u2) => b1 = b2 ∧ G.Adj u1.1 u2.1
      symm := ⟨by
        rintro (_ | ⟨b1, u1⟩) (_ | ⟨b2, u2⟩) h
        · exact h
        · exact h.symm
        · exact h.symm
        · exact ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨by
        rintro (_ | ⟨b, u⟩) h
        · exact h
        · exact G.loopless.irrefl u.1 h.2⟩ }
  have hcardK : Fintype.card (Option (Bool × {u : Fin n // u ∈ Sr})) < n := by
    simp only [Fintype.card_option, Fintype.card_prod, Fintype.card_bool, Fintype.card_coe]
    omega
  have hdegK : ∀ w : Option (Bool × {u : Fin n // u ∈ Sr}), 3 ≤ K.degree w := by
    rintro (_ | ⟨b, u⟩)
    · let Nr : Finset (Fin n) := S.filter (G.Adj r)
      have hNr_sub : Nr ⊆ Sr := by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr ⟨(G.ne_of_adj hz.2).symm, hz.1⟩
      let phi : Bool × {z : Fin n // z ∈ Nr} → Option (Bool × {v : Fin n // v ∈ Sr}) :=
        fun p => some (p.1, ⟨p.2.1, hNr_sub p.2.2⟩)
      have hphi_inj : Function.Injective phi := by
        rintro ⟨b1, z1⟩ ⟨b2, z2⟩ heq
        have hb : b1 = b2 := congrArg (fun w => match w with | none => false | some p => p.1) heq
        have hz : z1.1 = z2.1 := congrArg (fun w => match w with | none => r | some p => p.2.1) heq
        exact Prod.ext hb (Subtype.ext hz)
      have hsub : Finset.univ.map ⟨phi, hphi_inj⟩ ⊆ K.neighborFinset none := by
        intro w hw
        rw [Finset.mem_map] at hw
        rcases hw with ⟨⟨bw, zw⟩, _, rfl⟩
        rw [mem_neighborFinset]
        exact (Finset.mem_filter.mp zw.2).2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_coe, card_neighborFinset_eq_degree] at hle
      have h2Nr : 2 ≤ Nr.card := hdeg_r
      omega
    · have hu_S : u.1 ∈ S := (Finset.mem_erase.mp u.2).2
      have hu_ne : u.1 ≠ r := (Finset.mem_erase.mp u.2).1
      let Nu : Finset (Fin n) := S.filter (G.Adj u.1)
      have h3Nu : 3 ≤ Nu.card := hdeg_other u.1 hu_S hu_ne
      let psi : {z : Fin n // z ∈ Nu} → Option (Bool × {v : Fin n // v ∈ Sr}) :=
        fun z => if hzr : z.1 = r then none
          else some (b, ⟨z.1, Finset.mem_erase.mpr ⟨hzr, (Finset.mem_filter.mp z.2).1⟩⟩)
      let invPsi : Option (Bool × {v : Fin n // v ∈ Sr}) → Fin n :=
        fun w => match w with | none => r | some (_, v) => v.1
      have hleft : ∀ z : {z : Fin n // z ∈ Nu}, invPsi (psi z) = z.1 := by
        intro z
        dsimp [invPsi, psi]
        split_ifs with hzr
        · exact hzr.symm
        · rfl
      have hpsi_inj : Function.Injective psi := by
        intro z1 z2 heq
        have hv := congrArg invPsi heq
        rw [hleft z1, hleft z2] at hv
        exact Subtype.ext hv
      have hsub : Finset.univ.map ⟨psi, hpsi_inj⟩ ⊆ K.neighborFinset (some (b, u)) := by
        intro w hw
        rw [Finset.mem_map] at hw
        rcases hw with ⟨zw, _, rfl⟩
        have hzw_adj : G.Adj u.1 zw.1 := (Finset.mem_filter.mp zw.2).2
        rw [mem_neighborFinset]
        dsimp [psi]
        split_ifs with hzr
        · change G.Adj u.1 r
          exact hzr ▸ hzw_adj
        · exact ⟨rfl, hzw_adj⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_univ, Fintype.card_coe,
        card_neighborFinset_eq_degree] at hle
      omega
  have hminK : 3 ≤ K.minDegree := K.le_minDegree_of_forall_le_degree 3 hdegK
  obtain ⟨k, w0, cK, hk, hcK, hlenK⟩ := hsmall _ K hcardK hminK
  have hpow4 : 4 ≤ 2 ^ k := by
    have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  let piHom : K →g G :=
    { toFun := fun w => match w with
        | none => r
        | some (_, u) => u.1
      map_rel' := by
        rintro (_ | ⟨b1, u1⟩) (_ | ⟨b2, u2⟩) h
        · exact False.elim h
        · exact h
        · exact h
        · exact h.2 }
  have hbranch : ∀ {w1 w2 : Option (Bool × {u : Fin n // u ∈ Sr})} (q : K.Walk w1 w2)
      (b0 : Bool), none ∉ q.support → (∃ u1, w1 = some (b0, u1)) →
      ∀ z ∈ q.support, ∃ uz, z = some (b0, uz) := by
    intro w1 w2 q
    induction q with
    | nil =>
      intro b0 _ hw1 z hz
      rw [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hw1
    | cons h rest ih =>
      rename_i wa wb wc
      intro b0 hnone hw1 z hz
      rw [Walk.support_cons, List.mem_cons] at hnone hz
      rw [not_or] at hnone
      rcases hw1 with ⟨ua, rfl⟩
      rcases hz with rfl | hz_rest
      · exact ⟨ua, rfl⟩
      · have hwb_ne : wb ≠ none := fun heq => hnone.2 (heq ▸ Walk.start_mem_support rest)
        rcases wb with _ | ⟨bb, ub⟩
        · exact False.elim (hwb_ne rfl)
        · have hbb : b0 = bb := h.1
          subst hbb
          exact ih b0 hnone.2 ⟨ub, rfl⟩ z hz_rest
  have hinj_on_branch : ∀ (b0 : Bool) {L : List (Option (Bool × {u : Fin n // u ∈ Sr}))},
      L.Nodup → (∀ z ∈ L, ∃ uz, z = some (b0, uz)) → (L.map piHom).Nodup := by
    intro b0 L hnodup hall_b
    exact hnodup.map_on (by
      intro z1 hz1 z2 hz2 heq
      rcases hall_b z1 hz1 with ⟨u1, rfl⟩
      rcases hall_b z2 hz2 with ⟨u2, rfl⟩
      exact congrArg (fun u => some (b0, u)) (Subtype.ext heq))
  by_cases hn_in : none ∈ cK.support
  · let cR : K.Walk none none := cK.rotate none hn_in
    have hcR : cR.IsCycle := hcK.rotate hn_in
    have hlenR : cR.length = 2 ^ k := by
      dsimp [cR]
      rw [rotate_length]
      exact hlenK
    obtain ⟨w1, w2, h1K, h2K, qK, hqK_path, hqK_len, hn_not_qK⟩ :=
      peel_cycle_at cR hcR (by omega)
    have hw1_ne : w1 ≠ none := fun heq => hn_not_qK (heq ▸ Walk.start_mem_support qK)
    rcases w1 with _ | ⟨b0, u1⟩
    · exact hw1_ne rfl
    · have hall_b0 := hbranch qK b0 hn_not_qK ⟨u1, rfl⟩
      let qG : G.Walk (piHom (some (b0, u1))) (piHom w2) := qK.map piHom
      have hqG_path : qG.IsPath := by
        rw [Walk.isPath_def]
        dsimp [qG]
        rw [Walk.support_map]
        exact hinj_on_branch b0 ((Walk.isPath_def _).mp hqK_path) hall_b0
      have hr_not_qG : r ∉ qG.support := by
        dsimp [qG]
        rw [Walk.support_map, List.mem_map]
        rintro ⟨z, hz, hrz⟩
        rcases hall_b0 z hz with ⟨uz, rfl⟩
        exact (Finset.mem_erase.mp uz.2).1 hrz
      have h1G : G.Adj r (piHom (some (b0, u1))) := piHom.map_rel h1K
      have h2G : G.Adj r (piHom w2) := piHom.map_rel h2K
      let pG : G.Walk (piHom (some (b0, u1))) r := qG.concat h2G.symm
      have hpG_path : pG.IsPath := concat_isPath_of_notMem qG hqG_path h2G.symm hr_not_qG
      have hpG_len : 2 ≤ pG.length := by
        simp only [pG, qG, Walk.length_concat, Walk.length_map]
        omega
      have hcG : (Walk.cons h1G pG).IsCycle := path_cons_isCycle pG hpG_path hpG_len h1G
      exact hno ⟨k, r, Walk.cons h1G pG, hk, hcG, by
        simp only [pG, qG, Walk.length_cons, Walk.length_concat, Walk.length_map]
        omega⟩
  · have hw0_ne : w0 ≠ none := fun heq => hn_in (heq ▸ Walk.start_mem_support cK)
    rcases w0 with _ | ⟨b0, u0⟩
    · exact hw0_ne rfl
    · have hall_b0 := hbranch cK b0 hn_in ⟨u0, rfl⟩
      cases cK with
      | nil =>
        simp at hlenK
        omega
      | cons h1K pK =>
        rename_i w1
        have hpK_path : pK.IsPath := ((Walk.cons_isCycle_iff pK h1K).mp hcK).1
        let pG : G.Walk (piHom w1) (piHom (some (b0, u0))) := pK.map piHom
        have hpG_path : pG.IsPath := by
          rw [Walk.isPath_def]
          dsimp [pG]
          rw [Walk.support_map]
          exact hinj_on_branch b0 ((Walk.isPath_def _).mp hpK_path) (fun z hz =>
            hall_b0 z (by simp [hz]))
        have h1G : G.Adj (piHom (some (b0, u0))) (piHom w1) := piHom.map_rel h1K
        have hpG_len : 2 ≤ pG.length := by
          simp only [Walk.length_cons] at hlenK
          simp only [pG, Walk.length_map]
          omega
        have hcG : (Walk.cons h1G pG).IsCycle := path_cons_isCycle pG hpG_path hpG_len h1G
        exact hno ⟨k, piHom (some (b0, u0)), Walk.cons h1G pG, hk, hcG, by
          simp only [Walk.length_cons] at hlenK
          simp only [pG, Walk.length_cons, Walk.length_map]
          omega⟩

lemma bridgeless_of_min {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno : ¬ ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    (hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < n → 3 ≤ H.minDegree →
      ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k)
    {a b : Fin n} (hab : G.Adj a b) : ¬ G.IsBridge s(a, b) := by
  intro hbr
  rw [isBridge_iff] at hbr
  let Gm : SimpleGraph (Fin n) := G.deleteEdges {s(a, b)}
  let Sa : Finset (Fin n) := Finset.univ.filter (fun u => Gm.Reachable a u)
  let Sb : Finset (Fin n) := Finset.univ.filter (fun u => ¬ Gm.Reachable a u)
  have hpart : Sa.card + Sb.card = n := by
    have hunion : Sa ∪ Sb = Finset.univ := by
      ext u
      simp only [Sa, Sb, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact iff_true_intro (em _)
    have hdisj : Disjoint Sa Sb := by
      rw [Finset.disjoint_left]
      intro u hua hub
      exact (Finset.mem_filter.mp hub).2 (Finset.mem_filter.mp hua).2
    have hc := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hc
    omega
  have ha_Sa : a ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_univ a, Reachable.refl a⟩
  have hb_Sb : b ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbr⟩
  have hcut_edge : ∀ {u v : Fin n}, u ∈ Sa → v ∈ Sb → G.Adj u v → u = a ∧ v = b := by
    intro u v hu hv huv
    have hru : Gm.Reachable a u := (Finset.mem_filter.mp hu).2
    have hnr : ¬ Gm.Reachable a v := (Finset.mem_filter.mp hv).2
    by_cases heq : s(u, v) = s(a, b)
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact False.elim (hbr hru)
    · have hGm : Gm.Adj u v := deleteEdges_adj.mpr ⟨huv, by simpa using heq⟩
      exact False.elim (hnr (hru.trans hGm.reachable))
  have hSa_other : ∀ u ∈ Sa, u ≠ a → 3 ≤ (Sa.filter (G.Adj u)).card := by
    intro u hu hua
    have hsub : G.neighborFinset u ⊆ Sa.filter (G.Adj u) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzSa : z ∈ Sa
      · exact Finset.mem_filter.mpr ⟨hzSa, hz⟩
      · have hzSb : z ∈ Sb := Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, fun hr => hzSa (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr⟩)⟩
        exact False.elim (hua (hcut_edge hu hzSb hz).1)
    have hdu : 3 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    omega
  have hSa_a : 2 ≤ (Sa.filter (G.Adj a)).card := by
    have hsub : (G.neighborFinset a).erase b ⊆ Sa.filter (G.Adj a) := by
      intro z hz
      rw [Finset.mem_erase, mem_neighborFinset] at hz
      by_cases hzSa : z ∈ Sa
      · exact Finset.mem_filter.mpr ⟨hzSa, hz.2⟩
      · have hzSb : z ∈ Sb := Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, fun hr => hzSa (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hr⟩)⟩
        exact False.elim (hz.1 (hcut_edge ha_Sa hzSb hz.2).2)
    have hda : 3 ≤ G.degree a := hmin.trans (G.minDegree_le_degree a)
    have hb_mem : b ∈ G.neighborFinset a := (mem_neighborFinset G a b).mpr hab
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hb_mem, card_neighborFinset_eq_degree] at hle
    omega
  have hSb_other : ∀ u ∈ Sb, u ≠ b → 3 ≤ (Sb.filter (G.Adj u)).card := by
    intro u hu hub
    have hsub : G.neighborFinset u ⊆ Sb.filter (G.Adj u) := by
      intro z hz
      rw [mem_neighborFinset] at hz
      by_cases hzSb : z ∈ Sb
      · exact Finset.mem_filter.mpr ⟨hzSb, hz⟩
      · have hzSa : z ∈ Sa := Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, by
            by_contra hnr
            exact hzSb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnr⟩)⟩
        exact False.elim (hub (hcut_edge hzSa hu hz.symm).2)
    have hdu : 3 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    omega
  have hSb_b : 2 ≤ (Sb.filter (G.Adj b)).card := by
    have hsub : (G.neighborFinset b).erase a ⊆ Sb.filter (G.Adj b) := by
      intro z hz
      rw [Finset.mem_erase, mem_neighborFinset] at hz
      by_cases hzSb : z ∈ Sb
      · exact Finset.mem_filter.mpr ⟨hzSb, hz.2⟩
      · have hzSa : z ∈ Sa := Finset.mem_filter.mpr
          ⟨Finset.mem_univ z, by
            by_contra hnr
            exact hzSb (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hnr⟩)⟩
        exact False.elim (hz.1 (hcut_edge hzSa hb_Sb hz.2.symm).1)
    have hdb : 3 ≤ G.degree b := hmin.trans (G.minDegree_le_degree b)
    have ha_mem : a ∈ G.neighborFinset b := (mem_neighborFinset G b a).mpr hab.symm
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree] at hle
    omega
  by_cases hle : 2 * Sa.card ≤ n
  · exact no_half_side_cut G hno hsmall Sa a ha_Sa hle hSa_other hSa_a
  · exact no_half_side_cut G hno hsmall Sb b hb_Sb (by omega) hSb_other hSb_b

lemma ten_le_of_triangle_free {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (hno_tri : ∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a))
    (hcn : ∀ ⦃u v : Fin n⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) :
    10 ≤ n := by
  have hn_pos : 0 < n := pos_of_minDegree G hmin
  let v0 : Fin n := ⟨0, hn_pos⟩
  let N0 : Finset (Fin n) := G.neighborFinset v0
  have hN0_card : 3 ≤ N0.card := by
    simpa [N0, card_neighborFinset_eq_degree] using hmin.trans (G.minDegree_le_degree v0)
  let D : Fin n → Finset (Fin n) := fun a => (G.neighborFinset a).erase v0
  have hD_card : ∀ a ∈ N0, 2 ≤ (D a).card := by
    intro a ha
    have hv0_mem : v0 ∈ G.neighborFinset a :=
      (mem_neighborFinset G a v0).mpr ((mem_neighborFinset G v0 a).mp ha).symm
    have hda : 3 ≤ G.degree a := hmin.trans (G.minDegree_le_degree a)
    dsimp [D]
    rw [Finset.card_erase_of_mem hv0_mem, card_neighborFinset_eq_degree]
    omega
  have hD_disj : (↑N0 : Set (Fin n)).PairwiseDisjoint D := by
    intro a1 ha1 a2 ha2 ha12
    change Disjoint (D a1) (D a2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_erase, mem_neighborFinset] at hz1 hz2
    have hv0a1 : G.Adj v0 a1 := (mem_neighborFinset G v0 a1).mp ha1
    have hv0a2 : G.Adj v0 a2 := (mem_neighborFinset G v0 a2).mp ha2
    have hmem1 : a1 ∈ G.neighborFinset v0 ∩ G.neighborFinset z :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G v0 a1).mpr hv0a1,
        (mem_neighborFinset G z a1).mpr hz1.2.symm⟩
    have hmem2 : a2 ∈ G.neighborFinset v0 ∩ G.neighborFinset z :=
      Finset.mem_inter.mpr ⟨(mem_neighborFinset G v0 a2).mpr hv0a2,
        (mem_neighborFinset G z a2).mpr hz2.2.symm⟩
    have htwo : 2 ≤ (G.neighborFinset v0 ∩ G.neighborFinset z).card := by
      have hsub : ({a1, a2} : Finset (Fin n)) ⊆ G.neighborFinset v0 ∩ G.neighborFinset z := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw2
        · exact hmem1
        · rw [Finset.mem_singleton] at hw2
          subst hw2
          exact hmem2
      have hpair : ({a1, a2} : Finset (Fin n)).card = 2 := Finset.card_pair ha12
      have hle := Finset.card_le_card hsub
      omega
    have hle1 := hcn (Ne.symm hz1.1)
    omega
  have hbi_card : 6 ≤ (N0.biUnion D).card := by
    rw [Finset.card_biUnion hD_disj]
    have hsum : ∑ _a ∈ N0, 2 ≤ ∑ a ∈ N0, (D a).card := Finset.sum_le_sum hD_card
    simp only [Finset.sum_const, smul_eq_mul] at hsum
    omega
  have hv0_not_N0 : v0 ∉ N0 := by
    simp [N0, mem_neighborFinset]
  have hins_card : 4 ≤ (insert v0 N0).card := by
    rw [Finset.card_insert_of_notMem hv0_not_N0]
    omega
  have hdisj_all : Disjoint (insert v0 N0) (N0.biUnion D) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rw [Finset.mem_biUnion] at hz2
    rcases hz2 with ⟨a, haN0, hzDa⟩
    rw [Finset.mem_erase, mem_neighborFinset] at hzDa
    rcases Finset.mem_insert.mp hz1 with rfl | hzN0
    · exact hzDa.1 rfl
    · exact hno_tri v0 a z ⟨(mem_neighborFinset G v0 a).mp haN0, hzDa.2,
        ((mem_neighborFinset G v0 z).mp hzN0).symm⟩
  have hunion_card := Finset.card_union_of_disjoint hdisj_all
  have hle_univ : (insert v0 N0 ∪ N0.biUnion D).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hle_univ
  omega

lemma eight_le_of_triangle {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree)
    (htri : ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (hcn : ∀ ⦃u v : Fin n⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) :
    8 ≤ n := by
  rcases htri with ⟨a, b, c, hab, hbc, hca⟩
  have hab_ne : a ≠ b := G.ne_of_adj hab
  have hbc_ne : b ≠ c := G.ne_of_adj hbc
  have hca_ne : c ≠ a := G.ne_of_adj hca
  have pick3 : ∀ (x y z : Fin n), G.Adj x y → G.Adj x z → y ≠ z →
      ∃ d : Fin n, G.Adj x d ∧ d ≠ y ∧ d ≠ z := by
    intro x y z hxy hxz hyz
    have hdx : 3 ≤ G.degree x := hmin.trans (G.minDegree_le_degree x)
    have hy_mem : y ∈ G.neighborFinset x := (mem_neighborFinset G x y).mpr hxy
    have hz_mem : z ∈ (G.neighborFinset x).erase y :=
      Finset.mem_erase.mpr ⟨hyz.symm, (mem_neighborFinset G x z).mpr hxz⟩
    have hpos : 0 < (((G.neighborFinset x).erase y).erase z).card := by
      rw [Finset.card_erase_of_mem hz_mem, Finset.card_erase_of_mem hy_mem,
        card_neighborFinset_eq_degree]
      omega
    rcases Finset.card_pos.mp hpos with ⟨d, hd⟩
    rw [Finset.mem_erase, Finset.mem_erase, mem_neighborFinset] at hd
    exact ⟨d, hd.2.2, hd.2.1, hd.1⟩
  obtain ⟨da, hada, hda_b, hda_c⟩ := pick3 a b c hab hca.symm hbc_ne
  obtain ⟨db, hbdb, hdb_a, hdb_c⟩ := pick3 b a c hab.symm hbc hca_ne.symm
  obtain ⟨dc, hcdc, hdc_a, hdc_b⟩ := pick3 c a b hca hbc.symm hab_ne
  have two_cn_false : ∀ {u v w1 w2 : Fin n}, u ≠ v → w1 ≠ w2 →
      G.Adj u w1 → G.Adj v w1 → G.Adj u w2 → G.Adj v w2 → False := by
    intro u v w1 w2 huv hw12 hu1 hv1 hu2 hv2
    have hsub : ({w1, w2} : Finset (Fin n)) ⊆ G.neighborFinset u ∩ G.neighborFinset v := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzw1 | hz2
      · rw [hzw1]
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w1).mpr hu1,
          (mem_neighborFinset G v w1).mpr hv1⟩
      · rw [Finset.mem_singleton] at hz2
        rw [hz2]
        exact Finset.mem_inter.mpr ⟨(mem_neighborFinset G u w2).mpr hu2,
          (mem_neighborFinset G v w2).mpr hv2⟩
    have hpair : ({w1, w2} : Finset (Fin n)).card = 2 := Finset.card_pair hw12
    have hle1 := hcn huv
    have hle2 := Finset.card_le_card hsub
    omega
  have hnot_b_da : ¬ G.Adj b da := fun h =>
    two_cn_false hab_ne hda_c.symm hca.symm hbc hada h
  have hnot_c_da : ¬ G.Adj c da := fun h =>
    two_cn_false hca_ne.symm hda_b.symm hab hbc.symm hada h
  have hnot_b_dc : ¬ G.Adj b dc := fun h =>
    two_cn_false hbc_ne hdc_a.symm hab.symm hca h hcdc
  have hda_db : da ≠ db := fun heq => hnot_b_da (heq ▸ hbdb)
  have hda_dc : da ≠ dc := fun heq => hnot_c_da (heq ▸ hcdc)
  have hdb_dc : db ≠ dc := fun heq => hnot_b_dc (heq ▸ hbdb)
  have hda_a : da ≠ a := (G.ne_of_adj hada).symm
  have hdb_b : db ≠ b := (G.ne_of_adj hbdb).symm
  have hdc_c : dc ≠ c := (G.ne_of_adj hcdc).symm
  have hnot_da_db : ¬ G.Adj da db := fun h =>
    two_cn_false hda_b hdb_a.symm hada.symm hab.symm h hbdb
  have hnot_da_dc : ¬ G.Adj da dc := fun h =>
    two_cn_false hda_c hdc_a.symm hada.symm hca h hcdc
  let F : Finset (Fin n) := {a, b, c, da, db, dc}
  have hF_card : F.card = 6 := by
    dsimp [F]
    rw [Finset.card_insert_of_notMem (by simp [hab_ne, hca_ne.symm, hda_a.symm, hdb_a.symm, hdc_a.symm]),
        Finset.card_insert_of_notMem (by simp [hbc_ne, hda_b.symm, hdb_b.symm, hdc_b.symm]),
        Finset.card_insert_of_notMem (by simp [hda_c.symm, hdb_c.symm, hdc_c.symm]),
        Finset.card_insert_of_notMem (by simp [hda_db, hda_dc]),
        Finset.card_insert_of_notMem (by simp [hdb_dc]),
        Finset.card_singleton]
  let E : Finset (Fin n) := (G.neighborFinset da).erase a
  have hE_card : 2 ≤ E.card := by
    have ha_mem : a ∈ G.neighborFinset da := (mem_neighborFinset G da a).mpr hada.symm
    have hdda : 3 ≤ G.degree da := hmin.trans (G.minDegree_le_degree da)
    dsimp [E]
    rw [Finset.card_erase_of_mem ha_mem, card_neighborFinset_eq_degree]
    omega
  have hdisj_FE : Disjoint F E := by
    rw [Finset.disjoint_right]
    intro z hzE
    rw [Finset.mem_erase, mem_neighborFinset] at hzE
    have hz_da : z ≠ da := (G.ne_of_adj hzE.2).symm
    have hz_b : z ≠ b := fun heq => hnot_b_da (heq ▸ hzE.2.symm)
    have hz_c : z ≠ c := fun heq => hnot_c_da (heq ▸ hzE.2.symm)
    have hz_db : z ≠ db := fun heq => hnot_da_db (heq ▸ hzE.2)
    have hz_dc : z ≠ dc := fun heq => hnot_da_dc (heq ▸ hzE.2)
    simp [F, hzE.1, hz_b, hz_c, hz_da, hz_db, hz_dc]
  have hunion := Finset.card_union_of_disjoint hdisj_FE
  have hle_univ : (F ∪ E).card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ _)
  rw [Finset.card_univ, Fintype.card_fin] at hle_univ
  omega

lemma delete_high_edge_minDegree {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) {a b : Fin n} (ha : 4 ≤ G.degree a) (hb : 4 ≤ G.degree b) :
    3 ≤ (G.deleteEdges {s(a, b)}).minDegree := by
  have hn_pos : 0 < n := pos_of_minDegree G hmin
  have : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let H : SimpleGraph (Fin n) := G.deleteEdges {s(a, b)}
  refine H.le_minDegree_of_forall_le_degree 3 ?_
  intro x
  let rem : Finset (Fin n) := if x = a then {b} else if x = b then {a} else ∅
  have hsub : G.neighborFinset x ⊆ H.neighborFinset x ∪ rem := by
    intro y hy
    rw [mem_neighborFinset] at hy
    rw [Finset.mem_union]
    by_cases heq : s(x, y) = s(a, b)
    · right
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [rem, h1, h2]
      · by_cases hab : a = b <;> simp [rem, h1, h2, hab, eq_comm]
    · left
      rw [mem_neighborFinset]
      exact deleteEdges_adj.mpr ⟨hy, by simpa using heq⟩
  have hle : G.degree x ≤ H.degree x + rem.card := by
    simpa only [card_neighborFinset_eq_degree] using
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdx : 3 ≤ G.degree x := hmin.trans (G.minDegree_le_degree x)
  by_cases hxa : x = a
  · have hdegx : 4 ≤ G.degree x := hxa ▸ ha
    have hrem : rem.card = 1 := by simp [rem, hxa]
    omega
  · by_cases hxb : x = b
    · have hdegx : 4 ≤ G.degree x := hxb ▸ hb
      have hba : b ≠ a := hxb ▸ hxa
      have hrem : rem.card = 1 := by simp [rem, hxb, hba]
      omega
    · have hrem : rem.card = 0 := by simp [rem, hxa, hxb]
      omega

lemma exists_deg3_adj_deg3 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (hnbip : ¬ G.Colorable 2)
    (hhigh : ∀ ⦃u v : Fin n⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) :
    ∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 := by
  by_contra hno33
  push Not at hno33
  refine hnbip ((G.colorable_iff_exists_bdd_nat_coloring 2).mpr ?_)
  refine ⟨⟨fun v => if G.degree v = 3 then 0 else 1, ?_⟩, ?_⟩
  · intro u v huv
    have hh := hhigh huv
    have h33 := hno33 u v huv
    by_cases hu : G.degree u = 3 <;> by_cases hv : G.degree v = 3 <;> simp_all
  · intro v
    by_cases hv : G.degree v = 3 <;> simp [hv]

def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    10 ≤ n →
    3 ≤ G.minDegree →
    G.Connected →
    (∀ ⦃a b : Fin n⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    ¬ G.Colorable 2 →
    (∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)) →
    (∀ ⦃u v : Fin n⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ ⦃u v : Fin n⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (∀ v : Fin n, ∃ u : Fin n, G.Adj v u ∧ G.degree u = 3) →
    (∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ 2) →
    (∀ ⦃x y : Fin n⦄, x ≠ y →
      (∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ ⦃x y : Fin n⦄, G.Adj x y →
      ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(x, y) ∈ c.edges) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    8 ≤ n →
    3 ≤ G.minDegree →
    G.Connected →
    (∀ ⦃a b : Fin n⦄, G.Adj a b → ¬ G.IsBridge s(a, b)) →
    ¬ G.Colorable 2 →
    (∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) →
    (∀ ⦃u v : Fin n⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1) →
    (∀ ⦃u v : Fin n⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3) →
    (∀ v : Fin n, ∃ u : Fin n, G.Adj v u ∧ G.degree u = 3) →
    (∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ 2) →
    (∀ ⦃x y : Fin n⦄, x ≠ y →
      (∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w) →
      ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k) →
    (∀ ⦃x y : Fin n⦄, G.Adj x y →
      (∀ w : Fin n, ¬ (G.Adj x w ∧ G.Adj y w ∧ G.degree w = 3)) →
      ∃ (k : ℕ) (c : G.Walk x x), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k + 1 ∧ s(x, y) ∈ c.edges) →
    ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

lemma solve_fin (h1 : H1) (h2 : H2) :
    ∀ (n : ℕ) (m : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.edgeFinset.card = m → 3 ≤ G.minDegree →
      ∃ (k : ℕ) (v : Fin n) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih_n =>
    have hsmall : ∀ (W : Type) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
        Fintype.card W < n → 3 ≤ H.minDegree →
        ∃ (k : ℕ) (v : W) (c : H.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
      intro W _ H _ hlt hminH
      classical
      let e := (Fintype.equivFin W).symm
      let Hfin := H.comap e
      let iso : Hfin ≃g H := Iso.comap e H
      have hmin_fin : 3 ≤ Hfin.minDegree := iso.minDegree_eq ▸ hminH
      obtain ⟨k, v, c, hk, hc, hl⟩ := ih_n (Fintype.card W) hlt Hfin.edgeFinset.card Hfin rfl hmin_fin
      exact ⟨k, iso v, c.map iso.toHom, hk, hc.map iso.injective, by simpa using hl⟩
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih_m =>
      intro G _ hm hmin
      by_contra hno
      have hhigh : ∀ ⦃u v : Fin n⦄, G.Adj u v → G.degree u = 3 ∨ G.degree v = 3 := by
        intro u v huv
        by_contra hboth
        push Not at hboth
        have hdu : 3 ≤ G.degree u := hmin.trans (G.minDegree_le_degree u)
        have hdv : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
        let G' : SimpleGraph (Fin n) := G.deleteEdges {s(u, v)}
        have hmin' : 3 ≤ G'.minDegree :=
          delete_high_edge_minDegree G hmin (by omega) (by omega)
        have herase : G'.edgeFinset = G.edgeFinset.erase s(u, v) := by
          ext e
          simp [G', edgeSet_deleteEdges, and_comm]
        have hlt_m : G'.edgeFinset.card < m := by
          rw [herase, ← hm]
          exact Finset.card_erase_lt_of_mem (G.mem_edgeFinset.mpr huv)
        obtain ⟨k, w, c, hk, hc, hl⟩ := ih_m G'.edgeFinset.card hlt_m G' rfl hmin'
        let leG : G' ≤ G := G.deleteEdges_le _
        exact hno ⟨k, w, c.mapLe leG, hk, hc.mapLe leG, by simpa using hl⟩
      have hcub : ∀ v : Fin n, ∃ u : Fin n, G.Adj v u ∧ G.degree u = 3 := by
        intro v
        by_contra hnone
        push Not at hnone
        have hdv : 3 ≤ G.degree v := hmin.trans (G.minDegree_le_degree v)
        have hNv_ne : (G.neighborFinset v).Nonempty :=
          Finset.card_pos.mp (by rw [card_neighborFinset_eq_degree]; omega)
        rcases hNv_ne with ⟨u0, hu0⟩
        have hv_u0 : G.Adj v u0 := (mem_neighborFinset G v u0).mp hu0
        let S : Finset (Fin n) := Finset.univ.erase v
        have hu0_S : u0 ∈ S := Finset.mem_erase.mpr ⟨(G.ne_of_adj hv_u0).symm, Finset.mem_univ u0⟩
        have hS_proper : S ≠ Finset.univ := by
          intro heq
          have : v ∈ S := heq ▸ Finset.mem_univ v
          exact (Finset.mem_erase.mp this).1 rfl
        obtain ⟨w, hwS, hlow⟩ := proper_induced_low_deg G hno hsmall S ⟨u0, hu0_S⟩ hS_proper
        have hsub : (G.neighborFinset w).erase v ⊆ S.filter (G.Adj w) := by
          intro z hz
          rw [Finset.mem_erase, mem_neighborFinset] at hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hz.1, Finset.mem_univ z⟩, hz.2⟩
        have hdw : 3 ≤ G.degree w := hmin.trans (G.minDegree_le_degree w)
        have hle := Finset.card_le_card hsub
        by_cases hvw : G.Adj v w
        · have hdw_ne3 : G.degree w ≠ 3 := hnone w hvw
          have hv_mem : v ∈ G.neighborFinset w := (mem_neighborFinset G w v).mpr hvw.symm
          rw [Finset.card_erase_of_mem hv_mem, card_neighborFinset_eq_degree] at hle
          omega
        · have hv_not : v ∉ G.neighborFinset w := by
            simpa [mem_neighborFinset, adj_comm] using hvw
          rw [Finset.erase_eq_of_notMem hv_not, card_neighborFinset_eq_degree] at hle
          omega
      have hconn : G.Connected := connected_of_min G hmin hno hsmall
      have hbr : ∀ ⦃a b : Fin n⦄, G.Adj a b → ¬ G.IsBridge s(a, b) :=
        fun _ _ hab => bridgeless_of_min G hmin hno hsmall hab
      have hnbip : ¬ G.Colorable 2 := not_bipartite_of_min G hmin hno hsmall
      have h33 : ∃ u v : Fin n, G.Adj u v ∧ G.degree u = 3 ∧ G.degree v = 3 :=
        exists_deg3_adj_deg3 G hnbip hhigh
      have hcn : ∀ ⦃u v : Fin n⦄, u ≠ v → (G.neighborFinset u ∩ G.neighborFinset v).card ≤ 1 :=
        fun _ _ huv => common_neighbors_le_one G hno huv
      have hcrit : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          ∃ u ∈ S, (S.filter (G.Adj u)).card ≤ 2 :=
        proper_induced_low_deg G hno hsmall
      have hdpath : ∀ ⦃x y : Fin n⦄, x ≠ y →
          (∀ w : Fin n, G.Adj x w → G.Adj y w → 4 ≤ G.degree w) →
          ∃ (k : ℕ) (p : G.Walk x y), 2 ≤ k ∧ p.IsPath ∧ p.length = 2 ^ k :=
        fun _ _ hxy h => dyadic_path_of_no_deg3_cn G hmin hno hsmall hxy h
      by_cases htri : ∃ a b c : Fin n, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a
      · have hn8 : 8 ≤ n := eight_le_of_triangle G hmin htri hcn
        exact hno (h2 n G hn8 hmin hconn hbr hnbip htri hcn hhigh hcub h33 hcrit hdpath
          (fun _ _ hab hnt => dyadic_plus_one_cycle_of_edge G hmin hno hsmall hab hnt))
      · have hno_tri : ∀ a b c : Fin n, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c a) :=
          fun a b c h => htri ⟨a, b, c, h⟩
        have hn10 : 10 ≤ n := ten_le_of_triangle_free G hmin hno_tri hcn
        exact hno (h1 n G hn10 hmin hconn hbr hnbip hno_tri hcn hhigh hcub h33 hcrit hdpath
          (fun x y hab => dyadic_plus_one_cycle_of_edge G hmin hno hsmall hab
            (fun w ⟨hxw, hyw, _⟩ => hno_tri x y w ⟨hab, hyw, hxw.symm⟩)))

theorem main : H1 → H2 → type_of% @Erdos64.erdos_64 := by
  intro h1 h2 V G _ _ hmin
  classical
  let e := (Fintype.equivFin V).symm
  let H := G.comap e
  let iso : H ≃g G := Iso.comap e G
  have hminH : 3 ≤ H.minDegree := iso.minDegree_eq ▸ hmin
  obtain ⟨k, v, c, hk, hc, hl⟩ := solve_fin h1 h2 (Fintype.card V) H.edgeFinset.card H rfl hminH
  exact ⟨k, iso v, c.map iso.toHom, hk, hc.map iso.injective, by simpa using hl⟩

end OMA.R_Erdos64_erdos_64_R7
