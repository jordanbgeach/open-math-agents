import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Graphs on at most seven vertices, and graphs with four vertices spanning at
least five edges, have a 4-cycle when the minimum degree is at least 3. The
2-connected case on eight or more vertices, with no such four vertices and some
pair at distance greater than 2, stays open. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    Fintype.card V ≤ 7 →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      5 ≤ (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj a d then 1 else 0) + (if G.Adj b c then 1 else 0) +
        (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    ¬ (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    8 ≤ Fintype.card V →
    ¬ (∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      5 ≤ (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
        (if G.Adj a d then 1 else 0) + (if G.Adj b c then 1 else 0) +
        (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

variable {V : Type} {G : SimpleGraph V}

lemma four_distinct {s : Finset V} (h : s.card = 4) :
    ∃ a b c d : V, a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s ∧
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  classical
  have h0 : 0 < s.card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp h0
  have h1 : 0 < (s.erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hb' : b ∈ s := (Finset.mem_erase.mp hb).2
  have h2 : 0 < ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp h2
  have hc1 := Finset.mem_of_mem_erase hc
  have hc' : c ∈ s := Finset.mem_of_mem_erase hc1
  have hca : c ≠ a := (Finset.mem_erase.mp hc1).1
  have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
  have h3 : 0 < (((s.erase a).erase b).erase c).card := by
    rw [Finset.card_erase_of_mem hc, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]
    omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp h3
  have hd1 := Finset.mem_of_mem_erase hd
  have hd2 := Finset.mem_of_mem_erase hd1
  have hd' : d ∈ s := Finset.mem_of_mem_erase hd2
  have hda : d ≠ a := (Finset.mem_erase.mp hd2).1
  have hdb : d ≠ b := (Finset.mem_erase.mp hd1).1
  have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
  exact ⟨a, b, c, d, ha, hb', hc', hd', hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩

lemma clique_cycle {s : Finset V} (hcard : s.card = 4) (hcl : G.IsClique (s : Set V)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd⟩ := four_distinct hcard
  have edge (x y : V) (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) : G.Adj x y := hcl hx hy hne
  obtain ⟨w, hw, hlen⟩ :=
    OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4
      (edge a b ha hb hab) (edge b c hb hc hbc) (edge c d hc hd hcd) (edge d a hd ha had.symm)
      hac hbd
  exact ⟨2, a, w, by decide, hw, by rw [hlen]; decide⟩

variable [Fintype V] [DecidableRel G.Adj]

lemma nonempty_of_degree (hdeg : 3 ≤ G.minDegree) : Nonempty V := by
  by_contra hempty
  haveI : IsEmpty V := not_nonempty_iff.mp hempty
  haveI : Subsingleton V := ⟨fun u => isEmptyElim u⟩
  have : G.minDegree = 0 := G.minDegree_of_subsingleton
  omega

lemma card_ge_four (hdeg : 3 ≤ G.minDegree) : 4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := nonempty_of_degree hdeg
  have hv := hdeg.trans (G.minDegree_le_degree v)
  have hlt := G.degree_lt_card_verts v
  omega

lemma adjacent_outside_pair (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 5)
    {a b x : V} (hab : a ≠ b) (hn : ¬ G.Adj a b) (hxa : x ≠ a) (hxb : x ≠ b) :
    G.Adj a x := by
  classical
  by_contra hnx
  have hsub : G.neighborFinset a ⊆ ((Finset.univ.erase a).erase b).erase x := by
    intro y hy
    have hay := (G.mem_neighborFinset a y).mp hy
    have hya : y ≠ a := hay.ne.symm
    have hyb : y ≠ b := fun h => hn (h ▸ hay)
    have hyx : y ≠ x := fun h => hnx (h ▸ hay)
    exact Finset.mem_erase.mpr ⟨hyx, Finset.mem_erase.mpr ⟨hyb, Finset.mem_erase.mpr ⟨hya, Finset.mem_univ y⟩⟩⟩
  have hxb' : x ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ x⟩⟩
  have hba : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  have hcardle : (G.neighborFinset a).card ≤ 2 := by
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_erase_of_mem hxb', Finset.card_erase_of_mem hba, Finset.card_erase_of_mem
      (Finset.mem_univ a), Finset.card_univ, hcard]
  rw [card_neighborFinset_eq_degree] at hcardle
  have ha := hdeg.trans (G.minDegree_le_degree a)
  omega

lemma cycle_on_five (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 5) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hmiss : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b
  · obtain ⟨a, b, hab, hn⟩ := hmiss
    have hrest : 0 < (((Finset.univ.erase a).erase b).card) := by
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, hcard]
      omega
    obtain ⟨c, hc⟩ := Finset.card_pos.mp hrest
    have hc1 := Finset.mem_of_mem_erase hc
    have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
    have hca : c ≠ a := (Finset.mem_erase.mp hc1).1
    have hrest2 : 0 < ((((Finset.univ.erase a).erase b).erase c).card) := by
      rw [Finset.card_erase_of_mem hc]
      have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, hcard]
      omega
    obtain ⟨d, hd⟩ := Finset.card_pos.mp hrest2
    have hd1 := Finset.mem_of_mem_erase hd
    have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
    have hdb : d ≠ b := (Finset.mem_erase.mp hd1).1
    have hd2 := Finset.mem_of_mem_erase hd1
    have hda : d ≠ a := (Finset.mem_erase.mp hd2).1
    have hac := adjacent_outside_pair hdeg hcard hab hn hca hcb
    have hbc := adjacent_outside_pair hdeg hcard hab.symm (fun h => hn h.symm) hcb hca
    have hbd := adjacent_outside_pair hdeg hcard hab.symm (fun h => hn h.symm) hdb hda
    have hda_adj := adjacent_outside_pair hdeg hcard hab hn hda hdb
    obtain ⟨w, hw, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hac hbc.symm hbd hda_adj.symm hab hdc.symm
    exact ⟨2, a, w, by decide, hw, by rw [hlen]; decide⟩
  · push Not at hmiss
    obtain ⟨e⟩ := nonempty_of_degree hdeg
    let s := (Finset.univ.erase e)
    have hs : s.card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ e), Finset.card_univ, hcard]
    have hcl : G.IsClique (s : Set V) := by
      intro x hx y hy hxy
      exact hmiss x y hxy
    exact clique_cycle hs hcl

lemma of_cycle4 {a : V} {w : G.Walk a a} (hw : w.IsCycle) (hlen : w.length = 4) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  ⟨2, a, w, by decide, hw, by rw [hlen]; decide⟩

lemma ite_le_one (p : Prop) [Decidable p] : (if p then (1 : ℕ) else 0) ≤ 1 := by
  split_ifs <;> decide

lemma cycle_of_dense {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hcount : 5 ≤ (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
      (if G.Adj a d then 1 else 0) + (if G.Adj b c then 1 else 0) +
      (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0)) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hab' : G.Adj a b
  · by_cases hbc' : G.Adj b c
    · by_cases hcd' : G.Adj c d
      · by_cases had' : G.Adj a d
        · obtain ⟨w, hw, hlen⟩ :=
            OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab' hbc' hcd' had'.symm hac hbd
          exact of_cycle4 hw hlen
        · have hac' : G.Adj a c := by
            by_contra h
            rw [if_pos hab', if_neg h, if_neg had', if_pos hbc', if_pos hcd'] at hcount
            have h1 := ite_le_one (G.Adj b d)
            omega
          have hbd' : G.Adj b d := by
            by_contra h
            rw [if_pos hab', if_pos hac', if_neg had', if_pos hbc', if_neg h, if_pos hcd'] at hcount
            omega
          obtain ⟨w, hw, hlen⟩ :=
            OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab' hbd' hcd'.symm hac'.symm had hbc
          exact of_cycle4 hw hlen
      · have hac' : G.Adj a c := by
          by_contra h
          rw [if_pos hab', if_neg h, if_pos hbc', if_neg hcd'] at hcount
          have h1 := ite_le_one (G.Adj a d)
          have h2 := ite_le_one (G.Adj b d)
          omega
        have had' : G.Adj a d := by
          by_contra h
          rw [if_pos hab', if_pos hac', if_neg h, if_pos hbc', if_neg hcd'] at hcount
          have h1 := ite_le_one (G.Adj b d)
          omega
        have hbd' : G.Adj b d := by
          by_contra h
          rw [if_pos hab', if_pos hac', if_pos had', if_pos hbc', if_neg h, if_neg hcd'] at hcount
          omega
        obtain ⟨w, hw, hlen⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hac' hbc'.symm hbd' had'.symm hab hcd
        exact of_cycle4 hw hlen
    · have hac' : G.Adj a c := by
        by_contra h
        rw [if_pos hab', if_neg h, if_neg hbc'] at hcount
        have h1 := ite_le_one (G.Adj a d)
        have h2 := ite_le_one (G.Adj b d)
        have h3 := ite_le_one (G.Adj c d)
        omega
      have had' : G.Adj a d := by
        by_contra h
        rw [if_pos hab', if_pos hac', if_neg h, if_neg hbc'] at hcount
        have h1 := ite_le_one (G.Adj b d)
        have h2 := ite_le_one (G.Adj c d)
        omega
      have hbd' : G.Adj b d := by
        by_contra h
        rw [if_pos hab', if_pos hac', if_pos had', if_neg hbc', if_neg h] at hcount
        have h1 := ite_le_one (G.Adj c d)
        omega
      have hcd' : G.Adj c d := by
        by_contra h
        rw [if_pos hab', if_pos hac', if_pos had', if_neg hbc', if_pos hbd', if_neg h] at hcount
        omega
      obtain ⟨w, hw, hlen⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab' hbd' hcd'.symm hac'.symm had hbc
      exact of_cycle4 hw hlen
  · have hac' : G.Adj a c := by
      by_contra h
      rw [if_neg hab', if_neg h] at hcount
      have h1 := ite_le_one (G.Adj a d)
      have h2 := ite_le_one (G.Adj b c)
      have h3 := ite_le_one (G.Adj b d)
      have h4 := ite_le_one (G.Adj c d)
      omega
    have had' : G.Adj a d := by
      by_contra h
      rw [if_neg hab', if_pos hac', if_neg h] at hcount
      have h1 := ite_le_one (G.Adj b c)
      have h2 := ite_le_one (G.Adj b d)
      have h3 := ite_le_one (G.Adj c d)
      omega
    have hbc' : G.Adj b c := by
      by_contra h
      rw [if_neg hab', if_pos hac', if_pos had', if_neg h] at hcount
      have h1 := ite_le_one (G.Adj b d)
      have h2 := ite_le_one (G.Adj c d)
      omega
    have hbd' : G.Adj b d := by
      by_contra h
      rw [if_neg hab', if_pos hac', if_pos had', if_pos hbc', if_neg h] at hcount
      have h1 := ite_le_one (G.Adj c d)
      omega
    have hcd' : G.Adj c d := by
      by_contra h
      rw [if_neg hab', if_pos hac', if_pos had', if_pos hbc', if_pos hbd', if_neg h] at hcount
      omega
    obtain ⟨w, hw, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hac' hbc'.symm hbd' had'.symm hab hcd
    exact of_cycle4 hw hlen

theorem dense_four : H2 := by
  intro V G _ _ _ h
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hcount⟩ := h
  exact cycle_of_dense hab hac had hbc hbd hcd hcount

lemma two_neighbors (hdeg : 3 ≤ G.minDegree) (v : V) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  classical
  have hcard : 1 < (G.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    exact (by decide : 1 < 3).trans_le (hdeg.trans (G.minDegree_le_degree v))
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset v).card)
  have hrest : 0 < ((G.neighborFinset v).erase a).card := by
    rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp hrest
  exact ⟨a, b, (G.mem_neighborFinset v a).mp ha,
    (G.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hb), (Finset.mem_erase.mp hb).1.symm⟩

lemma two_other_neighbors (hdeg : 3 ≤ G.minDegree) {v x : V} (hx : G.Adj v x) :
    ∃ y z, G.Adj x y ∧ G.Adj x z ∧ y ≠ v ∧ z ≠ v ∧ y ≠ z := by
  classical
  have hmem : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hx.symm
  have hx3 : 3 ≤ G.degree x := hdeg.trans (G.minDegree_le_degree x)
  have hrest : 2 ≤ ((G.neighborFinset x).erase v).card := by
    rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase v).card)
  have hyv : y ≠ v := (Finset.mem_erase.mp hy).1
  have hrest2 : 0 < (((G.neighborFinset x).erase v).erase y).card := by
    rw [Finset.card_erase_of_mem hy]; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hrest2
  have hz1 := Finset.mem_of_mem_erase hz
  exact ⟨y, z, (G.mem_neighborFinset x y).mp (Finset.mem_of_mem_erase hy),
    (G.mem_neighborFinset x z).mp (Finset.mem_of_mem_erase hz1), hyv,
    (Finset.mem_erase.mp hz1).1, (Finset.mem_erase.mp hz).1.symm⟩

lemma cycle_universal (hdeg : 3 ≤ G.minDegree) {u : V}
    (hu : G.degree u = Fintype.card V - 1) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨x, _, hx, _, _⟩ := two_neighbors hdeg u
  obtain ⟨y, z, hy, hz, hyu, hzu, hyz⟩ := two_other_neighbors hdeg hx
  have huy : G.Adj u y := ((G.degree_eq_card_sub_one u).mp hu) hyu.symm
  have huz : G.Adj u z := ((G.degree_eq_card_sub_one u).mp hu) hzu.symm
  obtain ⟨w, hw, hlen⟩ :=
    OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 huy hy.symm hz huz.symm hx.ne hyz
  exact of_cycle4 hw hlen

lemma cycle_degree_four (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 6) {u : V}
    (hu : G.degree u = 4) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have outside : G.neighborFinset u ⊆ Finset.univ.erase u := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset u x).mp hx).ne.symm, Finset.mem_univ x⟩
  have hrest : ((Finset.univ.erase u) \ G.neighborFinset u).card = 1 := by
    rw [Finset.card_sdiff_of_subset outside, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, card_neighborFinset_eq_degree, hu, hcard]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest
  have hw_mem : w ∈ (Finset.univ.erase u) \ G.neighborFinset u := by
    rw [hw]; exact Finset.mem_singleton_self w
  have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hw_mem).1).1
  have only (z : V) (hzu : z ≠ u) (hnz : ¬ G.Adj u z) : z = w := by
    have hzmem : z ∈ (Finset.univ.erase u) \ G.neighborFinset u :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩,
        fun hz => hnz ((G.mem_neighborFinset u z).mp hz)⟩
    have : z ∈ ({w} : Finset V) := by simpa [hw] using hzmem
    exact Finset.mem_singleton.mp this
  by_cases hlink : ∀ t ∈ G.neighborFinset u, G.Adj t w
  · obtain ⟨a, b, ha, hb, hab⟩ := two_neighbors hdeg u
    have ha' : a ∈ G.neighborFinset u := (G.mem_neighborFinset u a).mpr ha
    have hb' : b ∈ G.neighborFinset u := (G.mem_neighborFinset u b).mpr hb
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 ha (hlink a ha') (hlink b hb').symm hb.symm
        hwu.symm hab
    exact of_cycle4 hcyc hlen
  · push Not at hlink
    obtain ⟨t, ht, hnt⟩ := hlink
    have htu : G.Adj u t := (G.mem_neighborFinset u t).mp ht
    have inN {y : V} (hy : G.Adj t y) (hyu : y ≠ u) : G.Adj u y := by
      by_contra hmiss
      exact hnt ((only y hyu hmiss) ▸ hy)
    have hmem : u ∈ G.neighborFinset t := (G.mem_neighborFinset t u).mpr htu.symm
    have ht3 : 3 ≤ G.degree t := hdeg.trans (G.minDegree_le_degree t)
    have hcardt : 2 ≤ ((G.neighborFinset t).erase u).card := by
      rw [Finset.card_erase_of_mem hmem, card_neighborFinset_eq_degree]
      omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset t).erase u).card)
    have hyu : y ≠ u := (Finset.mem_erase.mp hy).1
    have hresty : 0 < (((G.neighborFinset t).erase u).erase y).card := by
      rw [Finset.card_erase_of_mem hy]; omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hresty
    have hz1 := Finset.mem_of_mem_erase hz
    have hzu : z ≠ u := (Finset.mem_erase.mp hz1).1
    have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
    have hy_edge := (G.mem_neighborFinset t y).mp (Finset.mem_of_mem_erase hy)
    have hz_edge := (G.mem_neighborFinset t z).mp (Finset.mem_of_mem_erase hz1)
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 (inN hy_edge hyu) hy_edge.symm hz_edge
        (inN hz_edge hzu).symm htu.ne hyz
    exact of_cycle4 hcyc hlen

lemma cycle_high_degree (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 6) {u : V}
    (hu : 4 ≤ G.degree u) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have hlt := G.degree_lt_card_verts u
  have hsplit : G.degree u = 4 ∨ G.degree u = 5 := by omega
  rcases hsplit with h4 | h5
  · exact cycle_degree_four hdeg hcard h4
  · have hdeg5 : G.degree u = Fintype.card V - 1 := by rw [h5, hcard]
    exact cycle_universal hdeg hdeg5

lemma cycle_cubic (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 6)
    (hreg : ∀ u : V, G.degree u = 3) (v : V) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have hv : G.degree v = 3 := hreg v
  have outside : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
  let missed := (Finset.univ.erase v) \ G.neighborFinset v
  have hmiss : missed.card = 2 := by
    rw [Finset.card_sdiff_of_subset outside, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, card_neighborFinset_eq_degree, hv, hcard]
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < missed.card)
  have hx1 := Finset.mem_sdiff.mp hx
  have hxv : x ≠ v := (Finset.mem_erase.mp hx1.1).1
  have hnx : ¬ G.Adj v x := fun h => hx1.2 ((G.mem_neighborFinset v x).mpr h)
  have hrest : 0 < (missed.erase x).card := by
    rw [Finset.card_erase_of_mem hx, hmiss]; omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hrest
  have hy1 := Finset.mem_of_mem_erase hy
  have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  by_cases hxyadj : G.Adj x y
  · have hmemy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).mpr hxyadj
    have hnotv : v ∉ G.neighborFinset x := fun h => hnx ((G.mem_neighborFinset x v).mp h).symm
    have hin : (G.neighborFinset x).erase y ⊆ G.neighborFinset v := by
      intro z hz
      have hz' := Finset.mem_of_mem_erase hz
      have hxz := (G.mem_neighborFinset x z).mp hz'
      have hzv : z ≠ v := fun h => hnotv (h ▸ hz')
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      by_contra hzn
      have hzmiss : z ∈ missed :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzn⟩
      have hmem : z ∈ (missed.erase x).erase y :=
        Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hxz.ne.symm, hzmiss⟩⟩
      have hempty : ((missed.erase x).erase y).card = 0 := by
        rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hmiss]
      exact Finset.notMem_empty z (Finset.card_eq_zero.mp hempty ▸ hmem)
    have hcardx : 2 ≤ ((G.neighborFinset x).erase y).card := by
      rw [Finset.card_erase_of_mem hmemy, card_neighborFinset_eq_degree, hreg x]
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset x).erase y).card)
    have hp' : p ∈ G.neighborFinset x := Finset.mem_of_mem_erase hp
    have hrestp : 0 < (((G.neighborFinset x).erase y).erase p).card := by
      rw [Finset.card_erase_of_mem hp]; omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hrestp
    have hq_in : q ∈ (G.neighborFinset x).erase y := Finset.mem_of_mem_erase hq
    have hq' : q ∈ G.neighborFinset x := Finset.mem_of_mem_erase hq_in
    have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4
        ((G.mem_neighborFinset v p).mp (hin hp))
        ((G.mem_neighborFinset x p).mp hp').symm
        ((G.mem_neighborFinset x q).mp hq')
        ((G.mem_neighborFinset v q).mp (hin hq_in)).symm hxv.symm hpq
    exact of_cycle4 hcyc hlen
  · have allN (t : V) (ht : t ∈ missed)
        (hother : ∀ z ∈ missed, z ≠ t → ¬ G.Adj t z) :
        ∀ s ∈ G.neighborFinset v, G.Adj t s := by
      have htv : ¬ G.Adj v t := fun h => (Finset.mem_sdiff.mp ht).2 ((G.mem_neighborFinset v t).mpr h)
      have hsub : G.neighborFinset t ⊆ G.neighborFinset v := by
        intro z hz
        have htz := (G.mem_neighborFinset t z).mp hz
        have hzv : z ≠ v := fun h => htv (h ▸ htz.symm)
        by_contra hzn
        have hzmiss : z ∈ missed :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzn⟩
        exact hother z hzmiss htz.ne.symm htz
      have hcard_eq : (G.neighborFinset t).card = (G.neighborFinset v).card := by
        rw [card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hreg t, hreg v]
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro s hs
      exact (G.mem_neighborFinset t s).mp (heq.symm ▸ hs)
    have hx_all : ∀ s ∈ G.neighborFinset v, G.Adj x s :=
      allN x hx (fun z hz hzx hadj => by
        have hzy : z ≠ y := fun h => hxyadj (h ▸ hadj)
        have hmem : z ∈ (missed.erase x).erase y :=
          Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
        have hempty : ((missed.erase x).erase y).card = 0 := by
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hmiss]
        exact Finset.notMem_empty z (Finset.card_eq_zero.mp hempty ▸ hmem))
    have hy_all : ∀ s ∈ G.neighborFinset v, G.Adj y s :=
      allN y hy1 (fun z hz hzy hadj => by
        have hzx : z ≠ x := fun h => hxyadj (h ▸ hadj).symm
        have hmem : z ∈ (missed.erase x).erase y :=
          Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hz⟩⟩
        have hempty : ((missed.erase x).erase y).card = 0 := by
          rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx, hmiss]
        exact Finset.notMem_empty z (Finset.card_eq_zero.mp hempty ▸ hmem))
    obtain ⟨a, b, ha, hb, hab⟩ := two_neighbors hdeg v
    have ha' : a ∈ G.neighborFinset v := (G.mem_neighborFinset v a).mpr ha
    have hb' : b ∈ G.neighborFinset v := (G.mem_neighborFinset v b).mpr hb
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 (hx_all a ha') (hy_all a ha').symm
        (hy_all b hb') (hx_all b hb').symm hxy hab
    exact of_cycle4 hcyc hlen

lemma cycle_of_two_hits {v x p q : V} (hv : v ≠ x) (hp : G.Adj v p) (hq : G.Adj v q)
    (hpq : p ≠ q) (hpx : G.Adj p x) (hqx : G.Adj q x) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  obtain ⟨cyc, hcyc, hlen⟩ :=
    OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hp hpx hqx.symm hq.symm hv hpq
  exact of_cycle4 hcyc hlen

lemma two_hits [DecidableEq V] (hdeg : 3 ≤ G.minDegree) {v x : V} (hxv : x ≠ v)
    (hn : ¬ G.Adj v x)
    (hM : ((Finset.univ.erase v) \ G.neighborFinset v).card ≤ 2) :
    ∃ p q, G.Adj v p ∧ G.Adj v q ∧ p ≠ q ∧ G.Adj p x ∧ G.Adj q x := by
  classical
  let missed := (Finset.univ.erase v) \ G.neighborFinset v
  have hxout : x ∈ missed := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩, ?_⟩
    intro h
    exact hn ((G.mem_neighborFinset v x).mp h)
  have hM' : missed.card ≤ 2 := hM
  have hrest : (missed.erase x).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hxout]
    omega
  let hits := G.neighborFinset x ∩ G.neighborFinset v
  have hsub : G.neighborFinset x ⊆ hits ∪ (missed.erase x) := by
    intro y hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    have hyv : y ≠ v := fun h => hn (h ▸ hxy.symm)
    by_cases hyN : y ∈ G.neighborFinset v
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hy, hyN⟩))
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr
        ⟨hxy.ne.symm, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩, hyN⟩⟩))
  have hx3 : 3 ≤ (G.neighborFinset x).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg.trans (G.minDegree_le_degree x)
  have hhits : 2 ≤ hits.card := by
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < hits.card)
  have hrestp : 0 < (hits.erase p).card := by
    rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hrestp
  have hp' := Finset.mem_inter.mp hp
  have hq1 := Finset.mem_of_mem_erase hq
  have hq' := Finset.mem_inter.mp hq1
  exact ⟨p, q, (G.mem_neighborFinset v p).mp hp'.2, (G.mem_neighborFinset v q).mp hq'.2,
    (Finset.mem_erase.mp hq).1.symm, ((G.mem_neighborFinset x p).mp hp'.1).symm,
    ((G.mem_neighborFinset x q).mp hq'.1).symm⟩

lemma cycle_of_few_misses [DecidableEq V] (hdeg : 3 ≤ G.minDegree) {v : V}
    (hm : 1 ≤ ((Finset.univ.erase v) \ G.neighborFinset v).card)
    (hM : ((Finset.univ.erase v) \ G.neighborFinset v).card ≤ 2) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨x, hx⟩ := Finset.card_pos.mp
    (by omega : 0 < ((Finset.univ.erase v) \ G.neighborFinset v).card)
  have hx1 := Finset.mem_sdiff.mp hx
  have hxv : x ≠ v := (Finset.mem_erase.mp hx1.1).1
  have hn : ¬ G.Adj v x := fun h => hx1.2 ((G.mem_neighborFinset v x).mpr h)
  obtain ⟨p, q, hp, hq, hpq, hpx, hqx⟩ := two_hits hdeg hxv hn hM
  exact cycle_of_two_hits hxv.symm hp hq hpq hpx hqx

lemma exists_high_on_seven (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 7) :
    ∃ u : V, 4 ≤ G.degree u := by
  classical
  by_contra h
  push Not at h
  have h3 : ∀ u : V, G.degree u = 3 := by
    intro u
    have hlow := hdeg.trans (G.minDegree_le_degree u)
    have hu : G.degree u < 4 := h u
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  have hconst : ∑ v : V, G.degree v = ∑ v : V, (3 : ℕ) := by
    refine Finset.sum_congr rfl ?_
    intro v _
    exact h3 v
  have h21 : ∑ v : V, G.degree v = 21 := by
    rw [hconst, Finset.sum_const, Finset.card_univ, hcard]
    norm_num
  rw [h21] at hsum
  omega

lemma outside_card [DecidableEq V] {v : V} {d n : ℕ} (hd : G.degree v = d)
    (hcard : Fintype.card V = n) :
    ((Finset.univ.erase v) \ G.neighborFinset v).card = n - 1 - d := by
  classical
  have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ, card_neighborFinset_eq_degree, hd, hcard]

lemma cycle_on_seven (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 7) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨u, hu⟩ := exists_high_on_seven hdeg hcard
  have hlt := G.degree_lt_card_verts u
  have hsplit : G.degree u = 4 ∨ G.degree u = 5 ∨ G.degree u = 6 := by omega
  rcases hsplit with h4 | h5 | h6
  · have hm : ((Finset.univ.erase u) \ G.neighborFinset u).card = 2 := outside_card h4 hcard
    have hlo : 1 ≤ ((Finset.univ.erase u) \ G.neighborFinset u).card := by omega
    have hhi : ((Finset.univ.erase u) \ G.neighborFinset u).card ≤ 2 := by omega
    exact cycle_of_few_misses hdeg hlo hhi
  · have hm : ((Finset.univ.erase u) \ G.neighborFinset u).card = 1 := outside_card h5 hcard
    have hlo : 1 ≤ ((Finset.univ.erase u) \ G.neighborFinset u).card := by omega
    have hhi : ((Finset.univ.erase u) \ G.neighborFinset u).card ≤ 2 := by omega
    exact cycle_of_few_misses hdeg hlo hhi
  · exact cycle_universal hdeg (by rw [h6, hcard])

lemma cycle_from_two_hits [DecidableEq V] {v x : V} (hv : v ≠ x)
    (h2 : 2 ≤ (G.neighborFinset x ∩ G.neighborFinset v).card) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let hits := G.neighborFinset x ∩ G.neighborFinset v
  have h2' : 2 ≤ hits.card := h2
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < hits.card)
  have hrest : 0 < (hits.erase p).card := by
    rw [Finset.card_erase_of_mem hp]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hrest
  have hp' := Finset.mem_inter.mp hp
  have hq' := Finset.mem_inter.mp (Finset.mem_of_mem_erase hq)
  exact cycle_of_two_hits hv ((G.mem_neighborFinset v p).mp hp'.2)
    ((G.mem_neighborFinset v q).mp hq'.2) ((Finset.mem_erase.mp hq).1.symm)
    ((G.mem_neighborFinset x p).mp hp'.1).symm ((G.mem_neighborFinset x q).mp hq'.1).symm

lemma cycle_two_regular [DecidableEq V] {s : Finset V} (hs : s.card = 4)
    (hdeg : ∀ x ∈ s, (G.neighborFinset x ∩ s).card = 2) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let hits := G.neighborFinset a ∩ s
  have hhits : hits.card = 2 := by simpa [hits] using hdeg a ha
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < hits.card)
  have hrest : 0 < (hits.erase p).card := by
    rw [Finset.card_erase_of_mem hp, hhits]; omega
  obtain ⟨q, hq⟩ := Finset.card_pos.mp hrest
  have hpq : p ≠ q := (Finset.mem_erase.mp hq).1.symm
  have hp' := Finset.mem_inter.mp hp
  have hq' := Finset.mem_inter.mp (Finset.mem_of_mem_erase hq)
  have hpe : G.Adj a p := (G.mem_neighborFinset a p).mp hp'.1
  have hqe : G.Adj a q := (G.mem_neighborFinset a q).mp hq'.1
  have hp_in : p ∈ s.erase a := Finset.mem_erase.mpr ⟨hpe.ne.symm, hp'.2⟩
  have hq_in : q ∈ (s.erase a).erase p :=
    Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_erase.mpr ⟨hqe.ne.symm, hq'.2⟩⟩
  have hcard3 : (((s.erase a).erase p).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hq_in, Finset.card_erase_of_mem hp_in,
      Finset.card_erase_of_mem ha, hs]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcard3
  have hr_mem : r ∈ ((s.erase a).erase p).erase q := by
    rw [hr]; exact Finset.mem_singleton_self r
  have hr1 := Finset.mem_erase.mp hr_mem
  have hr2 := Finset.mem_erase.mp hr1.2
  have hr3 := Finset.mem_erase.mp hr2.2
  have hrq : r ≠ q := hr1.1
  have hrp : r ≠ p := hr2.1
  have hra : r ≠ a := hr3.1
  have hrs : r ∈ s := hr3.2
  have hnar : ¬ G.Adj a r := by
    intro har
    have hr_hits : r ∈ hits :=
      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a r).mpr har, hrs⟩
    have hmem : r ∈ (hits.erase p).erase q :=
      Finset.mem_erase.mpr ⟨hrq, Finset.mem_erase.mpr ⟨hrp, hr_hits⟩⟩
    have hempty : ((hits.erase p).erase q).card = 0 := by
      rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem hp, hhits]
    exact Finset.notMem_empty r (Finset.card_eq_zero.mp hempty ▸ hmem)
  have ha_in_p : a ∈ G.neighborFinset p ∩ s :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p a).mpr hpe.symm, ha⟩
  have hother : ((G.neighborFinset p ∩ s).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem ha_in_p, hdeg p hp'.2]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hother
  have ht_mem : t ∈ (G.neighborFinset p ∩ s).erase a := by
    rw [ht]; exact Finset.mem_singleton_self t
  have ht1 := Finset.mem_erase.mp ht_mem
  have ht' := Finset.mem_inter.mp ht1.2
  have hte : G.Adj p t := (G.mem_neighborFinset p t).mp ht'.1
  have hts : t ∈ s := ht'.2
  have hta : t ≠ a := ht1.1
  have hpair : (s.erase a).erase p = insert q {r} := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      by_cases hzq : z = q
      · exact Finset.mem_insert.mpr (Or.inl hzq)
      · have hz_er : z ∈ ((s.erase a).erase p).erase q := Finset.mem_erase.mpr ⟨hzq, hz⟩
        have hz_r : z = r := Finset.mem_singleton.mp (by simpa [hr] using hz_er)
        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hz_r))
    · have hcard2 : ((s.erase a).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hp_in, Finset.card_erase_of_mem ha, hs]
      have hright : (insert q ({r} : Finset V)).card = 2 := by
        rw [Finset.card_insert_of_notMem, Finset.card_singleton]
        exact fun h => hrq (Finset.mem_singleton.mp h).symm
      omega
  have ht_in : t ∈ (s.erase a).erase p :=
    Finset.mem_erase.mpr ⟨hte.ne.symm, Finset.mem_erase.mpr ⟨hta, hts⟩⟩
  have ht_or : t = q ∨ t = r := by
    have ht_mem : t ∈ insert q ({r} : Finset V) := by simpa [hpair] using ht_in
    rcases Finset.mem_insert.mp ht_mem with htq | htr
    · exact Or.inl htq
    · exact Or.inr (Finset.mem_singleton.mp htr)
  have htr : t = r := by
    rcases ht_or with htq | htr
    · have hnpr : ¬ G.Adj p r := by
        intro hpr
        have hr_hits : r ∈ (G.neighborFinset p ∩ s).erase a :=
          Finset.mem_erase.mpr ⟨hra, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p r).mpr hpr, hrs⟩⟩
        have hmem : r ∈ ((G.neighborFinset p ∩ s).erase a).erase t :=
          Finset.mem_erase.mpr ⟨htq.symm ▸ hrq, hr_hits⟩
        have hempty : (((G.neighborFinset p ∩ s).erase a).erase t).card = 0 := by
          rw [Finset.card_erase_of_mem ht_mem, hother]
        exact Finset.notMem_empty r (Finset.card_eq_zero.mp hempty ▸ hmem)
      have hsubr : G.neighborFinset r ∩ s ⊆ {q} := by
        intro z hz
        have hz' := Finset.mem_inter.mp hz
        have hza : z ≠ a := fun heq =>
          hnar ((heq ▸ ((G.mem_neighborFinset r z).mp hz'.1)).symm)
        have hzp : z ≠ p := fun heq =>
          hnpr ((heq ▸ ((G.mem_neighborFinset r z).mp hz'.1)).symm)
        have hzr : z ≠ r := ((G.mem_neighborFinset r z).mp hz'.1).ne.symm
        have hz_pair : z ∈ insert q ({r} : Finset V) := by
          have hz_in : z ∈ (s.erase a).erase p :=
            Finset.mem_erase.mpr ⟨hzp, Finset.mem_erase.mpr ⟨hza, hz'.2⟩⟩
          simpa [hpair] using hz_in
        rcases Finset.mem_insert.mp hz_pair with hzq | hzr'
        · exact Finset.mem_singleton.mpr hzq
        · exact (hzr (Finset.mem_singleton.mp hzr')).elim
      have hle := Finset.card_le_card hsubr
      have hcardr : (G.neighborFinset r ∩ s).card = 2 := hdeg r hrs
      simp [hcardr] at hle
    · exact htr
  have hpr : G.Adj p r := htr ▸ hte
  have hnq : ¬ G.Adj p q := by
    intro hpqadj
    have hq_hits : q ∈ (G.neighborFinset p ∩ s).erase a :=
      Finset.mem_erase.mpr ⟨hqe.ne.symm, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hpqadj, hq'.2⟩⟩
    have hmem : q ∈ ((G.neighborFinset p ∩ s).erase a).erase t :=
      Finset.mem_erase.mpr ⟨htr.symm ▸ hrq.symm, hq_hits⟩
    have hempty : (((G.neighborFinset p ∩ s).erase a).erase t).card = 0 := by
      rw [Finset.card_erase_of_mem ht_mem, hother]
    exact Finset.notMem_empty q (Finset.card_eq_zero.mp hempty ▸ hmem)
  have hq_in_q : a ∈ G.neighborFinset q ∩ s :=
    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q a).mpr hqe.symm, ha⟩
  have hotherq : ((G.neighborFinset q ∩ s).erase a).card = 1 := by
    rw [Finset.card_erase_of_mem hq_in_q, hdeg q hq'.2]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hotherq
  have hu_mem : u ∈ (G.neighborFinset q ∩ s).erase a := by
    rw [hu]; exact Finset.mem_singleton_self u
  have hu1 := Finset.mem_erase.mp hu_mem
  have hu' := Finset.mem_inter.mp hu1.2
  have hue : G.Adj q u := (G.mem_neighborFinset q u).mp hu'.1
  have hup : u ≠ p := fun h => hnq (h ▸ hue.symm)
  have hu_pair : u ∈ insert q ({r} : Finset V) := by
    have hu_in : u ∈ (s.erase a).erase p :=
      Finset.mem_erase.mpr ⟨hup, Finset.mem_erase.mpr ⟨hu1.1, hu'.2⟩⟩
    simpa [hpair] using hu_in
  have hur : u = r := by
    rcases Finset.mem_insert.mp hu_pair with huq | hurr
    · exact (hue.ne.symm huq).elim
    · exact Finset.mem_singleton.mp hurr
  have hqr : G.Adj q r := hur ▸ hue
  obtain ⟨cyc, hcyc, hlen⟩ :=
    OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hpe hpr hqr.symm hqe.symm hra.symm hpq
  exact of_cycle4 hcyc hlen

lemma neighbor_split [DecidableEq V] {v x : V} (hn : ¬ G.Adj v x) {missed : Finset V}
    (hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v) (hx : x ∈ missed) :
    G.neighborFinset x =
      (G.neighborFinset x ∩ G.neighborFinset v) ∪ (G.neighborFinset x ∩ missed) := by
  classical
  ext y
  constructor
  · intro hy
    have hxy := (G.mem_neighborFinset x y).mp hy
    have hyv : y ≠ v := fun h => hn (h ▸ hxy.symm)
    by_cases hyN : y ∈ G.neighborFinset v
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hy, hyN⟩))
    · have hym : y ∈ missed := by
        rw [hmiss]
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hyv, Finset.mem_univ y⟩, hyN⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hy, hym⟩))
  · intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (Finset.mem_inter.mp hy).1
    · exact (Finset.mem_inter.mp hy).1

lemma neighbor_split_card [DecidableEq V] {v x : V} (hn : ¬ G.Adj v x) {missed : Finset V}
    (hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v) (hx : x ∈ missed) :
    (G.neighborFinset x).card =
      (G.neighborFinset x ∩ G.neighborFinset v).card + (G.neighborFinset x ∩ missed).card := by
  classical
  have hdisj : Disjoint (G.neighborFinset x ∩ G.neighborFinset v)
      (G.neighborFinset x ∩ missed) := by
    rw [Finset.disjoint_left]
    intro y hy hym
    exact (Finset.mem_sdiff.mp (hmiss ▸ (Finset.mem_inter.mp hym).2)).2 (Finset.mem_inter.mp hy).2
  have hunion := neighbor_split hn hmiss hx
  exact (congrArg Finset.card hunion).trans (Finset.card_union_of_disjoint hdisj)

lemma cycle_deg4_eight (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 8) {v : V}
    (hv : G.degree v = 4) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hNeq : N = G.neighborFinset v := rfl
  have hN : N.card = 4 := by rw [hNeq, card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 3 := by
    have hraw := outside_card hv hcard
    have : missed.card = 8 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact hraw
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    have hxv : x ≠ v := (Finset.mem_erase.mp hx1.1).1
    exact cycle_from_two_hits hxv.symm (by rwa [hNeq] at h2)
  · push Not at hhit
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < missed.card)
    have hrestx : (missed.erase x).card = 2 := by
      rw [Finset.card_erase_of_mem hx, hM]
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (missed.erase x).card)
    have hy1 := Finset.mem_erase.mp hy
    have hresty : ((missed.erase x).erase y).card = 1 := by
      rw [Finset.card_erase_of_mem hy, hrestx]
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hresty
    have hz_mem : z ∈ (missed.erase x).erase y := by
      rw [hz]; exact Finset.mem_singleton_self z
    have hz1 := Finset.mem_erase.mp hz_mem
    have hz2 := Finset.mem_erase.mp hz1.2
    have hyx : y ≠ x := hy1.1
    have hzy : z ≠ y := hz1.1
    have hzx : z ≠ x := hz2.1
    have hy_mem : y ∈ missed := hy1.2
    have hz_m : z ∈ missed := hz2.2
    have herase : missed.erase x = insert y ({z} : Finset V) := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        by_cases hwy : w = y
        · exact Finset.mem_insert.mpr (Or.inl hwy)
        · have hwz : w ∈ (missed.erase x).erase y := Finset.mem_erase.mpr ⟨hwy, hw⟩
          have hw_eq : w = z := Finset.mem_singleton.mp (by simpa [hz] using hwz)
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hw_eq))
      · have hright : (insert y ({z} : Finset V)).card = 2 := by
          rw [Finset.card_insert_of_notMem, Finset.card_singleton]
          exact fun h => hzy (Finset.mem_singleton.mp h).symm
        omega
    have both (t : V) (ht : t ∈ missed) :
        G.neighborFinset t ∩ missed = missed.erase t := by
      have ht1 := Finset.mem_sdiff.mp ht
      have htn : ¬ G.Adj v t := fun h => ht1.2 ((G.mem_neighborFinset v t).mpr h)
      have hle1 : (G.neighborFinset t ∩ G.neighborFinset v).card ≤ 1 := by
        have hnot := hhit t ht
        rw [hNeq] at hnot
        omega
      have hcardt : 3 ≤ (G.neighborFinset t).card := by
        rw [card_neighborFinset_eq_degree]
        exact hdeg.trans (G.minDegree_le_degree t)
      have hsplit := neighbor_split_card htn hmiss ht
      have hrest : 2 ≤ (G.neighborFinset t ∩ missed).card := by omega
      have hsub : G.neighborFinset t ∩ missed ⊆ missed.erase t := by
        intro w hw
        have hw' := Finset.mem_inter.mp hw
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t w).mp hw'.1).ne.symm, hw'.2⟩
      have hcard_erase : (missed.erase t).card = 2 := by
        rw [Finset.card_erase_of_mem ht, hM]
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    have hxy : G.Adj x y := by
      have hy_in : y ∈ G.neighborFinset x ∩ missed := by
        rw [both x hx]
        exact Finset.mem_erase.mpr ⟨hyx, hy_mem⟩
      exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hy_in).1
    have hxz : G.Adj x z := by
      have hz_in : z ∈ G.neighborFinset x ∩ missed := by
        rw [both x hx]
        exact Finset.mem_erase.mpr ⟨hzx, hz_m⟩
      exact (G.mem_neighborFinset x z).mp (Finset.mem_inter.mp hz_in).1
    have hyz : G.Adj y z := by
      have hz_in : z ∈ G.neighborFinset y ∩ missed := by
        rw [both y hy_mem]
        exact Finset.mem_erase.mpr ⟨hzy, hz_m⟩
      exact (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hz_in).1
    have parent (t : V) (ht : t ∈ missed) :
        ∃ p, G.neighborFinset t ∩ N = {p} := by
      have ht1 := Finset.mem_sdiff.mp ht
      have htn : ¬ G.Adj v t := fun h => ht1.2 ((G.mem_neighborFinset v t).mpr h)
      have hsplit := neighbor_split_card htn hmiss ht
      have hlow := hdeg.trans (G.minDegree_le_degree t)
      have hrest : (G.neighborFinset t ∩ missed).card = 2 := by
        rw [both t ht, Finset.card_erase_of_mem ht, hM]
      have hle1 : (G.neighborFinset t ∩ G.neighborFinset v).card ≤ 1 := by
        have hnot := hhit t ht
        rw [hNeq] at hnot
        omega
      have hcardt : (G.neighborFinset t).card = 3 := by
        have hcd : (G.neighborFinset t).card = G.degree t := card_neighborFinset_eq_degree G t
        omega
      have hone : (G.neighborFinset t ∩ N).card = 1 := by
        rw [hNeq]
        have hsplit' := neighbor_split_card htn hmiss ht
        omega
      exact Finset.card_eq_one.mp hone
    obtain ⟨px, hpx⟩ := parent x hx
    obtain ⟨py, hpy⟩ := parent y hy_mem
    obtain ⟨pz, hpz⟩ := parent z hz_m
    have edge_parent {t p : V} (ht : t ∈ missed) (hp : G.neighborFinset t ∩ N = {p}) :
        G.Adj t p ∧ p ∈ N := by
      have hp_mem : p ∈ G.neighborFinset t ∩ N := by
        rw [hp]; exact Finset.mem_singleton_self p
      exact ⟨(G.mem_neighborFinset t p).mp (Finset.mem_inter.mp hp_mem).1,
        (Finset.mem_inter.mp hp_mem).2⟩
    have hpxe := edge_parent hx hpx
    have hpye := edge_parent hy_mem hpy
    have hpze := edge_parent hz_m hpz
    by_cases hshare : px = py ∨ px = pz ∨ py = pz
    · rcases hshare with hxy_p | hxz_p | hyz_p
      · have hpz_ne : px ≠ z := fun h => (Finset.mem_sdiff.mp hz_m).2 (h ▸ hpxe.2)
        obtain ⟨cyc, hcyc, hlen⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hpxe.1.symm hxz hyz.symm
            (hxy_p.symm ▸ hpye.1) hpz_ne hyx.symm
        exact of_cycle4 hcyc hlen
      · have hpy_ne : px ≠ y := fun h => (Finset.mem_sdiff.mp hy_mem).2 (h ▸ hpxe.2)
        obtain ⟨cyc, hcyc, hlen⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hpxe.1.symm hxy hyz
            (hxz_p.symm ▸ hpze.1) hpy_ne hzx.symm
        exact of_cycle4 hcyc hlen
      · have hpx_ne : py ≠ x := fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hpye.2)
        obtain ⟨cyc, hcyc, hlen⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hpye.1.symm hxy.symm hxz
            (hyz_p.symm ▸ hpze.1) hpx_ne hzy.symm
        exact of_cycle4 hcyc hlen
    · push Not at hshare
      have hpxN : px ∈ N := hpxe.2
      have hpyN : py ∈ N := hpye.2
      have hpzN : pz ∈ N := hpze.2
      have hpy_er : py ∈ N.erase px := Finset.mem_erase.mpr ⟨hshare.1.symm, hpyN⟩
      have hpz_er : pz ∈ (N.erase px).erase py :=
        Finset.mem_erase.mpr ⟨hshare.2.2.symm, Finset.mem_erase.mpr ⟨hshare.2.1.symm, hpzN⟩⟩
      have hlast : (((N.erase px).erase py).erase pz).card = 1 := by
        rw [Finset.card_erase_of_mem hpz_er, Finset.card_erase_of_mem hpy_er,
          Finset.card_erase_of_mem hpxN, hN]
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hlast
      have hd_mem : d ∈ ((N.erase px).erase py).erase pz := by
        rw [hd]; exact Finset.mem_singleton_self d
      have hd1 := Finset.mem_erase.mp hd_mem
      have hd2 := Finset.mem_erase.mp hd1.2
      have hd3 := Finset.mem_erase.mp hd2.2
      have hdN : d ∈ N := hd3.2
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
      have hnot (t : V) (ht : t ∈ missed) {p : V} (hp : G.neighborFinset t ∩ N = {p})
          (hp_ne : p ≠ d) : ¬ G.Adj t d := by
        intro h
        have hd_hit : d ∈ G.neighborFinset t ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t d).mpr h, hdN⟩
        exact hp_ne (Finset.mem_singleton.mp (by simpa [hp] using hd_hit)).symm
      have hnx : ¬ G.Adj x d := hnot x hx hpx hd3.1.symm
      have hny : ¬ G.Adj y d := hnot y hy_mem hpy hd2.1.symm
      have hnz : ¬ G.Adj z d := hnot z hz_m hpz hd1.1.symm
      have hvmem : v ∈ G.neighborFinset d := (G.mem_neighborFinset d v).mpr hdv.symm
      have hcardd : 2 ≤ ((G.neighborFinset d).erase v).card := by
        rw [Finset.card_erase_of_mem hvmem, card_neighborFinset_eq_degree]
        have hlow := hdeg.trans (G.minDegree_le_degree d)
        omega
      have hsub : (G.neighborFinset d).erase v ⊆ N.erase d := by
        intro t ht
        have ht' := Finset.mem_of_mem_erase ht
        have hdt := (G.mem_neighborFinset d t).mp ht'
        have htv : t ≠ v := (Finset.mem_erase.mp ht).1
        by_cases htm : t ∈ missed
        · have hthree : t = x ∨ t = y ∨ t = z := by
            by_cases htx : t = x
            · exact Or.inl htx
            · have ht_in : t ∈ missed.erase x := Finset.mem_erase.mpr ⟨htx, htm⟩
              have ht_pair : t ∈ insert y ({z} : Finset V) := by simpa [herase] using ht_in
              rcases Finset.mem_insert.mp ht_pair with hty | htz
              · exact Or.inr (Or.inl hty)
              · exact Or.inr (Or.inr (Finset.mem_singleton.mp htz))
          rcases hthree with htx | hty | htz
          · exact (hnx (htx ▸ hdt.symm)).elim
          · exact (hny (hty ▸ hdt.symm)).elim
          · exact (hnz (htz ▸ hdt.symm)).elim
        · have htN : t ∈ N := by
            by_contra htN
            exact htm (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩, htN⟩)
          exact Finset.mem_erase.mpr ⟨hdt.ne.symm, htN⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < ((G.neighborFinset d).erase v).card)
      have hresta : 0 < (((G.neighborFinset d).erase v).erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hresta
      have ha' := Finset.mem_of_mem_erase ha
      have hb1 := Finset.mem_of_mem_erase hb
      have hb' := Finset.mem_of_mem_erase hb1
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hae : G.Adj d a := (G.mem_neighborFinset d a).mp ha'
      have hbe : G.Adj d b := (G.mem_neighborFinset d b).mp hb'
      have haN := hsub ha
      have hbN := hsub hb1
      obtain ⟨cyc, hcyc, hlen⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hae
          ((G.mem_neighborFinset v a).mp (Finset.mem_of_mem_erase haN)).symm
          ((G.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hbN))
          hbe.symm hdv.ne.symm hab
      exact of_cycle4 hcyc hlen

theorem small_order (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V ≤ 7) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have h4 := card_ge_four hdeg
  have hsplit : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 ∨
      Fintype.card V = 7 := by omega
  rcases hsplit with h4 | h5 | h6 | h7
  · classical
    have hcl : G.IsClique (Set.univ : Set V) := by
      intro x _ y _ hxy
      have hx : G.degree x = Fintype.card V - 1 := by
        have hlow := hdeg.trans (G.minDegree_le_degree x)
        have hlt := G.degree_lt_card_verts x
        omega
      exact ((G.degree_eq_card_sub_one x).mp hx) hxy
    have hs : (Finset.univ : Finset V).card = 4 := by simp [h4]
    exact clique_cycle hs (by simpa using hcl)
  · exact cycle_on_five hdeg h5
  · classical
    by_cases hreg : ∀ u : V, G.degree u = 3
    · obtain ⟨v⟩ := nonempty_of_degree hdeg
      exact cycle_cubic hdeg h6 hreg v
    · push Not at hreg
      obtain ⟨u, hu⟩ := hreg
      have hu4 : 4 ≤ G.degree u := by
        have hlow := hdeg.trans (G.minDegree_le_degree u)
        have hlt := G.degree_lt_card_verts u
        omega
      exact cycle_high_degree hdeg h6 hu4
  · exact cycle_on_seven hdeg h7

theorem at_most_seven : H1 := by
  intro V G _ _ hdeg hcard
  exact small_order hdeg hcard

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro small dense far V G _ _ hdeg hcut hfar
  classical
  by_cases hcard : Fintype.card V ≤ 7
  · exact small V G hdeg hcard
  · by_cases hk : ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        5 ≤ (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
          (if G.Adj a d then 1 else 0) + (if G.Adj b c then 1 else 0) +
          (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0)
    · exact dense V G hdeg hk
    · exact far V G hdeg hcut hfar (by omega) hk

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
