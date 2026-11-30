import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Every graph of minimum degree at least 3 on at most eleven vertices has a
cycle of length 4 or 8, and so does every such graph that has four vertices
spanning at least five edges. The 2-connected case of order at least 12, with
no such four vertices and some pair at distance greater than 2, stays open. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    Fintype.card V ≤ 11 →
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
    12 ≤ Fintype.card V →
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

lemma cycle_of_neighborhood_wedge {v a b c : V}
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hac : a ≠ c) :
    ∃ (k : ℕ) (w : V) (p : G.Walk w w), 2 ≤ k ∧ p.IsCycle ∧ p.length = 2 ^ k := by
  have hcount : 5 ≤ (if G.Adj v a then 1 else 0) + (if G.Adj v b then 1 else 0) +
      (if G.Adj v c then 1 else 0) + (if G.Adj a b then 1 else 0) +
      (if G.Adj a c then 1 else 0) + (if G.Adj b c then 1 else 0) := by
    rw [if_pos hva, if_pos hvb, if_pos hvc, if_pos hab, if_pos hbc]
    omega
  exact cycle_of_dense hva.ne hvb.ne hvc.ne hab.ne hac hbc.ne hcount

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

lemma cycle_three_misses (hdeg : 3 ≤ G.minDegree) {v : V}
    (hn : 8 ≤ Fintype.card V) (hv : G.degree v + 4 = Fintype.card V) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hNeq : N = G.neighborFinset v := rfl
  have hd : G.degree v = Fintype.card V - 4 := by omega
  have hN : N.card = Fintype.card V - 4 := by rw [hNeq, card_neighborFinset_eq_degree, hd]
  have hM : missed.card = 3 := by
    have hraw := outside_card hd rfl
    have : missed.card = Fintype.card V - 1 - (Fintype.card V - 4) := by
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
      have hlast : 0 < (((N.erase px).erase py).erase pz).card := by
        rw [Finset.card_erase_of_mem hpz_er, Finset.card_erase_of_mem hpy_er,
          Finset.card_erase_of_mem hpxN, hN]
        omega
      obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp hlast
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

lemma cycle_cubic_eight (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 8)
    (hreg : ∀ u : V, G.degree u = 3) (v : V) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hN : N.card = 3 := by rw [hNeq, card_neighborFinset_eq_degree, hreg v]
  have hM : missed.card = 4 := by
    have hraw := outside_card (hreg v) hcard
    have : missed.card = 8 - 1 - 3 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact hraw
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) :
        (G.neighborFinset t ∩ G.neighborFinset v).card ≤ 1 := by
      have hnot := hhit t ht
      rw [hNeq] at hnot
      omega
    have rest_ge (t : V) (ht : t ∈ missed) :
        2 ≤ (G.neighborFinset t ∩ missed).card := by
      have ht1 := Finset.mem_sdiff.mp ht
      have htn : ¬ G.Adj v t := fun h => ht1.2 ((G.mem_neighborFinset v t).mpr h)
      have hsplit := neighbor_split_card htn hmiss ht
      have hcd : (G.neighborFinset t).card = 3 := by
        rw [card_neighborFinset_eq_degree, hreg t]
      have hle := hits_le t ht
      have hlink : (G.neighborFinset t).card = G.degree t := card_neighborFinset_eq_degree G t
      omega
    by_cases hfull : ∃ w ∈ missed, (G.neighborFinset w ∩ missed).card = 3
    · obtain ⟨w, hw, hwc⟩ := hfull
      have hsubw : G.neighborFinset w ∩ missed ⊆ missed.erase w := by
        intro u hu
        have hu' := Finset.mem_inter.mp hu
        exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w u).mp hu'.1).ne.symm, hu'.2⟩
      have hcard_er : (missed.erase w).card = 3 := by rw [Finset.card_erase_of_mem hw, hM]
      have heq : G.neighborFinset w ∩ missed = missed.erase w :=
        Finset.eq_of_subset_of_card_le hsubw (by rw [hwc, hcard_er])
      have hw_adj (t : V) (ht : t ∈ missed.erase w) : G.Adj w t := by
        have ht_in : t ∈ G.neighborFinset w ∩ missed := by rw [heq]; exact ht
        exact (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht_in).1
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (missed.erase w).card)
      have ha1 := Finset.mem_erase.mp ha
      have hresta : ((missed.erase w).erase a).card = 2 := by
        rw [Finset.card_erase_of_mem ha, hcard_er]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((missed.erase w).erase a).card)
      have hb1 := Finset.mem_erase.mp hb
      have hb2 := Finset.mem_erase.mp hb1.2
      have hrestb : (((missed.erase w).erase a).erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hb, hresta]
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrestb
      have hc_mem : c ∈ ((missed.erase w).erase a).erase b := by
        rw [hc]; exact Finset.mem_singleton_self c
      have hc1 := Finset.mem_erase.mp hc_mem
      have hc2 := Finset.mem_erase.mp hc1.2
      have hc3 := Finset.mem_erase.mp hc2.2
      have haw : a ≠ w := ha1.1
      have hab : b ≠ a := hb1.1
      have hbw : b ≠ w := hb2.1
      have hcb : c ≠ b := hc1.1
      have hca : c ≠ a := hc2.1
      have hcw : c ≠ w := hc3.1
      have ha_m : a ∈ missed := ha1.2
      have hb_m : b ∈ missed := hb2.2
      have hc_m : c ∈ missed := hc3.2
      have haw_adj : G.Adj w a := hw_adj a ha
      have hbw_adj : G.Adj w b := hw_adj b hb1.2
      have hcw_adj : G.Adj w c := hw_adj c hc2.2
      have three : missed = insert w (insert a (insert b ({c} : Finset V))) := by
        apply Finset.eq_of_subset_of_card_le
        · intro t ht
          by_cases htw : t = w
          · exact Finset.mem_insert.mpr (Or.inl htw)
          · have ht_w : t ∈ missed.erase w := Finset.mem_erase.mpr ⟨htw, ht⟩
            by_cases hta : t = a
            · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hta)))
            · have ht_a : t ∈ (missed.erase w).erase a := Finset.mem_erase.mpr ⟨hta, ht_w⟩
              by_cases htb : t = b
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                  (Or.inr (Finset.mem_insert.mpr (Or.inl htb)))))
              · have ht_b : t ∈ ((missed.erase w).erase a).erase b :=
                  Finset.mem_erase.mpr ⟨htb, ht_a⟩
                have ht_c : t = c := Finset.mem_singleton.mp (by simpa [hc] using ht_b)
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                  (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ht_c))))))
        · have hb_not : b ∉ ({c} : Finset V) := fun h => hcb.symm (Finset.mem_singleton.mp h)
          have ha_not : a ∉ insert b ({c} : Finset V) := by
            intro h
            rcases Finset.mem_insert.mp h with hab' | hac'
            · exact hab.symm hab'
            · exact hca.symm (Finset.mem_singleton.mp hac')
          have hw_not : w ∉ insert a (insert b ({c} : Finset V)) := by
            intro h
            rcases Finset.mem_insert.mp h with ha' | hrest
            · exact haw.symm ha'
            · rcases Finset.mem_insert.mp hrest with hb' | hc'
              · exact hbw.symm hb'
              · exact hcw.symm (Finset.mem_singleton.mp hc')
          rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem ha_not,
            Finset.card_insert_of_notMem hb_not, Finset.card_singleton]
          omega
      have cover (u : V) (hu : u ∈ missed) : u = w ∨ u = a ∨ u = b ∨ u = c := by
        have hu_all : u ∈ insert w (insert a (insert b ({c} : Finset V))) := by
          simpa [three] using hu
        rcases Finset.mem_insert.mp hu_all with huw | hrest
        · exact Or.inl huw
        · rcases Finset.mem_insert.mp hrest with hua | hrest
          · exact Or.inr (Or.inl hua)
          · rcases Finset.mem_insert.mp hrest with hub | huc
            · exact Or.inr (Or.inr (Or.inl hub))
            · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp huc)))
      have no_partner (t p q : V) (ht : t ∈ missed) (hn1 : ¬ G.Adj t p) (hn2 : ¬ G.Adj t q)
          (hdec : ∀ u ∈ missed, u = w ∨ u = t ∨ u = p ∨ u = q) : False := by
        have hsub : G.neighborFinset t ∩ missed ⊆ ({w} : Finset V) := by
          intro u hu
          have hu' := Finset.mem_inter.mp hu
          have hune : u ≠ t := ((G.mem_neighborFinset t u).mp hu'.1).ne.symm
          rcases hdec u hu'.2 with huw | hut | hup | huq
          · exact Finset.mem_singleton.mpr huw
          · exact (hune hut).elim
          · exact (hn1 (hup ▸ (G.mem_neighborFinset t u).mp hu'.1)).elim
          · exact (hn2 (huq ▸ (G.mem_neighborFinset t u).mp hu'.1)).elim
        have hle := Finset.card_le_card hsub
        have hge := rest_ge t ht
        have hone : (({w} : Finset V)).card = 1 := Finset.card_singleton w
        omega
      have hits_zero (t : V) (ht : t ∈ missed)
          (hrest : (G.neighborFinset t ∩ missed).card = 3) :
          (G.neighborFinset t ∩ N).card = 0 := by
        have ht1 := Finset.mem_sdiff.mp ht
        have htn : ¬ G.Adj v t := fun h => ht1.2 ((G.mem_neighborFinset v t).mpr h)
        have hsplit := neighbor_split_card htn hmiss ht
        have hcd : (G.neighborFinset t).card = 3 := by rw [card_neighborFinset_eq_degree, hreg t]
        rw [hNeq]
        omega
      have three_count (t p q r : V) (hp : p ∈ missed) (hq : q ∈ missed) (hr : r ∈ missed)
          (htp : G.Adj t p) (htq : G.Adj t q) (htr : G.Adj t r)
          (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
          3 ≤ (G.neighborFinset t ∩ missed).card := by
        have hp_in : p ∈ G.neighborFinset t ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t p).mpr htp, hp⟩
        have hq_in : q ∈ G.neighborFinset t ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t q).mpr htq, hq⟩
        have hr_in : r ∈ G.neighborFinset t ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t r).mpr htr, hr⟩
        have hq_er : q ∈ (G.neighborFinset t ∩ missed).erase p :=
          Finset.mem_erase.mpr ⟨hpq.symm, hq_in⟩
        have hr_er : r ∈ ((G.neighborFinset t ∩ missed).erase p).erase q :=
          Finset.mem_erase.mpr ⟨hqr.symm, Finset.mem_erase.mpr ⟨hpr.symm, hr_in⟩⟩
        have hpos : 0 < (((G.neighborFinset t ∩ missed).erase p).erase q).card :=
          Finset.card_pos.mpr ⟨r, hr_er⟩
        have htwo : 2 ≤ ((G.neighborFinset t ∩ missed).erase p).card := by
          have hsub := Finset.card_erase_of_mem hq_er
          omega
        have hsub := Finset.card_erase_of_mem hp_in
        omega
      have hw0 := hits_zero w hw hwc
      have path (s t u : V) (hs : s ∈ missed) (ht : t ∈ missed) (hu : u ∈ missed)
          (hst : G.Adj s t) (htu : G.Adj t u) (hnsu : ¬ G.Adj s u) (hsu : s ≠ u)
          (hsw : G.Adj w s) (htw : G.Adj w t) (huw : G.Adj w u)
          (hdec : ∀ x ∈ missed, x = w ∨ x = s ∨ x = t ∨ x = u) :
          ∃ (k : ℕ) (z : V) (c : G.Walk z z), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
        have hs_sub : G.neighborFinset s ∩ missed ⊆ insert w ({t} : Finset V) := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          have hx_ne : x ≠ s := ((G.mem_neighborFinset s x).mp hx'.1).ne.symm
          rcases hdec x hx'.2 with hxw | hxs | hxt | hxu
          · exact Finset.mem_insert.mpr (Or.inl hxw)
          · exact (hx_ne hxs).elim
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hxt))
          · exact (hnsu (hxu ▸ (G.mem_neighborFinset s x).mp hx'.1)).elim
        have hw_in : w ∈ G.neighborFinset s ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s w).mpr hsw.symm, hw⟩
        have ht_in : t ∈ G.neighborFinset s ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s t).mpr hst, ht⟩
        have ht_er : t ∈ (G.neighborFinset s ∩ missed).erase w :=
          Finset.mem_erase.mpr ⟨htw.ne.symm, ht_in⟩
        have hs_ge : 2 ≤ (G.neighborFinset s ∩ missed).card := by
          have hsubeq := Finset.card_erase_of_mem hw_in
          have hpos := Finset.card_pos.mpr ⟨t, ht_er⟩
          omega
        have hs_le : (G.neighborFinset s ∩ missed).card ≤ 2 := by
          have hright : (insert w ({t} : Finset V)).card = 2 := by
            rw [Finset.card_insert_of_notMem (fun h => htw.ne (Finset.mem_singleton.mp h)),
              Finset.card_singleton]
          exact (Finset.card_le_card hs_sub).trans (by rw [hright])
        have hs_card : (G.neighborFinset s ∩ missed).card = 2 := by omega
        have hs1 : (G.neighborFinset s ∩ N).card = 1 := by
          have hsm := Finset.mem_sdiff.mp hs
          have hsn : ¬ G.Adj v s := fun h => hsm.2 ((G.mem_neighborFinset v s).mpr h)
          have hsplit := neighbor_split_card hsn hmiss hs
          have hcd : (G.neighborFinset s).card = 3 := by
            rw [card_neighborFinset_eq_degree, hreg s]
          rw [hNeq]
          omega
        have hu_sub : G.neighborFinset u ∩ missed ⊆ insert w ({t} : Finset V) := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          have hx_ne : x ≠ u := ((G.mem_neighborFinset u x).mp hx'.1).ne.symm
          rcases hdec x hx'.2 with hxw | hxs | hxt | hxu
          · exact Finset.mem_insert.mpr (Or.inl hxw)
          · exact (hnsu ((hxs ▸ (G.mem_neighborFinset u x).mp hx'.1).symm)).elim
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hxt))
          · exact (hx_ne hxu).elim
        have hw_inu : w ∈ G.neighborFinset u ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u w).mpr huw.symm, hw⟩
        have ht_inu : t ∈ G.neighborFinset u ∩ missed :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u t).mpr htu.symm, ht⟩
        have ht_eru : t ∈ (G.neighborFinset u ∩ missed).erase w :=
          Finset.mem_erase.mpr ⟨htw.ne.symm, ht_inu⟩
        have hu_ge : 2 ≤ (G.neighborFinset u ∩ missed).card := by
          have hsubeq := Finset.card_erase_of_mem hw_inu
          have hpos := Finset.card_pos.mpr ⟨t, ht_eru⟩
          omega
        have hu_le : (G.neighborFinset u ∩ missed).card ≤ 2 := by
          have hright : (insert w ({t} : Finset V)).card = 2 := by
            rw [Finset.card_insert_of_notMem (fun h => htw.ne (Finset.mem_singleton.mp h)),
              Finset.card_singleton]
          exact (Finset.card_le_card hu_sub).trans (by rw [hright])
        have hu_card : (G.neighborFinset u ∩ missed).card = 2 := by omega
        have hu1 : (G.neighborFinset u ∩ N).card = 1 := by
          have hum := Finset.mem_sdiff.mp hu
          have hun : ¬ G.Adj v u := fun h => hum.2 ((G.mem_neighborFinset v u).mpr h)
          have hsplit := neighbor_split_card hun hmiss hu
          have hcd : (G.neighborFinset u).card = 3 := by
            rw [card_neighborFinset_eq_degree, hreg u]
          rw [hNeq]
          omega
        have ht3 := three_count t w s u hw hs hu htw.symm hst.symm htu hsw.ne huw.ne hsu
        have ht_le : (G.neighborFinset t ∩ missed).card ≤ 3 := by
          have hsub : G.neighborFinset t ∩ missed ⊆ missed.erase t := by
            intro x hx
            have hx' := Finset.mem_inter.mp hx
            exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t x).mp hx'.1).ne.symm, hx'.2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ht, hM])
        have ht_card : (G.neighborFinset t ∩ missed).card = 3 := by omega
        have ht0 := hits_zero t ht ht_card
        obtain ⟨ps, hps⟩ := Finset.card_eq_one.mp hs1
        obtain ⟨pu, hpu⟩ := Finset.card_eq_one.mp hu1
        have hps_mem : ps ∈ G.neighborFinset s ∩ N := by
          rw [hps]; exact Finset.mem_singleton_self ps
        have hpu_mem : pu ∈ G.neighborFinset u ∩ N := by
          rw [hpu]; exact Finset.mem_singleton_self pu
        have hpsN : ps ∈ N := (Finset.mem_inter.mp hps_mem).2
        have hpuN : pu ∈ N := (Finset.mem_inter.mp hpu_mem).2
        by_cases hsame : ps = pu
        · have hps_s : G.Adj s ps :=
            (G.mem_neighborFinset s ps).mp (Finset.mem_inter.mp hps_mem).1
          have hu_ps : G.Adj u ps :=
            hsame.symm ▸ (G.mem_neighborFinset u pu).mp (Finset.mem_inter.mp hpu_mem).1
          have hpsw : ps ≠ w := fun h => (Finset.mem_sdiff.mp hw).2 (h ▸ hpsN)
          obtain ⟨cyc, hcyc, hlen⟩ :=
            OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hps_s.symm hsw.symm huw hu_ps hpsw hsu
          exact of_cycle4 hcyc hlen
        · have hpu_er : pu ∈ N.erase ps := Finset.mem_erase.mpr ⟨Ne.symm hsame, hpuN⟩
          have hrest : ((N.erase ps).erase pu).card = 1 := by
            rw [Finset.card_erase_of_mem hpu_er, Finset.card_erase_of_mem hpsN, hN]
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hrest
          have hr_mem : r ∈ (N.erase ps).erase pu := by
            rw [hr]; exact Finset.mem_singleton_self r
          have hr1 := Finset.mem_erase.mp hr_mem
          have hr2 := Finset.mem_erase.mp hr1.2
          have hrN : r ∈ N := hr2.2
          have hrps : r ≠ ps := hr2.1
          have hrpu : r ≠ pu := hr1.1
          have no0 (x : V) (hx : x ∈ missed) (h0 : (G.neighborFinset x ∩ N).card = 0) :
              ¬ G.Adj x r := by
            intro h
            have hmem : r ∈ G.neighborFinset x ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr h, hrN⟩
            have hpos := Finset.card_pos.mpr ⟨r, hmem⟩
            omega
          have hsr : ¬ G.Adj s r := by
            intro h
            have hmem : r ∈ G.neighborFinset s ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset s r).mpr h, hrN⟩
            exact hrps (Finset.mem_singleton.mp (by simpa [hps] using hmem))
          have hur : ¬ G.Adj u r := by
            intro h
            have hmem : r ∈ G.neighborFinset u ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u r).mpr h, hrN⟩
            exact hrpu (Finset.mem_singleton.mp (by simpa [hpu] using hmem))
          have hsub : G.neighborFinset r ⊆ insert v (insert ps ({pu} : Finset V)) := by
            intro x hx
            have hrx := (G.mem_neighborFinset r x).mp hx
            by_cases hxv : x = v
            · exact Finset.mem_insert.mpr (Or.inl hxv)
            · have hnot : x ∉ missed := by
                intro hm
                rcases hdec x hm with hxw | hxs | hxt | hxu
                · exact no0 w hw hw0 (hxw ▸ hrx.symm)
                · exact hsr (hxs ▸ hrx.symm)
                · exact no0 t ht ht0 (hxt ▸ hrx.symm)
                · exact hur (hxu ▸ hrx.symm)
              have hxN : x ∈ N := by
                by_contra hn
                exact hnot (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ x⟩, hn⟩)
              by_cases hxps : x = ps
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hxps)))
              · by_cases hxpu : x = pu
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                    (Or.inr (Finset.mem_singleton.mpr hxpu))))
                · have hx_er : x ∈ (N.erase ps).erase pu :=
                    Finset.mem_erase.mpr ⟨hxpu, Finset.mem_erase.mpr ⟨hxps, hxN⟩⟩
                  exact (hrx.ne.symm (Finset.mem_singleton.mp (by simpa [hr] using hx_er))).elim
          have hbox : (insert v (insert ps ({pu} : Finset V))).card = 3 := by
            have hps_not : ps ∉ ({pu} : Finset V) := fun h => hsame (Finset.mem_singleton.mp h)
            have hv_not : v ∉ insert ps ({pu} : Finset V) := by
              intro h
              rcases Finset.mem_insert.mp h with hps' | hpu'
              · exact ((G.mem_neighborFinset v ps).mp hpsN).ne hps'
              · exact ((G.mem_neighborFinset v pu).mp hpuN).ne (Finset.mem_singleton.mp hpu')
            rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hps_not,
              Finset.card_singleton]
          have hfill : G.neighborFinset r = insert v (insert ps ({pu} : Finset V)) := by
            apply Finset.eq_of_subset_of_card_le hsub
            have hcd : (G.neighborFinset r).card = 3 := by
              rw [card_neighborFinset_eq_degree, hreg r]
            rw [hbox, hcd]
          have hrps_adj : G.Adj r ps := by
            have hmem : ps ∈ G.neighborFinset r := by
              rw [hfill]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl rfl)))
            exact (G.mem_neighborFinset r ps).mp hmem
          have hrpu_adj : G.Adj r pu := by
            have hmem : pu ∈ G.neighborFinset r := by
              rw [hfill]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                (Or.inr (Finset.mem_singleton.mpr rfl))))
            exact (G.mem_neighborFinset r pu).mp hmem
          obtain ⟨cyc, hcyc, hlen⟩ :=
            OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4
              ((G.mem_neighborFinset v ps).mp hpsN).symm
              ((G.mem_neighborFinset v pu).mp hpuN) hrpu_adj.symm hrps_adj hsame
              ((G.mem_neighborFinset v r).mp hrN).ne
          exact of_cycle4 hcyc hlen
      have cap (t : V) (ht : t ∈ missed) (hge : 3 ≤ (G.neighborFinset t ∩ missed).card) :
          (G.neighborFinset t ∩ missed).card = 3 := by
        have hsub : G.neighborFinset t ∩ missed ⊆ missed.erase t := by
          intro x hx
          have hx' := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t x).mp hx'.1).ne.symm, hx'.2⟩
        exact le_antisymm ((Finset.card_le_card hsub).trans
          (by rw [Finset.card_erase_of_mem ht, hM])) hge
      by_cases hab_adj : G.Adj a b
      · by_cases hbc_adj : G.Adj b c
        · by_cases hca_adj : G.Adj c a
          · have ha3 := three_count a w b c hw hb_m hc_m haw_adj.symm hab_adj hca_adj.symm hbw.symm hcw.symm hcb.symm
            have hb3 := three_count b w a c hw ha_m hc_m hbw_adj.symm hab_adj.symm hbc_adj haw.symm hcw.symm hca.symm
            have hc3 := three_count c w a b hw ha_m hb_m hcw_adj.symm hca_adj hbc_adj.symm haw.symm hbw.symm hab.symm
            have ha0 := hits_zero a ha_m (cap a ha_m ha3)
            have hb0 := hits_zero b hb_m (cap b hb_m hb3)
            have hc0 := hits_zero c hc_m (cap c hc_m hc3)
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
            have hrestp : (N.erase p).card = 2 := by rw [Finset.card_erase_of_mem hp, hN]
            obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < (N.erase p).card)
            have hq1 := Finset.mem_erase.mp hq
            have hrestq : ((N.erase p).erase q).card = 1 := by
              rw [Finset.card_erase_of_mem hq, hrestp]
            obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hrestq
            have hr_mem : r ∈ (N.erase p).erase q := by rw [hr]; exact Finset.mem_singleton_self r
            have hr1 := Finset.mem_erase.mp hr_mem
            have hr2 := Finset.mem_erase.mp hr1.2
            have hpq : q ≠ p := hq1.1
            have hrp : r ≠ p := hr2.1
            have hrq : r ≠ q := hr1.1
            have hpN : p ∈ N := hp
            have hqN : q ∈ N := hq1.2
            have hrN : r ∈ N := hr2.2
            have none (x : V) (hx : x ∈ missed) (h0 : (G.neighborFinset x ∩ N).card = 0) {s : V}
                (hs : s ∈ N) : ¬ G.Adj x s := by
              intro h
              have hmem : s ∈ G.neighborFinset x ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x s).mpr h, hs⟩
              have hpos := Finset.card_pos.mpr ⟨s, hmem⟩
              omega
            have closed (s : V) (hs : s ∈ N) : G.neighborFinset s ⊆ insert v (N.erase s) := by
              intro t ht
              have hst := (G.mem_neighborFinset s t).mp ht
              by_cases htv : t = v
              · exact Finset.mem_insert.mpr (Or.inl htv)
              · have htm : t ∉ missed := by
                  intro hm
                  rcases cover t hm with htw | hta | htb | htc
                  · exact none w hw hw0 hs (htw ▸ hst.symm)
                  · exact none a ha_m ha0 hs (hta ▸ hst.symm)
                  · exact none b hb_m hb0 hs (htb ▸ hst.symm)
                  · exact none c hc_m hc0 hs (htc ▸ hst.symm)
                have htN : t ∈ N := by
                  by_contra htN
                  exact htm (Finset.mem_sdiff.mpr
                    ⟨Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩, htN⟩)
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hst.ne.symm, htN⟩))
            have hv_out : v ∉ N := fun h => ((G.mem_neighborFinset v v).mp h).ne rfl
            have box (s : V) (hs : s ∈ N) : (insert v (N.erase s)).card = 3 := by
              rw [Finset.card_insert_of_notMem (fun h => hv_out (Finset.mem_of_mem_erase h)),
                Finset.card_erase_of_mem hs, hN]
            have fill (s : V) (hs : s ∈ N) : G.neighborFinset s = insert v (N.erase s) := by
              apply Finset.eq_of_subset_of_card_le (closed s hs)
              have hcd : (G.neighborFinset s).card = 3 := by
                rw [card_neighborFinset_eq_degree, hreg s]
              rw [box s hs, hcd]
            have hpq_adj : G.Adj p q := by
              have hmem : q ∈ G.neighborFinset p := by
                rw [fill p hpN]
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hpq, hqN⟩))
              exact (G.mem_neighborFinset p q).mp hmem
            have hqr_adj : G.Adj q r := by
              have hmem : r ∈ G.neighborFinset q := by
                rw [fill q hqN]
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨hrq, hrN⟩))
              exact (G.mem_neighborFinset q r).mp hmem
            obtain ⟨cyc, hcyc, hlen⟩ :=
              OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4
                ((G.mem_neighborFinset v p).mp hpN) hpq_adj hqr_adj
                ((G.mem_neighborFinset v r).mp hrN).symm
                ((G.mem_neighborFinset v q).mp hqN).ne hrp.symm
            exact of_cycle4 hcyc hlen
          · exact path a b c ha_m hb_m hc_m hab_adj hbc_adj (fun h => hca_adj h.symm) hca.symm
              haw_adj hbw_adj hcw_adj cover
        · by_cases hca_adj : G.Adj c a
          · exact path c a b hc_m ha_m hb_m hca_adj hab_adj (fun h => hbc_adj h.symm) hcb
              hcw_adj haw_adj hbw_adj (by
                intro x hx
                rcases cover x hx with hxw | hxa | hxb | hxc
                · exact Or.inl hxw
                · exact Or.inr (Or.inr (Or.inl hxa))
                · exact Or.inr (Or.inr (Or.inr hxb))
                · exact Or.inr (Or.inl hxc))
          · have hfalse := no_partner c a b hc_m hca_adj (fun h => hbc_adj h.symm) (by
              intro x hx
              rcases cover x hx with hxw | hxa | hxb | hxc
              · exact Or.inl hxw
              · exact Or.inr (Or.inr (Or.inl hxa))
              · exact Or.inr (Or.inr (Or.inr hxb))
              · exact Or.inr (Or.inl hxc))
            exact hfalse.elim
      · by_cases hbc_adj : G.Adj b c
        · by_cases hca_adj : G.Adj c a
          · exact path b c a hb_m hc_m ha_m hbc_adj hca_adj (fun h => hab_adj h.symm) hab
              hbw_adj hcw_adj haw_adj (by
                intro x hx
                rcases cover x hx with hxw | hxa | hxb | hxc
                · exact Or.inl hxw
                · exact Or.inr (Or.inr (Or.inr hxa))
                · exact Or.inr (Or.inl hxb)
                · exact Or.inr (Or.inr (Or.inl hxc)))
          · exact (no_partner a b c ha_m hab_adj (fun h => hca_adj h.symm) cover).elim
        · by_cases hca_adj : G.Adj c a
          · have hfalse := no_partner b a c hb_m (fun h => hab_adj h.symm) hbc_adj (by
              intro x hx
              rcases cover x hx with hxw | hxa | hxb | hxc
              · exact Or.inl hxw
              · exact Or.inr (Or.inr (Or.inl hxa))
              · exact Or.inr (Or.inl hxb)
              · exact Or.inr (Or.inr (Or.inr hxc)))
            exact hfalse.elim
          · exact (no_partner a b c ha_m hab_adj (fun h => hca_adj h.symm) cover).elim
    · have hdeg2 : ∀ t ∈ missed, (G.neighborFinset t ∩ missed).card = 2 := by
        intro t ht
        have hge := rest_ge t ht
        have hne : (G.neighborFinset t ∩ missed).card ≠ 3 := fun h => hfull ⟨t, ht, h⟩
        have hle : (G.neighborFinset t ∩ missed).card ≤ 3 := by
          have hsub : G.neighborFinset t ∩ missed ⊆ missed.erase t := by
            intro u hu
            have hu' := Finset.mem_inter.mp hu
            exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t u).mp hu'.1).ne.symm, hu'.2⟩
          exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ht, hM])
        omega
      exact cycle_two_regular hM hdeg2

lemma cycle_of_at_most_three_misses [DecidableEq V] (hdeg : 3 ≤ G.minDegree) {v : V}
    (hn : 8 ≤ Fintype.card V)
    (hM : ((Finset.univ.erase v) \ G.neighborFinset v).card ≤ 3) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  set m := ((Finset.univ.erase v) \ G.neighborFinset v).card with hm_def
  have hraw : m = Fintype.card V - 1 - G.degree v :=
    outside_card (rfl : G.degree v = G.degree v) rfl
  have hlt := G.degree_lt_card_verts v
  have hsplit : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hsplit with h0 | h1 | h2 | h3
  · have hu : G.degree v = Fintype.card V - 1 := by
      have hraw0 : Fintype.card V - 1 - G.degree v = 0 := hraw.symm.trans h0
      omega
    exact cycle_universal hdeg hu
  · have hlo : 1 ≤ ((Finset.univ.erase v) \ G.neighborFinset v).card := by
      rw [← hm_def]; omega
    have hhi : ((Finset.univ.erase v) \ G.neighborFinset v).card ≤ 2 := by
      rw [← hm_def]; omega
    exact cycle_of_few_misses hdeg hlo hhi
  · have hlo : 1 ≤ ((Finset.univ.erase v) \ G.neighborFinset v).card := by
      rw [← hm_def]; omega
    have hhi : ((Finset.univ.erase v) \ G.neighborFinset v).card ≤ 2 := by
      rw [← hm_def]; omega
    exact cycle_of_few_misses hdeg hlo hhi
  · have hv4 : G.degree v + 4 = Fintype.card V := by
      have hraw3 : Fintype.card V - 1 - G.degree v = 3 := hraw.symm.trans h3
      omega
    exact cycle_three_misses hdeg hn hv4

lemma cycle_on_eight (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 8) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hhigh : ∃ u : V, 4 ≤ G.degree u
  · obtain ⟨u, hu⟩ := hhigh
    have hm : ((Finset.univ.erase u) \ G.neighborFinset u).card ≤ 3 := by
      have hraw : ((Finset.univ.erase u) \ G.neighborFinset u).card = 8 - 1 - G.degree u :=
        outside_card (rfl : G.degree u = G.degree u) hcard
      have hlt := G.degree_lt_card_verts u
      omega
    exact cycle_of_at_most_three_misses hdeg (by omega) hm
  · push Not at hhigh
    have hreg : ∀ u : V, G.degree u = 3 := by
      intro u
      have hlow := hdeg.trans (G.minDegree_le_degree u)
      have hlt : G.degree u < 4 := hhigh u
      omega
    obtain ⟨v⟩ := nonempty_of_degree hdeg
    exact cycle_cubic_eight hdeg hcard hreg v

lemma cycle_high_nine (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 9) {u : V}
    (hu : 5 ≤ G.degree u) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have hm : ((Finset.univ.erase u) \ G.neighborFinset u).card ≤ 3 := by
    have hraw : ((Finset.univ.erase u) \ G.neighborFinset u).card = 9 - 1 - G.degree u :=
      outside_card (rfl : G.degree u = G.degree u) hcard
    have hlt := G.degree_lt_card_verts u
    omega
  exact cycle_of_at_most_three_misses hdeg (by omega) hm

lemma cycle_of_majority (hdeg : 3 ≤ G.minDegree) {v : V}
    (hhalf : Fintype.card V ≤ 2 * G.degree v) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hN : N.card = G.degree v := by rw [hNeq, card_neighborFinset_eq_degree]
  have hraw : missed.card = Fintype.card V - 1 - G.degree v := by
    rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
    exact outside_card rfl rfl
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card ≤ 1 := by
      have hnot := hhit t ht
      omega
    by_cases hbare : ∃ d ∈ N, (G.neighborFinset d ∩ missed).card = 0
    · obtain ⟨d, hdN, hd0⟩ := hbare
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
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
        have htm : t ∉ missed := by
          intro hm
          have hmem : t ∈ G.neighborFinset d ∩ missed := Finset.mem_inter.mpr ⟨ht', hm⟩
          have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
          omega
        have htN : t ∈ N := by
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
          ((G.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hbN)) hbe.symm hdv.ne.symm hab
      exact of_cycle4 hcyc hlen
    · push Not at hbare
      have cover_pos (d : V) (hd : d ∈ N) : ∃ x, x ∈ missed ∧ G.Adj d x := by
        have hne : (G.neighborFinset d ∩ missed).card ≠ 0 := hbare d hd
        have hpos : 0 < (G.neighborFinset d ∩ missed).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_inter.mp hx).2,
          (G.mem_neighborFinset d x).mp (Finset.mem_inter.mp hx).1⟩
      let f : V → V := fun d => if hd : d ∈ N then Classical.choose (cover_pos d hd) else d
      have hf (d : V) (hd : d ∈ N) : f d ∈ missed ∧ G.Adj d (f d) := by
        have hfd : f d = Classical.choose (cover_pos d hd) := by
          unfold f
          rw [dif_pos hd]
        rw [hfd]
        exact Classical.choose_spec (cover_pos d hd)
      have hinj : Set.InjOn f (N : Set V) := by
        intro d1 hd1 d2 hd2 heq
        by_contra hne
        have hd1N : d1 ∈ N := Finset.mem_coe.mp hd1
        have hd2N : d2 ∈ N := Finset.mem_coe.mp hd2
        have hx1 : G.Adj d1 (f d1) := (hf d1 hd1N).2
        have hx2 : G.Adj d2 (f d1) := heq ▸ (hf d2 hd2N).2
        have h1 : d1 ∈ G.neighborFinset (f d1) ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (f d1) d1).mpr hx1.symm, hd1N⟩
        have h2 : d2 ∈ (G.neighborFinset (f d1) ∩ N).erase d1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hne,
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (f d1) d2).mpr hx2.symm, hd2N⟩⟩
        have hge : 2 ≤ (G.neighborFinset (f d1) ∩ N).card := by
          have hsubeq := Finset.card_erase_of_mem h1
          have hpos := Finset.card_pos.mpr ⟨d2, h2⟩
          omega
        have hle := hits_le (f d1) (hf d1 hd1N).1
        omega
      have hsubimg : N.image f ⊆ missed := by
        intro x hx
        obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hx
        rw [← hdeq]
        exact (hf d hd).1
      have hfalse : False := by
        have hle : (N.image f).card ≤ missed.card := Finset.card_le_card hsubimg
        have hcardimg : (N.image f).card = G.degree v := by
          rw [Finset.card_image_of_injOn hinj, hN]
        rw [hcardimg, hraw] at hle
        have hlt := G.degree_lt_card_verts v
        omega
      exact hfalse.elim

lemma cycle_deg4_nine (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 9) {v : V}
    (hv : G.degree v = 4) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hN : N.card = 4 := by rw [hNeq, card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 4 := by
    have hraw : missed.card = 9 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card ≤ 1 := by
      have hnot := hhit t ht
      omega
    by_cases hbare : ∃ d ∈ N, (G.neighborFinset d ∩ missed).card = 0
    · obtain ⟨d, hdN, hd0⟩ := hbare
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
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
        have htm : t ∉ missed := by
          intro hm
          have hmem : t ∈ G.neighborFinset d ∩ missed := Finset.mem_inter.mpr ⟨ht', hm⟩
          have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
          omega
        have htN : t ∈ N := by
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
          ((G.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hbN)) hbe.symm hdv.ne.symm hab
      exact of_cycle4 hcyc hlen
    · push Not at hbare
      have cover_pos (d : V) (hd : d ∈ N) : ∃ x, x ∈ missed ∧ G.Adj d x := by
        have hne : (G.neighborFinset d ∩ missed).card ≠ 0 := hbare d hd
        have hpos : 0 < (G.neighborFinset d ∩ missed).card := by omega
        obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
        exact ⟨x, (Finset.mem_inter.mp hx).2,
          (G.mem_neighborFinset d x).mp (Finset.mem_inter.mp hx).1⟩
      let f : V → V := fun d => if hd : d ∈ N then Classical.choose (cover_pos d hd) else d
      have hf (d : V) (hd : d ∈ N) : f d ∈ missed ∧ G.Adj d (f d) := by
        have hfd : f d = Classical.choose (cover_pos d hd) := by
          unfold f
          rw [dif_pos hd]
        rw [hfd]
        exact Classical.choose_spec (cover_pos d hd)
      have hinj : Set.InjOn f (N : Set V) := by
        intro d1 hd1 d2 hd2 heq
        by_contra hne
        have hd1N : d1 ∈ N := Finset.mem_coe.mp hd1
        have hd2N : d2 ∈ N := Finset.mem_coe.mp hd2
        have hx1 : G.Adj d1 (f d1) := (hf d1 hd1N).2
        have hx2 : G.Adj d2 (f d1) := heq ▸ (hf d2 hd2N).2
        have h1 : d1 ∈ G.neighborFinset (f d1) ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (f d1) d1).mpr hx1.symm, hd1N⟩
        have h2 : d2 ∈ (G.neighborFinset (f d1) ∩ N).erase d1 :=
          Finset.mem_erase.mpr ⟨Ne.symm hne,
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (f d1) d2).mpr hx2.symm, hd2N⟩⟩
        have hge : 2 ≤ (G.neighborFinset (f d1) ∩ N).card := by
          have hsubeq := Finset.card_erase_of_mem h1
          have hpos := Finset.card_pos.mpr ⟨d2, h2⟩
          omega
        have hle := hits_le (f d1) (hf d1 hd1N).1
        omega
      have hsubimg : N.image f ⊆ missed := by
        intro x hx
        obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hx
        rw [← hdeq]
        exact (hf d hd).1
      have hcardimg : (N.image f).card = 4 := by rw [Finset.card_image_of_injOn hinj, hN]
      have himg : N.image f = missed :=
        Finset.eq_of_subset_of_card_le hsubimg (by rw [hM, hcardimg])
      have hits_one (x : V) (hx : x ∈ missed) : (G.neighborFinset x ∩ N).card = 1 := by
        have hx_img : x ∈ N.image f := by rw [himg]; exact hx
        obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hx_img
        have hadj : G.Adj d x := hdeq ▸ (hf d hd).2
        have hd_in : d ∈ G.neighborFinset x ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x d).mpr hadj.symm, hd⟩
        have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
        have hle := hits_le x hx
        omega
      have rest_card (x : V) (hx : x ∈ missed) :
          (G.neighborFinset x ∩ missed).card = G.degree x - 1 := by
        have hx1 := Finset.mem_sdiff.mp hx
        have hxn : ¬ G.Adj v x := fun h => hx1.2 ((G.mem_neighborFinset v x).mpr h)
        have hsplit := neighbor_split_card hxn hmiss hx
        have hcd : (G.neighborFinset x).card = G.degree x := card_neighborFinset_eq_degree G x
        have hone := hits_one x hx
        rw [hNeq] at hone
        omega
      have rest_ge (x : V) (hx : x ∈ missed) : 2 ≤ (G.neighborFinset x ∩ missed).card := by
        have hrest := rest_card x hx
        have hlow := hdeg.trans (G.minDegree_le_degree x)
        omega
      by_cases hfull : ∃ w ∈ missed, (G.neighborFinset w ∩ missed).card = 3
      · obtain ⟨w, hw, hwc⟩ := hfull
        have hsubw : G.neighborFinset w ∩ missed ⊆ missed.erase w := by
          intro u hu
          have hu' := Finset.mem_inter.mp hu
          exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset w u).mp hu'.1).ne.symm, hu'.2⟩
        have hcard_er : (missed.erase w).card = 3 := by rw [Finset.card_erase_of_mem hw, hM]
        have heq : G.neighborFinset w ∩ missed = missed.erase w :=
          Finset.eq_of_subset_of_card_le hsubw (by rw [hwc, hcard_er])
        have hw_adj (t : V) (ht : t ∈ missed.erase w) : G.Adj w t := by
          have ht_in : t ∈ G.neighborFinset w ∩ missed := by rw [heq]; exact ht
          exact (G.mem_neighborFinset w t).mp (Finset.mem_inter.mp ht_in).1
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (missed.erase w).card)
        have ha1 := Finset.mem_erase.mp ha
        have hresta : ((missed.erase w).erase a).card = 2 := by
          rw [Finset.card_erase_of_mem ha, hcard_er]
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((missed.erase w).erase a).card)
        have hb1 := Finset.mem_erase.mp hb
        have hb2 := Finset.mem_erase.mp hb1.2
        have hrestb : (((missed.erase w).erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb, hresta]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrestb
        have hc_mem : c ∈ ((missed.erase w).erase a).erase b := by
          rw [hc]; exact Finset.mem_singleton_self c
        have hc1 := Finset.mem_erase.mp hc_mem
        have hc2 := Finset.mem_erase.mp hc1.2
        have hc3 := Finset.mem_erase.mp hc2.2
        have haw : a ≠ w := ha1.1
        have hab : b ≠ a := hb1.1
        have hbw : b ≠ w := hb2.1
        have hcb : c ≠ b := hc1.1
        have hca : c ≠ a := hc2.1
        have hcw : c ≠ w := hc3.1
        have ha_m : a ∈ missed := ha1.2
        have hb_m : b ∈ missed := hb2.2
        have hc_m : c ∈ missed := hc3.2
        have haw_adj : G.Adj w a := hw_adj a ha
        have hbw_adj : G.Adj w b := hw_adj b hb1.2
        have hcw_adj : G.Adj w c := hw_adj c hc2.2
        have three : missed = insert w (insert a (insert b ({c} : Finset V))) := by
          apply Finset.eq_of_subset_of_card_le
          · intro t ht
            by_cases htw : t = w
            · exact Finset.mem_insert.mpr (Or.inl htw)
            · have ht_w : t ∈ missed.erase w := Finset.mem_erase.mpr ⟨htw, ht⟩
              by_cases hta : t = a
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hta)))
              · have ht_a : t ∈ (missed.erase w).erase a := Finset.mem_erase.mpr ⟨hta, ht_w⟩
                by_cases htb : t = b
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                    (Or.inr (Finset.mem_insert.mpr (Or.inl htb)))))
                · have ht_b : t ∈ ((missed.erase w).erase a).erase b :=
                    Finset.mem_erase.mpr ⟨htb, ht_a⟩
                  have ht_c : t = c := Finset.mem_singleton.mp (by simpa [hc] using ht_b)
                  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                    (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr ht_c))))))
          · have hb_not : b ∉ ({c} : Finset V) := fun h => hcb.symm (Finset.mem_singleton.mp h)
            have ha_not : a ∉ insert b ({c} : Finset V) := by
              intro h
              rcases Finset.mem_insert.mp h with hab' | hac'
              · exact hab.symm hab'
              · exact hca.symm (Finset.mem_singleton.mp hac')
            have hw_not : w ∉ insert a (insert b ({c} : Finset V)) := by
              intro h
              rcases Finset.mem_insert.mp h with ha' | hrest
              · exact haw.symm ha'
              · rcases Finset.mem_insert.mp hrest with hb' | hc'
                · exact hbw.symm hb'
                · exact hcw.symm (Finset.mem_singleton.mp hc')
            rw [Finset.card_insert_of_notMem hw_not, Finset.card_insert_of_notMem ha_not,
              Finset.card_insert_of_notMem hb_not, Finset.card_singleton]
            omega
        have cover (u : V) (hu : u ∈ missed) : u = w ∨ u = a ∨ u = b ∨ u = c := by
          have hu_all : u ∈ insert w (insert a (insert b ({c} : Finset V))) := by
            simpa [three] using hu
          rcases Finset.mem_insert.mp hu_all with huw | hrest
          · exact Or.inl huw
          · rcases Finset.mem_insert.mp hrest with hua | hrest
            · exact Or.inr (Or.inl hua)
            · rcases Finset.mem_insert.mp hrest with hub | huc
              · exact Or.inr (Or.inr (Or.inl hub))
              · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp huc)))
        have no_partner (t p q : V) (ht : t ∈ missed) (hn1 : ¬ G.Adj t p) (hn2 : ¬ G.Adj t q)
            (hdec : ∀ u ∈ missed, u = w ∨ u = t ∨ u = p ∨ u = q) : False := by
          have hsub : G.neighborFinset t ∩ missed ⊆ ({w} : Finset V) := by
            intro u hu
            have hu' := Finset.mem_inter.mp hu
            have hune : u ≠ t := ((G.mem_neighborFinset t u).mp hu'.1).ne.symm
            rcases hdec u hu'.2 with huw | hut | hup | huq
            · exact Finset.mem_singleton.mpr huw
            · exact (hune hut).elim
            · exact (hn1 (hup ▸ (G.mem_neighborFinset t u).mp hu'.1)).elim
            · exact (hn2 (huq ▸ (G.mem_neighborFinset t u).mp hu'.1)).elim
          have hle := Finset.card_le_card hsub
          have hge := rest_ge t ht
          have hone : (({w} : Finset V)).card = 1 := Finset.card_singleton w
          omega
        by_cases hab_adj : G.Adj a b
        · by_cases hbc_adj : G.Adj b c
          · obtain ⟨cyc, hcyc, hlen⟩ :=
              OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 haw_adj hab_adj hbc_adj hcw_adj.symm
                hbw.symm hca.symm
            exact of_cycle4 hcyc hlen
          · by_cases hca_adj : G.Adj c a
            · obtain ⟨cyc, hcyc, hlen⟩ :=
                OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hbw_adj hab_adj.symm hca_adj.symm
                  hcw_adj.symm haw.symm hcb.symm
              exact of_cycle4 hcyc hlen
            · exact (no_partner c a b hc_m hca_adj (fun h => hbc_adj h.symm) (by
                intro u hu
                rcases cover u hu with huw | hua | hub | huc
                · exact Or.inl huw
                · exact Or.inr (Or.inr (Or.inl hua))
                · exact Or.inr (Or.inr (Or.inr hub))
                · exact Or.inr (Or.inl huc))).elim
        · by_cases hbc_adj : G.Adj b c
          · by_cases hca_adj : G.Adj c a
            · obtain ⟨cyc, hcyc, hlen⟩ :=
                OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 haw_adj hca_adj.symm hbc_adj.symm
                  hbw_adj.symm hcw.symm hab.symm
              exact of_cycle4 hcyc hlen
            · exact (no_partner a b c ha_m hab_adj (fun h => hca_adj h.symm) cover).elim
          · by_cases hca_adj : G.Adj c a
            · exact (no_partner b a c hb_m (fun h => hab_adj h.symm) hbc_adj (by
                intro u hu
                rcases cover u hu with huw | hua | hub | huc
                · exact Or.inl huw
                · exact Or.inr (Or.inr (Or.inl hua))
                · exact Or.inr (Or.inl hub)
                · exact Or.inr (Or.inr (Or.inr huc)))).elim
            · exact (no_partner a b c ha_m hab_adj (fun h => hca_adj h.symm) cover).elim
      · have hdeg2 : ∀ t ∈ missed, (G.neighborFinset t ∩ missed).card = 2 := by
          intro t ht
          have hge := rest_ge t ht
          have hne : (G.neighborFinset t ∩ missed).card ≠ 3 := fun h => hfull ⟨t, ht, h⟩
          have hle : (G.neighborFinset t ∩ missed).card ≤ 3 := by
            have hsub : G.neighborFinset t ∩ missed ⊆ missed.erase t := by
              intro u hu
              have hu' := Finset.mem_inter.mp hu
              exact Finset.mem_erase.mpr ⟨((G.mem_neighborFinset t u).mp hu'.1).ne.symm, hu'.2⟩
            exact (Finset.card_le_card hsub).trans (by rw [Finset.card_erase_of_mem ht, hM])
          omega
        exact cycle_two_regular hM hdeg2

lemma cycle_on_nine (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 9) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hhigh : ∃ u : V, 5 ≤ G.degree u
  · obtain ⟨u, hu⟩ := hhigh
    exact cycle_high_nine hdeg hcard hu
  · push Not at hhigh
    have h4 : ∃ v : V, G.degree v = 4 := by
      by_contra h
      push Not at h
      have h3 : ∀ u : V, G.degree u = 3 := by
        intro u
        have hlow := hdeg.trans (G.minDegree_le_degree u)
        have hlt : G.degree u < 5 := hhigh u
        have hne : G.degree u ≠ 4 := h u
        omega
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hconst : ∑ v : V, G.degree v = ∑ v : V, (3 : ℕ) := by
        refine Finset.sum_congr rfl ?_
        intro v _
        exact h3 v
      have h27 : ∑ v : V, G.degree v = 27 := by
        rw [hconst, Finset.sum_const, Finset.card_univ, hcard]
        norm_num
      rw [h27] at hsum
      omega
    obtain ⟨v, hv⟩ := h4
    exact cycle_deg4_nine hdeg hcard hv

theorem small_order (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V ≤ 9) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have h4 := card_ge_four hdeg
  have hsplit : Fintype.card V = 4 ∨ Fintype.card V = 5 ∨ Fintype.card V = 6 ∨
      Fintype.card V = 7 ∨ Fintype.card V = 8 ∨ Fintype.card V = 9 := by omega
  rcases hsplit with h4 | h5 | h6 | h7 | h8 | h9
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
  · exact cycle_on_eight hdeg h8
  · exact cycle_on_nine hdeg h9

lemma of_cycle8 {a : V} {w : G.Walk a a} (hw : w.IsCycle) (hlen : w.length = 8) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  ⟨3, a, w, by decide, hw, by rw [hlen]; decide⟩

lemma cycle_deg4_ten (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 10)
    (hmax : ∀ u : V, G.degree u ≤ 4) {v : V} (hv : G.degree v = 4) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hN : N.card = 4 := by rw [hNeq, card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 5 := by
    have hraw : missed.card = 10 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card ≤ 1 := by
      have hnot := hhit t ht
      omega
    by_cases hbare : ∃ d ∈ N, (G.neighborFinset d ∩ missed).card = 0
    · obtain ⟨d, hdN, hd0⟩ := hbare
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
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
        have htm : t ∉ missed := by
          intro hm
          have hmem : t ∈ G.neighborFinset d ∩ missed := Finset.mem_inter.mpr ⟨ht', hm⟩
          have hpos := Finset.card_pos.mpr ⟨t, hmem⟩
          omega
        have htN : t ∈ N := by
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
          ((G.mem_neighborFinset v b).mp (Finset.mem_of_mem_erase hbN)) hbe.symm hdv.ne.symm hab
      exact of_cycle4 hcyc hlen
    · push Not at hbare
      by_cases htwoN : ∃ d ∈ N, 2 ≤ (G.neighborFinset d ∩ N).card
      · obtain ⟨d, hdN, h2⟩ := htwoN
        have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset d ∩ N).card)
        have hresta : 0 < ((G.neighborFinset d ∩ N).erase a).card := by
          rw [Finset.card_erase_of_mem ha]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp hresta
        have ha' := Finset.mem_inter.mp ha
        have hb' := Finset.mem_inter.mp (Finset.mem_of_mem_erase hb)
        have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
        have hae : G.Adj d a := (G.mem_neighborFinset d a).mp ha'.1
        have hbe : G.Adj d b := (G.mem_neighborFinset d b).mp hb'.1
        have hav : G.Adj v a := (G.mem_neighborFinset v a).mp ha'.2
        have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp hb'.2
        obtain ⟨cyc, hcyc, hlen⟩ :=
          OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hav hae.symm hbe hbv.symm hdv.ne hab
        exact of_cycle4 hcyc hlen
      · push Not at htwoN
        have hleN (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card ≤ 1 := by
          have hnot := htwoN d hd
          omega
        have edge_swap :
            ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
              ∑ x ∈ missed, (G.neighborFinset x ∩ N).card := by
          have left_sum (d : V) :
              (G.neighborFinset d ∩ missed).card =
                ∑ x ∈ missed, if G.Adj d x then (1 : ℕ) else 0 := by
            have hfilter :
                (G.neighborFinset d ∩ missed).card =
                  (missed.filter fun x => G.Adj d x).card := by
              apply congrArg Finset.card
              ext x
              simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
              exact and_comm
            rw [hfilter]
            exact (Finset.sum_boole (fun x => G.Adj d x) missed).symm
          have right_sum (x : V) :
              (G.neighborFinset x ∩ N).card =
                ∑ d ∈ N, if G.Adj x d then (1 : ℕ) else 0 := by
            have hfilter :
                (G.neighborFinset x ∩ N).card =
                  (N.filter fun d => G.Adj x d).card := by
              apply congrArg Finset.card
              ext d
              simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
              exact and_comm
            rw [hfilter]
            exact (Finset.sum_boole (fun d => G.Adj x d) N).symm
          have hflip (a b : V) :
              (if G.Adj a b then (1 : ℕ) else 0) = (if G.Adj b a then 1 else 0) := by
            by_cases h : G.Adj a b
            · simp [h, h.symm]
            · have hba : ¬ G.Adj b a := fun hba => h hba.symm
              simp [h, hba]
          rw [show ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
              ∑ d ∈ N, ∑ x ∈ missed, if G.Adj d x then (1 : ℕ) else 0 by
            apply Finset.sum_congr rfl
            intro d _
            exact left_sum d]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x hx
          rw [right_sum x]
          apply Finset.sum_congr rfl
          intro d _
          exact hflip d x
        have deg_parts (d : V) (hd : d ∈ N) :
            G.degree d = 1 + (G.neighborFinset d ∩ N).card +
              (G.neighborFinset d ∩ missed).card := by
          have hvN : v ∉ N := by
            intro hvv
            exact ((G.mem_neighborFinset v v).mp hvv).ne rfl
          have hvM : v ∉ missed := by
            intro hvm
            exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvm).1).1 rfl
          have hdisj : Disjoint (G.neighborFinset d ∩ N) (G.neighborFinset d ∩ missed) := by
            rw [Finset.disjoint_left]
            intro t ht hm
            exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).2 (Finset.mem_inter.mp ht).2
          have hvU : v ∉ (G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed) := by
            intro h
            rcases Finset.mem_union.mp h with h | h
            · exact hvN (Finset.mem_inter.mp h).2
            · exact hvM (Finset.mem_inter.mp h).2
          have hunion : G.neighborFinset d =
              insert v ((G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed)) := by
            ext t
            constructor
            · intro ht
              by_cases htv : t = v
              · exact Finset.mem_insert.mpr (Or.inl htv)
              · by_cases htN : t ∈ N
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                    (Or.inl (Finset.mem_inter.mpr ⟨ht, htN⟩))))
                · have htm : t ∈ missed :=
                    Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩, htN⟩
                  exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                    (Or.inr (Finset.mem_inter.mpr ⟨ht, htm⟩))))
            · intro ht
              rcases Finset.mem_insert.mp ht with htv | ht
              · rw [htv]
                exact (G.mem_neighborFinset d v).mpr ((G.mem_neighborFinset v d).mp hd).symm
              · rcases Finset.mem_union.mp ht with ht | ht
                · exact (Finset.mem_inter.mp ht).1
                · exact (Finset.mem_inter.mp ht).1
          have hcardu := congrArg Finset.card hunion
          rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hdisj,
            card_neighborFinset_eq_degree] at hcardu
          omega
        have hsum_le : ∑ x ∈ missed, (G.neighborFinset x ∩ N).card ≤ 5 := by
          have hle : ∑ x ∈ missed, (G.neighborFinset x ∩ N).card ≤ ∑ x ∈ missed, (1 : ℕ) := by
            apply Finset.sum_le_sum
            intro x hx
            exact hits_le x hx
          have hone : ∑ x ∈ missed, (1 : ℕ) = 5 := by
            rw [Finset.sum_const, hM]
            norm_num
          omega
        have hmiss_le : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card ≤ 5 := by
          rw [edge_swap]
          exact hsum_le
        let S := N.filter fun d => (G.neighborFinset d ∩ N).card = 1
        have hSsub : S ⊆ N := Finset.filter_subset _ N
        have hsumS : ∑ d ∈ N, (G.neighborFinset d ∩ N).card = S.card := by
          have hzero (d : V) (hd : d ∈ N \ S) : (G.neighborFinset d ∩ N).card = 0 := by
            have hdN := (Finset.mem_sdiff.mp hd).1
            have hdS := (Finset.mem_sdiff.mp hd).2
            have hle := hleN d hdN
            have hne : (G.neighborFinset d ∩ N).card ≠ 1 := by
              intro h
              exact hdS (Finset.mem_filter.mpr ⟨hdN, h⟩)
            omega
          have hone (d : V) (hd : d ∈ S) : (G.neighborFinset d ∩ N).card = 1 :=
            (Finset.mem_filter.mp hd).2
          rw [← Finset.sum_sdiff hSsub]
          have hzs : ∑ d ∈ N \ S, (G.neighborFinset d ∩ N).card = 0 := by
            apply Finset.sum_eq_zero
            intro d hd
            exact hzero d hd
          have hos : ∑ d ∈ S, (G.neighborFinset d ∩ N).card = S.card := by
            rw [show ∑ d ∈ S, (G.neighborFinset d ∩ N).card = ∑ d ∈ S, (1 : ℕ) by
              apply Finset.sum_congr rfl
              intro d hd
              exact hone d hd, Finset.sum_const]
            simp
          omega
        have hne1 : S.card ≠ 1 := by
          intro h1
          obtain ⟨d, hdS⟩ := Finset.card_eq_one.mp h1
          have hdmem : d ∈ S := by rw [hdS]; exact Finset.mem_singleton_self d
          have hdN : d ∈ N := (Finset.mem_filter.mp hdmem).1
          have hcard1 : (G.neighborFinset d ∩ N).card = 1 := (Finset.mem_filter.mp hdmem).2
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
          have hp_mem : p ∈ G.neighborFinset d ∩ N := by
            rw [hp]; exact Finset.mem_singleton_self p
          have hpd : G.Adj d p := (G.mem_neighborFinset d p).mp (Finset.mem_inter.mp hp_mem).1
          have hpN : p ∈ N := (Finset.mem_inter.mp hp_mem).2
          have hpne : p ≠ d := hpd.ne.symm
          have hd_in : d ∈ G.neighborFinset p ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p d).mpr hpd.symm, hdN⟩
          have hp1 : (G.neighborFinset p ∩ N).card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
            have hle := hleN p hpN
            omega
          have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpN, hp1⟩
          have htwo : 2 ≤ S.card := by
            have hsub : ({d, p} : Finset V) ⊆ S := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht, hdS]
                exact Finset.mem_singleton_self d
              · rw [Finset.mem_singleton.mp ht]
                exact hpS
            have hcard2 : ({d, p} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              intro hs
              exact hpne (Finset.mem_singleton.mp hs).symm
            exact hcard2 ▸ Finset.card_le_card hsub
          omega
        have hne3 : S.card ≠ 3 := by
          intro h3
          have hZ : (N \ S).card = 1 := by
            rw [Finset.card_sdiff_of_subset hSsub, hN, h3]
          obtain ⟨z0, hz0⟩ := Finset.card_eq_one.mp hZ
          have hz0mem : z0 ∈ N \ S := by rw [hz0]; exact Finset.mem_singleton_self z0
          have hz0N : z0 ∈ N := (Finset.mem_sdiff.mp hz0mem).1
          have hz0c : (G.neighborFinset z0 ∩ N).card = 0 := by
            have hle := hleN z0 hz0N
            have hne : (G.neighborFinset z0 ∩ N).card ≠ 1 := by
              intro h
              exact (Finset.mem_sdiff.mp hz0mem).2 (Finset.mem_filter.mpr ⟨hz0N, h⟩)
            omega
          obtain ⟨d, hdS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have hdN : d ∈ N := (Finset.mem_filter.mp hdS).1
          have hcard1 : (G.neighborFinset d ∩ N).card = 1 := (Finset.mem_filter.mp hdS).2
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
          have hp_mem : p ∈ G.neighborFinset d ∩ N := by
            rw [hp]; exact Finset.mem_singleton_self p
          have hpd : G.Adj d p := (G.mem_neighborFinset d p).mp (Finset.mem_inter.mp hp_mem).1
          have hpN : p ∈ N := (Finset.mem_inter.mp hp_mem).2
          have hpne : p ≠ d := hpd.ne.symm
          have hd_in : d ∈ G.neighborFinset p ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p d).mpr hpd.symm, hdN⟩
          have hp1 : (G.neighborFinset p ∩ N).card = 1 := by
            have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
            have hle := hleN p hpN
            omega
          obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp hp1
          have hd'_eq : d' = d := by
            have hd_in' : d ∈ ({d'} : Finset V) := by rw [← hd']; exact hd_in
            exact (Finset.mem_singleton.mp hd_in').symm
          have hpset : G.neighborFinset p ∩ N = {d} := by rw [hd', hd'_eq]
          have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpN, hp1⟩
          have hp_not_z : p ≠ z0 := by
            intro h
            have hpos : 0 < (G.neighborFinset p ∩ N).card := by omega
            rw [h, hz0c] at hpos
            omega
          have hpair : ({d, p} : Finset V) ⊆ S := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact hdS
            · rw [Finset.mem_singleton.mp ht]; exact hpS
          have hpair_card : ({d, p} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            intro hs
            exact hpne (Finset.mem_singleton.mp hs).symm
          have hrest : (S \ ({d, p} : Finset V)).card = 1 := by
            rw [Finset.card_sdiff_of_subset hpair, h3, hpair_card]
          obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hrest
          have hqmem : q ∈ S \ ({d, p} : Finset V) := by
            rw [hq]; exact Finset.mem_singleton_self q
          have hqS : q ∈ S := (Finset.mem_sdiff.mp hqmem).1
          have hq_out : q ∉ ({d, p} : Finset V) := (Finset.mem_sdiff.mp hqmem).2
          have hqd : q ≠ d := by
            intro h
            apply hq_out
            rw [h]
            exact Finset.mem_insert_self d ({p} : Finset V)
          have hqp : q ≠ p := by
            intro h
            exact hq_out (by
              rw [h]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self p)))
          have hqN : q ∈ N := (Finset.mem_filter.mp hqS).1
          have hqcard : (G.neighborFinset q ∩ N).card = 1 := (Finset.mem_filter.mp hqS).2
          obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hqcard
          have hr_mem : r ∈ G.neighborFinset q ∩ N := by
            rw [hr]; exact Finset.mem_singleton_self r
          have hqr : G.Adj q r := (G.mem_neighborFinset q r).mp (Finset.mem_inter.mp hr_mem).1
          have hrN : r ∈ N := (Finset.mem_inter.mp hr_mem).2
          have hrne : r ≠ q := hqr.ne.symm
          have hr1 : (G.neighborFinset r ∩ N).card = 1 := by
            have hq_in : q ∈ G.neighborFinset r ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset r q).mpr hqr.symm, hqN⟩
            have hpos := Finset.card_pos.mpr ⟨q, hq_in⟩
            have hle := hleN r hrN
            omega
          have hrS : r ∈ S := Finset.mem_filter.mpr ⟨hrN, hr1⟩
          have hS3 : S = insert q ({d, p} : Finset V) := by
            have hsub : insert q ({d, p} : Finset V) ⊆ S := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hqS
              · exact hpair ht
            have hcardq : (insert q ({d, p} : Finset V)).card = 3 := by
              rw [Finset.card_insert_of_notMem hq_out, hpair_card]
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [h3, hcardq])).symm
          have hr_cases : r = d ∨ r = p := by
            have hrSmem : r ∈ insert q ({d, p} : Finset V) := by rw [← hS3]; exact hrS
            rcases Finset.mem_insert.mp hrSmem with hrq | hr
            · exact (hrne hrq).elim
            · rcases Finset.mem_insert.mp hr with hrd | hrp
              · exact Or.inl hrd
              · exact Or.inr (Finset.mem_singleton.mp hrp)
          rcases hr_cases with hrd | hrp
          · have hq_in_d : q ∈ G.neighborFinset d ∩ N := by
              rw [hrd] at hr_mem
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d q).mpr
                ((G.mem_neighborFinset q d).mp (Finset.mem_inter.mp hr_mem).1).symm, hqN⟩
            rw [hp] at hq_in_d
            exact hqp (Finset.mem_singleton.mp hq_in_d)
          · have hq_in_p : q ∈ G.neighborFinset p ∩ N := by
              rw [hrp] at hr_mem
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr
                ((G.mem_neighborFinset q p).mp (Finset.mem_inter.mp hr_mem).1).symm, hqN⟩
            rw [hpset] at hq_in_p
            exact hqd (Finset.mem_singleton.mp hq_in_p)
        have hScard : S.card = 0 ∨ S.card = 2 ∨ S.card = 4 := by
          have hle : S.card ≤ 4 := (Finset.card_le_card hSsub).trans (by rw [hN])
          omega
        rcases hScard with h0 | h2 | h4
        · have hge (d : V) (hd : d ∈ N) : 2 ≤ (G.neighborFinset d ∩ missed).card := by
            have h0c : (G.neighborFinset d ∩ N).card = 0 := by
              have hne : (G.neighborFinset d ∩ N).card ≠ 1 := by
                intro h
                have hdS : d ∈ S := Finset.mem_filter.mpr ⟨hd, h⟩
                rw [Finset.card_eq_zero.mp h0] at hdS
                exact Finset.notMem_empty d hdS
              have hle := hleN d hd
              omega
            have hdegd := deg_parts d hd
            have hlow := hdeg.trans (G.minDegree_le_degree d)
            omega
          have hbig : 8 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
            have hconst : ∑ d ∈ N, (2 : ℕ) ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card :=
              Finset.sum_le_sum fun d hd => hge d hd
            have heq : ∑ d ∈ N, (2 : ℕ) = 8 := by
              rw [Finset.sum_const, hN]
              norm_num
            omega
          omega
        · have hZcard : (N \ S).card = 2 := by
            rw [Finset.card_sdiff_of_subset hSsub, hN, h2]
          have hgeS (d : V) (hd : d ∈ S) : 1 ≤ (G.neighborFinset d ∩ missed).card := by
            have hdN : d ∈ N := (Finset.mem_filter.mp hd).1
            have h1 : (G.neighborFinset d ∩ N).card = 1 := (Finset.mem_filter.mp hd).2
            have hdegd := deg_parts d hdN
            have hlow := hdeg.trans (G.minDegree_le_degree d)
            omega
          have hgeZ (d : V) (hd : d ∈ N \ S) : 2 ≤ (G.neighborFinset d ∩ missed).card := by
            have hdN : d ∈ N := (Finset.mem_sdiff.mp hd).1
            have h0c : (G.neighborFinset d ∩ N).card = 0 := by
              have hne : (G.neighborFinset d ∩ N).card ≠ 1 := by
                intro h
                exact (Finset.mem_sdiff.mp hd).2 (Finset.mem_filter.mpr ⟨hdN, h⟩)
              have hle := hleN d hdN
              omega
            have hdegd := deg_parts d hdN
            have hlow := hdeg.trans (G.minDegree_le_degree d)
            omega
          have hlow6 : 6 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
            have hparts :
                (∑ d ∈ N \ S, (G.neighborFinset d ∩ missed).card) +
                  ∑ d ∈ S, (G.neighborFinset d ∩ missed).card =
                  ∑ d ∈ N, (G.neighborFinset d ∩ missed).card :=
              Finset.sum_sdiff hSsub
            have hSge : ∑ d ∈ S, (1 : ℕ) ≤ ∑ d ∈ S, (G.neighborFinset d ∩ missed).card :=
              Finset.sum_le_sum fun d hd => hgeS d hd
            have hZge : ∑ d ∈ N \ S, (2 : ℕ) ≤ ∑ d ∈ N \ S, (G.neighborFinset d ∩ missed).card :=
              Finset.sum_le_sum fun d hd => hgeZ d hd
            have hS1 : ∑ d ∈ S, (1 : ℕ) = 2 := by
              rw [Finset.sum_const, h2]
              norm_num
            have hZ2 : ∑ d ∈ N \ S, (2 : ℕ) = 4 := by
              rw [Finset.sum_const, hZcard]
              norm_num
            omega
          omega
        · have hSN : S = N :=
            Finset.eq_of_subset_of_card_le hSsub (by rw [hN, h4])
          have cardN1 (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card = 1 := by
            have hdS : d ∈ S := by rw [hSN]; exact hd
            exact (Finset.mem_filter.mp hdS).2
          have cardMb (d : V) (hd : d ∈ N) :
              1 ≤ (G.neighborFinset d ∩ missed).card ∧
                (G.neighborFinset d ∩ missed).card ≤ 2 := by
            have hdegd := deg_parts d hd
            have h1 := cardN1 d hd
            have hlow := hdeg.trans (G.minDegree_le_degree d)
            have hhi := hmax d
            constructor <;> omega
          have hsumM : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 4 ∨
              ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 5 := by
            have hge : 4 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
              have hconst : ∑ d ∈ N, (1 : ℕ) ≤
                  ∑ d ∈ N, (G.neighborFinset d ∩ missed).card :=
                Finset.sum_le_sum fun d hd => (cardMb d hd).1
              have heq : ∑ d ∈ N, (1 : ℕ) = 4 := by
                rw [Finset.sum_const, hN]
                norm_num
              omega
            omega
          have give4 {a b c d0 : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d0)
              (hda : G.Adj d0 a) (hac : a ≠ c) (hbd : b ≠ d0) :
              ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
            obtain ⟨cyc, hcyc, hlen⟩ :=
              OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda hac hbd
            exact of_cycle4 hcyc hlen
          have give8 {a b c d0 e f g0 h0 : V}
              (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d0) (hde : G.Adj d0 e)
              (hef : G.Adj e f) (hfg : G.Adj f g0) (hgh : G.Adj g0 h0) (hha : G.Adj h0 a)
              (hac : a ≠ c) (had : a ≠ d0) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g0)
              (hbd : b ≠ d0) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g0) (hbh : b ≠ h0)
              (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g0) (hch : c ≠ h0)
              (hdf : d0 ≠ f) (hdg : d0 ≠ g0) (hdh : d0 ≠ h0)
              (heg : e ≠ g0) (heh : e ≠ h0) (hfh : f ≠ h0) :
              ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
            obtain ⟨cyc, hcyc, hlen⟩ :=
              OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde hef hfg hgh hha
                hac had hae haf hag hbd hbe hbf hbg hbh hce hcf hcg hch hdf hdg hdh heg heh hfh
            exact of_cycle8 hcyc hlen
          rcases hsumM with hsum4 | hsum5
          · have honeM (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ missed).card = 1 := by
              have hb := cardMb d hd
              by_contra hne
              have h2 : (G.neighborFinset d ∩ missed).card = 2 := by omega
              have hsub : ({d} : Finset V) ⊆ N := Finset.singleton_subset_iff.mpr hd
              have hcard3 : (N \ ({d} : Finset V)).card = 3 := by
                rw [Finset.card_sdiff_of_subset hsub, hN, Finset.card_singleton]
              have hrest : 3 ≤ ∑ x ∈ N \ ({d} : Finset V), (G.neighborFinset x ∩ missed).card := by
                have hge1 : ∑ x ∈ N \ ({d} : Finset V), (1 : ℕ) ≤
                    ∑ x ∈ N \ ({d} : Finset V), (G.neighborFinset x ∩ missed).card :=
                  Finset.sum_le_sum fun x hx => (cardMb x (Finset.mem_sdiff.mp hx).1).1
                have heq : ∑ x ∈ N \ ({d} : Finset V), (1 : ℕ) = 3 := by
                  rw [Finset.sum_const, hcard3]
                  norm_num
                omega
              have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem hd
                (fun x => (G.neighborFinset x ∩ missed).card)
              omega
            have pset (d : V) (hd : d ∈ N) : ∃ p, G.neighborFinset d ∩ N = {p} :=
              Finset.card_eq_one.mp (cardN1 d hd)
            have yset (d : V) (hd : d ∈ N) : ∃ x, G.neighborFinset d ∩ missed = {x} :=
              Finset.card_eq_one.mp (honeM d hd)
            let g : V → V := fun d => if hd : d ∈ N then Classical.choose (pset d hd) else d
            let y : V → V := fun d => if hd : d ∈ N then Classical.choose (yset d hd) else d
            have hg (d : V) (hd : d ∈ N) : G.neighborFinset d ∩ N = {g d} := by
              have hgd : g d = Classical.choose (pset d hd) := by
                unfold g
                rw [dif_pos hd]
              rw [hgd]
              exact Classical.choose_spec (pset d hd)
            have hy (d : V) (hd : d ∈ N) : G.neighborFinset d ∩ missed = {y d} := by
              have hyd : y d = Classical.choose (yset d hd) := by
                unfold y
                rw [dif_pos hd]
              rw [hyd]
              exact Classical.choose_spec (yset d hd)
            have hg_mem (d : V) (hd : d ∈ N) : g d ∈ N := by
              have hmem : g d ∈ G.neighborFinset d ∩ N := by
                rw [hg d hd]
                exact Finset.mem_singleton_self (g d)
              exact (Finset.mem_inter.mp hmem).2
            have hg_adj (d : V) (hd : d ∈ N) : G.Adj d (g d) := by
              have hmem : g d ∈ G.neighborFinset d ∩ N := by
                rw [hg d hd]
                exact Finset.mem_singleton_self (g d)
              exact (G.mem_neighborFinset d (g d)).mp (Finset.mem_inter.mp hmem).1
            have hg_ne (d : V) (hd : d ∈ N) : g d ≠ d := (hg_adj d hd).ne.symm
            have hg_inv (d : V) (hd : d ∈ N) : g (g d) = d := by
              have hgd := hg_mem d hd
              have hd_in : d ∈ G.neighborFinset (g d) ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (g d) d).mpr (hg_adj d hd).symm, hd⟩
              have hset := hg (g d) hgd
              have : d ∈ ({g (g d)} : Finset V) := by rw [← hset]; exact hd_in
              exact (Finset.mem_singleton.mp this).symm
            have hy_mem (d : V) (hd : d ∈ N) : y d ∈ missed := by
              have hmem : y d ∈ G.neighborFinset d ∩ missed := by
                rw [hy d hd]
                exact Finset.mem_singleton_self (y d)
              exact (Finset.mem_inter.mp hmem).2
            have hy_adj (d : V) (hd : d ∈ N) : G.Adj d (y d) := by
              have hmem : y d ∈ G.neighborFinset d ∩ missed := by
                rw [hy d hd]
                exact Finset.mem_singleton_self (y d)
              exact (G.mem_neighborFinset d (y d)).mp (Finset.mem_inter.mp hmem).1
            have hy_unique (d : V) (hd : d ∈ N) : G.neighborFinset (y d) ∩ N = {d} := by
              have hd_in : d ∈ G.neighborFinset (y d) ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (y d) d).mpr (hy_adj d hd).symm, hd⟩
              have hle := hits_le (y d) (hy_mem d hd)
              have hone : (G.neighborFinset (y d) ∩ N).card = 1 := by
                have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
                omega
              obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp hone
              have hd'eq : d' = d := by
                have : d ∈ ({d'} : Finset V) := by rw [← hd']; exact hd_in
                exact (Finset.mem_singleton.mp this).symm
              rw [hd', hd'eq]
            have hy_inj : Set.InjOn y (N : Set V) := by
              intro d1 hd1 d2 hd2 heq
              have hd1N := Finset.mem_coe.mp hd1
              have hd2N := Finset.mem_coe.mp hd2
              have hd2_in : d2 ∈ ({d2} : Finset V) := Finset.mem_singleton_self d2
              have hd2_in1 : d2 ∈ G.neighborFinset (y d1) ∩ N := by
                rw [heq, hy_unique d2 hd2N]
                exact Finset.mem_singleton_self d2
              rw [hy_unique d1 hd1N] at hd2_in1
              exact (Finset.mem_singleton.mp hd2_in1).symm
            obtain ⟨d1, hd1⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
            have hd2N : g d1 ∈ N := hg_mem d1 hd1
            have hd2ne : g d1 ≠ d1 := hg_ne d1 hd1
            have hd2e : g d1 ∈ N.erase d1 := Finset.mem_erase.mpr ⟨hd2ne, hd2N⟩
            have hrest : ((N.erase d1).erase (g d1)).card = 2 := by
              rw [Finset.card_erase_of_mem hd2e, Finset.card_erase_of_mem hd1, hN]
            obtain ⟨d3, hd3⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase d1).erase (g d1)).card)
            have hd3e := Finset.mem_erase.mp hd3
            have hd3e2 := Finset.mem_erase.mp hd3e.2
            have hd3N : d3 ∈ N := hd3e2.2
            have hd3_ne_d2 : d3 ≠ g d1 := hd3e.1
            have hd3_ne_d1 : d3 ≠ d1 := hd3e2.1
            have hd4N : g d3 ∈ N := hg_mem d3 hd3N
            have hd4_ne_d3 : g d3 ≠ d3 := hg_ne d3 hd3N
            have hd4_ne_d1 : g d3 ≠ d1 := by
              intro h
              apply hd3_ne_d2
              rw [← hg_inv d3 hd3N, h]
            have hd4_ne_d2 : g d3 ≠ g d1 := by
              intro h
              apply hd3_ne_d1
              rw [← hg_inv d3 hd3N, h, hg_inv d1 hd1]
            set d2 := g d1
            set d4 := g d3
            set y1 := y d1
            set y2 := y d2
            set y3 := y d3
            set y4 := y d4
            have hy1n := hy_mem d1 hd1
            have hy2n := hy_mem d2 hd2N
            have hy3n := hy_mem d3 hd3N
            have hy4n := hy_mem d4 hd4N
            have hy_ne (a b : V) (ha : a ∈ N) (hb : b ∈ N) (hne : a ≠ b) : y a ≠ y b := by
              intro h
              exact hne (hy_inj (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) h)
            have hy12 : y1 ≠ y2 := hy_ne d1 d2 hd1 hd2N hd2ne.symm
            have hy13 : y1 ≠ y3 := hy_ne d1 d3 hd1 hd3N hd3_ne_d1.symm
            have hy14 : y1 ≠ y4 := hy_ne d1 d4 hd1 hd4N hd4_ne_d1.symm
            have hy23 : y2 ≠ y3 := hy_ne d2 d3 hd2N hd3N hd3_ne_d2.symm
            have hy24 : y2 ≠ y4 := hy_ne d2 d4 hd2N hd4N hd4_ne_d2.symm
            have hy34 : y3 ≠ y4 := hy_ne d3 d4 hd3N hd4N hd4_ne_d3.symm
            have neYN {a b : V} (ha : a ∈ missed) (hb : b ∈ N) : a ≠ b := by
              intro h
              exact (Finset.mem_sdiff.mp ha).2 (h ▸ hb)
            have hsubimg : N.image y ⊆ missed := by
              intro x hx
              obtain ⟨d, hd, hdeq⟩ := Finset.mem_image.mp hx
              rw [← hdeq]
              exact hy_mem d hd
            have himg : (N.image y).card = 4 := by
              rw [Finset.card_image_of_injOn hy_inj, hN]
            have hdiff : (missed \ N.image y).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsubimg, hM, himg]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
            have hzmem : z ∈ missed \ N.image y := by rw [hz]; exact Finset.mem_singleton_self z
            have hzM : z ∈ missed := (Finset.mem_sdiff.mp hzmem).1
            have hz_not : z ∉ N.image y := (Finset.mem_sdiff.mp hzmem).2
            have hz_ne (d : V) (hd : d ∈ N) : z ≠ y d := by
              intro h
              exact hz_not (by rw [h]; exact Finset.mem_image.mpr ⟨d, hd, rfl⟩)
            have hz1 : z ≠ y1 := hz_ne d1 hd1
            have hz2 : z ≠ y2 := hz_ne d2 hd2N
            have hz3 : z ≠ y3 := hz_ne d3 hd3N
            have hz4 : z ≠ y4 := hz_ne d4 hd4N
            have hYsub : ({y1, y2, y3, y4} : Finset V) ⊆ N.image y := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with ht | ht | ht | ht
              · rw [ht]; exact Finset.mem_image.mpr ⟨d1, hd1, rfl⟩
              · rw [ht]; exact Finset.mem_image.mpr ⟨d2, hd2N, rfl⟩
              · rw [ht]; exact Finset.mem_image.mpr ⟨d3, hd3N, rfl⟩
              · rw [ht]; exact Finset.mem_image.mpr ⟨d4, hd4N, rfl⟩
            have hYcard : ({y1, y2, y3, y4} : Finset V).card = 4 := by
              have hnot1 : y1 ∉ ({y2, y3, y4} : Finset V) := by
                intro h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h | h
                · exact hy12 h
                · exact hy13 h
                · exact hy14 h
              have hnot2 : y2 ∉ ({y3, y4} : Finset V) := by
                intro h
                simp only [Finset.mem_insert, Finset.mem_singleton] at h
                rcases h with h | h
                · exact hy23 h
                · exact hy24 h
              have hnot3 : y3 ∉ ({y4} : Finset V) := by
                intro h
                exact hy34 (Finset.mem_singleton.mp h)
              rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
                Finset.card_insert_of_notMem hnot3, Finset.card_singleton]
            have hYeq : ({y1, y2, y3, y4} : Finset V) = N.image y :=
              Finset.eq_of_subset_of_card_le hYsub (by rw [himg, hYcard])
            have hmiss_eq : missed = insert z ({y1, y2, y3, y4} : Finset V) := by
              have hsub : insert z ({y1, y2, y3, y4} : Finset V) ⊆ missed := by
                intro t ht
                rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hzM
                · exact hsubimg (by rw [← hYeq]; exact ht)
              have hcardz : (insert z ({y1, y2, y3, y4} : Finset V)).card = 5 := by
                rw [Finset.card_insert_of_notMem, hYcard]
                intro h
                exact hz_not (by rw [← hYeq]; exact h)
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcardz, hM])).symm
            have rest_ge (d : V) (hd : d ∈ N) : 2 ≤ (G.neighborFinset (y d) ∩ missed).card := by
              have hyn : ¬ G.Adj v (y d) := by
                intro h
                exact (Finset.mem_sdiff.mp (hy_mem d hd)).2 ((G.mem_neighborFinset v (y d)).mpr h)
              have hsplit := neighbor_split_card hyn hmiss (hy_mem d hd)
              have hone : (G.neighborFinset (y d) ∩ G.neighborFinset v).card = 1 := by
                rw [← hNeq, hy_unique d hd]
                exact Finset.card_singleton d
              have hcd : (G.neighborFinset (y d)).card = G.degree (y d) :=
                card_neighborFinset_eq_degree G (y d)
              have hlow := hdeg.trans (G.minDegree_le_degree (y d))
              omega
            have pair_cycle (a : V) (ha : a ∈ N) (hxy : G.Adj (y a) (y (g a))) :
                ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
              have hga := hg_mem a ha
              exact give4 (hy_adj a ha).symm (hg_adj a ha) (hy_adj (g a) hga) hxy.symm
                (neYN (hy_mem a ha) hga) ((neYN (hy_mem (g a) hga) ha).symm)
            by_cases h12 : G.Adj y1 y2
            · exact pair_cycle d1 hd1 h12
            · by_cases h34 : G.Adj y3 y4
              · exact pair_cycle d3 hd3N h34
              · have hzN0 (d : V) (hd : d ∈ N) : ¬ G.Adj d z := by
                  intro h
                  have hz_in : z ∈ G.neighborFinset d ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d z).mpr h, hzM⟩
                  rw [hy d hd] at hz_in
                  exact hz_ne d hd (Finset.mem_singleton.mp hz_in)
                have hznv : ¬ G.Adj v z := by
                  intro h
                  exact (Finset.mem_sdiff.mp hzM).2 ((G.mem_neighborFinset v z).mpr h)
                have hsplitz := neighbor_split_card hznv hmiss hzM
                have hzcard : 3 ≤ (G.neighborFinset z ∩ missed).card := by
                  have hzero : (G.neighborFinset z ∩ G.neighborFinset v).card = 0 := by
                    rw [← hNeq]
                    apply Finset.card_eq_zero.mpr
                    ext t
                    constructor
                    · intro ht
                      exact ((hzN0 t (Finset.mem_inter.mp ht).2)
                        ((G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1).symm).elim
                    · intro ht
                      exact (Finset.notMem_empty t ht).elim
                  have hcd : (G.neighborFinset z).card = G.degree z :=
                    card_neighborFinset_eq_degree G z
                  have hlow := hdeg.trans (G.minDegree_le_degree z)
                  omega
                let Y : Finset V := {y1, y2, y3, y4}
                have hYmem1 : y1 ∈ Y := Finset.mem_insert_self y1 _
                have hYmem2 : y2 ∈ Y := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self y2 _))
                have hYmem3 : y3 ∈ Y := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                  (Or.inr (Finset.mem_insert_self y3 _))))
                have hYmem4 : y4 ∈ Y := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
                  (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y4))))))
                have hinter : G.neighborFinset z ∩ missed = G.neighborFinset z ∩ Y := by
                  ext t
                  constructor
                  · intro ht
                    have htn := (Finset.mem_inter.mp ht).1
                    have htM := (Finset.mem_inter.mp ht).2
                    have htne : t ≠ z := ((G.mem_neighborFinset z t).mp htn).ne.symm
                    have ht5 : t ∈ insert z Y := by rw [← hmiss_eq]; exact htM
                    rcases Finset.mem_insert.mp ht5 with htz | htY
                    · exact (htne htz).elim
                    · exact Finset.mem_inter.mpr ⟨htn, htY⟩
                  · intro ht
                    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1,
                      by rw [hmiss_eq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mp ht).2)⟩
                have hYz : 3 ≤ (G.neighborFinset z ∩ Y).card := by rw [← hinter]; exact hzcard
                by_cases hfour : (G.neighborFinset z ∩ Y).card = 4
                · have halleq : G.neighborFinset z ∩ Y = Y :=
                    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hYcard, hfour])
                  have hzadj (t : V) (ht : t ∈ Y) : G.Adj z t := by
                    have ht_in : t ∈ G.neighborFinset z ∩ Y := by rw [halleq]; exact ht
                    exact (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht_in).1
                  have hz1a := hzadj y1 hYmem1
                  have hz2a := hzadj y2 hYmem2
                  have hz3a := hzadj y3 hYmem3
                  have hz4a := hzadj y4 hYmem4
                  have pinch (u : V) (hu : u ∈ missed)
                      (hzu : G.Adj z u) (hnp : ¬ G.Adj u y2) (hn3 : ¬ G.Adj u y3) (hn4 : ¬ G.Adj u y4)
                      (hself : u = y1) : False := by
                    have hsub : G.neighborFinset u ∩ missed ⊆ ({z} : Finset V) := by
                      intro s hs
                      have hsM := (Finset.mem_inter.mp hs).2
                      have hsadj := (G.mem_neighborFinset u s).mp (Finset.mem_inter.mp hs).1
                      have hs5 : s ∈ insert z Y := by rw [← hmiss_eq]; exact hsM
                      rcases Finset.mem_insert.mp hs5 with hsz | hsY
                      · rw [hsz]; exact Finset.mem_singleton_self z
                      · rcases Finset.mem_insert.mp hsY with hs | hsY
                        · exact (hsadj.ne (hself.trans hs.symm)).elim
                        · rcases Finset.mem_insert.mp hsY with hs | hsY
                          · exact (hnp (hs ▸ hsadj)).elim
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · exact (hn3 (hs ▸ hsadj)).elim
                            · exact (hn4 ((Finset.mem_singleton.mp hsY) ▸ hsadj)).elim
                    have hle := Finset.card_le_card hsub
                    rw [Finset.card_singleton] at hle
                    have hge : 2 ≤ (G.neighborFinset u ∩ missed).card := by
                      rw [hself]
                      exact rest_ge d1 hd1
                    omega
                  by_cases h13 : G.Adj y1 y3
                  · by_cases h14 : G.Adj y1 y4
                    · exact give4 h13 hz3a.symm hz4a h14.symm hz1.symm hy34
                    · by_cases h23 : G.Adj y2 y3
                      · exact give4 h13 h23.symm hz2a.symm hz1a hy12 hz3.symm
                      · have h24 : G.Adj y2 y4 := by
                          by_contra h24
                          have hsub : G.neighborFinset y2 ∩ missed ⊆ ({z} : Finset V) := by
                            intro s hs
                            have hsM := (Finset.mem_inter.mp hs).2
                            have hsadj := (G.mem_neighborFinset y2 s).mp (Finset.mem_inter.mp hs).1
                            have hs5 : s ∈ insert z Y := by rw [← hmiss_eq]; exact hsM
                            rcases Finset.mem_insert.mp hs5 with hsz | hsY
                            · rw [hsz]; exact Finset.mem_singleton_self z
                            · rcases Finset.mem_insert.mp hsY with hs | hsY
                              · exact (h12 (hs ▸ hsadj).symm).elim
                              · rcases Finset.mem_insert.mp hsY with hs | hsY
                                · exact (hsadj.ne hs.symm).elim
                                · rcases Finset.mem_insert.mp hsY with hs | hsY
                                  · exact (h23 (hs ▸ hsadj)).elim
                                  · exact (h24 ((Finset.mem_singleton.mp hsY) ▸ hsadj)).elim
                          have hle := Finset.card_le_card hsub
                          rw [Finset.card_singleton] at hle
                          have hge : 2 ≤ (G.neighborFinset y2 ∩ missed).card := rest_ge d2 hd2N
                          omega
                        have hd2d1 : G.Adj d2 d1 := by
                          have h := hg_adj d2 hd2N
                          rw [show g d2 = d1 from hg_inv d1 hd1] at h
                          exact h
                        exact give8 h13 (hy_adj d3 hd3N).symm (hg_adj d3 hd3N) (hy_adj d4 hd4N)
                          h24.symm (hy_adj d2 hd2N).symm hd2d1 (hy_adj d1 hd1)
                          (neYN hy1n hd3N) (neYN hy1n hd4N) hy14 hy12 (neYN hy1n hd2N)
                          (neYN hy3n hd4N) hy34 hy23.symm (neYN hy3n hd2N) (neYN hy3n hd1)
                          (neYN hy4n hd3N).symm (neYN hy2n hd3N).symm hd3_ne_d2 hd3_ne_d1
                          (neYN hy2n hd4N).symm hd4_ne_d2 hd4_ne_d1
                          (neYN hy4n hd2N) (neYN hy4n hd1) (neYN hy2n hd1)
                  · have h14 : G.Adj y1 y4 := by
                      by_contra h14
                      exact pinch y1 hy1n hz1a h12 h13 h14 rfl
                    by_cases h24 : G.Adj y2 y4
                    · exact give4 h14 h24.symm hz2a.symm hz1a hy12 hz4.symm
                    · have h23 : G.Adj y2 y3 := by
                        by_contra h23
                        have hsub : G.neighborFinset y2 ∩ missed ⊆ ({z} : Finset V) := by
                          intro s hs
                          have hsM := (Finset.mem_inter.mp hs).2
                          have hsadj := (G.mem_neighborFinset y2 s).mp (Finset.mem_inter.mp hs).1
                          have hs5 : s ∈ insert z Y := by rw [← hmiss_eq]; exact hsM
                          rcases Finset.mem_insert.mp hs5 with hsz | hsY
                          · rw [hsz]; exact Finset.mem_singleton_self z
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · exact (h12 (hs ▸ hsadj).symm).elim
                            · rcases Finset.mem_insert.mp hsY with hs | hsY
                              · exact (hsadj.ne hs.symm).elim
                              · rcases Finset.mem_insert.mp hsY with hs | hsY
                                · exact (h23 (hs ▸ hsadj)).elim
                                · exact (h24 ((Finset.mem_singleton.mp hsY) ▸ hsadj)).elim
                        have hle := Finset.card_le_card hsub
                        rw [Finset.card_singleton] at hle
                        have hge : 2 ≤ (G.neighborFinset y2 ∩ missed).card := rest_ge d2 hd2N
                        omega
                      have hd4d3 : G.Adj d4 d3 := by
                        have h := hg_adj d4 hd4N
                        rw [show g d4 = d3 from hg_inv d3 hd3N] at h
                        exact h
                      have hd2d1' : G.Adj d2 d1 := by
                        have h := hg_adj d2 hd2N
                        rw [show g d2 = d1 from hg_inv d1 hd1] at h
                        exact h
                      exact give8 h14 (hy_adj d4 hd4N).symm hd4d3 (hy_adj d3 hd3N)
                        h23.symm (hy_adj d2 hd2N).symm hd2d1' (hy_adj d1 hd1)
                        (neYN hy1n hd4N) (neYN hy1n hd3N) hy13 hy12 (neYN hy1n hd2N)
                        (neYN hy4n hd3N) hy34.symm hy24.symm (neYN hy4n hd2N) (neYN hy4n hd1)
                        (neYN hy3n hd4N).symm (neYN hy2n hd4N).symm hd4_ne_d2 hd4_ne_d1
                        (neYN hy2n hd3N).symm hd3_ne_d2 hd3_ne_d1
                        (neYN hy3n hd2N) (neYN hy3n hd1) (neYN hy2n hd1)
                · have hthree : (G.neighborFinset z ∩ Y).card = 3 := by
                    have hle : (G.neighborFinset z ∩ Y).card ≤ 4 :=
                      (Finset.card_le_card Finset.inter_subset_right).trans (by rw [hYcard])
                    omega
                  have hdiff : (Y \ (G.neighborFinset z ∩ Y)).card = 1 := by
                    rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hYcard, hthree]
                  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hdiff
                  have htmem : t ∈ Y \ (G.neighborFinset z ∩ Y) := by
                    rw [ht]; exact Finset.mem_singleton_self t
                  have htY : t ∈ Y := (Finset.mem_sdiff.mp htmem).1
                  have ht_out : t ∉ G.neighborFinset z ∩ Y := (Finset.mem_sdiff.mp htmem).2
                  have ht_naz : ¬ G.Adj z t := by
                    intro h
                    exact ht_out (Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z t).mpr h, htY⟩)
                  have adjz (u : V) (hu : u ∈ Y) (hne : u ≠ t) : G.Adj z u := by
                    have huS : u ∈ G.neighborFinset z ∩ Y := by
                      by_contra h
                      have : u ∈ Y \ (G.neighborFinset z ∩ Y) := Finset.mem_sdiff.mpr ⟨hu, h⟩
                      rw [ht] at this
                      exact hne (Finset.mem_singleton.mp this)
                    exact (G.mem_neighborFinset z u).mp (Finset.mem_inter.mp huS).1
                  have t_or : t = y1 ∨ t = y2 ∨ t = y3 ∨ t = y4 := by
                    rcases Finset.mem_insert.mp htY with h | htY
                    · exact Or.inl h
                    · rcases Finset.mem_insert.mp htY with h | htY
                      · exact Or.inr (Or.inl h)
                      · rcases Finset.mem_insert.mp htY with h | htY
                        · exact Or.inr (Or.inr (Or.inl h))
                        · exact Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp htY)))
                  have both_of_sub (u p q : V) (hpq : p ≠ q)
                      (hsub : G.neighborFinset u ∩ missed ⊆ ({p, q} : Finset V))
                      (hge : 2 ≤ (G.neighborFinset u ∩ missed).card) :
                      G.Adj u p ∧ G.Adj u q := by
                    have hpair : ({p, q} : Finset V).card = 2 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                      intro hmem
                      exact hpq (Finset.mem_singleton.mp hmem)
                    have heq : G.neighborFinset u ∩ missed = ({p, q} : Finset V) :=
                      Finset.eq_of_subset_of_card_le hsub (by
                        have hle := Finset.card_le_card hsub
                        omega)
                    constructor
                    · have : p ∈ G.neighborFinset u ∩ missed := by
                        rw [heq]
                        exact Finset.mem_insert_self p _
                      exact (G.mem_neighborFinset u p).mp (Finset.mem_inter.mp this).1
                    · have : q ∈ G.neighborFinset u ∩ missed := by
                        rw [heq]
                        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self q))
                      exact (G.mem_neighborFinset u q).mp (Finset.mem_inter.mp this).1
                  rcases t_or with ht1 | ht2 | ht3 | ht4
                  · have hsub : G.neighborFinset y1 ∩ missed ⊆ ({y3, y4} : Finset V) := by
                      intro s hs
                      have hsM := (Finset.mem_inter.mp hs).2
                      have hsadj := (G.mem_neighborFinset y1 s).mp (Finset.mem_inter.mp hs).1
                      have hs5 : s ∈ insert z ({y1, y2, y3, y4} : Finset V) := by
                        rw [← hmiss_eq]; exact hsM
                      rcases Finset.mem_insert.mp hs5 with hsz | hsY
                      · exact (ht_naz (ht1.symm ▸ (hsz ▸ hsadj).symm)).elim
                      · rcases Finset.mem_insert.mp hsY with hs | hsY
                        · exact (hsadj.ne hs.symm).elim
                        · rcases Finset.mem_insert.mp hsY with hs | hsY
                          · exact (h12 (hs ▸ hsadj)).elim
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · rw [hs]; exact Finset.mem_insert_self y3 _
                            · rw [Finset.mem_singleton.mp hsY]
                              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y4))
                    have hboth := both_of_sub y1 y3 y4 hy34 hsub (rest_ge d1 hd1)
                    have hz3a' : G.Adj z y3 := adjz y3 hYmem3 (by rw [ht1]; exact hy13.symm)
                    have hz4a' : G.Adj z y4 := adjz y4 hYmem4 (by rw [ht1]; exact hy14.symm)
                    exact give4 hz3a'.symm hz4a' hboth.2.symm hboth.1 hy34 hz1
                  · have hsub : G.neighborFinset y2 ∩ missed ⊆ ({y3, y4} : Finset V) := by
                      intro s hs
                      have hsM := (Finset.mem_inter.mp hs).2
                      have hsadj := (G.mem_neighborFinset y2 s).mp (Finset.mem_inter.mp hs).1
                      have hs5 : s ∈ insert z ({y1, y2, y3, y4} : Finset V) := by
                        rw [← hmiss_eq]; exact hsM
                      rcases Finset.mem_insert.mp hs5 with hsz | hsY
                      · exact (ht_naz (ht2.symm ▸ (hsz ▸ hsadj).symm)).elim
                      · rcases Finset.mem_insert.mp hsY with hs | hsY
                        · exact (h12 (hs ▸ hsadj).symm).elim
                        · rcases Finset.mem_insert.mp hsY with hs | hsY
                          · exact (hsadj.ne hs.symm).elim
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · rw [hs]; exact Finset.mem_insert_self y3 _
                            · rw [Finset.mem_singleton.mp hsY]
                              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y4))
                    have hboth := both_of_sub y2 y3 y4 hy34 hsub (rest_ge d2 hd2N)
                    have hz3a' : G.Adj z y3 := adjz y3 hYmem3 (by rw [ht2]; exact hy23.symm)
                    have hz4a' : G.Adj z y4 := adjz y4 hYmem4 (by rw [ht2]; exact hy24.symm)
                    exact give4 hz3a'.symm hz4a' hboth.2.symm hboth.1 hy34 hz2
                  · have hsub : G.neighborFinset y3 ∩ missed ⊆ ({y1, y2} : Finset V) := by
                      intro s hs
                      have hsM := (Finset.mem_inter.mp hs).2
                      have hsadj := (G.mem_neighborFinset y3 s).mp (Finset.mem_inter.mp hs).1
                      have hs5 : s ∈ insert z ({y1, y2, y3, y4} : Finset V) := by
                        rw [← hmiss_eq]; exact hsM
                      rcases Finset.mem_insert.mp hs5 with hsz | hsY
                      · exact (ht_naz (ht3.symm ▸ (hsz ▸ hsadj).symm)).elim
                      · rcases Finset.mem_insert.mp hsY with hs | hsY
                        · rw [hs]; exact Finset.mem_insert_self y1 _
                        · rcases Finset.mem_insert.mp hsY with hs | hsY
                          · rw [hs]
                            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y2))
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · exact (hsadj.ne hs.symm).elim
                            · exact (h34 ((Finset.mem_singleton.mp hsY) ▸ hsadj)).elim
                    have hboth := both_of_sub y3 y1 y2 hy12 hsub (rest_ge d3 hd3N)
                    have hz1a' : G.Adj z y1 := adjz y1 hYmem1 (by rw [ht3]; exact hy13)
                    have hz2a' : G.Adj z y2 := adjz y2 hYmem2 (by rw [ht3]; exact hy23)
                    exact give4 hz1a'.symm hz2a' hboth.2.symm hboth.1 hy12 hz3
                  · have hsub : G.neighborFinset y4 ∩ missed ⊆ ({y1, y2} : Finset V) := by
                      intro s hs
                      have hsM := (Finset.mem_inter.mp hs).2
                      have hsadj := (G.mem_neighborFinset y4 s).mp (Finset.mem_inter.mp hs).1
                      have hs5 : s ∈ insert z ({y1, y2, y3, y4} : Finset V) := by
                        rw [← hmiss_eq]; exact hsM
                      rcases Finset.mem_insert.mp hs5 with hsz | hsY
                      · exact (ht_naz (ht4.symm ▸ (hsz ▸ hsadj).symm)).elim
                      · rcases Finset.mem_insert.mp hsY with hs | hsY
                        · rw [hs]; exact Finset.mem_insert_self y1 _
                        · rcases Finset.mem_insert.mp hsY with hs | hsY
                          · rw [hs]
                            exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self y2))
                          · rcases Finset.mem_insert.mp hsY with hs | hsY
                            · exact (h34 (hs ▸ hsadj.symm)).elim
                            · exact (hsadj.ne (Finset.mem_singleton.mp hsY).symm).elim
                    have hboth := both_of_sub y4 y1 y2 hy12 hsub (rest_ge d4 hd4N)
                    have hz1a' : G.Adj z y1 := adjz y1 hYmem1 (by rw [ht4]; exact hy14)
                    have hz2a' : G.Adj z y2 := adjz y2 hYmem2 (by rw [ht4]; exact hy24)
                    exact give4 hz1a'.symm hz2a' hboth.2.symm hboth.1 hy12 hz4
          · have hex : ∃ d ∈ N, (G.neighborFinset d ∩ missed).card = 2 := by
              by_contra hnone
              push Not at hnone
              have h1 : ∀ d ∈ N, (G.neighborFinset d ∩ missed).card = 1 := by
                intro d hd
                have hb := cardMb d hd
                have hnot := hnone d hd
                omega
              have hsum1 : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 4 := by
                have heq : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
                    ∑ d ∈ N, (1 : ℕ) := Finset.sum_congr rfl h1
                rw [heq, Finset.sum_const, hN]
                norm_num
              omega
            obtain ⟨ds, hds, hds2⟩ := hex
            have hone (d : V) (hd : d ∈ N) (hne : d ≠ ds) :
                (G.neighborFinset d ∩ missed).card = 1 := by
              have hdisj : (G.neighborFinset d ∩ missed).card = 1 ∨
                  (G.neighborFinset d ∩ missed).card = 2 := by
                have hb := cardMb d hd
                omega
              rcases hdisj with h1 | h2
              · exact h1
              · have hds_mem : ds ∈ N \ ({d} : Finset V) :=
                  Finset.mem_sdiff.mpr ⟨hds, fun hm => hne (Finset.mem_singleton.mp hm).symm⟩
                have hsplit := Finset.sum_eq_add_sum_sdiff_singleton_of_mem hd
                  (fun x => (G.neighborFinset x ∩ missed).card)
                have hsplit2 := Finset.sum_eq_add_sum_sdiff_singleton_of_mem hds_mem
                  (fun x => (G.neighborFinset x ∩ missed).card)
                have htail : 2 ≤ ∑ x ∈ (N \ ({d} : Finset V)) \ ({ds} : Finset V),
                    (G.neighborFinset x ∩ missed).card := by
                  have hsub_d : ({d} : Finset V) ⊆ N := Finset.singleton_subset_iff.mpr hd
                  have hsub_s : ({ds} : Finset V) ⊆ N \ ({d} : Finset V) :=
                    Finset.singleton_subset_iff.mpr hds_mem
                  have hcard : ((N \ ({d} : Finset V)) \ ({ds} : Finset V)).card = 2 := by
                    rw [Finset.card_sdiff_of_subset hsub_s, Finset.card_sdiff_of_subset hsub_d,
                      hN, Finset.card_singleton, Finset.card_singleton]
                  have hconst : ∑ x ∈ (N \ ({d} : Finset V)) \ ({ds} : Finset V), (1 : ℕ) ≤
                      ∑ x ∈ (N \ ({d} : Finset V)) \ ({ds} : Finset V),
                        (G.neighborFinset x ∩ missed).card :=
                    Finset.sum_le_sum fun x hx =>
                      (cardMb x (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx).1).1).1
                  have heq : ∑ x ∈ (N \ ({d} : Finset V)) \ ({ds} : Finset V), (1 : ℕ) = 2 := by
                    rw [Finset.sum_const, hcard]
                    norm_num
                  omega
                have hcalc : ∑ x ∈ N, (G.neighborFinset x ∩ missed).card =
                    2 + (2 + ∑ x ∈ (N \ ({d} : Finset V)) \ ({ds} : Finset V),
                      (G.neighborFinset x ∩ missed).card) := by
                  rw [hsplit, h2, hsplit2, hds2]
                rw [hcalc] at hsum5
                omega
            have pset (d : V) (hd : d ∈ N) : ∃ q, G.neighborFinset d ∩ N = {q} :=
              Finset.card_eq_one.mp (cardN1 d hd)
            let g : V → V := fun d => if hd : d ∈ N then Classical.choose (pset d hd) else d
            have hg (d : V) (hd : d ∈ N) : G.neighborFinset d ∩ N = {g d} := by
              unfold g
              rw [dif_pos hd]
              exact Classical.choose_spec (pset d hd)
            have hg_mem (d : V) (hd : d ∈ N) : g d ∈ N := by
              have hmem : g d ∈ G.neighborFinset d ∩ N := by
                rw [hg d hd]
                exact Finset.mem_singleton_self (g d)
              exact (Finset.mem_inter.mp hmem).2
            have hg_adj (d : V) (hd : d ∈ N) : G.Adj d (g d) := by
              have hmem : g d ∈ G.neighborFinset d ∩ N := by
                rw [hg d hd]
                exact Finset.mem_singleton_self (g d)
              exact (G.mem_neighborFinset d (g d)).mp (Finset.mem_inter.mp hmem).1
            have hg_ne (d : V) (hd : d ∈ N) : g d ≠ d := (hg_adj d hd).ne.symm
            have hg_inv (d : V) (hd : d ∈ N) : g (g d) = d := by
              have hgd := hg_mem d hd
              have hd_in : d ∈ G.neighborFinset (g d) ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset (g d) d).mpr (hg_adj d hd).symm, hd⟩
              have : d ∈ ({g (g d)} : Finset V) := by rw [← hg (g d) hgd]; exact hd_in
              exact (Finset.mem_singleton.mp this).symm
            set p := g ds
            have hp := hg_mem ds hds
            have hp_ne : p ≠ ds := hg_ne ds hds
            have hpe : p ∈ N.erase ds := Finset.mem_erase.mpr ⟨hp_ne, hp⟩
            have hrest : ((N.erase ds).erase p).card = 2 := by
              rw [Finset.card_erase_of_mem hpe, Finset.card_erase_of_mem hds, hN]
            obtain ⟨a, hae⟩ := Finset.card_pos.mp (by omega : 0 < ((N.erase ds).erase p).card)
            have hae1 := Finset.mem_erase.mp hae
            have hae2 := Finset.mem_erase.mp hae1.2
            have haN : a ∈ N := hae2.2
            have ha_ne_p : a ≠ p := hae1.1
            have ha_ne_ds : a ≠ ds := hae2.1
            set b := g a
            have hb := hg_mem a haN
            have hb_ne_a : b ≠ a := hg_ne a haN
            have hb_ne_ds : b ≠ ds := by
              intro h
              apply ha_ne_p
              rw [← hg_inv a haN]
              rw [show g a = ds from h]
            have hb_ne_p : b ≠ p := by
              intro h
              apply ha_ne_ds
              rw [← hg_inv a haN]
              rw [show g a = g ds from h]
              exact hg_inv ds hds
            have hds_p : G.Adj ds p := hg_adj ds hds
            have hab : G.Adj a b := hg_adj a haN
            have hba : G.Adj b a := by
              have h := hg_adj b hb
              rw [show g b = a from hg_inv a haN] at h
              exact h
            have hp_ds : G.Adj p ds := hds_p.symm
            obtain ⟨n1, hn1⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset ds ∩ missed).card)
            have herase : ((G.neighborFinset ds ∩ missed).erase n1).card = 1 := by
              rw [Finset.card_erase_of_mem hn1, hds2]
            obtain ⟨n2, hn2eq⟩ := Finset.card_eq_one.mp herase
            have hn2 : n2 ∈ (G.neighborFinset ds ∩ missed).erase n1 := by
              rw [hn2eq]
              exact Finset.mem_singleton_self n2
            have hn2e := Finset.mem_erase.mp hn2
            have hn1M : n1 ∈ missed := (Finset.mem_inter.mp hn1).2
            have hn2M : n2 ∈ missed := (Finset.mem_inter.mp hn2e.2).2
            have hn12 : n1 ≠ n2 := hn2e.1.symm
            have hn1ds : G.Adj ds n1 := (G.mem_neighborFinset ds n1).mp (Finset.mem_inter.mp hn1).1
            have hn2ds : G.Adj ds n2 := (G.mem_neighborFinset ds n2).mp (Finset.mem_inter.mp hn2e.2).1
            have yset (d : V) (hd : d ∈ N) (hne : d ≠ ds) :
                ∃ x, G.neighborFinset d ∩ missed = {x} := Finset.card_eq_one.mp (hone d hd hne)
            let yp : V := Classical.choose (yset p hp hp_ne)
            let ya : V := Classical.choose (yset a haN ha_ne_ds)
            let yb : V := Classical.choose (yset b hb hb_ne_ds)
            have hyp : G.neighborFinset p ∩ missed = {yp} := Classical.choose_spec (yset p hp hp_ne)
            have hya : G.neighborFinset a ∩ missed = {ya} := Classical.choose_spec (yset a haN ha_ne_ds)
            have hyb : G.neighborFinset b ∩ missed = {yb} := Classical.choose_spec (yset b hb hb_ne_ds)
            have memY (d : V) (x : V) (hx : G.neighborFinset d ∩ missed = {x}) : x ∈ missed := by
              have : x ∈ G.neighborFinset d ∩ missed := by
                rw [hx]
                exact Finset.mem_singleton_self x
              exact (Finset.mem_inter.mp this).2
            have hypM := memY p yp hyp
            have hyaM := memY a ya hya
            have hybM := memY b yb hyb
            have hadj (d : V) (x : V) (hx : G.neighborFinset d ∩ missed = {x}) : G.Adj d x := by
              have : x ∈ G.neighborFinset d ∩ missed := by
                rw [hx]
                exact Finset.mem_singleton_self x
              exact (G.mem_neighborFinset d x).mp (Finset.mem_inter.mp this).1
            have hpyp := hadj p yp hyp
            have haya := hadj a ya hya
            have hbyb := hadj b yb hyb
            have unique_of (d : V) (hd : d ∈ N) (x : V)
                (hx : G.neighborFinset d ∩ missed = {x}) : G.neighborFinset x ∩ N = {d} := by
              have hxM := memY d x hx
              have hd_in : d ∈ G.neighborFinset x ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x d).mpr (hadj d x hx).symm, hd⟩
              have hle := hits_le x hxM
              have honeC : (G.neighborFinset x ∩ N).card = 1 := by
                have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
                omega
              obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp honeC
              have hd'eq : d' = d := by
                have : d ∈ ({d'} : Finset V) := by rw [← hd']; exact hd_in
                exact (Finset.mem_singleton.mp this).symm
              rw [hd', hd'eq]
            have hypU := unique_of p hp yp hyp
            have hyaU := unique_of a haN ya hya
            have hybU := unique_of b hb yb hyb
            have n_unique (x : V) (hx : x ∈ G.neighborFinset ds ∩ missed) :
                G.neighborFinset x ∩ N = {ds} := by
              have hxM := (Finset.mem_inter.mp hx).2
              have hds_in : ds ∈ G.neighborFinset x ∩ N :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x ds).mpr
                  ((G.mem_neighborFinset ds x).mp (Finset.mem_inter.mp hx).1).symm, hds⟩
              have hle := hits_le x hxM
              have honeC : (G.neighborFinset x ∩ N).card = 1 := by
                have hpos := Finset.card_pos.mpr ⟨ds, hds_in⟩
                omega
              obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp honeC
              have hd'eq : d' = ds := by
                have : ds ∈ ({d'} : Finset V) := by rw [← hd']; exact hds_in
                exact (Finset.mem_singleton.mp this).symm
              rw [hd', hd'eq]
            have hn1U := n_unique n1 hn1
            have hn2U := n_unique n2 hn2e.2
            have ne_pair (d1 d2 : V) (hd1 : d1 ∈ N) (hd2 : d2 ∈ N) (hne : d1 ≠ d2)
                (x1 x2 : V) (hx1 : G.neighborFinset x1 ∩ N = {d1})
                (hx2 : G.neighborFinset x2 ∩ N = {d2}) : x1 ≠ x2 := by
              intro h
              have : d1 = d2 := by
                have : d1 ∈ ({d2} : Finset V) := by
                  rw [← hx2, ← h, hx1]
                  exact Finset.mem_singleton_self d1
                exact Finset.mem_singleton.mp this
              exact hne this
            have h_n1yp : n1 ≠ yp := ne_pair ds p hds hp hp_ne.symm n1 yp hn1U hypU
            have h_n1ya : n1 ≠ ya := ne_pair ds a hds haN ha_ne_ds.symm n1 ya hn1U hyaU
            have h_n1yb : n1 ≠ yb := ne_pair ds b hds hb hb_ne_ds.symm n1 yb hn1U hybU
            have h_n2yp : n2 ≠ yp := ne_pair ds p hds hp hp_ne.symm n2 yp hn2U hypU
            have h_n2ya : n2 ≠ ya := ne_pair ds a hds haN ha_ne_ds.symm n2 ya hn2U hyaU
            have h_n2yb : n2 ≠ yb := ne_pair ds b hds hb hb_ne_ds.symm n2 yb hn2U hybU
            have h_ypya : yp ≠ ya := ne_pair p a hp haN ha_ne_p.symm yp ya hypU hyaU
            have h_ypyb : yp ≠ yb := ne_pair p b hp hb hb_ne_p.symm yp yb hypU hybU
            have h_yayb : ya ≠ yb := ne_pair a b haN hb hb_ne_a.symm ya yb hyaU hybU
            have neYN {x d : V} (hx : x ∈ missed) (hd : d ∈ N) : x ≠ d := by
              intro h
              exact (Finset.mem_sdiff.mp hx).2 (h ▸ hd)
            have hfive : ({n1, n2, yp, ya, yb} : Finset V).card = 5 := by
              have n1out : n1 ∉ ({n2, yp, ya, yb} : Finset V) := by
                intro h
                rcases Finset.mem_insert.mp h with h | h
                · exact hn12 h
                · rcases Finset.mem_insert.mp h with h | h
                  · exact h_n1yp h
                  · rcases Finset.mem_insert.mp h with h | h
                    · exact h_n1ya h
                    · exact h_n1yb (Finset.mem_singleton.mp h)
              have n2out : n2 ∉ ({yp, ya, yb} : Finset V) := by
                intro h
                rcases Finset.mem_insert.mp h with h | h
                · exact h_n2yp h
                · rcases Finset.mem_insert.mp h with h | h
                  · exact h_n2ya h
                  · exact h_n2yb (Finset.mem_singleton.mp h)
              have ypout : yp ∉ ({ya, yb} : Finset V) := by
                intro h
                rcases Finset.mem_insert.mp h with h | h
                · exact h_ypya h
                · exact h_ypyb (Finset.mem_singleton.mp h)
              have yaout : ya ∉ ({yb} : Finset V) := fun h => h_yayb (Finset.mem_singleton.mp h)
              rw [Finset.card_insert_of_notMem n1out, Finset.card_insert_of_notMem n2out,
                Finset.card_insert_of_notMem ypout, Finset.card_insert_of_notMem yaout,
                Finset.card_singleton]
            have hsub5 : ({n1, n2, yp, ya, yb} : Finset V) ⊆ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hn1M
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hn2M
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hypM
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hyaM
                    · rw [Finset.mem_singleton.mp ht]; exact hybM
            have hmiss5 : missed = ({n1, n2, yp, ya, yb} : Finset V) :=
              (Finset.eq_of_subset_of_card_le hsub5 (by rw [hfive, hM])).symm
            have rest2 (x : V) (hx : x ∈ missed) (honeN : (G.neighborFinset x ∩ N).card = 1) :
                2 ≤ (G.neighborFinset x ∩ missed).card := by
              have hnv : ¬ G.Adj v x := by
                intro h
                exact (Finset.mem_sdiff.mp hx).2 ((G.mem_neighborFinset v x).mpr h)
              have hsplit := neighbor_split_card hnv hmiss hx
              have honev : (G.neighborFinset x ∩ G.neighborFinset v).card = 1 := by
                rw [← hNeq, honeN]
              have hcd : (G.neighborFinset x).card = G.degree x := card_neighborFinset_eq_degree G x
              have hlow := hdeg.trans (G.minDegree_le_degree x)
              omega
            have rn1 := rest2 n1 hn1M (by rw [hn1U]; exact Finset.card_singleton ds)
            have rn2 := rest2 n2 hn2M (by rw [hn2U]; exact Finset.card_singleton ds)
            have ryp := rest2 yp hypM (by rw [hypU]; exact Finset.card_singleton p)
            have rya := rest2 ya hyaM (by rw [hyaU]; exact Finset.card_singleton a)
            have ryb := rest2 yb hybM (by rw [hybU]; exact Finset.card_singleton b)
            have classify (s : V) (hs : s ∈ missed) :
                s = n1 ∨ s = n2 ∨ s = yp ∨ s = ya ∨ s = yb := by
              have hs5 : s ∈ ({n1, n2, yp, ya, yb} : Finset V) := by rw [← hmiss5]; exact hs
              rcases Finset.mem_insert.mp hs5 with h | hs
              · exact Or.inl h
              · rcases Finset.mem_insert.mp hs with h | hs
                · exact Or.inr (Or.inl h)
                · rcases Finset.mem_insert.mp hs with h | hs
                  · exact Or.inr (Or.inr (Or.inl h))
                  · rcases Finset.mem_insert.mp hs with h | hs
                    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                    · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp hs))))
            have too_few (u w0 : V) (hge : 2 ≤ (G.neighborFinset u ∩ missed).card)
                (hsub : G.neighborFinset u ∩ missed ⊆ ({w0} : Finset V)) : False := by
              have hle := Finset.card_le_card hsub
              rw [Finset.card_singleton] at hle
              omega
            by_cases h1P : G.Adj n1 yp
            · exact give4 hn1ds.symm hds_p hpyp h1P.symm (neYN hn1M hp) (neYN hypM hds).symm
            · by_cases h2P : G.Adj n2 yp
              · exact give4 hn2ds.symm hds_p hpyp h2P.symm (neYN hn2M hp) (neYN hypM hds).symm
              · have hyp_both : G.Adj yp ya ∧ G.Adj yp yb := by
                  have hsub : G.neighborFinset yp ∩ missed ⊆ ({ya, yb} : Finset V) := by
                    intro s hs
                    have hsM := (Finset.mem_inter.mp hs).2
                    have hsadj := (G.mem_neighborFinset yp s).mp (Finset.mem_inter.mp hs).1
                    rcases classify s hsM with h | h | h | h | h
                    · exact (h1P (h ▸ hsadj).symm).elim
                    · exact (h2P (h ▸ hsadj).symm).elim
                    · exact (hsadj.ne h.symm).elim
                    · rw [h]; exact Finset.mem_insert_self ya _
                    · rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self yb))
                  have hpair : ({ya, yb} : Finset V).card = 2 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_singleton]
                    intro h
                    exact h_yayb (Finset.mem_singleton.mp h)
                  have heq : G.neighborFinset yp ∩ missed = ({ya, yb} : Finset V) :=
                    Finset.eq_of_subset_of_card_le hsub (by
                      have hle := Finset.card_le_card hsub
                      omega)
                  constructor
                  · have : ya ∈ G.neighborFinset yp ∩ missed := by
                      rw [heq]; exact Finset.mem_insert_self ya _
                    exact (G.mem_neighborFinset yp ya).mp (Finset.mem_inter.mp this).1
                  · have : yb ∈ G.neighborFinset yp ∩ missed := by
                      rw [heq]
                      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self yb))
                    exact (G.mem_neighborFinset yp yb).mp (Finset.mem_inter.mp this).1
                by_cases habY : G.Adj ya yb
                · exact give4 haya.symm hab hbyb habY.symm (neYN hyaM hb) (neYN hybM haN).symm
                · by_cases h1a : G.Adj n1 ya
                  · by_cases h2a : G.Adj n2 ya
                    · exact give4 hn1ds.symm hn2ds h2a h1a.symm hn12 (neYN hyaM hds).symm
                    · by_cases h1b : G.Adj n1 yb
                      · exact give4 h1a hyp_both.1.symm hyp_both.2 h1b.symm h_n1yp h_yayb
                      · have h12e : G.Adj n1 n2 := by
                          by_contra hno
                          have hsub : G.neighborFinset n1 ∩ missed ⊆ ({ya} : Finset V) := by
                            intro s hs
                            have hsM := (Finset.mem_inter.mp hs).2
                            have hsadj := (G.mem_neighborFinset n1 s).mp (Finset.mem_inter.mp hs).1
                            rcases classify s hsM with h | h | h | h | h
                            · exact (hsadj.ne h.symm).elim
                            · exact (hno (h ▸ hsadj)).elim
                            · exact (h1P (h ▸ hsadj)).elim
                            · rw [h]; exact Finset.mem_singleton_self ya
                            · exact (h1b (h ▸ hsadj)).elim
                          exact too_few n1 ya rn1 hsub
                        have h2b : G.Adj n2 yb := by
                          by_contra hno
                          have hsub : G.neighborFinset n2 ∩ missed ⊆ ({n1} : Finset V) := by
                            intro s hs
                            have hsM := (Finset.mem_inter.mp hs).2
                            have hsadj := (G.mem_neighborFinset n2 s).mp (Finset.mem_inter.mp hs).1
                            rcases classify s hsM with h | h | h | h | h
                            · rw [h]; exact Finset.mem_singleton_self n1
                            · exact (hsadj.ne h.symm).elim
                            · exact (h2P (h ▸ hsadj)).elim
                            · exact (h2a (h ▸ hsadj)).elim
                            · exact (hno (h ▸ hsadj)).elim
                          exact too_few n2 n1 rn2 hsub
                        exact give8 h1a haya.symm hab hbyb hyp_both.2.symm hpyp.symm hp_ds hn1ds
                          (neYN hn1M haN) (neYN hn1M hb) h_n1yb h_n1yp (neYN hn1M hp)
                          (neYN hyaM hb) h_yayb h_ypya.symm (neYN hyaM hp) (neYN hyaM hds)
                          (neYN hybM haN).symm (neYN hypM haN).symm ha_ne_p ha_ne_ds
                          (neYN hypM hb).symm hb_ne_p hb_ne_ds
                          (neYN hybM hp) (neYN hybM hds) (neYN hypM hds)
                  · by_cases h1b : G.Adj n1 yb
                    · by_cases h2b : G.Adj n2 yb
                      · exact give4 hn1ds.symm hn2ds h2b h1b.symm hn12 (neYN hybM hds).symm
                      · have h12e : G.Adj n1 n2 := by
                          by_contra hno
                          have hsub : G.neighborFinset n1 ∩ missed ⊆ ({yb} : Finset V) := by
                            intro s hs
                            have hsM := (Finset.mem_inter.mp hs).2
                            have hsadj := (G.mem_neighborFinset n1 s).mp (Finset.mem_inter.mp hs).1
                            rcases classify s hsM with h | h | h | h | h
                            · exact (hsadj.ne h.symm).elim
                            · exact (hno (h ▸ hsadj)).elim
                            · exact (h1P (h ▸ hsadj)).elim
                            · exact (h1a (h ▸ hsadj)).elim
                            · rw [h]; exact Finset.mem_singleton_self yb
                          exact too_few n1 yb rn1 hsub
                        have h2a : G.Adj n2 ya := by
                          by_contra hno
                          have hsub : G.neighborFinset n2 ∩ missed ⊆ ({n1} : Finset V) := by
                            intro s hs
                            have hsM := (Finset.mem_inter.mp hs).2
                            have hsadj := (G.mem_neighborFinset n2 s).mp (Finset.mem_inter.mp hs).1
                            rcases classify s hsM with h | h | h | h | h
                            · rw [h]; exact Finset.mem_singleton_self n1
                            · exact (hsadj.ne h.symm).elim
                            · exact (h2P (h ▸ hsadj)).elim
                            · exact (hno (h ▸ hsadj)).elim
                            · exact (h2b (h ▸ hsadj)).elim
                          exact too_few n2 n1 rn2 hsub
                        exact give8 h1b hbyb.symm hba haya hyp_both.1.symm hpyp.symm hp_ds hn1ds
                          (neYN hn1M hb) (neYN hn1M haN) h_n1ya h_n1yp (neYN hn1M hp)
                          (neYN hybM haN) h_yayb.symm h_ypyb.symm (neYN hybM hp) (neYN hybM hds)
                          (neYN hyaM hb).symm (neYN hypM hb).symm hb_ne_p hb_ne_ds
                          (neYN hypM haN).symm ha_ne_p ha_ne_ds
                          (neYN hyaM hp) (neYN hyaM hds) (neYN hypM hds)
                    · have hsub : G.neighborFinset n1 ∩ missed ⊆ ({n2} : Finset V) := by
                        intro s hs
                        have hsM := (Finset.mem_inter.mp hs).2
                        have hsadj := (G.mem_neighborFinset n1 s).mp (Finset.mem_inter.mp hs).1
                        rcases classify s hsM with h | h | h | h | h
                        · exact (hsadj.ne h.symm).elim
                        · rw [h]; exact Finset.mem_singleton_self n2
                        · exact (h1P (h ▸ hsadj)).elim
                        · exact (h1a (h ▸ hsadj)).elim
                        · exact (h1b (h ▸ hsadj)).elim
                      exact (too_few n1 n2 rn1 hsub).elim

lemma cycle_cubic_ten (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 10)
    (hcub : ∀ u : V, G.degree u = 3) (v : V) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hmiss : missed = (Finset.univ.erase v) \ G.neighborFinset v := rfl
  have hN : N.card = 3 := by rw [hNeq, card_neighborFinset_eq_degree, hcub v]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 10 - 1 - 3 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card (hcub v) hcard
    omega
  have give4 {a b c d0 : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d0)
      (hda : G.Adj d0 a) (hac : a ≠ c) (hbd : b ≠ d0) :
      ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda hac hbd
    exact of_cycle4 hcyc hlen
  have give8 {a b c d0 e f g0 h0 : V}
      (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d0) (hde : G.Adj d0 e)
      (hef : G.Adj e f) (hfg : G.Adj f g0) (hgh : G.Adj g0 h0) (hha : G.Adj h0 a)
      (hac : a ≠ c) (had : a ≠ d0) (hae : a ≠ e) (haf : a ≠ f) (hag : a ≠ g0)
      (hbd : b ≠ d0) (hbe : b ≠ e) (hbf : b ≠ f) (hbg : b ≠ g0) (hbh : b ≠ h0)
      (hce : c ≠ e) (hcf : c ≠ f) (hcg : c ≠ g0) (hch : c ≠ h0)
      (hdf : d0 ≠ f) (hdg : d0 ≠ g0) (hdh : d0 ≠ h0)
      (heg : e ≠ g0) (heh : e ≠ h0) (hfh : f ≠ h0) :
      ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde hef hfg hgh hha
        hac had hae haf hag hbd hbe hbf hbg hbh hce hcf hcg hch hdf hdg hdh heg heh hfh
    exact of_cycle8 hcyc hlen
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card ≤ 1 := by
      have hnot := hhit t ht
      omega
    by_cases htwoN : ∃ d ∈ N, 2 ≤ (G.neighborFinset d ∩ N).card
    · obtain ⟨d, hdN, h2⟩ := htwoN
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset d ∩ N).card)
      have hresta : 0 < ((G.neighborFinset d ∩ N).erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hresta
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp (Finset.mem_of_mem_erase hb)
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hae : G.Adj d a := (G.mem_neighborFinset d a).mp ha'.1
      have hbe : G.Adj d b := (G.mem_neighborFinset d b).mp hb'.1
      have hav : G.Adj v a := (G.mem_neighborFinset v a).mp ha'.2
      have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp hb'.2
      exact give4 hav hae.symm hbe hbv.symm hdv.ne hab
    · push Not at htwoN
      have hleN (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card ≤ 1 := by
        have hnot := htwoN d hd
        omega
      have deg_parts (d : V) (hd : d ∈ N) :
          G.degree d = 1 + (G.neighborFinset d ∩ N).card +
            (G.neighborFinset d ∩ missed).card := by
        have hvN : v ∉ N := by
          intro hvv
          exact ((G.mem_neighborFinset v v).mp hvv).ne rfl
        have hvM : v ∉ missed := by
          intro hvm
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvm).1).1 rfl
        have hdisj : Disjoint (G.neighborFinset d ∩ N) (G.neighborFinset d ∩ missed) := by
          rw [Finset.disjoint_left]
          intro t ht hm
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).2 (Finset.mem_inter.mp ht).2
        have hvU : v ∉ (G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed) := by
          intro h
          rcases Finset.mem_union.mp h with h | h
          · exact hvN (Finset.mem_inter.mp h).2
          · exact hvM (Finset.mem_inter.mp h).2
        have hunion : G.neighborFinset d =
            insert v ((G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed)) := by
          ext t
          constructor
          · intro ht
            by_cases htv : t = v
            · exact Finset.mem_insert.mpr (Or.inl htv)
            · by_cases htN : t ∈ N
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                  (Or.inl (Finset.mem_inter.mpr ⟨ht, htN⟩))))
              · have htm : t ∈ missed :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩, htN⟩
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                  (Or.inr (Finset.mem_inter.mpr ⟨ht, htm⟩))))
          · intro ht
            rcases Finset.mem_insert.mp ht with htv | ht
            · rw [htv]
              exact (G.mem_neighborFinset d v).mpr ((G.mem_neighborFinset v d).mp hd).symm
            · rcases Finset.mem_union.mp ht with ht | ht
              · exact (Finset.mem_inter.mp ht).1
              · exact (Finset.mem_inter.mp ht).1
        have hcardu := congrArg Finset.card hunion
        rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hdisj,
          card_neighborFinset_eq_degree] at hcardu
        omega
      have cardM_of (d : V) (hd : d ∈ N) :
          (G.neighborFinset d ∩ missed).card = 2 - (G.neighborFinset d ∩ N).card := by
        have hdegd := deg_parts d hd
        have h3 := hcub d
        omega
      let S : Finset V := N.filter fun d => (G.neighborFinset d ∩ N).card = 1
      have hSsub : S ⊆ N := Finset.filter_subset _ N
      have hne1 : S.card ≠ 1 := by
        intro h1
        obtain ⟨d, hdS⟩ := Finset.card_eq_one.mp h1
        have hdmem : d ∈ S := by rw [hdS]; exact Finset.mem_singleton_self d
        have hdN : d ∈ N := (Finset.mem_filter.mp hdmem).1
        have hcard1 : (G.neighborFinset d ∩ N).card = 1 := (Finset.mem_filter.mp hdmem).2
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ G.neighborFinset d ∩ N := by
          rw [hp]; exact Finset.mem_singleton_self p
        have hpd : G.Adj d p := (G.mem_neighborFinset d p).mp (Finset.mem_inter.mp hp_mem).1
        have hpN : p ∈ N := (Finset.mem_inter.mp hp_mem).2
        have hpne : p ≠ d := hpd.ne.symm
        have hd_in : d ∈ G.neighborFinset p ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p d).mpr hpd.symm, hdN⟩
        have hp1 : (G.neighborFinset p ∩ N).card = 1 := by
          have hpos := Finset.card_pos.mpr ⟨d, hd_in⟩
          have hle := hleN p hpN
          omega
        have hpS : p ∈ S := Finset.mem_filter.mpr ⟨hpN, hp1⟩
        have : p = d := by
          have : p ∈ ({d} : Finset V) := by rw [← hdS]; exact hpS
          exact Finset.mem_singleton.mp this
        exact hpne this
      have hne3 : S.card ≠ 3 := by
        intro h3
        have hSN : S = N := Finset.eq_of_subset_of_card_le hSsub (by rw [hN, h3])
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        have hcard1 : (G.neighborFinset d ∩ N).card = 1 := by
          have hdS : d ∈ S := by rw [hSN]; exact hd
          exact (Finset.mem_filter.mp hdS).2
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ G.neighborFinset d ∩ N := by
          rw [hp]; exact Finset.mem_singleton_self p
        have hpd : G.Adj d p := (G.mem_neighborFinset d p).mp (Finset.mem_inter.mp hp_mem).1
        have hpN : p ∈ N := (Finset.mem_inter.mp hp_mem).2
        have hpne : p ≠ d := hpd.ne.symm
        have hrest : ((N.erase d).erase p).card = 1 := by
          have hpe : p ∈ N.erase d := Finset.mem_erase.mpr ⟨hpne, hpN⟩
          rw [Finset.card_erase_of_mem hpe, Finset.card_erase_of_mem hd, hN]
        obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hrest
        have hqmem : q ∈ (N.erase d).erase p := by rw [hq]; exact Finset.mem_singleton_self q
        have hq1 := Finset.mem_erase.mp hqmem
        have hq2 := Finset.mem_erase.mp hq1.2
        have hqN : q ∈ N := hq2.2
        have hq1c : (G.neighborFinset q ∩ N).card = 1 := by
          have hqS : q ∈ S := by rw [hSN]; exact hqN
          exact (Finset.mem_filter.mp hqS).2
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hq1c
        have hr_mem : r ∈ G.neighborFinset q ∩ N := by
          rw [hr]; exact Finset.mem_singleton_self r
        have hrN : r ∈ N := (Finset.mem_inter.mp hr_mem).2
        have hrq : r ≠ q :=
          ((G.mem_neighborFinset q r).mp (Finset.mem_inter.mp hr_mem).1).ne.symm
        have hr_in : r ∈ N.erase q := Finset.mem_erase.mpr ⟨hrq, hrN⟩
        have honly : N.erase q = {d, p} := by
          have hsub : ({d, p} : Finset V) ⊆ N.erase q := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · exact Finset.mem_erase.mpr ⟨by rw [ht]; exact hq2.1.symm, by rw [ht]; exact hd⟩
            · have ht' : t = p := Finset.mem_singleton.mp ht
              exact Finset.mem_erase.mpr ⟨by rw [ht']; exact hq1.1.symm, by rw [ht']; exact hpN⟩
          have hcard : ({d, p} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            intro hs
            exact hpne (Finset.mem_singleton.mp hs).symm
          have herase : (N.erase q).card = 2 := by
            rw [Finset.card_erase_of_mem hqN, hN]
          exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, herase])).symm
        have hr_pair : r ∈ ({d, p} : Finset V) := by rw [← honly]; exact hr_in
        rcases Finset.mem_insert.mp hr_pair with hr | hr
        · have hqd : G.Adj q d := by
            have hmem := hr_mem
            rw [hr] at hmem
            exact (G.mem_neighborFinset q d).mp (Finset.mem_inter.mp hmem).1
          have hq_in : q ∈ G.neighborFinset d ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d q).mpr hqd.symm, hqN⟩
          have : q = p := by
            have : q ∈ ({p} : Finset V) := by rw [← hp]; exact hq_in
            exact Finset.mem_singleton.mp this
          exact hq1.1 this
        · have hrp : r = p := Finset.mem_singleton.mp hr
          have hqp : G.Adj q p := by
            have hmem := hr_mem
            rw [hrp] at hmem
            exact (G.mem_neighborFinset q p).mp (Finset.mem_inter.mp hmem).1
          have hd_in : d ∈ G.neighborFinset p ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p d).mpr hpd.symm, hd⟩
          have hp_card : (G.neighborFinset p ∩ N).card = 1 := by
            have hpS : p ∈ S := by rw [hSN]; exact hpN
            exact (Finset.mem_filter.mp hpS).2
          have hp_only : G.neighborFinset p ∩ N = {d} := by
            obtain ⟨d', hd'⟩ := Finset.card_eq_one.mp hp_card
            have : d ∈ ({d'} : Finset V) := by rw [← hd']; exact hd_in
            have hd'eq : d' = d := (Finset.mem_singleton.mp this).symm
            rw [hd', hd'eq]
          have hq_in : q ∈ ({d} : Finset V) := by
            rw [← hp_only]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hqp.symm, hqN⟩
          exact hq2.1 (Finset.mem_singleton.mp hq_in)
      have hScard : S.card = 0 ∨ S.card = 2 := by
        have hle : S.card ≤ 3 := by rw [← hN]; exact Finset.card_le_card hSsub
        omega
      rcases hScard with hS0 | hS2
      · have hempty : S = ∅ := Finset.card_eq_zero.mp hS0
        have cardN0 (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card = 0 := by
          have hle := hleN d hd
          have hnot : (G.neighborFinset d ∩ N).card ≠ 1 := by
            intro h
            exact Finset.notMem_empty d (by rw [← hempty]; exact Finset.mem_filter.mpr ⟨hd, h⟩)
          omega
        have cardM2 (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ missed).card = 2 := by
          have h := cardM_of d hd
          rw [cardN0 d hd] at h
          omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        have ha_erase : (N.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha, hN]
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (N.erase a).card)
        have hb1 := Finset.mem_erase.mp hb
        have hbN : b ∈ N := hb1.2
        have hba : b ≠ a := hb1.1
        have hb_erase : ((N.erase a).erase b).card = 1 := by
          rw [Finset.card_erase_of_mem hb, ha_erase]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hb_erase
        have hcmem : c ∈ (N.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
        have hc1 := Finset.mem_erase.mp hcmem
        have hc2 := Finset.mem_erase.mp hc1.2
        have hcN : c ∈ N := hc2.2
        have hca : c ≠ a := hc2.1
        have hcb : c ≠ b := hc1.1
        have pairDisj (d e : V) (hd : d ∈ N) (he : e ∈ N) (hne : d ≠ e) :
            Disjoint (G.neighborFinset d ∩ missed) (G.neighborFinset e ∩ missed) := by
          rw [Finset.disjoint_left]
          intro x hx hm
          have hxd : d ∈ G.neighborFinset x ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x d).mpr
              ((G.mem_neighborFinset d x).mp (Finset.mem_inter.mp hx).1).symm, hd⟩
          have hxe : e ∈ G.neighborFinset x ∩ N :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x e).mpr
              ((G.mem_neighborFinset e x).mp (Finset.mem_inter.mp hm).1).symm, he⟩
          have htwo : ({d, e} : Finset V) ⊆ G.neighborFinset x ∩ N := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact hxd
            · rw [Finset.mem_singleton.mp ht]; exact hxe
          have hcard2 : ({d, e} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem, Finset.card_singleton]
            intro hs
            exact hne (Finset.mem_singleton.mp hs)
          have hle := hits_le x (Finset.mem_inter.mp hx).2
          have hge : 2 ≤ (G.neighborFinset x ∩ N).card := by
            rw [← hcard2]
            exact Finset.card_le_card htwo
          omega
        let Pa := G.neighborFinset a ∩ missed
        let Pb := G.neighborFinset b ∩ missed
        let Pc := G.neighborFinset c ∩ missed
        have hPa : Pa.card = 2 := cardM2 a ha
        have hPb : Pb.card = 2 := cardM2 b hbN
        have hPc : Pc.card = 2 := cardM2 c hcN
        have hdisj_ab : Disjoint Pa Pb := pairDisj a b ha hbN hba.symm
        have hdisj_ac : Disjoint Pa Pc := pairDisj a c ha hcN hca.symm
        have hdisj_bc : Disjoint Pb Pc := pairDisj b c hbN hcN hcb.symm
        have hcover : Pa ∪ Pb ∪ Pc = missed := by
          have hsub : Pa ∪ Pb ∪ Pc ⊆ missed := by
            intro t ht
            rcases Finset.mem_union.mp ht with ht | ht
            · rcases Finset.mem_union.mp ht with ht | ht
              · exact (Finset.mem_inter.mp ht).2
              · exact (Finset.mem_inter.mp ht).2
            · exact (Finset.mem_inter.mp ht).2
          have habc : (Pa ∪ Pb).card = 4 := by
            rw [Finset.card_union_of_disjoint hdisj_ab, hPa, hPb]
          have hdisj3 : Disjoint (Pa ∪ Pb) Pc := by
            rw [Finset.disjoint_left]
            intro t ht hpc
            rcases Finset.mem_union.mp ht with ht | ht
            · exact Finset.disjoint_left.mp hdisj_ac ht hpc
            · exact Finset.disjoint_left.mp hdisj_bc ht hpc
          have hcard : (Pa ∪ Pb ∪ Pc).card = 6 := by
            rw [Finset.card_union_of_disjoint hdisj3, habc, hPc]
          exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hM])
        have hits1 (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card = 1 := by
          have hle := hits_le t ht
          have hpos : 0 < (G.neighborFinset t ∩ N).card := by
            have htU : t ∈ Pa ∪ Pb ∪ Pc := by rw [hcover]; exact ht
            rcases Finset.mem_union.mp htU with ht | ht
            · rcases Finset.mem_union.mp ht with ht | ht
              · exact Finset.card_pos.mpr ⟨a, Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset t a).mpr
                    ((G.mem_neighborFinset a t).mp (Finset.mem_inter.mp ht).1).symm, ha⟩⟩
              · exact Finset.card_pos.mpr ⟨b, Finset.mem_inter.mpr
                  ⟨(G.mem_neighborFinset t b).mpr
                    ((G.mem_neighborFinset b t).mp (Finset.mem_inter.mp ht).1).symm, hbN⟩⟩
            · exact Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr
                ⟨(G.mem_neighborFinset t c).mpr
                  ((G.mem_neighborFinset c t).mp (Finset.mem_inter.mp ht).1).symm, hcN⟩⟩
          omega
        have rest2 (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ missed).card = 2 := by
          have hnv : ¬ G.Adj v t := by
            intro h
            exact (Finset.mem_sdiff.mp ht).2 ((G.mem_neighborFinset v t).mpr h)
          have hsplit := neighbor_split_card hnv hmiss ht
          have hone : (G.neighborFinset t ∩ G.neighborFinset v).card = 1 := by
            rw [← hNeq, hits1 t ht]
          have hcd : (G.neighborFinset t).card = 3 := by
            rw [card_neighborFinset_eq_degree, hcub t]
          omega
        have neYM {x d : V} (hx : x ∈ missed) (hd : d ∈ N) : x ≠ d := by
          intro h
          exact (Finset.mem_sdiff.mp hx).2 (h ▸ hd)
        have neYV (x : V) (hx : x ∈ missed) : x ≠ v := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
        have neNV (d : V) (hd : d ∈ N) : d ≠ v := ((G.mem_neighborFinset v d).mp hd).ne.symm
        by_cases htri : ∃ x ∈ missed, ∃ p ∈ G.neighborFinset x ∩ missed,
            ∃ q ∈ G.neighborFinset x ∩ missed, p ≠ q ∧ G.Adj p q
        · obtain ⟨x, hx, p, hp, q, hq, hpq, hpq_adj⟩ := htri
          have hx2 := rest2 x hx
          have hset : G.neighborFinset x ∩ missed = ({p, q} : Finset V) := by
            have hsub : ({p, q} : Finset V) ⊆ G.neighborFinset x ∩ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hp
              · rw [Finset.mem_singleton.mp ht]; exact hq
            have hcard : ({p, q} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem, Finset.card_singleton]
              intro hs
              exact hpq (Finset.mem_singleton.mp hs)
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hx2])).symm
          have parentSet (t : V) (ht : t ∈ missed) :
              ∃ d, G.neighborFinset t ∩ N = {d} := Finset.card_eq_one.mp (hits1 t ht)
          let px : V := Classical.choose (parentSet x hx)
          let pp : V := Classical.choose (parentSet p (Finset.mem_inter.mp hp).2)
          let pq : V := Classical.choose (parentSet q (Finset.mem_inter.mp hq).2)
          have hpx : G.neighborFinset x ∩ N = {px} := Classical.choose_spec (parentSet x hx)
          have hpp : G.neighborFinset p ∩ N = {pp} :=
            Classical.choose_spec (parentSet p (Finset.mem_inter.mp hp).2)
          have hpqN : G.neighborFinset q ∩ N = {pq} :=
            Classical.choose_spec (parentSet q (Finset.mem_inter.mp hq).2)
          have hpxN : px ∈ N := by
            have : px ∈ G.neighborFinset x ∩ N := by rw [hpx]; exact Finset.mem_singleton_self px
            exact (Finset.mem_inter.mp this).2
          have hppN : pp ∈ N := by
            have : pp ∈ G.neighborFinset p ∩ N := by rw [hpp]; exact Finset.mem_singleton_self pp
            exact (Finset.mem_inter.mp this).2
          have hpqNN : pq ∈ N := by
            have : pq ∈ G.neighborFinset q ∩ N := by rw [hpqN]; exact Finset.mem_singleton_self pq
            exact (Finset.mem_inter.mp this).2
          have hapx : G.Adj px x := by
            have hmem : px ∈ G.neighborFinset x ∩ N := by
              rw [hpx]; exact Finset.mem_singleton_self px
            exact ((G.mem_neighborFinset x px).mp (Finset.mem_inter.mp hmem).1).symm
          have hp_mem : p ∈ missed := (Finset.mem_inter.mp hp).2
          have hq_mem : q ∈ missed := (Finset.mem_inter.mp hq).2
          have hxp_ne : x ≠ p := ((G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hp).1).ne
          have hxq_ne : x ≠ q := ((G.mem_neighborFinset x q).mp (Finset.mem_inter.mp hq).1).ne
          have happ : G.Adj pp p := by
            have hmem : pp ∈ G.neighborFinset p ∩ N := by rw [hpp]; exact Finset.mem_singleton_self pp
            exact ((G.mem_neighborFinset p pp).mp (Finset.mem_inter.mp hmem).1).symm
          have hapq : G.Adj pq q := by
            have hmem : pq ∈ G.neighborFinset q ∩ N := by rw [hpqN]; exact Finset.mem_singleton_self pq
            exact ((G.mem_neighborFinset q pq).mp (Finset.mem_inter.mp hmem).1).symm
          have hxp_adj : G.Adj x p := (G.mem_neighborFinset x p).mp (Finset.mem_inter.mp hp).1
          have hxq_adj : G.Adj x q := (G.mem_neighborFinset x q).mp (Finset.mem_inter.mp hq).1
          by_cases h_xp : px = pp
          · have hpxp : G.Adj p px := by
              have hadj : G.Adj p pp := happ.symm
              rwa [← h_xp] at hadj
            exact give4 hapx hxq_adj hpq_adj.symm hpxp (neYM hq_mem hpxN).symm hxp_ne
          · by_cases h_xq : px = pq
            · have hqpx : G.Adj q px := by
                have hadj : G.Adj q pq := hapq.symm
                rwa [← h_xq] at hadj
              exact give4 hapx hxp_adj hpq_adj hqpx (neYM hp_mem hpxN).symm hxq_ne
            · by_cases h_pq : pp = pq
              · have hqpp : G.Adj q pp := by
                  have hadj : G.Adj q pq := hapq.symm
                  rwa [← h_pq] at hadj
                exact give4 happ hxp_adj.symm hxq_adj hqpp (neYM hx hppN).symm hpq
              · have hp_set : G.neighborFinset p ∩ missed = ({x, q} : Finset V) := by
                  have hx_in : x ∈ G.neighborFinset p ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p x).mpr hxp_adj.symm, hx⟩
                  have hq_in : q ∈ G.neighborFinset p ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p q).mpr hpq_adj, hq_mem⟩
                  have hsub : ({x, q} : Finset V) ⊆ G.neighborFinset p ∩ missed := by
                    intro t ht
                    rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hx_in
                    · rw [Finset.mem_singleton.mp ht]; exact hq_in
                  have hx_not : x ∉ ({q} : Finset V) := fun hs => hxq_ne (Finset.mem_singleton.mp hs)
                  have hcard2 : ({x, q} : Finset V).card = 2 := by
                    rw [Finset.card_insert_of_notMem hx_not, Finset.card_singleton]
                  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, rest2 p hp_mem])).symm
                have hq_set : G.neighborFinset q ∩ missed = ({x, p} : Finset V) := by
                  have hx_in : x ∈ G.neighborFinset q ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q x).mpr hxq_adj.symm, hx⟩
                  have hp_in : p ∈ G.neighborFinset q ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q p).mpr hpq_adj.symm, hp_mem⟩
                  have hsub : ({x, p} : Finset V) ⊆ G.neighborFinset q ∩ missed := by
                    intro t ht
                    rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hx_in
                    · rw [Finset.mem_singleton.mp ht]; exact hp_in
                  have hx_not : x ∉ ({p} : Finset V) := fun hs => hxp_ne (Finset.mem_singleton.mp hs)
                  have hcard2 : ({x, p} : Finset V).card = 2 := by
                    rw [Finset.card_insert_of_notMem hx_not, Finset.card_singleton]
                  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, rest2 q hq_mem])).symm
                let T1 : Finset V := ({x, p, q} : Finset V)
                have hx_notT : x ∉ ({p, q} : Finset V) := by
                  intro hs
                  rcases Finset.mem_insert.mp hs with hs | hs
                  · exact hxp_ne hs
                  · exact hxq_ne (Finset.mem_singleton.mp hs)
                have hp_notT : p ∉ ({q} : Finset V) := fun hs => hpq (Finset.mem_singleton.mp hs)
                have hT1card : T1.card = 3 := by
                  rw [Finset.card_insert_of_notMem hx_notT, Finset.card_insert_of_notMem hp_notT,
                    Finset.card_singleton]
                have hT1sub : T1 ⊆ missed := by
                  intro t ht
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hp_mem
                    · rw [Finset.mem_singleton.mp ht]; exact hq_mem
                have hT2card : (missed \ T1).card = 3 := by
                  rw [Finset.card_sdiff_of_subset hT1sub, hM, hT1card]
                have inT1 {t u : V} (ht : t ∈ T1) (huM : u ∈ missed) (hadj : G.Adj t u) : u ∈ T1 := by
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht] at hadj
                    have hu_in : u ∈ ({p, q} : Finset V) := by
                      rw [← hset]
                      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x u).mpr hadj, huM⟩
                    rcases Finset.mem_insert.mp hu_in with hu | hu
                    · rw [hu]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self p ({q} : Finset V))
                    · rw [Finset.mem_singleton.mp hu]
                      exact Finset.mem_insert_of_mem
                        (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht] at hadj
                      have hu_in : u ∈ ({x, q} : Finset V) := by
                        rw [← hp_set]
                        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p u).mpr hadj, huM⟩
                      rcases Finset.mem_insert.mp hu_in with hu | hu
                      · rw [hu]; exact Finset.mem_insert_self x ({p, q} : Finset V)
                      · rw [Finset.mem_singleton.mp hu]
                        exact Finset.mem_insert_of_mem
                          (Finset.mem_insert_of_mem (Finset.mem_singleton_self q))
                    · have htq : t = q := Finset.mem_singleton.mp ht
                      rw [htq] at hadj
                      have hu_in : u ∈ ({x, p} : Finset V) := by
                        rw [← hq_set]
                        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q u).mpr hadj, huM⟩
                      rcases Finset.mem_insert.mp hu_in with hu | hu
                      · rw [hu]; exact Finset.mem_insert_self x ({p, q} : Finset V)
                      · rw [Finset.mem_singleton.mp hu]
                        exact Finset.mem_insert_of_mem (Finset.mem_insert_self p ({q} : Finset V))
                have T2tri {u w : V} (hu : u ∈ missed \ T1) (hw : w ∈ missed \ T1) (hne : u ≠ w) :
                    G.Adj u w := by
                  have huM : u ∈ missed := (Finset.mem_sdiff.mp hu).1
                  have hsub : G.neighborFinset u ∩ missed ⊆ (missed \ T1).erase u := by
                    intro t ht
                    have htM := (Finset.mem_inter.mp ht).2
                    have htadj := (G.mem_neighborFinset u t).mp (Finset.mem_inter.mp ht).1
                    have ht_not : t ∉ T1 := by
                      intro htT
                      exact (Finset.mem_sdiff.mp hu).2 (inT1 htT huM htadj.symm)
                    exact Finset.mem_erase.mpr ⟨htadj.ne.symm, Finset.mem_sdiff.mpr ⟨htM, ht_not⟩⟩
                  have herase : ((missed \ T1).erase u).card = 2 := by
                    rw [Finset.card_erase_of_mem hu, hT2card]
                  have heq : G.neighborFinset u ∩ missed = (missed \ T1).erase u :=
                    Finset.eq_of_subset_of_card_le hsub (by rw [rest2 u huM, herase])
                  have hw_in : w ∈ (missed \ T1).erase u := Finset.mem_erase.mpr ⟨hne.symm, hw⟩
                  exact (G.mem_neighborFinset u w).mp (Finset.mem_inter.mp (by rw [heq]; exact hw_in)).1
                have other {d y : V} (hd : d ∈ N) (hy : y ∈ missed) (hady : G.Adj d y) :
                    ∃ z, z ≠ y ∧ z ∈ missed ∧ G.Adj d z := by
                  have hy_in : y ∈ G.neighborFinset d ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d y).mpr hady, hy⟩
                  have hrest : 0 < ((G.neighborFinset d ∩ missed).erase y).card := by
                    rw [Finset.card_erase_of_mem hy_in, cardM2 d hd]
                    omega
                  obtain ⟨z, hz⟩ := Finset.card_pos.mp hrest
                  have hz1 := Finset.mem_erase.mp hz
                  exact ⟨z, hz1.1, (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).2,
                    (G.mem_neighborFinset d z).mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz)).1⟩
                obtain ⟨x2, hx2ne, hx2M, hx2adj⟩ := other hpxN hx hapx
                obtain ⟨p2, hp2ne, hp2M, hp2adj⟩ := other hppN hp_mem happ
                obtain ⟨q2, hq2ne, hq2M, hq2adj⟩ := other hpqNN hq_mem hapq
                have notIn (d e y : V) (hd : d ∈ N) (hy : y ∈ missed)
                    (hparent : G.neighborFinset y ∩ N = {e}) (hne : d ≠ e) :
                    y ∉ G.neighborFinset d ∩ missed := by
                  intro hyin
                  have hd_in : d ∈ G.neighborFinset y ∩ N :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y d).mpr
                      ((G.mem_neighborFinset d y).mp (Finset.mem_inter.mp hyin).1).symm, hd⟩
                  have : d = e := by
                    have : d ∈ ({e} : Finset V) := by rw [← hparent]; exact hd_in
                    exact Finset.mem_singleton.mp this
                  exact hne this
                have hx2_not_p : x2 ≠ p := by
                  intro h
                  have hp_in : p ∈ G.neighborFinset px ∩ missed := by
                    have hx2in : x2 ∈ G.neighborFinset px ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset px x2).mpr hx2adj, hx2M⟩
                    rwa [h] at hx2in
                  exact notIn px pp p hpxN hp_mem hpp h_xp hp_in
                have hx2_not_q : x2 ≠ q := by
                  intro h
                  have hq_in : q ∈ G.neighborFinset px ∩ missed := by
                    have hx2in : x2 ∈ G.neighborFinset px ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset px x2).mpr hx2adj, hx2M⟩
                    rwa [h] at hx2in
                  exact notIn px pq q hpxN hq_mem hpqN h_xq hq_in
                have hp2_not_x : p2 ≠ x := by
                  intro h
                  have hx_in : x ∈ G.neighborFinset pp ∩ missed := by
                    have hp2in : p2 ∈ G.neighborFinset pp ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset pp p2).mpr hp2adj, hp2M⟩
                    rwa [h] at hp2in
                  exact notIn pp px x hppN hx hpx (Ne.symm h_xp) hx_in
                have hp2_not_q : p2 ≠ q := by
                  intro h
                  have hq_in : q ∈ G.neighborFinset pp ∩ missed := by
                    have hp2in : p2 ∈ G.neighborFinset pp ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset pp p2).mpr hp2adj, hp2M⟩
                    rwa [h] at hp2in
                  exact notIn pp pq q hppN hq_mem hpqN h_pq hq_in
                have hq2_not_x : q2 ≠ x := by
                  intro h
                  have hx_in : x ∈ G.neighborFinset pq ∩ missed := by
                    have hq2in : q2 ∈ G.neighborFinset pq ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset pq q2).mpr hq2adj, hq2M⟩
                    rwa [h] at hq2in
                  exact notIn pq px x hpqNN hx hpx (Ne.symm h_xq) hx_in
                have hq2_not_p : q2 ≠ p := by
                  intro h
                  have hp_in : p ∈ G.neighborFinset pq ∩ missed := by
                    have hq2in : q2 ∈ G.neighborFinset pq ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset pq q2).mpr hq2adj, hq2M⟩
                    rwa [h] at hq2in
                  exact notIn pq pp p hpqNN hp_mem hpp (Ne.symm h_pq) hp_in
                have memT2 (z : V) (hzM : z ∈ missed) (hzx : z ≠ x) (hzp : z ≠ p) (hzq : z ≠ q) :
                    z ∈ missed \ T1 := by
                  refine Finset.mem_sdiff.mpr ⟨hzM, ?_⟩
                  intro hz
                  rcases Finset.mem_insert.mp hz with hz | hz
                  · exact hzx hz
                  · rcases Finset.mem_insert.mp hz with hz | hz
                    · exact hzp hz
                    · exact hzq (Finset.mem_singleton.mp hz)
                have hx2T := memT2 x2 hx2M hx2ne hx2_not_p hx2_not_q
                have hp2T := memT2 p2 hp2M hp2_not_x hp2ne hp2_not_q
                have hq2T := memT2 q2 hq2M hq2_not_x hq2_not_p hq2ne
                have twoParents {t d e : V} (ht : t ∈ missed) (hd : d ∈ N) (he : e ∈ N)
                    (hdt : G.Adj d t) (het : G.Adj e t) (hne : d ≠ e) : False := by
                  have hsub : ({d, e} : Finset V) ⊆ G.neighborFinset t ∩ N := by
                    intro s hs
                    rcases Finset.mem_insert.mp hs with hs | hs
                    · rw [hs]
                      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t d).mpr hdt.symm, hd⟩
                    · rw [Finset.mem_singleton.mp hs]
                      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t e).mpr het.symm, he⟩
                  have hnot : d ∉ ({e} : Finset V) := fun hs => hne (Finset.mem_singleton.mp hs)
                  have hcard2 : ({d, e} : Finset V).card = 2 := by
                    rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                  have hge : 2 ≤ (G.neighborFinset t ∩ N).card := by
                    rw [← hcard2]
                    exact Finset.card_le_card hsub
                  have hle := hits_le t ht
                  omega
                have hx2p2 : x2 ≠ p2 := by
                  intro h
                  exact twoParents hx2M hpxN hppN hx2adj
                    (by have hadj := hp2adj; rw [← h] at hadj; exact hadj) h_xp
                have hx2q2 : x2 ≠ q2 := by
                  intro h
                  exact twoParents hx2M hpxN hpqNN hx2adj
                    (by have hadj := hq2adj; rw [← h] at hadj; exact hadj) h_xq
                have hp2q2 : p2 ≠ q2 := by
                  intro h
                  exact twoParents hp2M hppN hpqNN hp2adj
                    (by have hadj := hq2adj; rw [← h] at hadj; exact hadj) h_pq
                have hp2q2_adj : G.Adj p2 q2 := T2tri hp2T hq2T hp2q2
                have hvpx : G.Adj v px := (G.mem_neighborFinset v px).mp hpxN
                have hpqv : G.Adj pq v := ((G.mem_neighborFinset v pq).mp hpqNN).symm
                exact give8 hvpx hapx hxp_adj happ.symm hp2adj hp2q2_adj hq2adj.symm hpqv
                  (neYV x hx).symm (neYV p hp_mem).symm (neNV pp hppN).symm (neYV p2 hp2M).symm
                  (neYV q2 hq2M).symm
                  (neYM hp_mem hpxN).symm h_xp (neYM hp2M hpxN).symm (neYM hq2M hpxN).symm h_xq
                  (neYM hx hppN) hp2_not_x.symm hq2_not_x.symm (neYM hx hpqNN)
                  hp2ne.symm hq2_not_p.symm (neYM hp_mem hpqNN)
                  (neYM hq2M hppN).symm h_pq
                  (neYM hp2M hpqNN)
        · obtain ⟨x0, hx0⟩ := Finset.card_pos.mp (by rw [hM]; omega : 0 < missed.card)
          have other {y prev : V} (hy : y ∈ missed) (hprev : G.Adj y prev) (hprevM : prev ∈ missed) :
              ∃ z, z ≠ y ∧ z ≠ prev ∧ z ∈ missed ∧ G.Adj y z ∧
                G.neighborFinset y ∩ missed = {prev, z} := by
            have hprev_in : prev ∈ G.neighborFinset y ∩ missed :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset y prev).mpr hprev, hprevM⟩
            have hrest : 0 < ((G.neighborFinset y ∩ missed).erase prev).card := by
              rw [Finset.card_erase_of_mem hprev_in, rest2 y hy]
              omega
            obtain ⟨z, hz⟩ := Finset.card_pos.mp hrest
            have hz1 := Finset.mem_erase.mp hz
            have hzmem := Finset.mem_of_mem_erase hz
            have hzM : z ∈ missed := (Finset.mem_inter.mp hzmem).2
            have hzadj : G.Adj y z := (G.mem_neighborFinset y z).mp (Finset.mem_inter.mp hzmem).1
            have hzy : z ≠ y := hzadj.ne.symm
            have hzp : z ≠ prev := hz1.1
            refine ⟨z, hzy, hzp, hzM, hzadj, ?_⟩
            have hsub : ({prev, z} : Finset V) ⊆ G.neighborFinset y ∩ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hprev_in
              · rw [Finset.mem_singleton.mp ht]; exact hzmem
            have hnot : prev ∉ ({z} : Finset V) := fun hs => hzp (Finset.mem_singleton.mp hs).symm
            have hcard2 : ({prev, z} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, rest2 y hy])).symm
          have hx0rest := rest2 x0 hx0
          obtain ⟨x1, hx1mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset x0 ∩ missed).card)
          have hx1M : x1 ∈ missed := (Finset.mem_inter.mp hx1mem).2
          have hx01 : G.Adj x0 x1 := (G.mem_neighborFinset x0 x1).mp (Finset.mem_inter.mp hx1mem).1
          have hrest5 : 0 < ((G.neighborFinset x0 ∩ missed).erase x1).card := by
            rw [Finset.card_erase_of_mem hx1mem, hx0rest]
            omega
          obtain ⟨x5, hx5e⟩ := Finset.card_pos.mp hrest5
          have hx5mem := Finset.mem_of_mem_erase hx5e
          have hx5M : x5 ∈ missed := (Finset.mem_inter.mp hx5mem).2
          have hx05 : G.Adj x0 x5 := (G.mem_neighborFinset x0 x5).mp (Finset.mem_inter.mp hx5mem).1
          have hx15ne : x1 ≠ x5 := (Finset.mem_erase.mp hx5e).1.symm
          have hset0 : G.neighborFinset x0 ∩ missed = {x1, x5} := by
            have hsub : ({x1, x5} : Finset V) ⊆ G.neighborFinset x0 ∩ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hx1mem
              · rw [Finset.mem_singleton.mp ht]; exact hx5mem
            have hnot : x1 ∉ ({x5} : Finset V) := fun hs => hx15ne (Finset.mem_singleton.mp hs)
            have hcard2 : ({x1, x5} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
            exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, hx0rest])).symm
          have hnotri {y p q : V} (hy : y ∈ missed) (hp : p ∈ G.neighborFinset y ∩ missed)
              (hq : q ∈ G.neighborFinset y ∩ missed) (hpq : p ≠ q) : ¬ G.Adj p q := by
            intro hadj
            exact htri ⟨y, hy, p, hp, q, hq, hpq, hadj⟩
          obtain ⟨x2, hx2y, hx2p, hx2M, hx21, hx2set⟩ := other hx1M hx01.symm hx0
          have hx20 : ¬ G.Adj x0 x2 := by
            have hx0in : x0 ∈ G.neighborFinset x1 ∩ missed :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x1 x0).mpr hx01.symm, hx0⟩
            have hx2in : x2 ∈ G.neighborFinset x1 ∩ missed := by
              rw [hx2set]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x2))
            exact hnotri hx1M hx0in hx2in hx2p.symm
          have hx25 : x2 ≠ x5 := by
            intro h
            exact hx20 (by rw [h]; exact hx05)
          obtain ⟨x3, hx3y, hx3p, hx3M, hx32, hx3set⟩ := other hx2M hx21.symm hx1M
          have hx30 : x3 ≠ x0 := by
            intro h
            have hadj : G.Adj x2 x0 := by
              have a := hx32
              rw [h] at a
              exact a
            exact hx20 hadj.symm
          have hx35 : x3 ≠ x5 := by
            intro h
            have hx52 : G.Adj x5 x2 := by
              have a := hx32
              rw [h] at a
              exact a.symm
            have hx02ne : x0 ≠ x2 := hx2p.symm
            have hx5set : G.neighborFinset x5 ∩ missed = ({x0, x2} : Finset V) := by
              have hx0in : x0 ∈ G.neighborFinset x5 ∩ missed :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x5 x0).mpr hx05.symm, hx0⟩
              have hx2in : x2 ∈ G.neighborFinset x5 ∩ missed :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x5 x2).mpr hx52, hx2M⟩
              have hsub : ({x0, x2} : Finset V) ⊆ G.neighborFinset x5 ∩ missed := by
                intro t ht
                rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hx0in
                · rw [Finset.mem_singleton.mp ht]; exact hx2in
              have hnot : x0 ∉ ({x2} : Finset V) := fun hs => hx02ne (Finset.mem_singleton.mp hs)
              have hcard2 : ({x0, x2} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, rest2 x5 hx5M])).symm
            let S35 : Finset V := ({x0, x1, x2, x5} : Finset V)
            have h0 : x0 ∉ ({x1, x2, x5} : Finset V) := by
              intro hs
              rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx01.ne hs
              · rcases Finset.mem_insert.mp hs with hs | hs
                · exact hx2p hs.symm
                · exact hx05.ne (Finset.mem_singleton.mp hs)
            have h1 : x1 ∉ ({x2, x5} : Finset V) := by
              intro hs
              rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx2y hs.symm
              · exact hx15ne (Finset.mem_singleton.mp hs)
            have h2 : x2 ∉ ({x5} : Finset V) := fun hs => hx25 (Finset.mem_singleton.mp hs)
            have hScard : S35.card = 4 := by
              rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
                Finset.card_insert_of_notMem h2, Finset.card_singleton]
            have hSsub : S35 ⊆ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hx0
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hx1M
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx2M
                  · rw [Finset.mem_singleton.mp ht]; exact hx5M
            have x1S : x1 ∈ S35 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_self x1 ({x2, x5} : Finset V))
            have x2S : x2 ∈ S35 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_self x2 ({x5} : Finset V)))
            have x5S : x5 ∈ S35 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self x5)))
            have x0S : x0 ∈ S35 := Finset.mem_insert_self x0 ({x1, x2, x5} : Finset V)
            have saturated {t z : V} (ht : t ∈ S35) (hz : z ∈ G.neighborFinset t ∩ missed) : z ∈ S35 := by
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht, hset0] at hz
                rcases Finset.mem_insert.mp hz with hz | hz
                · rw [hz]; exact x1S
                · rw [Finset.mem_singleton.mp hz]; exact x5S
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht, hx2set] at hz
                  rcases Finset.mem_insert.mp hz with hz | hz
                  · rw [hz]; exact x0S
                  · rw [Finset.mem_singleton.mp hz]; exact x2S
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · have ht2 : t = x2 := ht
                    have hz' : z ∈ ({x1, x5} : Finset V) := by
                      rw [ht2] at hz
                      have hset : G.neighborFinset x2 ∩ missed = ({x1, x5} : Finset V) := by
                        rw [hx3set, h]
                      rw [hset] at hz
                      exact hz
                    rcases Finset.mem_insert.mp hz' with hz | hz
                    · rw [hz]; exact x1S
                    · rw [Finset.mem_singleton.mp hz]; exact x5S
                  · have ht5 : t = x5 := Finset.mem_singleton.mp ht
                    rw [ht5, hx5set] at hz
                    rcases Finset.mem_insert.mp hz with hz | hz
                    · rw [hz]; exact x0S
                    · rw [Finset.mem_singleton.mp hz]; exact x2S
            have hdiff : (missed \ S35).card = 2 := by
              rw [Finset.card_sdiff_of_subset hSsub, hM, hScard]
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [hdiff]; omega : 0 < (missed \ S35).card)
            have hzM : z ∈ missed := (Finset.mem_sdiff.mp hz).1
            have hsubz : G.neighborFinset z ∩ missed ⊆ (missed \ S35).erase z := by
              intro t ht
              have htM := (Finset.mem_inter.mp ht).2
              have htadj := (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1
              have ht_not : t ∉ S35 := by
                intro htS
                have hz_in : z ∈ G.neighborFinset t ∩ missed :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t z).mpr htadj.symm, hzM⟩
                exact (Finset.mem_sdiff.mp hz).2 (saturated htS hz_in)
              exact Finset.mem_erase.mpr ⟨htadj.ne.symm, Finset.mem_sdiff.mpr ⟨htM, ht_not⟩⟩
            have herase : ((missed \ S35).erase z).card = 1 := by
              rw [Finset.card_erase_of_mem hz, hdiff]
            have hle : (G.neighborFinset z ∩ missed).card ≤ ((missed \ S35).erase z).card :=
              Finset.card_le_card hsubz
            rw [rest2 z hzM, herase] at hle
            omega
          obtain ⟨x4, hx4y, hx4p, hx4M, hx43, hx4set⟩ := other hx3M hx32.symm hx2M
          have hx40 : x4 ≠ x0 := by
            intro h
            have hadj : G.Adj x3 x0 := by
              have a := hx43
              rw [h] at a
              exact a
            have hx3in : x3 ∈ G.neighborFinset x0 ∩ missed :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x0 x3).mpr hadj.symm, hx3M⟩
            rw [hset0] at hx3in
            rcases Finset.mem_insert.mp hx3in with hx3in | hx3in
            · exact hx3p hx3in
            · exact hx35 (Finset.mem_singleton.mp hx3in)
          have hx41 : x4 ≠ x1 := by
            intro h
            have hx13 : G.Adj x1 x3 := by
              have a := hx43
              rw [h] at a
              exact a.symm
            have hx1in : x1 ∈ G.neighborFinset x2 ∩ missed := by
              rw [hx3set]
              exact Finset.mem_insert_self x1 ({x3} : Finset V)
            have hx3in : x3 ∈ G.neighborFinset x2 ∩ missed := by
              rw [hx3set]
              exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self x3))
            exact hnotri hx2M hx1in hx3in hx3p.symm hx13
          have hx45 : x4 ≠ x5 := by
            intro h
            have hx53 : G.Adj x5 x3 := by
              have a := hx43
              rw [h] at a
              exact a.symm
            have hx03ne : x0 ≠ x3 := fun h => hx30 h.symm
            have hx5set : G.neighborFinset x5 ∩ missed = ({x0, x3} : Finset V) := by
              have hx0in : x0 ∈ G.neighborFinset x5 ∩ missed :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x5 x0).mpr hx05.symm, hx0⟩
              have hx3in : x3 ∈ G.neighborFinset x5 ∩ missed :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x5 x3).mpr hx53, hx3M⟩
              have hsub : ({x0, x3} : Finset V) ⊆ G.neighborFinset x5 ∩ missed := by
                intro t ht
                rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hx0in
                · rw [Finset.mem_singleton.mp ht]; exact hx3in
              have hnot : x0 ∉ ({x3} : Finset V) := fun hs => hx03ne (Finset.mem_singleton.mp hs)
              have hcard2 : ({x0, x3} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, rest2 x5 hx5M])).symm
            let S45 : Finset V := ({x0, x1, x2, x3, x5} : Finset V)
            have n0 : x0 ∉ ({x1, x2, x3, x5} : Finset V) := by
              intro hs
              rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx01.ne hs
              · rcases Finset.mem_insert.mp hs with hs | hs
                · exact hx2p hs.symm
                · rcases Finset.mem_insert.mp hs with hs | hs
                  · exact hx30 hs.symm
                  · exact hx05.ne (Finset.mem_singleton.mp hs)
            have n1 : x1 ∉ ({x2, x3, x5} : Finset V) := by
              intro hs
              rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx2y hs.symm
              · rcases Finset.mem_insert.mp hs with hs | hs
                · exact hx3p.symm hs
                · exact hx15ne (Finset.mem_singleton.mp hs)
            have n2 : x2 ∉ ({x3, x5} : Finset V) := by
              intro hs
              rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx3y hs.symm
              · exact hx25 (Finset.mem_singleton.mp hs)
            have n3 : x3 ∉ ({x5} : Finset V) := fun hs => hx35 (Finset.mem_singleton.mp hs)
            have hScard : S45.card = 5 := by
              rw [Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
                Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
                Finset.card_singleton]
            have hSsub : S45 ⊆ missed := by
              intro t ht
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hx0
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hx1M
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx2M
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hx3M
                    · rw [Finset.mem_singleton.mp ht]; exact hx5M
            have x0S : x0 ∈ S45 := Finset.mem_insert_self x0 _
            have x1S : x1 ∈ S45 := Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _)
            have x2S : x2 ∈ S45 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self x2 _))
            have x3S : x3 ∈ S45 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_insert_self x3 _)))
            have x5S : x5 ∈ S45 :=
              Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_singleton_self x5))))
            have saturated {t z : V} (ht : t ∈ S45) (hz : z ∈ G.neighborFinset t ∩ missed) : z ∈ S45 := by
              rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht, hset0] at hz
                rcases Finset.mem_insert.mp hz with hz | hz
                · rw [hz]; exact x1S
                · rw [Finset.mem_singleton.mp hz]; exact x5S
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht, hx2set] at hz
                  rcases Finset.mem_insert.mp hz with hz | hz
                  · rw [hz]; exact x0S
                  · rw [Finset.mem_singleton.mp hz]; exact x2S
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht, hx3set] at hz
                    rcases Finset.mem_insert.mp hz with hz | hz
                    · rw [hz]; exact x1S
                    · rw [Finset.mem_singleton.mp hz]; exact x3S
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · have ht3 : t = x3 := ht
                      have hz' : z ∈ ({x2, x5} : Finset V) := by
                        rw [ht3] at hz
                        have hset : G.neighborFinset x3 ∩ missed = ({x2, x5} : Finset V) := by
                          rw [hx4set, h]
                        rw [hset] at hz
                        exact hz
                      rcases Finset.mem_insert.mp hz' with hz | hz
                      · rw [hz]; exact x2S
                      · rw [Finset.mem_singleton.mp hz]; exact x5S
                    · have ht5 : t = x5 := Finset.mem_singleton.mp ht
                      rw [ht5, hx5set] at hz
                      rcases Finset.mem_insert.mp hz with hz | hz
                      · rw [hz]; exact x0S
                      · rw [Finset.mem_singleton.mp hz]; exact x3S
            have hdiff : (missed \ S45).card = 1 := by
              rw [Finset.card_sdiff_of_subset hSsub, hM, hScard]
            obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff
            have hzmem : z ∈ missed \ S45 := by rw [hz]; exact Finset.mem_singleton_self z
            have hzM : z ∈ missed := (Finset.mem_sdiff.mp hzmem).1
            have hsubz : G.neighborFinset z ∩ missed ⊆ (missed \ S45).erase z := by
              intro t ht
              have htM := (Finset.mem_inter.mp ht).2
              have htadj := (G.mem_neighborFinset z t).mp (Finset.mem_inter.mp ht).1
              have ht_not : t ∉ S45 := by
                intro htS
                have hz_in : z ∈ G.neighborFinset t ∩ missed :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t z).mpr htadj.symm, hzM⟩
                exact (Finset.mem_sdiff.mp hzmem).2 (saturated htS hz_in)
              exact Finset.mem_erase.mpr ⟨htadj.ne.symm, Finset.mem_sdiff.mpr ⟨htM, ht_not⟩⟩
            have herase : ((missed \ S45).erase z).card = 0 := by
              rw [Finset.card_erase_of_mem hzmem, hdiff]
            have hle : (G.neighborFinset z ∩ missed).card ≤ ((missed \ S45).erase z).card :=
              Finset.card_le_card hsubz
            rw [rest2 z hzM, herase] at hle
            omega
          have n0 : x0 ∉ ({x1, x2, x3, x4, x5} : Finset V) := by
            intro hs
            rcases Finset.mem_insert.mp hs with hs | hs
            · exact hx01.ne hs
            · rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx2p hs.symm
              · rcases Finset.mem_insert.mp hs with hs | hs
                · exact hx30 hs.symm
                · rcases Finset.mem_insert.mp hs with hs | hs
                  · exact hx40 hs.symm
                  · exact hx05.ne (Finset.mem_singleton.mp hs)
          have n1 : x1 ∉ ({x2, x3, x4, x5} : Finset V) := by
            intro hs
            rcases Finset.mem_insert.mp hs with hs | hs
            · exact hx2y hs.symm
            · rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx3p.symm hs
              · rcases Finset.mem_insert.mp hs with hs | hs
                · exact hx41 hs.symm
                · exact hx15ne (Finset.mem_singleton.mp hs)
          have n2 : x2 ∉ ({x3, x4, x5} : Finset V) := by
            intro hs
            rcases Finset.mem_insert.mp hs with hs | hs
            · exact hx3y hs.symm
            · rcases Finset.mem_insert.mp hs with hs | hs
              · exact hx4p.symm hs
              · exact hx25 (Finset.mem_singleton.mp hs)
          have n3 : x3 ∉ ({x4, x5} : Finset V) := by
            intro hs
            rcases Finset.mem_insert.mp hs with hs | hs
            · exact hx4y hs.symm
            · exact hx35 (Finset.mem_singleton.mp hs)
          have n4 : x4 ∉ ({x5} : Finset V) := fun hs => hx45 (Finset.mem_singleton.mp hs)
          let C6 : Finset V := ({x0, x1, x2, x3, x4, x5} : Finset V)
          have hC6 : C6.card = 6 := by
            rw [Finset.card_insert_of_notMem n0, Finset.card_insert_of_notMem n1,
              Finset.card_insert_of_notMem n2, Finset.card_insert_of_notMem n3,
              Finset.card_insert_of_notMem n4, Finset.card_singleton]
          have hC6sub : C6 ⊆ missed := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact hx0
            · rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hx1M
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hx2M
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx3M
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hx4M
                    · rw [Finset.mem_singleton.mp ht]; exact hx5M
          have hC6eq : C6 = missed :=
            Finset.eq_of_subset_of_card_le hC6sub (by rw [hC6, hM])
          obtain ⟨x5b, hx5by, hx5bp, hx5bM, hx5adj, hx5set⟩ := other hx5M hx05.symm hx0
          have hx5b1 : x5b ≠ x1 := by
            intro h
            have hadj : G.Adj x5 x1 := by
              have a := hx5adj
              rw [h] at a
              exact a
            have hx1in : x1 ∈ G.neighborFinset x0 ∩ missed := hx1mem
            have hx5in : x5 ∈ G.neighborFinset x0 ∩ missed := hx5mem
            exact hnotri hx0 hx1in hx5in hx15ne hadj.symm
          have hx5b2 : x5b ≠ x2 := by
            intro h
            have hx5in : x5 ∈ G.neighborFinset x2 ∩ missed := by
              have a := hx5adj
              rw [h] at a
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x2 x5).mpr a.symm, hx5M⟩
            rw [hx3set] at hx5in
            rcases Finset.mem_insert.mp hx5in with hx5in | hx5in
            · exact hx15ne hx5in.symm
            · exact hx35 (Finset.mem_singleton.mp hx5in).symm
          have hx5b3 : x5b ≠ x3 := by
            intro h
            have hx5in : x5 ∈ G.neighborFinset x3 ∩ missed := by
              have a := hx5adj
              rw [h] at a
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x3 x5).mpr a.symm, hx5M⟩
            rw [hx4set] at hx5in
            rcases Finset.mem_insert.mp hx5in with hx5in | hx5in
            · exact hx25 hx5in.symm
            · exact hx45 (Finset.mem_singleton.mp hx5in).symm
          have hx5b4 : x5b = x4 := by
            have hx5b_mem : x5b ∈ C6 := by
              rw [hC6eq]
              exact hx5bM
            rcases Finset.mem_insert.mp hx5b_mem with h | h
            · exact (hx5bp h).elim
            · rcases Finset.mem_insert.mp h with h | h
              · exact (hx5b1 h).elim
              · rcases Finset.mem_insert.mp h with h | h
                · exact (hx5b2 h).elim
                · rcases Finset.mem_insert.mp h with h | h
                  · exact (hx5b3 h).elim
                  · rcases Finset.mem_insert.mp h with h | h
                    · exact h
                    · exact (hx5by (Finset.mem_singleton.mp h)).elim
          have hx54 : G.Adj x4 x5 := by
            have a := hx5adj
            rw [hx5b4] at a
            exact a.symm
          have pspec (t : V) (ht : t ∈ missed) :
              ∃ d, d ∈ N ∧ G.neighborFinset t ∩ N = {d} := by
            obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hits1 t ht)
            refine ⟨d, ?_, hd⟩
            have hdmem : d ∈ G.neighborFinset t ∩ N := by
              rw [hd]; exact Finset.mem_singleton_self d
            exact (Finset.mem_inter.mp hdmem).2
          let p0 : V := Classical.choose (pspec x0 hx0)
          have hp0 := Classical.choose_spec (pspec x0 hx0)
          have hp0N : p0 ∈ N := hp0.1
          have hp0set : G.neighborFinset x0 ∩ N = {p0} := hp0.2
          have hp0adj : G.Adj p0 x0 := by
            have hmem : p0 ∈ G.neighborFinset x0 ∩ N := by
              rw [hp0set]; exact Finset.mem_singleton_self p0
            exact ((G.mem_neighborFinset x0 p0).mp (Finset.mem_inter.mp hmem).1).symm
          have hx0child : x0 ∈ G.neighborFinset p0 ∩ missed :=
            Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x0).mpr hp0adj, hx0⟩
          have hrestP : 0 < ((G.neighborFinset p0 ∩ missed).erase x0).card := by
            rw [Finset.card_erase_of_mem hx0child, cardM2 p0 hp0N]
            omega
          obtain ⟨s0, hs0e⟩ := Finset.card_pos.mp hrestP
          have hs0mem := Finset.mem_of_mem_erase hs0e
          have hs0M : s0 ∈ missed := (Finset.mem_inter.mp hs0mem).2
          have hs0adj : G.Adj p0 s0 := (G.mem_neighborFinset p0 s0).mp (Finset.mem_inter.mp hs0mem).1
          have hs0ne : s0 ≠ x0 := (Finset.mem_erase.mp hs0e).1
          have hs0_mem : s0 ∈ C6 := by
            rw [hC6eq]
            exact hs0M
          have far (d x y z : V) (hd : d ∈ N) (hdx : G.Adj d x) (hxy : G.Adj x y) (hyz : G.Adj y z)
              (hdz : G.Adj z d) (hdy : d ≠ y) (hxz : x ≠ z) :
              ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
            give4 hdx hxy hyz hdz hdy hxz
          rcases Finset.mem_insert.mp hs0_mem with hs0 | hs0
          · exact (hs0ne hs0).elim
          · rcases Finset.mem_insert.mp hs0 with hs0 | hs0
            · have hs01 : s0 = x1 := hs0
              have hp0x1 : G.Adj p0 x1 := by
                have a := hs0adj
                rw [hs01] at a
                exact a
              have hP0 : G.neighborFinset p0 ∩ missed = ({x0, x1} : Finset V) := by
                have hsub : ({x0, x1} : Finset V) ⊆ G.neighborFinset p0 ∩ missed := by
                  intro t ht
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx0child
                  · rw [Finset.mem_singleton.mp ht]
                    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x1).mpr hp0x1, hx1M⟩
                have hnot : x0 ∉ ({x1} : Finset V) := fun hs => hx01.ne (Finset.mem_singleton.mp hs)
                have hcard2 : ({x0, x1} : Finset V).card = 2 := by
                  rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, cardM2 p0 hp0N])).symm
              let p2 : V := Classical.choose (pspec x2 hx2M)
              have hp2 := Classical.choose_spec (pspec x2 hx2M)
              have hp2N : p2 ∈ N := hp2.1
              have hp2set : G.neighborFinset x2 ∩ N = {p2} := hp2.2
              have hp2adj : G.Adj p2 x2 := by
                have hmem : p2 ∈ G.neighborFinset x2 ∩ N := by
                  rw [hp2set]; exact Finset.mem_singleton_self p2
                exact ((G.mem_neighborFinset x2 p2).mp (Finset.mem_inter.mp hmem).1).symm
              have hp2ne : p2 ≠ p0 := by
                intro h
                have hx2in : x2 ∈ G.neighborFinset p0 ∩ missed := by
                  have a := hp2adj
                  rw [h] at a
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x2).mpr a, hx2M⟩
                rw [hP0] at hx2in
                rcases Finset.mem_insert.mp hx2in with hx2in | hx2in
                · exact hx2p hx2in
                · exact hx2y (Finset.mem_singleton.mp hx2in)
              have hx2child : x2 ∈ G.neighborFinset p2 ∩ missed :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p2 x2).mpr hp2adj, hx2M⟩
              have hrest2 : 0 < ((G.neighborFinset p2 ∩ missed).erase x2).card := by
                rw [Finset.card_erase_of_mem hx2child, cardM2 p2 hp2N]
                omega
              obtain ⟨s2, hs2e⟩ := Finset.card_pos.mp hrest2
              have hs2mem := Finset.mem_of_mem_erase hs2e
              have hs2M : s2 ∈ missed := (Finset.mem_inter.mp hs2mem).2
              have hs2adj : G.Adj p2 s2 := (G.mem_neighborFinset p2 s2).mp (Finset.mem_inter.mp hs2mem).1
              have hs2ne : s2 ≠ x2 := (Finset.mem_erase.mp hs2e).1
              have notOld (t : V) (ht : t ∈ missed) (hpar : G.neighborFinset t ∩ N = {p0}) : s2 ≠ t := by
                intro h
                have hp_in : p2 ∈ G.neighborFinset t ∩ N := by
                  have a := hs2adj
                  rw [h] at a
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t p2).mpr a.symm, hp2N⟩
                have : p2 = p0 := by
                  have : p2 ∈ ({p0} : Finset V) := by rw [← hpar]; exact hp_in
                  exact Finset.mem_singleton.mp this
                exact hp2ne this
              have hs2_0 : s2 ≠ x0 := notOld x0 hx0 hp0set
              have hx1par : G.neighborFinset x1 ∩ N = {p0} := by
                have hmem : p0 ∈ G.neighborFinset x1 ∩ N :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x1 p0).mpr hp0x1.symm, hp0N⟩
                obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hits1 x1 hx1M)
                have hdmem : p0 ∈ ({d} : Finset V) := by rw [← hd]; exact hmem
                have hd0 : d = p0 := (Finset.mem_singleton.mp hdmem).symm
                rw [hd, hd0]
              have hs2_1 : s2 ≠ x1 := notOld x1 hx1M hx1par
              have hs2_mem : s2 ∈ C6 := by rw [hC6eq]; exact hs2M
              have third (q1 q2 : V) (hq1 : q1 ∈ missed) (hq2 : q2 ∈ missed) (hqne : q1 ≠ q2)
                  (h1 : q1 ∉ ({x0, x1, x2, s2} : Finset V)) (h2 : q2 ∉ ({x0, x1, x2, s2} : Finset V)) :
                  ∃ c, c ∈ N ∧ c ≠ p0 ∧ c ≠ p2 ∧ G.Adj c q1 ∧ G.Adj c q2 := by
                have herase : ((N.erase p0).erase p2).card = 1 := by
                  have h1c : (N.erase p0).card = 2 := by rw [Finset.card_erase_of_mem hp0N, hN]
                  have hp2e : p2 ∈ N.erase p0 := Finset.mem_erase.mpr ⟨hp2ne, hp2N⟩
                  rw [Finset.card_erase_of_mem hp2e, h1c]
                obtain ⟨c, hc⟩ := Finset.card_eq_one.mp herase
                have hcmem : c ∈ (N.erase p0).erase p2 := by rw [hc]; exact Finset.mem_singleton_self c
                have hc1 := Finset.mem_erase.mp hcmem
                have hc2 := Finset.mem_erase.mp hc1.2
                have hcN : c ∈ N := hc2.2
                have hc2ne : c ≠ p2 := hc1.1
                have hc0ne : c ≠ p0 := hc2.1
                let used : Finset V := ({x0, x1, x2, s2} : Finset V)
                have hused : used.card = 4 := by
                  have u0 : x0 ∉ ({x1, x2, s2} : Finset V) := by
                    intro hs
                    rcases Finset.mem_insert.mp hs with hs | hs
                    · exact hx01.ne hs
                    · rcases Finset.mem_insert.mp hs with hs | hs
                      · exact hx2p hs.symm
                      · exact hs2_0 (Finset.mem_singleton.mp hs).symm
                  have u1 : x1 ∉ ({x2, s2} : Finset V) := by
                    intro hs
                    rcases Finset.mem_insert.mp hs with hs | hs
                    · exact hx2y hs.symm
                    · exact hs2_1 (Finset.mem_singleton.mp hs).symm
                  have u2 : x2 ∉ ({s2} : Finset V) := fun hs => hs2ne (Finset.mem_singleton.mp hs).symm
                  rw [Finset.card_insert_of_notMem u0, Finset.card_insert_of_notMem u1,
                    Finset.card_insert_of_notMem u2, Finset.card_singleton]
                have hused_sub : used ⊆ missed := by
                  intro t ht
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]; exact hx0
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · rw [ht]; exact hx1M
                    · rcases Finset.mem_insert.mp ht with ht | ht
                      · rw [ht]; exact hx2M
                      · rw [Finset.mem_singleton.mp ht]; exact hs2M
                have hdisj02 := pairDisj p0 p2 hp0N hp2N (fun h => hp2ne h.symm)
                have hdisj0c := pairDisj p0 c hp0N hcN hc0ne.symm
                have hdisj2c := pairDisj p2 c hp2N hcN hc2ne.symm
                have hUcard : ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p2 ∩ missed)).card = 4 := by
                  rw [Finset.card_union_of_disjoint hdisj02, cardM2 p0 hp0N, cardM2 p2 hp2N]
                have hUsub : (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p2 ∩ missed) ⊆ missed := by
                  intro t ht
                  rcases Finset.mem_union.mp ht with ht | ht
                  · exact (Finset.mem_inter.mp ht).2
                  · exact (Finset.mem_inter.mp ht).2
                have hdiff : (missed \ ((G.neighborFinset p0 ∩ missed) ∪
                    (G.neighborFinset p2 ∩ missed))).card = 2 := by
                  rw [Finset.card_sdiff_of_subset hUsub, hM, hUcard]
                have hchild : G.neighborFinset c ∩ missed =
                    missed \ ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p2 ∩ missed)) := by
                  have hsub : G.neighborFinset c ∩ missed ⊆
                      missed \ ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p2 ∩ missed)) := by
                    intro t ht
                    have htM := (Finset.mem_inter.mp ht).2
                    have hnot : t ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p2 ∩ missed) := by
                      intro hu
                      rcases Finset.mem_union.mp hu with hu | hu
                      · exact Finset.disjoint_left.mp hdisj0c hu ht
                      · exact Finset.disjoint_left.mp hdisj2c hu ht
                    exact Finset.mem_sdiff.mpr ⟨htM, hnot⟩
                  exact Finset.eq_of_subset_of_card_le hsub (by rw [cardM2 c hcN, hdiff])
                have hq_child (q : V) (hq : q ∈ missed) (hn : q ∉ used) : G.Adj c q := by
                  have hqdiff : q ∈ missed \ ((G.neighborFinset p0 ∩ missed) ∪
                      (G.neighborFinset p2 ∩ missed)) := by
                    refine Finset.mem_sdiff.mpr ⟨hq, ?_⟩
                    intro hu
                    rcases Finset.mem_union.mp hu with hu | hu
                    · have : q ∈ ({x0, x1} : Finset V) := by rw [← hP0]; exact hu
                      rcases Finset.mem_insert.mp this with hq | hq
                      · exact hn (by rw [hq]; exact Finset.mem_insert_self x0 _)
                      · exact hn (by rw [Finset.mem_singleton.mp hq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self x1 _))
                    · have hP2 : G.neighborFinset p2 ∩ missed = ({x2, s2} : Finset V) := by
                        have hsub2 : ({x2, s2} : Finset V) ⊆ G.neighborFinset p2 ∩ missed := by
                          intro t ht
                          rcases Finset.mem_insert.mp ht with ht | ht
                          · rw [ht]; exact hx2child
                          · rw [Finset.mem_singleton.mp ht]; exact hs2mem
                        have hnot2 : x2 ∉ ({s2} : Finset V) :=
                          fun hs => hs2ne (Finset.mem_singleton.mp hs).symm
                        have hcard : ({x2, s2} : Finset V).card = 2 := by
                          rw [Finset.card_insert_of_notMem hnot2, Finset.card_singleton]
                        exact (Finset.eq_of_subset_of_card_le hsub2
                          (by rw [hcard, cardM2 p2 hp2N])).symm
                      have : q ∈ ({x2, s2} : Finset V) := by rw [← hP2]; exact hu
                      rcases Finset.mem_insert.mp this with hq | hq
                      · exact hn (by rw [hq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self x2 _)))
                      · exact hn (by rw [Finset.mem_singleton.mp hq]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self s2))))
                  have hqC : q ∈ G.neighborFinset c ∩ missed := by rw [hchild]; exact hqdiff
                  exact (G.mem_neighborFinset c q).mp (Finset.mem_inter.mp hqC).1
                exact ⟨c, hcN, hc0ne, hc2ne, hq_child q1 hq1 h1, hq_child q2 hq2 h2⟩
              rcases Finset.mem_insert.mp hs2_mem with hs2 | hs2
              · exact (hs2_0 hs2).elim
              · rcases Finset.mem_insert.mp hs2 with hs2 | hs2
                · exact (hs2_1 hs2).elim
                · rcases Finset.mem_insert.mp hs2 with hs2 | hs2
                  · exact (hs2ne hs2).elim
                  · rcases Finset.mem_insert.mp hs2 with hs2 | hs2
                    · have hs23 : s2 = x3 := hs2
                      have hnot4 : x4 ∉ ({x0, x1, x2, s2} : Finset V) := by
                        intro hs
                        rcases Finset.mem_insert.mp hs with hs | hs
                        · exact hx40 hs
                        · rcases Finset.mem_insert.mp hs with hs | hs
                          · exact hx41 hs
                          · rcases Finset.mem_insert.mp hs with hs | hs
                            · exact hx4p hs
                            · exact hx4y (by rw [hs23] at hs; exact Finset.mem_singleton.mp hs)
                      have hnot5 : x5 ∉ ({x0, x1, x2, s2} : Finset V) := by
                        intro hs
                        rcases Finset.mem_insert.mp hs with hs | hs
                        · exact hx05.ne hs.symm
                        · rcases Finset.mem_insert.mp hs with hs | hs
                          · exact hx15ne hs.symm
                          · rcases Finset.mem_insert.mp hs with hs | hs
                            · exact hx25 hs.symm
                            · exact hx35 (by rw [hs23] at hs; exact (Finset.mem_singleton.mp hs).symm)
                      obtain ⟨c, hcN, hc0, hc2, hc4, hc5⟩ := third x4 x5 hx4M hx5M hx45 hnot4 hnot5
                      have hv0 : G.Adj v p0 := (G.mem_neighborFinset v p0).mp hp0N
                      have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                      have hp2x3 : G.Adj p2 x3 := by
                        have a := hs2adj
                        rw [hs23] at a
                        exact a
                      exact give8 hv0 hp0x1 hx21 hp2adj.symm hp2x3 hx43 hc4.symm hcv
                        (neYV x1 hx1M).symm (neYV x2 hx2M).symm (neNV p2 hp2N).symm
                        (neYV x3 hx3M).symm (neYV x4 hx4M).symm
                        (neYM hx2M hp0N).symm (fun h => hp2ne h.symm) (neYM hx3M hp0N).symm
                        (neYM hx4M hp0N).symm hc0.symm
                        (neYM hx1M hp2N) (fun h => hx3p h.symm) (fun h => hx41 h.symm)
                        (neYM hx1M hcN)
                        (fun h => hx3y h.symm) hx4p.symm (neYM hx2M hcN)
                        (neYM hx4M hp2N).symm hc2.symm
                        (neYM hx3M hcN)
                    · rcases Finset.mem_insert.mp hs2 with hs2 | hs2
                      · have hs24 : s2 = x4 := hs2
                        have hdz : G.Adj x4 p2 := by
                          have a := hs2adj
                          rw [hs24] at a
                          exact a.symm
                        exact far p2 x2 x3 x4 hp2N hp2adj hx32 hx43 hdz (neYM hx3M hp2N).symm hx4p.symm
                      · have hs25 : s2 = x5 := Finset.mem_singleton.mp hs2
                        have hnot3 : x3 ∉ ({x0, x1, x2, s2} : Finset V) := by
                          intro hs
                          rcases Finset.mem_insert.mp hs with hs | hs
                          · exact hx30 hs
                          · rcases Finset.mem_insert.mp hs with hs | hs
                            · exact hx3p hs
                            · rcases Finset.mem_insert.mp hs with hs | hs
                              · exact hx3y hs
                              · exact hx35 (by rw [hs25] at hs; exact Finset.mem_singleton.mp hs)
                        have hnot4 : x4 ∉ ({x0, x1, x2, s2} : Finset V) := by
                          intro hs
                          rcases Finset.mem_insert.mp hs with hs | hs
                          · exact hx40 hs
                          · rcases Finset.mem_insert.mp hs with hs | hs
                            · exact hx41 hs
                            · rcases Finset.mem_insert.mp hs with hs | hs
                              · exact hx4p hs
                              · exact hx45 (by rw [hs25] at hs; exact Finset.mem_singleton.mp hs)
                        obtain ⟨c, hcN, hc0, hc2, hc3, hc4⟩ :=
                          third x3 x4 hx3M hx4M (fun h => hx4y h.symm) hnot3 hnot4
                        have hv0 : G.Adj v p0 := (G.mem_neighborFinset v p0).mp hp0N
                        have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                        have hx5p2 : G.Adj x5 p2 := by
                          have a := hs2adj
                          rw [hs25] at a
                          exact a.symm
                        exact give8 hv0 hp0adj hx05 hx5p2 hp2adj hx32 hc3.symm hcv
                          (neYV x0 hx0).symm (neYV x5 hx5M).symm (neNV p2 hp2N).symm
                          (neYV x2 hx2M).symm (neYV x3 hx3M).symm
                          (neYM hx5M hp0N).symm (fun h => hp2ne h.symm) (neYM hx2M hp0N).symm
                          (neYM hx3M hp0N).symm hc0.symm
                          (neYM hx0 hp2N) hx2p.symm (fun h => hx30 h.symm) (neYM hx0 hcN)
                          hx25.symm (fun h => hx35 h.symm) (neYM hx5M hcN)
                          (neYM hx3M hp2N).symm hc2.symm
                          (neYM hx2M hcN)
            · rcases Finset.mem_insert.mp hs0 with hs0 | hs0
              · have hs02 : s0 = x2 := hs0
                have hdz : G.Adj x2 p0 := by
                  have a := hs0adj
                  rw [hs02] at a
                  exact a.symm
                exact far p0 x0 x1 x2 hp0N hp0adj hx01 hx21 hdz (neYM hx1M hp0N).symm hx2p.symm
              · rcases Finset.mem_insert.mp hs0 with hs0 | hs0
                · have hs03 : s0 = x3 := hs0
                  have hp0x3 : G.Adj p0 x3 := by
                    have a := hs0adj
                    rw [hs03] at a
                    exact a
                  have hP0 : G.neighborFinset p0 ∩ missed = ({x0, x3} : Finset V) := by
                    have hsub : ({x0, x3} : Finset V) ⊆ G.neighborFinset p0 ∩ missed := by
                      intro t ht
                      rcases Finset.mem_insert.mp ht with ht | ht
                      · rw [ht]; exact hx0child
                      · rw [Finset.mem_singleton.mp ht]
                        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x3).mpr hp0x3, hx3M⟩
                    have hnot : x0 ∉ ({x3} : Finset V) := fun hs => hx30 (Finset.mem_singleton.mp hs).symm
                    have hcard2 : ({x0, x3} : Finset V).card = 2 := by
                      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, cardM2 p0 hp0N])).symm
                  let p1 : V := Classical.choose (pspec x1 hx1M)
                  have hp1 := Classical.choose_spec (pspec x1 hx1M)
                  have hp1N : p1 ∈ N := hp1.1
                  have hp1set : G.neighborFinset x1 ∩ N = {p1} := hp1.2
                  have hp1adj : G.Adj p1 x1 := by
                    have hmem : p1 ∈ G.neighborFinset x1 ∩ N := by
                      rw [hp1set]; exact Finset.mem_singleton_self p1
                    exact ((G.mem_neighborFinset x1 p1).mp (Finset.mem_inter.mp hmem).1).symm
                  have hp1ne : p1 ≠ p0 := by
                    intro h
                    have hx1in : x1 ∈ G.neighborFinset p0 ∩ missed := by
                      have a := hp1adj
                      rw [h] at a
                      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x1).mpr a, hx1M⟩
                    rw [hP0] at hx1in
                    rcases Finset.mem_insert.mp hx1in with hx1in | hx1in
                    · exact hx01.ne.symm hx1in
                    · exact hx3p (Finset.mem_singleton.mp hx1in).symm
                  have hx1child : x1 ∈ G.neighborFinset p1 ∩ missed :=
                    Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p1 x1).mpr hp1adj, hx1M⟩
                  have hrest1 : 0 < ((G.neighborFinset p1 ∩ missed).erase x1).card := by
                    rw [Finset.card_erase_of_mem hx1child, cardM2 p1 hp1N]
                    omega
                  obtain ⟨s1, hs1e⟩ := Finset.card_pos.mp hrest1
                  have hs1mem := Finset.mem_of_mem_erase hs1e
                  have hs1M : s1 ∈ missed := (Finset.mem_inter.mp hs1mem).2
                  have hs1adj : G.Adj p1 s1 := (G.mem_neighborFinset p1 s1).mp (Finset.mem_inter.mp hs1mem).1
                  have hs1ne : s1 ≠ x1 := (Finset.mem_erase.mp hs1e).1
                  have notOld (t : V) (ht : t ∈ missed) (hpar : G.neighborFinset t ∩ N = {p0}) : s1 ≠ t := by
                    intro h
                    have hp_in : p1 ∈ G.neighborFinset t ∩ N := by
                      have a := hs1adj
                      rw [h] at a
                      exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t p1).mpr a.symm, hp1N⟩
                    have : p1 = p0 := by
                      have : p1 ∈ ({p0} : Finset V) := by rw [← hpar]; exact hp_in
                      exact Finset.mem_singleton.mp this
                    exact hp1ne this
                  have hs1_0 : s1 ≠ x0 := notOld x0 hx0 hp0set
                  have hx3par : G.neighborFinset x3 ∩ N = {p0} := by
                    have hmem : p0 ∈ G.neighborFinset x3 ∩ N :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x3 p0).mpr hp0x3.symm, hp0N⟩
                    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hits1 x3 hx3M)
                    have hdmem : p0 ∈ ({d} : Finset V) := by rw [← hd]; exact hmem
                    rw [hd, (Finset.mem_singleton.mp hdmem).symm]
                  have hs1_3 : s1 ≠ x3 := notOld x3 hx3M hx3par
                  have hP1 : G.neighborFinset p1 ∩ missed = ({x1, s1} : Finset V) := by
                    have hsub : ({x1, s1} : Finset V) ⊆ G.neighborFinset p1 ∩ missed := by
                      intro t ht
                      rcases Finset.mem_insert.mp ht with ht | ht
                      · rw [ht]; exact hx1child
                      · rw [Finset.mem_singleton.mp ht]; exact hs1mem
                    have hnot : x1 ∉ ({s1} : Finset V) := fun hs => hs1ne (Finset.mem_singleton.mp hs).symm
                    have hcard2 : ({x1, s1} : Finset V).card = 2 := by
                      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, cardM2 p1 hp1N])).symm
                  have outside (q : V) (hq0 : q ≠ x0) (hq3 : q ≠ x3) (hq1 : q ≠ x1) (hqs : q ≠ s1) :
                      q ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed) := by
                    intro hu
                    rcases Finset.mem_union.mp hu with hu | hu
                    · rw [hP0] at hu
                      rcases Finset.mem_insert.mp hu with hu | hu
                      · exact hq0 hu
                      · exact hq3 (Finset.mem_singleton.mp hu)
                    · rw [hP1] at hu
                      rcases Finset.mem_insert.mp hu with hu | hu
                      · exact hq1 hu
                      · exact hqs (Finset.mem_singleton.mp hu)
                  have third (q1 q2 : V) (hq1 : q1 ∈ missed) (hq2 : q2 ∈ missed)
                      (h1 : q1 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed))
                      (h2 : q2 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed)) :
                      ∃ c, c ∈ N ∧ c ≠ p0 ∧ c ≠ p1 ∧ G.Adj c q1 ∧ G.Adj c q2 := by
                    have herase : ((N.erase p0).erase p1).card = 1 := by
                      have h1c : (N.erase p0).card = 2 := by rw [Finset.card_erase_of_mem hp0N, hN]
                      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp1ne, hp1N⟩), h1c]
                    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp herase
                    have hcmem : c ∈ (N.erase p0).erase p1 := by rw [hc]; exact Finset.mem_singleton_self c
                    have hc1 := Finset.mem_erase.mp hcmem
                    have hc2 := Finset.mem_erase.mp hc1.2
                    have hcN : c ∈ N := hc2.2
                    have hdisj0 := pairDisj p0 c hp0N hcN (fun h => hc2.1 h.symm)
                    have hdisj1 := pairDisj p1 c hp1N hcN (fun h => hc1.1 h.symm)
                    have hUsub : (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed) ⊆ missed := by
                      intro t ht
                      rcases Finset.mem_union.mp ht with ht | ht
                      · exact (Finset.mem_inter.mp ht).2
                      · exact (Finset.mem_inter.mp ht).2
                    have hUcard : ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed)).card = 4 := by
                      rw [Finset.card_union_of_disjoint (pairDisj p0 p1 hp0N hp1N (fun h => hp1ne h.symm)),
                        cardM2 p0 hp0N, cardM2 p1 hp1N]
                    have hdiff : (missed \ ((G.neighborFinset p0 ∩ missed) ∪
                        (G.neighborFinset p1 ∩ missed))).card = 2 := by
                      rw [Finset.card_sdiff_of_subset hUsub, hM, hUcard]
                    have hchild : G.neighborFinset c ∩ missed =
                        missed \ ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed)) := by
                      have hsub : G.neighborFinset c ∩ missed ⊆
                          missed \ ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed)) := by
                        intro t ht
                        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ht).2, ?_⟩
                        intro hu
                        rcases Finset.mem_union.mp hu with hu | hu
                        · exact Finset.disjoint_left.mp hdisj0 hu ht
                        · exact Finset.disjoint_left.mp hdisj1 hu ht
                      exact Finset.eq_of_subset_of_card_le hsub (by rw [cardM2 c hcN, hdiff])
                    have edge (q : V) (hq : q ∈ missed)
                        (hn : q ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed)) :
                        G.Adj c q := by
                      have hqC : q ∈ G.neighborFinset c ∩ missed := by
                        rw [hchild]
                        exact Finset.mem_sdiff.mpr ⟨hq, hn⟩
                      exact (G.mem_neighborFinset c q).mp (Finset.mem_inter.mp hqC).1
                    exact ⟨c, hcN, hc2.1, hc1.1, edge q1 hq1 h1, edge q2 hq2 h2⟩
                  have hs1_mem : s1 ∈ C6 := by rw [hC6eq]; exact hs1M
                  rcases Finset.mem_insert.mp hs1_mem with hs1 | hs1
                  · exact (hs1_0 hs1).elim
                  · rcases Finset.mem_insert.mp hs1 with hs1 | hs1
                    · exact (hs1ne hs1).elim
                    · rcases Finset.mem_insert.mp hs1 with hs1 | hs1
                      · have hs12 : s1 = x2 := hs1
                        have h4 : x4 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed) :=
                          outside x4 hx40 hx4y hx41 (by rw [hs12]; exact hx4p)
                        have h5 : x5 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p1 ∩ missed) :=
                          outside x5 (fun h => hx05.ne h.symm) (fun h => hx35 h.symm)
                            (fun h => hx15ne h.symm) (by rw [hs12]; exact fun h => hx25 h.symm)
                        obtain ⟨c, hcN, hc0, hc1, hc4, hc5⟩ := third x4 x5 hx4M hx5M h4 h5
                        have hv1 : G.Adj v p1 := (G.mem_neighborFinset v p1).mp hp1N
                        have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                        have hp1x2 : G.Adj p1 x2 := by
                          have a := hs1adj
                          rw [hs12] at a
                          exact a
                        exact give8 hv1 hp1adj hx01.symm hp0adj.symm hp0x3 hx43 hc4.symm hcv
                          (neYV x1 hx1M).symm (neYV x0 hx0).symm (neNV p0 hp0N).symm
                          (neYV x3 hx3M).symm (neYV x4 hx4M).symm
                          (neYM hx0 hp1N).symm hp1ne (neYM hx3M hp1N).symm
                          (neYM hx4M hp1N).symm (fun h => hc1 h.symm)
                          (neYM hx1M hp0N) (fun h => hx3p h.symm) (fun h => hx41 h.symm)
                          (neYM hx1M hcN)
                          (fun h => hx30 h.symm) (fun h => hx40 h.symm) (neYM hx0 hcN)
                          (neYM hx4M hp0N).symm (fun h => hc0 h.symm)
                          (neYM hx3M hcN)
                      · rcases Finset.mem_insert.mp hs1 with hs1 | hs1
                        · exact (hs1_3 hs1).elim
                        · rcases Finset.mem_insert.mp hs1 with hs1 | hs1
                          · have hs14 : s1 = x4 := hs1
                            have h2 : x2 ∉ (G.neighborFinset p0 ∩ missed) ∪
                                (G.neighborFinset p1 ∩ missed) :=
                              outside x2 hx2p (fun h => hx3y h.symm) hx2y
                                (by rw [hs14]; exact fun h => hx4p h.symm)
                            have h5 : x5 ∉ (G.neighborFinset p0 ∩ missed) ∪
                                (G.neighborFinset p1 ∩ missed) :=
                              outside x5 (fun h => hx05.ne h.symm) (fun h => hx35 h.symm)
                                (fun h => hx15ne h.symm) (by rw [hs14]; exact fun h => hx45 h.symm)
                            obtain ⟨c, hcN, hc0, hc1, hc2, hc5⟩ := third x2 x5 hx2M hx5M h2 h5
                            have hv0 : G.Adj v p0 := (G.mem_neighborFinset v p0).mp hp0N
                            have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                            have hp1x4 : G.Adj p1 x4 := by
                              have a := hs1adj
                              rw [hs14] at a
                              exact a
                            exact give8 hv0 hp0adj hx01 hp1adj.symm hp1x4 hx54 hc5.symm hcv
                              (neYV x0 hx0).symm (neYV x1 hx1M).symm (neNV p1 hp1N).symm
                              (neYV x4 hx4M).symm (neYV x5 hx5M).symm
                              (neYM hx1M hp0N).symm (fun h => hp1ne h.symm) (neYM hx4M hp0N).symm
                              (neYM hx5M hp0N).symm (fun h => hc0 h.symm)
                              (neYM hx0 hp1N) (fun h => hx40 h.symm) hx05.ne
                              (neYM hx0 hcN)
                              (fun h => hx41 h.symm) hx15ne (neYM hx1M hcN)
                              (neYM hx5M hp1N).symm (fun h => hc1 h.symm)
                              (neYM hx4M hcN)
                          · have hs15 : s1 = x5 := Finset.mem_singleton.mp hs1
                            have hdz : G.Adj x5 p1 := by
                              have a := hs1adj
                              rw [hs15] at a
                              exact a.symm
                            exact far p1 x1 x0 x5 hp1N hp1adj hx01.symm hx05 hdz
                              (neYM hx0 hp1N).symm hx15ne
                · rcases Finset.mem_insert.mp hs0 with hs0 | hs0
                  · have hs04 : s0 = x4 := hs0
                    have hdz : G.Adj x4 p0 := by
                      have a := hs0adj
                      rw [hs04] at a
                      exact a.symm
                    exact far p0 x0 x5 x4 hp0N hp0adj hx05 hx54.symm hdz (neYM hx5M hp0N).symm
                      (fun h => hx40 h.symm)
                  · have hs05 : s0 = x5 := Finset.mem_singleton.mp hs0
                    have hp0x5 : G.Adj p0 x5 := by
                      have a := hs0adj
                      rw [hs05] at a
                      exact a
                    have hP0 : G.neighborFinset p0 ∩ missed = ({x0, x5} : Finset V) := by
                      have hsub : ({x0, x5} : Finset V) ⊆ G.neighborFinset p0 ∩ missed := by
                        intro t ht
                        rcases Finset.mem_insert.mp ht with ht | ht
                        · rw [ht]; exact hx0child
                        · rw [Finset.mem_singleton.mp ht]
                          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x5).mpr hp0x5, hx5M⟩
                      have hnot : x0 ∉ ({x5} : Finset V) := fun hs => hx05.ne (Finset.mem_singleton.mp hs)
                      have hcard2 : ({x0, x5} : Finset V).card = 2 := by
                        rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, cardM2 p0 hp0N])).symm
                    let p4 : V := Classical.choose (pspec x4 hx4M)
                    have hp4 := Classical.choose_spec (pspec x4 hx4M)
                    have hp4N : p4 ∈ N := hp4.1
                    have hp4set : G.neighborFinset x4 ∩ N = {p4} := hp4.2
                    have hp4adj : G.Adj p4 x4 := by
                      have hmem : p4 ∈ G.neighborFinset x4 ∩ N := by
                        rw [hp4set]; exact Finset.mem_singleton_self p4
                      exact ((G.mem_neighborFinset x4 p4).mp (Finset.mem_inter.mp hmem).1).symm
                    have hp4ne : p4 ≠ p0 := by
                      intro h
                      have hx4in : x4 ∈ G.neighborFinset p0 ∩ missed := by
                        have a := hp4adj
                        rw [h] at a
                        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p0 x4).mpr a, hx4M⟩
                      rw [hP0] at hx4in
                      rcases Finset.mem_insert.mp hx4in with hx4in | hx4in
                      · exact hx40 hx4in
                      · exact hx45 (Finset.mem_singleton.mp hx4in)
                    have hx4child : x4 ∈ G.neighborFinset p4 ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p4 x4).mpr hp4adj, hx4M⟩
                    have hrest4 : 0 < ((G.neighborFinset p4 ∩ missed).erase x4).card := by
                      rw [Finset.card_erase_of_mem hx4child, cardM2 p4 hp4N]
                      omega
                    obtain ⟨s4, hs4e⟩ := Finset.card_pos.mp hrest4
                    have hs4mem := Finset.mem_of_mem_erase hs4e
                    have hs4M : s4 ∈ missed := (Finset.mem_inter.mp hs4mem).2
                    have hs4adj : G.Adj p4 s4 := (G.mem_neighborFinset p4 s4).mp (Finset.mem_inter.mp hs4mem).1
                    have hs4ne : s4 ≠ x4 := (Finset.mem_erase.mp hs4e).1
                    have notOld (t : V) (ht : t ∈ missed) (hpar : G.neighborFinset t ∩ N = {p0}) :
                        s4 ≠ t := by
                      intro h
                      have hp_in : p4 ∈ G.neighborFinset t ∩ N := by
                        have a := hs4adj
                        rw [h] at a
                        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t p4).mpr a.symm, hp4N⟩
                      have : p4 = p0 := by
                        have : p4 ∈ ({p0} : Finset V) := by rw [← hpar]; exact hp_in
                        exact Finset.mem_singleton.mp this
                      exact hp4ne this
                    have hs4_0 : s4 ≠ x0 := notOld x0 hx0 hp0set
                    have hx5par : G.neighborFinset x5 ∩ N = {p0} := by
                      have hmem : p0 ∈ G.neighborFinset x5 ∩ N :=
                        Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x5 p0).mpr hp0x5.symm, hp0N⟩
                      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (hits1 x5 hx5M)
                      have hdmem : p0 ∈ ({d} : Finset V) := by rw [← hd]; exact hmem
                      rw [hd, (Finset.mem_singleton.mp hdmem).symm]
                    have hs4_5 : s4 ≠ x5 := notOld x5 hx5M hx5par
                    have hP4 : G.neighborFinset p4 ∩ missed = ({x4, s4} : Finset V) := by
                      have hsub : ({x4, s4} : Finset V) ⊆ G.neighborFinset p4 ∩ missed := by
                        intro t ht
                        rcases Finset.mem_insert.mp ht with ht | ht
                        · rw [ht]; exact hx4child
                        · rw [Finset.mem_singleton.mp ht]; exact hs4mem
                      have hnot : x4 ∉ ({s4} : Finset V) := fun hs => hs4ne (Finset.mem_singleton.mp hs).symm
                      have hcard2 : ({x4, s4} : Finset V).card = 2 := by
                        rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
                      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard2, cardM2 p4 hp4N])).symm
                    have outside (q : V) (hq0 : q ≠ x0) (hq5 : q ≠ x5) (hq4 : q ≠ x4) (hqs : q ≠ s4) :
                        q ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed) := by
                      intro hu
                      rcases Finset.mem_union.mp hu with hu | hu
                      · rw [hP0] at hu
                        rcases Finset.mem_insert.mp hu with hu | hu
                        · exact hq0 hu
                        · exact hq5 (Finset.mem_singleton.mp hu)
                      · rw [hP4] at hu
                        rcases Finset.mem_insert.mp hu with hu | hu
                        · exact hq4 hu
                        · exact hqs (Finset.mem_singleton.mp hu)
                    have third (q1 q2 : V) (hq1 : q1 ∈ missed) (hq2 : q2 ∈ missed)
                        (h1 : q1 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed))
                        (h2 : q2 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed)) :
                        ∃ c, c ∈ N ∧ c ≠ p0 ∧ c ≠ p4 ∧ G.Adj c q1 ∧ G.Adj c q2 := by
                      have herase : ((N.erase p0).erase p4).card = 1 := by
                        have h1c : (N.erase p0).card = 2 := by rw [Finset.card_erase_of_mem hp0N, hN]
                        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hp4ne, hp4N⟩), h1c]
                      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp herase
                      have hcmem : c ∈ (N.erase p0).erase p4 := by rw [hc]; exact Finset.mem_singleton_self c
                      have hc1 := Finset.mem_erase.mp hcmem
                      have hc2 := Finset.mem_erase.mp hc1.2
                      have hcN : c ∈ N := hc2.2
                      have hdisj0 := pairDisj p0 c hp0N hcN (fun h => hc2.1 h.symm)
                      have hdisj4 := pairDisj p4 c hp4N hcN (fun h => hc1.1 h.symm)
                      have hUsub : (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed) ⊆
                          missed := by
                        intro t ht
                        rcases Finset.mem_union.mp ht with ht | ht
                        · exact (Finset.mem_inter.mp ht).2
                        · exact (Finset.mem_inter.mp ht).2
                      have hUcard : ((G.neighborFinset p0 ∩ missed) ∪
                          (G.neighborFinset p4 ∩ missed)).card = 4 := by
                        rw [Finset.card_union_of_disjoint
                            (pairDisj p0 p4 hp0N hp4N (fun h => hp4ne h.symm)),
                          cardM2 p0 hp0N, cardM2 p4 hp4N]
                      have hdiff : (missed \ ((G.neighborFinset p0 ∩ missed) ∪
                          (G.neighborFinset p4 ∩ missed))).card = 2 := by
                        rw [Finset.card_sdiff_of_subset hUsub, hM, hUcard]
                      have hchild : G.neighborFinset c ∩ missed =
                          missed \ ((G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed)) := by
                        have hsub : G.neighborFinset c ∩ missed ⊆
                            missed \ ((G.neighborFinset p0 ∩ missed) ∪
                              (G.neighborFinset p4 ∩ missed)) := by
                          intro t ht
                          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp ht).2, ?_⟩
                          intro hu
                          rcases Finset.mem_union.mp hu with hu | hu
                          · exact Finset.disjoint_left.mp hdisj0 hu ht
                          · exact Finset.disjoint_left.mp hdisj4 hu ht
                        exact Finset.eq_of_subset_of_card_le hsub (by rw [cardM2 c hcN, hdiff])
                      have edge (q : V) (hq : q ∈ missed)
                          (hn : q ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed)) :
                          G.Adj c q := by
                        have hqC : q ∈ G.neighborFinset c ∩ missed := by
                          rw [hchild]
                          exact Finset.mem_sdiff.mpr ⟨hq, hn⟩
                        exact (G.mem_neighborFinset c q).mp (Finset.mem_inter.mp hqC).1
                      exact ⟨c, hcN, hc2.1, hc1.1, edge q1 hq1 h1, edge q2 hq2 h2⟩
                    have hs4_mem : s4 ∈ C6 := by rw [hC6eq]; exact hs4M
                    rcases Finset.mem_insert.mp hs4_mem with hs4 | hs4
                    · exact (hs4_0 hs4).elim
                    · rcases Finset.mem_insert.mp hs4 with hs4 | hs4
                      · have hs41 : s4 = x1 := hs4
                        have h2 : x2 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed) :=
                          outside x2 hx2p hx25 (fun h => hx4p h.symm) (by rw [hs41]; exact hx2y)
                        have h3 : x3 ∉ (G.neighborFinset p0 ∩ missed) ∪ (G.neighborFinset p4 ∩ missed) :=
                          outside x3 hx30 hx35 (fun h => hx4y h.symm)
                            (by rw [hs41]; exact hx3p)
                        obtain ⟨c, hcN, hc0, hc4n, hc2, hc3⟩ := third x2 x3 hx2M hx3M h2 h3
                        have hv0 : G.Adj v p0 := (G.mem_neighborFinset v p0).mp hp0N
                        have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                        have hp4x1 : G.Adj p4 x1 := by
                          have a := hs4adj
                          rw [hs41] at a
                          exact a
                        exact give8 hv0 hp0x5 hx54.symm hp4adj.symm hp4x1 hx21 hc2.symm hcv
                          (neYV x5 hx5M).symm (neYV x4 hx4M).symm (neNV p4 hp4N).symm
                          (neYV x1 hx1M).symm (neYV x2 hx2M).symm
                          (neYM hx4M hp0N).symm (fun h => hp4ne h.symm) (neYM hx1M hp0N).symm
                          (neYM hx2M hp0N).symm (fun h => hc0 h.symm)
                          (neYM hx5M hp4N) (fun h => hx15ne h.symm) (fun h => hx25 h.symm)
                          (neYM hx5M hcN)
                          hx41 hx4p (neYM hx4M hcN)
                          (neYM hx2M hp4N).symm (fun h => hc4n h.symm)
                          (neYM hx1M hcN)
                      · rcases Finset.mem_insert.mp hs4 with hs4 | hs4
                        · have hs42 : s4 = x2 := hs4
                          have hdz : G.Adj x2 p4 := by
                            have a := hs4adj
                            rw [hs42] at a
                            exact a.symm
                          exact far p4 x4 x3 x2 hp4N hp4adj hx43.symm hx32.symm hdz
                            (neYM hx3M hp4N).symm hx4p
                        · rcases Finset.mem_insert.mp hs4 with hs4 | hs4
                          · have hs43 : s4 = x3 := hs4
                            have h1 : x1 ∉ (G.neighborFinset p0 ∩ missed) ∪
                                (G.neighborFinset p4 ∩ missed) :=
                              outside x1 (fun h => hx01.ne h.symm) hx15ne (fun h => hx41 h.symm)
                                (by rw [hs43]; exact fun h => hx3p h.symm)
                            have h2 : x2 ∉ (G.neighborFinset p0 ∩ missed) ∪
                                (G.neighborFinset p4 ∩ missed) :=
                              outside x2 hx2p hx25 (fun h => hx4p h.symm)
                                (by rw [hs43]; exact fun h => hx3y h.symm)
                            obtain ⟨c, hcN, hc0, hc4n, hc1, hc2⟩ := third x1 x2 hx1M hx2M h1 h2
                            have hv4 : G.Adj v p4 := (G.mem_neighborFinset v p4).mp hp4N
                            have hcv : G.Adj c v := ((G.mem_neighborFinset v c).mp hcN).symm
                            have hp4x3 : G.Adj p4 x3 := by
                              have a := hs4adj
                              rw [hs43] at a
                              exact a
                            exact give8 hv4 hp4adj hx54 hp0x5.symm hp0adj hx01 hc1.symm hcv
                              (neYV x4 hx4M).symm (neYV x5 hx5M).symm (neNV p0 hp0N).symm
                              (neYV x0 hx0).symm (neYV x1 hx1M).symm
                              (neYM hx5M hp4N).symm hp4ne (neYM hx0 hp4N).symm
                              (neYM hx1M hp4N).symm (fun h => hc4n h.symm)
                              (neYM hx4M hp0N) hx40 hx41
                              (neYM hx4M hcN)
                              (fun h => hx05.ne h.symm) (fun h => hx15ne h.symm) (neYM hx5M hcN)
                              (neYM hx1M hp0N).symm (fun h => hc0 h.symm)
                              (neYM hx0 hcN)
                          · rcases Finset.mem_insert.mp hs4 with hs4 | hs4
                            · exact (hs4ne hs4).elim
                            · exact (hs4_5 (Finset.mem_singleton.mp hs4)).elim
      · obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hS2]; omega : 0 < S.card)
        have haF := Finset.mem_filter.mp ha
        have haN : a ∈ N := haF.1
        have ha1 : (G.neighborFinset a ∩ N).card = 1 := haF.2
        obtain ⟨b0, hb0⟩ := Finset.card_eq_one.mp ha1
        have hb0mem : b0 ∈ G.neighborFinset a ∩ N := by rw [hb0]; exact Finset.mem_singleton_self b0
        have hab0 : G.Adj a b0 := (G.mem_neighborFinset a b0).mp (Finset.mem_inter.mp hb0mem).1
        have hb0N : b0 ∈ N := (Finset.mem_inter.mp hb0mem).2
        have hb0ne : b0 ≠ a := hab0.ne.symm
        have hb0_in : a ∈ G.neighborFinset b0 ∩ N :=
          Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b0 a).mpr hab0.symm, haN⟩
        have hb0card : (G.neighborFinset b0 ∩ N).card = 1 := by
          have hpos := Finset.card_pos.mpr ⟨a, hb0_in⟩
          have hle := hleN b0 hb0N
          omega
        have hb0S : b0 ∈ S := Finset.mem_filter.mpr ⟨hb0N, hb0card⟩
        have hSerase : (S.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hS2]
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hSerase
        have hbmem : b ∈ S.erase a := by rw [hb]; exact Finset.mem_singleton_self b
        have hb1 := Finset.mem_erase.mp hbmem
        have hbS : b ∈ S := hb1.2
        have hba : b ≠ a := hb1.1
        have hbN : b ∈ N := (Finset.mem_filter.mp hbS).1
        have hb0b : b0 = b := by
          have hb0e : b0 ∈ S.erase a := Finset.mem_erase.mpr ⟨hb0ne, hb0S⟩
          have : b0 ∈ ({b} : Finset V) := by rw [← hb]; exact hb0e
          exact Finset.mem_singleton.mp this
        have hab : G.Adj a b := by rw [← hb0b]; exact hab0
        have hNrest : ((N.erase a).erase b).card = 1 := by
          have hbe : b ∈ N.erase a := Finset.mem_erase.mpr ⟨hba, hbN⟩
          rw [Finset.card_erase_of_mem hbe, Finset.card_erase_of_mem haN, hN]
        obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hNrest
        have hcmem : c ∈ (N.erase a).erase b := by rw [hc]; exact Finset.mem_singleton_self c
        have hc1 := Finset.mem_erase.mp hcmem
        have hc2 := Finset.mem_erase.mp hc1.2
        have hcN : c ∈ N := hc2.2
        have hca : c ≠ a := hc2.1
        have hcb : c ≠ b := hc1.1
        have hc0 : (G.neighborFinset c ∩ N).card = 0 := by
          have hle := hleN c hcN
          have hnot : (G.neighborFinset c ∩ N).card ≠ 1 := by
            intro h
            have hcS : c ∈ S := Finset.mem_filter.mpr ⟨hcN, h⟩
            have hcE : c ∈ S.erase a := Finset.mem_erase.mpr ⟨hca, hcS⟩
            have : c = b := by
              have : c ∈ ({b} : Finset V) := by rw [← hb]; exact hcE
              exact Finset.mem_singleton.mp this
            exact hcb this
          omega
        have cardA : (G.neighborFinset a ∩ missed).card = 1 := by
          have h := cardM_of a haN
          rw [ha1] at h
          omega
        have cardB : (G.neighborFinset b ∩ missed).card = 1 := by
          have h := cardM_of b hbN
          have hb1c : (G.neighborFinset b ∩ N).card = 1 := (Finset.mem_filter.mp hbS).2
          rw [hb1c] at h
          omega
        have cardC : (G.neighborFinset c ∩ missed).card = 2 := by
          have h := cardM_of c hcN
          rw [hc0] at h
          omega
        obtain ⟨a', ha'mem⟩ := Finset.card_eq_one.mp cardA
        have ha'm := Finset.mem_inter.mp (by rw [ha'mem]; exact Finset.mem_singleton_self a' :
          a' ∈ G.neighborFinset a ∩ missed)
        have ha'M : a' ∈ missed := ha'm.2
        have haa' : G.Adj a a' := (G.mem_neighborFinset a a').mp ha'm.1
        obtain ⟨b', hb'mem⟩ := Finset.card_eq_one.mp cardB
        have hb'm := Finset.mem_inter.mp (by rw [hb'mem]; exact Finset.mem_singleton_self b' :
          b' ∈ G.neighborFinset b ∩ missed)
        have hb'M : b' ∈ missed := hb'm.2
        have hbb' : G.Adj b b' := (G.mem_neighborFinset b b').mp hb'm.1
        obtain ⟨c1, hc1mem⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset c ∩ missed).card)
        have hc1m := Finset.mem_inter.mp hc1mem
        have hc1M : c1 ∈ missed := hc1m.2
        have hcc1 : G.Adj c c1 := (G.mem_neighborFinset c c1).mp hc1m.1
        have hrestc : 0 < ((G.neighborFinset c ∩ missed).erase c1).card := by
          rw [Finset.card_erase_of_mem hc1mem, cardC]
          omega
        obtain ⟨c2, hc2e⟩ := Finset.card_pos.mp hrestc
        have hc2mem := Finset.mem_of_mem_erase hc2e
        have hc2m := Finset.mem_inter.mp hc2mem
        have hc2M : c2 ∈ missed := hc2m.2
        have hcc2 : G.Adj c c2 := (G.mem_neighborFinset c c2).mp hc2m.1
        have hc12 : c1 ≠ c2 := (Finset.mem_erase.mp hc2e).1.symm
        have distinctEnds (x y : V) (hx : x ∈ missed) (hy : y ∈ missed)
            (d e : V) (hd : d ∈ N) (he : e ∈ N) (hde : d ≠ e)
            (hdx : G.Adj d x) (hey : G.Adj e y) : x ≠ y := by
          intro h
          have htwo : ({d, e} : Finset V) ⊆ G.neighborFinset x ∩ N := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x d).mpr hdx.symm, hd⟩
            · rw [Finset.mem_singleton.mp ht]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x e).mpr (h ▸ hey).symm, he⟩
          have hnot : d ∉ ({e} : Finset V) := fun hs => hde (Finset.mem_singleton.mp hs)
          have hcard2 : ({d, e} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
          have hge : 2 ≤ (G.neighborFinset x ∩ N).card := by
            rw [← hcard2]
            exact Finset.card_le_card htwo
          have hle := hits_le x hx
          omega
        have ha'b' : a' ≠ b' := distinctEnds a' b' ha'M hb'M a b haN hbN hba.symm haa' hbb'
        have ha'c1 : a' ≠ c1 := distinctEnds a' c1 ha'M hc1M a c haN hcN hca.symm haa' hcc1
        have ha'c2 : a' ≠ c2 := distinctEnds a' c2 ha'M hc2M a c haN hcN hca.symm haa' hcc2
        have hb'c1 : b' ≠ c1 := distinctEnds b' c1 hb'M hc1M b c hbN hcN hcb.symm hbb' hcc1
        have hb'c2 : b' ≠ c2 := distinctEnds b' c2 hb'M hc2M b c hbN hcN hcb.symm hbb' hcc2
        by_cases hab' : G.Adj a' b'
        · exact give4 haa' hab' hbb'.symm hab.symm
            (fun h => (Finset.mem_sdiff.mp hb'M).2 (h ▸ haN))
            (fun h => (Finset.mem_sdiff.mp ha'M).2 (h ▸ hbN))
        · have hpairA : G.neighborFinset a ∩ missed = {a'} := ha'mem
          have hpairB : G.neighborFinset b ∩ missed = {b'} := hb'mem
          have hCpair : ({c1, c2} : Finset V) ⊆ G.neighborFinset c ∩ missed := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c c1).mpr hcc1, hc1M⟩
            · rw [Finset.mem_singleton.mp ht]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c c2).mpr hcc2, hc2M⟩
          have hCcard : ({c1, c2} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (fun h => hc12 (Finset.mem_singleton.mp h)),
              Finset.card_singleton]
          have hpairC : ({c1, c2} : Finset V) = G.neighborFinset c ∩ missed :=
            Finset.eq_of_subset_of_card_le hCpair (by rw [hCcard, cardC])
          have hnota : a ∉ ({b, c} : Finset V) := by
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact hba h.symm
            · exact hca (Finset.mem_singleton.mp h).symm
          have hnotb : b ∉ ({c} : Finset V) := fun h => hcb (Finset.mem_singleton.mp h).symm
          have hNcard : ({a, b, c} : Finset V).card = 3 := by
            rw [Finset.card_insert_of_notMem hnota, Finset.card_insert_of_notMem hnotb,
              Finset.card_singleton]
          have hNsub : ({a, b, c} : Finset V) ⊆ N := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact haN
            · rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hbN
              · rw [Finset.mem_singleton.mp ht]; exact hcN
          have hNabc : ({a, b, c} : Finset V) = N :=
            Finset.eq_of_subset_of_card_le hNsub (by rw [hNcard, hN])
          let ends : Finset V := {a', b', c1, c2}
          have hnota' : a' ∉ ({b', c1, c2} : Finset V) := by
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact ha'b' h
            · rcases Finset.mem_insert.mp h with h | h
              · exact ha'c1 h
              · exact ha'c2 (Finset.mem_singleton.mp h)
          have hnotb' : b' ∉ ({c1, c2} : Finset V) := by
            intro h
            rcases Finset.mem_insert.mp h with h | h
            · exact hb'c1 h
            · exact hb'c2 (Finset.mem_singleton.mp h)
          have hnotc1 : c1 ∉ ({c2} : Finset V) := fun h => hc12 (Finset.mem_singleton.mp h)
          have hends : ends.card = 4 := by
            rw [Finset.card_insert_of_notMem hnota', Finset.card_insert_of_notMem hnotb',
              Finset.card_insert_of_notMem hnotc1, Finset.card_singleton]
          have ha'E : a' ∈ ends := Finset.mem_insert_self a' _
          have hb'E : b' ∈ ends := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self b' _))
          have hc1E : c1 ∈ ends := Finset.mem_insert.mpr
            (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self c1 _))))
          have hc2E : c2 ∈ ends := Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
            (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))))))
          have hendsM : ends ⊆ missed := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact ha'M
            · rcases Finset.mem_insert.mp ht with ht | ht
              · rw [ht]; exact hb'M
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hc1M
                · rw [Finset.mem_singleton.mp ht]; exact hc2M
          have hleft : (missed \ ends).card = 2 := by
            rw [Finset.card_sdiff_of_subset hendsM, hM, hends]
          obtain ⟨z1, hz1⟩ := Finset.card_pos.mp (by omega : 0 < (missed \ ends).card)
          have hz1M : z1 ∈ missed := (Finset.mem_sdiff.mp hz1).1
          have hz1out : z1 ∉ ends := (Finset.mem_sdiff.mp hz1).2
          have hrestz : 0 < ((missed \ ends).erase z1).card := by
            rw [Finset.card_erase_of_mem hz1, hleft]
            omega
          obtain ⟨z2, hz2e⟩ := Finset.card_pos.mp hrestz
          have hz2mem : z2 ∈ missed \ ends := Finset.mem_of_mem_erase hz2e
          have hz2M : z2 ∈ missed := (Finset.mem_sdiff.mp hz2mem).1
          have hz2out : z2 ∉ ends := (Finset.mem_sdiff.mp hz2mem).2
          have hz12 : z1 ≠ z2 := (Finset.mem_erase.mp hz2e).1.symm
          have hsubzw : ({z1, z2} : Finset V) ⊆ missed \ ends := by
            intro t ht
            rcases Finset.mem_insert.mp ht with ht | ht
            · rw [ht]; exact hz1
            · rw [Finset.mem_singleton.mp ht]; exact hz2mem
          have hzwcard : ({z1, z2} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (fun h => hz12 (Finset.mem_singleton.mp h)),
              Finset.card_singleton]
          have hrestSet : missed \ ends = ({z1, z2} : Finset V) :=
            (Finset.eq_of_subset_of_card_le hsubzw (by rw [hzwcard, hleft])).symm
          have hcover : missed = ends ∪ ({z1, z2} : Finset V) := by
            ext t
            constructor
            · intro ht
              by_cases hte : t ∈ ends
              · exact Finset.mem_union.mpr (Or.inl hte)
              · have htd : t ∈ missed \ ends := Finset.mem_sdiff.mpr ⟨ht, hte⟩
                exact Finset.mem_union.mpr (Or.inr (by rw [hrestSet] at htd; exact htd))
            · intro ht
              rcases Finset.mem_union.mp ht with ht | ht
              · exact hendsM ht
              · rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]; exact hz1M
                · rw [Finset.mem_singleton.mp ht]; exact hz2M
          have noParent (z : V) (hzM : z ∈ missed) (hzout : z ∉ ends) :
              (G.neighborFinset z ∩ N).card = 0 := by
            by_contra hnz
            have hpos : 0 < (G.neighborFinset z ∩ N).card := by omega
            obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
            have hdi := Finset.mem_inter.mp hd
            have hdz : G.Adj z d := (G.mem_neighborFinset z d).mp hdi.1
            have hdN : d ∈ N := hdi.2
            have hdset : d ∈ ({a, b, c} : Finset V) := by rw [hNabc]; exact hdN
            have hzdm : z ∈ G.neighborFinset d ∩ missed :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d z).mpr hdz.symm, hzM⟩
            rcases Finset.mem_insert.mp hdset with hd | hd
            · have hzA : z ∈ ({a'} : Finset V) := by
                rw [← hpairA]
                rw [hd] at hzdm
                exact hzdm
              exact hzout (by rw [Finset.mem_singleton.mp hzA]; exact ha'E)
            · rcases Finset.mem_insert.mp hd with hd | hd
              · have hzB : z ∈ ({b'} : Finset V) := by
                  rw [← hpairB]
                  rw [hd] at hzdm
                  exact hzdm
                exact hzout (by rw [Finset.mem_singleton.mp hzB]; exact hb'E)
              · have hzC : z ∈ ({c1, c2} : Finset V) := by
                  rw [hpairC]
                  rw [Finset.mem_singleton.mp hd] at hzdm
                  exact hzdm
                rcases Finset.mem_insert.mp hzC with hz | hz
                · exact hzout (by rw [hz]; exact hc1E)
                · exact hzout (by rw [Finset.mem_singleton.mp hz]; exact hc2E)
          have missCard (x : V) (hx : x ∈ missed) :
              (G.neighborFinset x ∩ missed).card + (G.neighborFinset x ∩ N).card = 3 := by
            have hnv : ¬ G.Adj v x :=
              fun h => (Finset.mem_sdiff.mp hx).2 ((G.mem_neighborFinset v x).mpr h)
            have hsplit := neighbor_split_card hnv hmiss hx
            have hdegx : (G.neighborFinset x).card = 3 := by
              rw [card_neighborFinset_eq_degree, hcub x]
            rw [hdegx, ← hNeq] at hsplit
            omega
          have parentOne (x d : V) (hx : x ∈ missed) (hd : d ∈ N) (hdx : G.Adj d x) :
              (G.neighborFinset x ∩ N).card = 1 := by
            have hmem : d ∈ G.neighborFinset x ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x d).mpr hdx.symm, hd⟩
            have hpos := Finset.card_pos.mpr ⟨d, hmem⟩
            have hle := hits_le x hx
            omega
          have h2a' : (G.neighborFinset a' ∩ missed).card = 2 := by
            have h := missCard a' ha'M
            have h1 := parentOne a' a ha'M haN haa'
            omega
          have h2b' : (G.neighborFinset b' ∩ missed).card = 2 := by
            have h := missCard b' hb'M
            have h1 := parentOne b' b hb'M hbN hbb'
            omega
          have h2c1 : (G.neighborFinset c1 ∩ missed).card = 2 := by
            have h := missCard c1 hc1M
            have h1 := parentOne c1 c hc1M hcN hcc1
            omega
          have h2c2 : (G.neighborFinset c2 ∩ missed).card = 2 := by
            have h := missCard c2 hc2M
            have h1 := parentOne c2 c hc2M hcN hcc2
            omega
          have h3z1 : (G.neighborFinset z1 ∩ missed).card = 3 := by
            have h := missCard z1 hz1M
            have h0 := noParent z1 hz1M hz1out
            omega
          have h3z2 : (G.neighborFinset z2 ∩ missed).card = 3 := by
            have h := missCard z2 hz2M
            have h0 := noParent z2 hz2M hz2out
            omega
          have which (t : V) (ht : t ∈ missed) :
              t = a' ∨ t = b' ∨ t = c1 ∨ t = c2 ∨ t = z1 ∨ t = z2 := by
            have htU : t ∈ ends ∪ ({z1, z2} : Finset V) := by rw [← hcover]; exact ht
            rcases Finset.mem_union.mp htU with ht | ht
            · rcases Finset.mem_insert.mp ht with ht | ht
              · exact Or.inl ht
              · rcases Finset.mem_insert.mp ht with ht | ht
                · exact Or.inr (Or.inl ht)
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · exact Or.inr (Or.inr (Or.inl ht))
                  · exact Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_singleton.mp ht))))
            · rcases Finset.mem_insert.mp ht with ht | ht
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ht))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_singleton.mp ht)))))
          have neVM (x : V) (hx : x ∈ missed) : v ≠ x :=
            fun h => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1 h.symm
          have neNM (d x : V) (hd : d ∈ N) (hx : x ∈ missed) : d ≠ x :=
            fun h => (Finset.mem_sdiff.mp hx).2 (h ▸ hd)
          have neZ1 (x : V) (hx : x ∈ ends) : z1 ≠ x := fun h => hz1out (h ▸ hx)
          have neZ2 (x : V) (hx : x ∈ ends) : z2 ≠ x := fun h => hz2out (h ▸ hx)
          by_cases hboth : ∃ x ∈ ({a', b', z1, z2} : Finset V), G.Adj x c1 ∧ G.Adj x c2
          · obtain ⟨x, hxS, hx1, hx2⟩ := hboth
            have hxM : x ∈ missed := by
              rcases Finset.mem_insert.mp hxS with hx | hx
              · rw [hx]; exact ha'M
              · rcases Finset.mem_insert.mp hx with hx | hx
                · rw [hx]; exact hb'M
                · rcases Finset.mem_insert.mp hx with hx | hx
                  · rw [hx]; exact hz1M
                  · rw [Finset.mem_singleton.mp hx]; exact hz2M
            exact give4 hcc1 hx1.symm hx2 hcc2.symm
              (fun h => (Finset.mem_sdiff.mp hxM).2 (h ▸ hcN)) hc12
          · have notBoth (x : V) (hx : x ∈ ({a', b', z1, z2} : Finset V)) :
                ¬ (G.Adj x c1 ∧ G.Adj x c2) :=
              fun h => hboth ⟨x, ⟨hx, h⟩⟩
            have leC (x : V) (hx : x ∈ ({a', b', z1, z2} : Finset V)) :
                (G.neighborFinset x ∩ ({c1, c2} : Finset V)).card ≤ 1 := by
              by_contra hge
              have h2 : 2 ≤ (G.neighborFinset x ∩ ({c1, c2} : Finset V)).card := by omega
              have hsub : G.neighborFinset x ∩ ({c1, c2} : Finset V) ⊆ ({c1, c2} : Finset V) :=
                Finset.inter_subset_right
              have heq : G.neighborFinset x ∩ ({c1, c2} : Finset V) = ({c1, c2} : Finset V) :=
                Finset.eq_of_subset_of_card_le hsub (by rw [hCcard]; omega)
              have hc1n : c1 ∈ G.neighborFinset x := by
                have : c1 ∈ G.neighborFinset x ∩ ({c1, c2} : Finset V) := by
                  rw [heq]; exact Finset.mem_insert_self c1 _
                exact (Finset.mem_inter.mp this).1
              have hc2n : c2 ∈ G.neighborFinset x := by
                have : c2 ∈ G.neighborFinset x ∩ ({c1, c2} : Finset V) := by
                  rw [heq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))
                exact (Finset.mem_inter.mp this).1
              exact notBoth x hx ⟨(G.mem_neighborFinset x c1).mp hc1n,
                (G.mem_neighborFinset x c2).mp hc2n⟩
            have ha'in : a' ∈ ({a', b', z1, z2} : Finset V) := Finset.mem_insert_self a' _
            have hb'in : b' ∈ ({a', b', z1, z2} : Finset V) :=
              Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self b' _))
            have hz1in : z1 ∈ ({a', b', z1, z2} : Finset V) := Finset.mem_insert.mpr
              (Or.inr (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert_self z1 _))))
            have hz2in : z2 ∈ ({a', b', z1, z2} : Finset V) := Finset.mem_insert.mpr
              (Or.inr (Finset.mem_insert.mpr (Or.inr
                (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self z2))))))
            have subZ1 (hno : ¬ G.Adj z1 z2) : G.neighborFinset z1 ∩ missed ⊆ ends := by
              intro t ht
              have htM := (Finset.mem_inter.mp ht).2
              have htadj := (G.mem_neighborFinset z1 t).mp (Finset.mem_inter.mp ht).1
              rcases which t htM with ht | ht | ht | ht | ht | ht
              · exact (by rw [ht]; exact ha'E)
              · exact (by rw [ht]; exact hb'E)
              · exact (by rw [ht]; exact hc1E)
              · exact (by rw [ht]; exact hc2E)
              · exact (htadj.ne ht.symm).elim
              · exact (hno (ht ▸ htadj)).elim
            have subZ2 (hno : ¬ G.Adj z2 z1) : G.neighborFinset z2 ∩ missed ⊆ ends := by
              intro t ht
              have htM := (Finset.mem_inter.mp ht).2
              have htadj := (G.mem_neighborFinset z2 t).mp (Finset.mem_inter.mp ht).1
              rcases which t htM with ht | ht | ht | ht | ht | ht
              · exact (by rw [ht]; exact ha'E)
              · exact (by rw [ht]; exact hb'E)
              · exact (by rw [ht]; exact hc1E)
              · exact (by rw [ht]; exact hc2E)
              · exact (hno (ht ▸ htadj)).elim
              · exact (htadj.ne ht.symm).elim
            have linkBoth (z : V) (hzM : z ∈ missed)
                (hsubz : G.neighborFinset z ∩ missed ⊆ ends)
                (h3 : (G.neighborFinset z ∩ missed).card = 3)
                (hnot : ¬ (G.Adj z c1 ∧ G.Adj z c2)) :
                G.Adj z a' ∧ G.Adj z b' := by
              have hPcard : ({a', b'} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem (fun h => ha'b' (Finset.mem_singleton.mp h)),
                  Finset.card_singleton]
              have hdisjP : Disjoint ({a', b'} : Finset V) ({c1, c2} : Finset V) := by
                rw [Finset.disjoint_left]
                intro t ht hc
                rcases Finset.mem_insert.mp ht with ht | ht
                · rcases Finset.mem_insert.mp hc with hc | hc
                  · exact ha'c1 (ht.symm.trans hc)
                  · exact ha'c2 (ht.symm.trans (Finset.mem_singleton.mp hc))
                · have htb : t = b' := Finset.mem_singleton.mp ht
                  rcases Finset.mem_insert.mp hc with hc | hc
                  · exact hb'c1 (htb.symm.trans hc)
                  · exact hb'c2 (htb.symm.trans (Finset.mem_singleton.mp hc))
              have hunion : G.neighborFinset z ∩ missed =
                  (G.neighborFinset z ∩ ({a', b'} : Finset V)) ∪
                  (G.neighborFinset z ∩ ({c1, c2} : Finset V)) := by
                ext t
                constructor
                · intro ht
                  have htN := (Finset.mem_inter.mp ht).1
                  have htE : t ∈ ends := hsubz ht
                  rcases Finset.mem_insert.mp htE with ht | ht
                  · have hmem : t ∈ ({a', b'} : Finset V) := by
                      rw [ht]; exact Finset.mem_insert_self a' _
                    exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨htN, hmem⟩))
                  · rcases Finset.mem_insert.mp ht with ht | ht
                    · have hmem : t ∈ ({a', b'} : Finset V) := by
                        rw [ht]
                        exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b'))
                      exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨htN, hmem⟩))
                    · rcases Finset.mem_insert.mp ht with ht | ht
                      · have hmem : t ∈ ({c1, c2} : Finset V) := by
                          rw [ht]; exact Finset.mem_insert_self c1 _
                        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨htN, hmem⟩))
                      · have hmem : t ∈ ({c1, c2} : Finset V) := by
                          rw [Finset.mem_singleton.mp ht]
                          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))
                        exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨htN, hmem⟩))
                · intro ht
                  rcases Finset.mem_union.mp ht with ht | ht
                  · have hti := Finset.mem_inter.mp ht
                    rcases Finset.mem_insert.mp hti.2 with h | h
                    · have hM : t ∈ missed := by rw [h]; exact ha'M
                      exact Finset.mem_inter.mpr ⟨hti.1, hM⟩
                    · have hM : t ∈ missed := by rw [Finset.mem_singleton.mp h]; exact hb'M
                      exact Finset.mem_inter.mpr ⟨hti.1, hM⟩
                  · have hti := Finset.mem_inter.mp ht
                    rcases Finset.mem_insert.mp hti.2 with h | h
                    · have hM : t ∈ missed := by rw [h]; exact hc1M
                      exact Finset.mem_inter.mpr ⟨hti.1, hM⟩
                    · have hM : t ∈ missed := by rw [Finset.mem_singleton.mp h]; exact hc2M
                      exact Finset.mem_inter.mpr ⟨hti.1, hM⟩
              have hdisjI : Disjoint (G.neighborFinset z ∩ ({a', b'} : Finset V))
                  (G.neighborFinset z ∩ ({c1, c2} : Finset V)) := by
                rw [Finset.disjoint_left]
                intro t ht hc
                exact Finset.disjoint_left.mp hdisjP (Finset.mem_inter.mp ht).2
                  (Finset.mem_inter.mp hc).2
              have hcards := congrArg Finset.card hunion
              rw [Finset.card_union_of_disjoint hdisjI] at hcards
              have hCle : (G.neighborFinset z ∩ ({c1, c2} : Finset V)).card ≤ 1 := by
                by_contra hge
                have h2 : 2 ≤ (G.neighborFinset z ∩ ({c1, c2} : Finset V)).card := by omega
                have heq : G.neighborFinset z ∩ ({c1, c2} : Finset V) = ({c1, c2} : Finset V) :=
                  Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hCcard]; omega)
                have hc1n : c1 ∈ G.neighborFinset z := by
                  have : c1 ∈ G.neighborFinset z ∩ ({c1, c2} : Finset V) := by
                    rw [heq]; exact Finset.mem_insert_self c1 _
                  exact (Finset.mem_inter.mp this).1
                have hc2n : c2 ∈ G.neighborFinset z := by
                  have : c2 ∈ G.neighborFinset z ∩ ({c1, c2} : Finset V) := by
                    rw [heq]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))
                  exact (Finset.mem_inter.mp this).1
                exact hnot ⟨(G.mem_neighborFinset z c1).mp hc1n, (G.mem_neighborFinset z c2).mp hc2n⟩
              have hPge : 2 ≤ (G.neighborFinset z ∩ ({a', b'} : Finset V)).card := by
                rw [h3] at hcards
                omega
              have hPeq : G.neighborFinset z ∩ ({a', b'} : Finset V) = ({a', b'} : Finset V) :=
                Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hPcard]; omega)
              have edge (p : V) (hp : p ∈ ({a', b'} : Finset V)) : G.Adj z p := by
                have : p ∈ G.neighborFinset z ∩ ({a', b'} : Finset V) := by rw [hPeq]; exact hp
                exact (G.mem_neighborFinset z p).mp (Finset.mem_inter.mp this).1
              exact ⟨edge a' (Finset.mem_insert_self a' _),
                edge b' (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self b')))⟩
            by_cases hz : G.Adj z1 z2
            · have hva : G.Adj v a := (G.mem_neighborFinset v a).mp haN
              have hvb : G.Adj v b := (G.mem_neighborFinset v b).mp hbN
              have habSym : ¬ G.Adj b' a' := fun h => hab' h.symm
              have pairCard (p q : V) (hpq : p ≠ q) : ({p, q} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem (fun h => hpq (Finset.mem_singleton.mp h)),
                  Finset.card_singleton]
              have tripleCard (p q r : V) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
                  ({p, q, r} : Finset V).card = 3 := by
                have hnot : p ∉ ({q, r} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact hpq h
                  · exact hpr (Finset.mem_singleton.mp h)
                rw [Finset.card_insert_of_notMem hnot,
                  Finset.card_insert_of_notMem (fun h => hqr (Finset.mem_singleton.mp h)),
                  Finset.card_singleton]
              have twoSub (x p q : V) (hp : G.Adj x p) (hq : G.Adj x q)
                  (hpM : p ∈ missed) (hqM : q ∈ missed) :
                  ({p, q} : Finset V) ⊆ G.neighborFinset x ∩ missed := by
                intro t ht
                rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x p).mpr hp, hpM⟩
                · rw [Finset.mem_singleton.mp ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x q).mpr hq, hqM⟩
              have threeSub (x p q r : V) (hp : G.Adj x p) (hq : G.Adj x q) (hr : G.Adj x r)
                  (hpM : p ∈ missed) (hqM : q ∈ missed) (hrM : r ∈ missed) :
                  ({p, q, r} : Finset V) ⊆ G.neighborFinset x ∩ missed := by
                intro t ht
                rcases Finset.mem_insert.mp ht with ht | ht
                · rw [ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x p).mpr hp, hpM⟩
                · rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht]
                    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x q).mpr hq, hqM⟩
                  · rw [Finset.mem_singleton.mp ht]
                    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x r).mpr hr, hrM⟩
              have filled (x : V) (K : Finset V) (hsub : K ⊆ G.neighborFinset x ∩ missed)
                  (hcard : K.card = (G.neighborFinset x ∩ missed).card) :
                  G.neighborFinset x ∩ missed = K :=
                (Finset.eq_of_subset_of_card_le hsub (by rw [hcard])).symm
              have edgeAt (x y : V) (K : Finset V) (heq : G.neighborFinset x ∩ missed = K)
                  (hy : y ∈ K) : G.Adj x y := by
                have hmem : y ∈ G.neighborFinset x ∩ missed := heq.symm ▸ hy
                exact (G.mem_neighborFinset x y).mp (Finset.mem_inter.mp hmem).1
              have absent (x y : V) (hy : y ∈ missed) (K : Finset V)
                  (heq : G.neighborFinset x ∩ missed = K) (hyK : y ∉ K) : ¬ G.Adj x y :=
                fun h => hyK (heq ▸ Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x y).mpr h, hy⟩)
              have neighSub (x : V) (allowed : Finset V)
                  (hno : ∀ y, y ∈ missed → G.Adj x y → y ∈ allowed) :
                  G.neighborFinset x ∩ missed ⊆ allowed := by
                intro t ht
                exact hno t (Finset.mem_inter.mp ht).2
                  ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht).1)
              have extra (x : V) (hx : x ∈ missed) (K : Finset V)
                  (hKsub : K ⊆ G.neighborFinset x ∩ missed)
                  (hcard : (G.neighborFinset x ∩ missed).card = K.card + 1)
                  (hsub : G.neighborFinset x ∩ missed ⊆ K ∪ ({c1, c2} : Finset V))
                  (hdisj : Disjoint K ({c1, c2} : Finset V)) :
                  ∃ t, (t = c1 ∨ t = c2) ∧ G.neighborFinset x ∩ missed = insert t K := by
                have hdiff : ((G.neighborFinset x ∩ missed) \ K).card = 1 := by
                  rw [Finset.card_sdiff_of_subset hKsub, hcard]
                  omega
                obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hdiff
                have htmem : t ∈ (G.neighborFinset x ∩ missed) \ K := by
                  rw [ht]; exact Finset.mem_singleton_self t
                have ht1 := Finset.mem_sdiff.mp htmem
                have htU := hsub ht1.1
                have htC : t ∈ ({c1, c2} : Finset V) := by
                  rcases Finset.mem_union.mp htU with h | h
                  · exact (ht1.2 h).elim
                  · exact h
                have htadj : G.Adj x t :=
                  (G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1.1).1
                have htM : t ∈ missed := (Finset.mem_inter.mp ht1.1).2
                have hins : insert t K ⊆ G.neighborFinset x ∩ missed := by
                  intro y hy
                  rcases Finset.mem_insert.mp hy with hy | hy
                  · rw [hy]
                    exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x t).mpr htadj, htM⟩
                  · exact hKsub hy
                have hcardi : (insert t K).card = (G.neighborFinset x ∩ missed).card := by
                  rw [Finset.card_insert_of_notMem ht1.2, hcard]
                have heq : G.neighborFinset x ∩ missed = insert t K :=
                  (Finset.eq_of_subset_of_card_le hins (by rw [hcardi])).symm
                rcases Finset.mem_insert.mp htC with hc | hc
                · exact ⟨t, Or.inl hc, heq⟩
                · exact ⟨t, Or.inr (Finset.mem_singleton.mp hc), heq⟩
              have cover_ab12 : ∀ y, y ∈ missed →
                  y = a' ∨ y = b' ∨ y = z1 ∨ y = z2 ∨ y = c1 ∨ y = c2 := by
                intro y hy
                rcases which y hy with h | h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              have cover_ab21 : ∀ y, y ∈ missed →
                  y = a' ∨ y = b' ∨ y = z2 ∨ y = z1 ∨ y = c1 ∨ y = c2 := by
                intro y hy
                rcases which y hy with h | h | h | h | h | h
                · exact Or.inl h
                · exact Or.inr (Or.inl h)
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inl h))
              have cover_ba12 : ∀ y, y ∈ missed →
                  y = b' ∨ y = a' ∨ y = z1 ∨ y = z2 ∨ y = c1 ∨ y = c2 := by
                intro y hy
                rcases which y hy with h | h | h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
                · exact Or.inr (Or.inr (Or.inl h))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
              have cover_ba21 : ∀ y, y ∈ missed →
                  y = b' ∨ y = a' ∨ y = z2 ∨ y = z1 ∨ y = c1 ∨ y = c2 := by
                intro y hy
                rcases which y hy with h | h | h | h | h | h
                · exact Or.inr (Or.inl h)
                · exact Or.inl h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h)))))
                · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
                · exact Or.inr (Or.inr (Or.inl h))
              have noZa (hn1 : ¬ G.Adj a' z1) (hn2 : ¬ G.Adj a' z2) : False := by
                have hsub : G.neighborFinset a' ∩ missed ⊆ ({c1, c2} : Finset V) :=
                  neighSub a' _ (by
                    intro y hy hadj
                    rcases which y hy with h | h | h | h | h | h
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact (hab' (h ▸ hadj)).elim
                    · exact (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V))
                    · exact (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))
                    · exact (hn1 (h ▸ hadj)).elim
                    · exact (hn2 (h ▸ hadj)).elim)
                have hsub' : G.neighborFinset a' ∩ missed ⊆
                    G.neighborFinset a' ∩ ({c1, c2} : Finset V) := by
                  intro t ht
                  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1, hsub ht⟩
                have hle := Finset.card_le_card hsub'
                have hC := leC a' ha'in
                rw [h2a'] at hle
                omega
              have noZb (hn1 : ¬ G.Adj b' z1) (hn2 : ¬ G.Adj b' z2) : False := by
                have hsub : G.neighborFinset b' ∩ missed ⊆ ({c1, c2} : Finset V) :=
                  neighSub b' _ (by
                    intro y hy hadj
                    rcases which y hy with h | h | h | h | h | h
                    · exact (habSym (h ▸ hadj)).elim
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V))
                    · exact (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))
                    · exact (hn1 (h ▸ hadj)).elim
                    · exact (hn2 (h ▸ hadj)).elim)
                have hsub' : G.neighborFinset b' ∩ missed ⊆
                    G.neighborFinset b' ∩ ({c1, c2} : Finset V) := by
                  intro t ht
                  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ht).1, hsub ht⟩
                have hle := Finset.card_le_card hsub'
                have hC := leC b' hb'in
                rw [h2b'] at hle
                omega
              have noPz1 (hna : ¬ G.Adj z1 a') (hnb : ¬ G.Adj z1 b') : False := by
                have hsub : G.neighborFinset z1 ∩ missed ⊆ insert z2 ({c1, c2} : Finset V) :=
                  neighSub z1 _ (by
                    intro y hy hadj
                    rcases which y hy with h | h | h | h | h | h
                    · exact (hna (h ▸ hadj)).elim
                    · exact (hnb (h ▸ hadj)).elim
                    · exact Finset.mem_insert.mpr (Or.inr
                        (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_insert.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))))
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact Finset.mem_insert.mpr (Or.inl h))
                have hw : z2 ∈ G.neighborFinset z1 ∩ missed :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z1 z2).mpr hz, hz2M⟩
                have hrest : (G.neighborFinset z1 ∩ missed).erase z2 ⊆ ({c1, c2} : Finset V) := by
                  intro t ht
                  have ht1 := Finset.mem_erase.mp ht
                  rcases Finset.mem_insert.mp (hsub ht1.2) with hs | hs
                  · exact (ht1.1 hs).elim
                  · exact hs
                have hcardE : ((G.neighborFinset z1 ∩ missed).erase z2).card = 2 := by
                  rw [Finset.card_erase_of_mem hw, h3z1]
                have hsub' : (G.neighborFinset z1 ∩ missed).erase z2 ⊆
                    G.neighborFinset z1 ∩ ({c1, c2} : Finset V) := by
                  intro t ht
                  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase ht)).1, hrest ht⟩
                have hle := Finset.card_le_card hsub'
                have hC := leC z1 hz1in
                rw [hcardE] at hle
                omega
              have noPz2 (hna : ¬ G.Adj z2 a') (hnb : ¬ G.Adj z2 b') : False := by
                have hsub : G.neighborFinset z2 ∩ missed ⊆ insert z1 ({c1, c2} : Finset V) :=
                  neighSub z2 _ (by
                    intro y hy hadj
                    rcases which y hy with h | h | h | h | h | h
                    · exact (hna (h ▸ hadj)).elim
                    · exact (hnb (h ▸ hadj)).elim
                    · exact Finset.mem_insert.mpr (Or.inr
                        (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_insert.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2))))
                    · exact Finset.mem_insert.mpr (Or.inl h)
                    · exact ((h ▸ hadj).ne rfl).elim)
                have hw : z1 ∈ G.neighborFinset z2 ∩ missed :=
                  Finset.mem_inter.mpr ⟨(G.mem_neighborFinset z2 z1).mpr hz.symm, hz1M⟩
                have hrest : (G.neighborFinset z2 ∩ missed).erase z1 ⊆ ({c1, c2} : Finset V) := by
                  intro t ht
                  have ht1 := Finset.mem_erase.mp ht
                  rcases Finset.mem_insert.mp (hsub ht1.2) with hs | hs
                  · exact (ht1.1 hs).elim
                  · exact hs
                have hcardE : ((G.neighborFinset z2 ∩ missed).erase z1).card = 2 := by
                  rw [Finset.card_erase_of_mem hw, h3z2]
                have hsub' : (G.neighborFinset z2 ∩ missed).erase z1 ⊆
                    G.neighborFinset z2 ∩ ({c1, c2} : Finset V) := by
                  intro t ht
                  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase ht)).1, hrest ht⟩
                have hle := Finset.card_le_card hsub'
                have hC := leC z2 hz2in
                rw [hcardE] at hle
                omega
              have allFour (eaz1 : G.Adj a' z1) (eaz2 : G.Adj a' z2)
                  (ebz1 : G.Adj b' z1) (ebz2 : G.Adj b' z2) : False := by
                have setA : G.neighborFinset a' ∩ missed = ({z1, z2} : Finset V) :=
                  filled a' _ (twoSub a' z1 z2 eaz1 eaz2 hz1M hz2M)
                    (by rw [pairCard z1 z2 hz12, h2a'])
                have setB : G.neighborFinset b' ∩ missed = ({z1, z2} : Finset V) :=
                  filled b' _ (twoSub b' z1 z2 ebz1 ebz2 hz1M hz2M)
                    (by rw [pairCard z1 z2 hz12, h2b'])
                have setZ1 : G.neighborFinset z1 ∩ missed = ({a', b', z2} : Finset V) :=
                  filled z1 _ (threeSub z1 a' b' z2 eaz1.symm ebz1.symm hz ha'M hb'M hz2M)
                    (by rw [tripleCard a' b' z2 ha'b' (neZ2 a' ha'E).symm (neZ2 b' hb'E).symm, h3z1])
                have setZ2 : G.neighborFinset z2 ∩ missed = ({a', b', z1} : Finset V) :=
                  filled z2 _ (threeSub z2 a' b' z1 eaz2.symm ebz2.symm hz.symm ha'M hb'M hz1M)
                    (by rw [tripleCard a' b' z1 ha'b' (neZ1 a' ha'E).symm (neZ1 b' hb'E).symm, h3z2])
                have notZ (y : V) (hy : y ∈ ends) : y ∉ ({z1, z2} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact neZ1 y hy h.symm
                  · exact neZ2 y hy (Finset.mem_singleton.mp h).symm
                have notA (y : V) (h1 : y ≠ a') (h2 : y ≠ b') (h3 : y ≠ z2) :
                    y ∉ ({a', b', z2} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact h1 h
                  · rcases Finset.mem_insert.mp h with h | h
                    · exact h2 h
                    · exact h3 (Finset.mem_singleton.mp h)
                have notB (y : V) (h1 : y ≠ a') (h2 : y ≠ b') (h3 : y ≠ z1) :
                    y ∉ ({a', b', z1} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact h1 h
                  · rcases Finset.mem_insert.mp h with h | h
                    · exact h2 h
                    · exact h3 (Finset.mem_singleton.mp h)
                have na := absent a' c1 hc1M _ setA (notZ c1 hc1E)
                have nb := absent b' c1 hc1M _ setB (notZ c1 hc1E)
                have nz1 := absent z1 c1 hc1M _ setZ1
                  (notA c1 ha'c1.symm hb'c1.symm (neZ2 c1 hc1E).symm)
                have nz2 := absent z2 c1 hc1M _ setZ2
                  (notB c1 ha'c1.symm hb'c1.symm (neZ1 c1 hc1E).symm)
                have hsub := neighSub c1 ({c2} : Finset V) (by
                  intro y hy hadj
                  rcases which y hy with h | h | h | h | h | h
                  · exact (na ((h ▸ hadj).symm)).elim
                  · exact (nb ((h ▸ hadj).symm)).elim
                  · exact ((h ▸ hadj).ne rfl).elim
                  · exact (by rw [h]; exact Finset.mem_singleton_self c2)
                  · exact (nz1 ((h ▸ hadj).symm)).elim
                  · exact (nz2 ((h ▸ hadj).symm)).elim)
                have hle := Finset.card_le_card hsub
                rw [h2c1, Finset.card_singleton] at hle
                omega
              have branch3 (p q zp zf u w : V)
                  (hpM : p ∈ missed) (hqM : q ∈ missed)
                  (hzpM : zp ∈ missed) (hzfM : zf ∈ missed)
                  (hpE : p ∈ ends) (hqE : q ∈ ends)
                  (hzpOut : zp ∉ ends) (hzfOut : zf ∉ ends)
                  (huN : u ∈ N) (hwN : w ∈ N) (huw : u ≠ w)
                  (hp2 : (G.neighborFinset p ∩ missed).card = 2)
                  (hq2 : (G.neighborFinset q ∩ missed).card = 2)
                  (hzp3 : (G.neighborFinset zp ∩ missed).card = 3)
                  (hzf3 : (G.neighborFinset zf ∩ missed).card = 3)
                  (hpzp : G.Adj p zp) (hpf : G.Adj p zf) (hqzp : G.Adj q zp)
                  (hnqf : ¬ G.Adj q zf) (hzpf : G.Adj zp zf) (hpq : ¬ G.Adj p q)
                  (hpqne : p ≠ q) (hzne : zp ≠ zf)
                  (hpc1 : p ≠ c1) (hpc2 : p ≠ c2) (hqc1 : q ≠ c1) (hqc2 : q ≠ c2)
                  (hvu : G.Adj v u) (hup : G.Adj u p) (hvw : G.Adj v w) (hwq : G.Adj w q)
                  (hcover4 : ∀ y, y ∈ missed →
                    y = p ∨ y = q ∨ y = zp ∨ y = zf ∨ y = c1 ∨ y = c2) :
                  ∃ (k : ℕ) (w0 : V) (c0 : G.Walk w0 w0), 2 ≤ k ∧ c0.IsCycle ∧ c0.length = 2 ^ k := by
                have neOut (z : V) (hzout : z ∉ ends) (y : V) (hy : y ∈ ends) : z ≠ y :=
                  fun h => hzout (h ▸ hy)
                have setP : G.neighborFinset p ∩ missed = ({zp, zf} : Finset V) :=
                  filled p _ (twoSub p zp zf hpzp hpf hzpM hzfM)
                    (by rw [pairCard zp zf hzne, hp2])
                have setZp : G.neighborFinset zp ∩ missed = ({p, q, zf} : Finset V) :=
                  filled zp _ (threeSub zp p q zf hpzp.symm hqzp.symm hzpf hpM hqM hzfM)
                    (by rw [tripleCard p q zf hpqne (fun h => hzfOut (h ▸ hpE))
                        (fun h => hzfOut (h ▸ hqE)), hzp3])
                have notPair (y : V) (hy : y ∈ ends) : y ∉ ({zp, zf} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact hzpOut (h ▸ hy)
                  · exact hzfOut ((Finset.mem_singleton.mp h) ▸ hy)
                have notTriple (y : V) (h1 : y ≠ p) (h2 : y ≠ q) (h3 : y ≠ zf) :
                    y ∉ ({p, q, zf} : Finset V) := by
                  intro h
                  rcases Finset.mem_insert.mp h with h | h
                  · exact h1 h
                  · rcases Finset.mem_insert.mp h with h | h
                    · exact h2 h
                    · exact h3 (Finset.mem_singleton.mp h)
                have hKq : ({zp} : Finset V) ⊆ G.neighborFinset q ∩ missed := by
                  intro t ht
                  rw [Finset.mem_singleton.mp ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q zp).mpr hqzp, hzpM⟩
                have hcardq : (G.neighborFinset q ∩ missed).card = ({zp} : Finset V).card + 1 := by
                  rw [hq2, Finset.card_singleton]
                have hdisj1 : Disjoint ({zp} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rw [Finset.mem_singleton.mp ht] at hc
                  rcases Finset.mem_insert.mp hc with hc | hc
                  · exact hzpOut (hc ▸ hc1E)
                  · exact hzpOut ((Finset.mem_singleton.mp hc) ▸ hc2E)
                have hsubQ : G.neighborFinset q ∩ missed ⊆
                    ({zp} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub q _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact (hpq ((h ▸ hadj).symm)).elim
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_singleton_self zp))
                    · exact (hnqf (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inr
                        (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                have hzpp : zp ≠ p := fun h => hzpOut (h ▸ hpE)
                have hKz : ({zp, p} : Finset V) ⊆ G.neighborFinset zf ∩ missed :=
                  twoSub zf zp p hzpf.symm hpf.symm hzpM hpM
                have hcardz : (G.neighborFinset zf ∩ missed).card =
                    ({zp, p} : Finset V).card + 1 := by
                  rw [hzf3, pairCard zp p hzpp]
                have hdisj2 : Disjoint ({zp, p} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hzpOut (hc ▸ hc1E)
                    · exact hzpOut ((Finset.mem_singleton.mp hc) ▸ hc2E)
                  · rw [Finset.mem_singleton.mp ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hpc1 hc
                    · exact hpc2 (Finset.mem_singleton.mp hc)
                have hqzf : ¬ G.Adj zf q := fun h => hnqf h.symm
                have hsubF : G.neighborFinset zf ∩ missed ⊆
                    ({zp, p} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub zf _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self p))))
                    · exact (hqzf (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert_self zp ({p} : Finset V)))
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact Finset.mem_union.mpr (Or.inr
                        (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                obtain ⟨tb, htb, setQ⟩ := extra q hqM ({zp} : Finset V) hKq hcardq hsubQ hdisj1
                obtain ⟨tz, htz, setF⟩ := extra zf hzfM ({zp, p} : Finset V) hKz hcardz hsubF hdisj2
                rcases htb with htb | htb
                · rcases htz with htz | htz
                  · have setQ1 : G.neighborFinset q ∩ missed = insert c1 ({zp} : Finset V) := by
                      rw [htb] at setQ; exact setQ
                    have setF1 : G.neighborFinset zf ∩ missed = insert c1 ({zp, p} : Finset V) := by
                      rw [htz] at setF; exact setF
                    have np := absent p c2 hc2M _ setP (notPair c2 hc2E)
                    have nq := absent q c2 hc2M _ setQ1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12.symm h
                      · exact hzpOut ((Finset.mem_singleton.mp h).symm ▸ hc2E))
                    have nzp := absent zp c2 hc2M _ setZp
                      (notTriple c2 hpc2.symm hqc2.symm (neOut zf hzfOut c2 hc2E).symm)
                    have nzf := absent zf c2 hc2M _ setF1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12.symm h
                      · rcases Finset.mem_insert.mp h with h | h
                        · exact hzpOut (h.symm ▸ hc2E)
                        · exact hpc2 (Finset.mem_singleton.mp h).symm)
                    have hsub := neighSub c2 ({c1} : Finset V) (by
                      intro y hy hadj
                      rcases hcover4 y hy with h | h | h | h | h | h
                      · exact (np ((h ▸ hadj).symm)).elim
                      · exact (nq ((h ▸ hadj).symm)).elim
                      · exact (nzp ((h ▸ hadj).symm)).elim
                      · exact (nzf ((h ▸ hadj).symm)).elim
                      · exact (by rw [h]; exact Finset.mem_singleton_self c1)
                      · exact ((h ▸ hadj).ne rfl).elim)
                    have hle := Finset.card_le_card hsub
                    rw [h2c2, Finset.card_singleton] at hle
                    omega
                  · have setQ1 : G.neighborFinset q ∩ missed = insert c1 ({zp} : Finset V) := by
                      rw [htb] at setQ; exact setQ
                    have setF1 : G.neighborFinset zf ∩ missed = insert c2 ({zp, p} : Finset V) := by
                      rw [htz] at setF; exact setF
                    have hqc : G.Adj q c1 := edgeAt q c1 _ setQ1 (Finset.mem_insert_self c1 _)
                    have hzc : G.Adj zf c2 := edgeAt zf c2 _ setF1 (Finset.mem_insert_self c2 _)
                    have np := absent p c1 hc1M _ setP (notPair c1 hc1E)
                    have np2 := absent p c2 hc2M _ setP (notPair c2 hc2E)
                    have nzp1 := absent zp c1 hc1M _ setZp
                      (notTriple c1 hpc1.symm hqc1.symm (neOut zf hzfOut c1 hc1E).symm)
                    have nzp2 := absent zp c2 hc2M _ setZp
                      (notTriple c2 hpc2.symm hqc2.symm (neOut zf hzfOut c2 hc2E).symm)
                    have nzf1 := absent zf c1 hc1M _ setF1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12 h
                      · rcases Finset.mem_insert.mp h with h | h
                        · exact hzpOut (h.symm ▸ hc1E)
                        · exact hpc1 (Finset.mem_singleton.mp h).symm)
                    have nq2 := absent q c2 hc2M _ setQ1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12.symm h
                      · exact hzpOut ((Finset.mem_singleton.mp h).symm ▸ hc2E))
                    have hsubc := neighSub c1 ({q, c2} : Finset V) (by
                      intro y hy hadj
                      rcases hcover4 y hy with h | h | h | h | h | h
                      · exact (np ((h ▸ hadj).symm)).elim
                      · exact Finset.mem_insert.mpr (Or.inl h)
                      · exact (nzp1 ((h ▸ hadj).symm)).elim
                      · exact (nzf1 ((h ▸ hadj).symm)).elim
                      · exact ((h ▸ hadj).ne rfl).elim
                      · exact Finset.mem_insert.mpr (Or.inr (by rw [h]; exact Finset.mem_singleton_self c2)))
                    have hqmem : q ∈ G.neighborFinset c1 ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c1 q).mpr hqc.symm, hqM⟩
                    have hrest : ((G.neighborFinset c1 ∩ missed).erase q).card = 1 := by
                      rw [Finset.card_erase_of_mem hqmem, h2c1]
                    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hrest
                    have htmem : t ∈ (G.neighborFinset c1 ∩ missed).erase q := by
                      rw [ht]; exact Finset.mem_singleton_self t
                    have ht1 := Finset.mem_erase.mp htmem
                    have htS := hsubc ht1.2
                    rcases Finset.mem_insert.mp htS with hs | hs
                    · exact (ht1.1 hs).elim
                    · have htc : t = c2 := Finset.mem_singleton.mp hs
                      have htadj : G.Adj c1 t :=
                        (G.mem_neighborFinset c1 t).mp (Finset.mem_inter.mp ht1.2).1
                      have hcc : G.Adj c1 c2 := htc ▸ htadj
                      exact give8 hvu hup hpf hzc hcc.symm hqc.symm hwq.symm hvw.symm
                        (neVM p hpM) (neVM zf hzfM) (neVM c2 hc2M) (neVM c1 hc1M) (neVM q hqM)
                        (neNM u zf huN hzfM) (neNM u c2 huN hc2M) (neNM u c1 huN hc1M)
                        (neNM u q huN hqM) huw
                        hpc2 hpc1 hpqne (neNM w p hwN hpM).symm
                        (neOut zf hzfOut c1 hc1E) (neOut zf hzfOut q hqE) (neNM w zf hwN hzfM).symm
                        hqc2.symm (neNM w c2 hwN hc2M).symm
                        (neNM w c1 hwN hc1M).symm
                · rcases htz with htz | htz
                  · have setQ1 : G.neighborFinset q ∩ missed = insert c2 ({zp} : Finset V) := by
                      rw [htb] at setQ; exact setQ
                    have setF1 : G.neighborFinset zf ∩ missed = insert c1 ({zp, p} : Finset V) := by
                      rw [htz] at setF; exact setF
                    have hqc : G.Adj q c2 := edgeAt q c2 _ setQ1 (Finset.mem_insert_self c2 _)
                    have hzc : G.Adj zf c1 := edgeAt zf c1 _ setF1 (Finset.mem_insert_self c1 _)
                    have np := absent p c2 hc2M _ setP (notPair c2 hc2E)
                    have nzp2 := absent zp c2 hc2M _ setZp
                      (notTriple c2 hpc2.symm hqc2.symm (neOut zf hzfOut c2 hc2E).symm)
                    have nzf2 := absent zf c2 hc2M _ setF1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12.symm h
                      · rcases Finset.mem_insert.mp h with h | h
                        · exact hzpOut (h.symm ▸ hc2E)
                        · exact hpc2 (Finset.mem_singleton.mp h).symm)
                    have nq1 := absent q c1 hc1M _ setQ1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12 h
                      · exact hzpOut ((Finset.mem_singleton.mp h).symm ▸ hc1E))
                    have hsubc := neighSub c2 ({q, c1} : Finset V) (by
                      intro y hy hadj
                      rcases hcover4 y hy with h | h | h | h | h | h
                      · exact (np ((h ▸ hadj).symm)).elim
                      · exact Finset.mem_insert.mpr (Or.inl h)
                      · exact (nzp2 ((h ▸ hadj).symm)).elim
                      · exact (nzf2 ((h ▸ hadj).symm)).elim
                      · exact Finset.mem_insert.mpr (Or.inr (by rw [h]; exact Finset.mem_singleton_self c1))
                      · exact ((h ▸ hadj).ne rfl).elim)
                    have hqmem : q ∈ G.neighborFinset c2 ∩ missed :=
                      Finset.mem_inter.mpr ⟨(G.mem_neighborFinset c2 q).mpr hqc.symm, hqM⟩
                    have hrest : ((G.neighborFinset c2 ∩ missed).erase q).card = 1 := by
                      rw [Finset.card_erase_of_mem hqmem, h2c2]
                    obtain ⟨t, ht⟩ := Finset.card_eq_one.mp hrest
                    have htmem : t ∈ (G.neighborFinset c2 ∩ missed).erase q := by
                      rw [ht]; exact Finset.mem_singleton_self t
                    have ht1 := Finset.mem_erase.mp htmem
                    have htS := hsubc ht1.2
                    rcases Finset.mem_insert.mp htS with hs | hs
                    · exact (ht1.1 hs).elim
                    · have htc : t = c1 := Finset.mem_singleton.mp hs
                      have htadj : G.Adj c2 t :=
                        (G.mem_neighborFinset c2 t).mp (Finset.mem_inter.mp ht1.2).1
                      have hcc : G.Adj c2 c1 := htc ▸ htadj
                      exact give8 hvu hup hpf hzc hcc.symm hqc.symm hwq.symm hvw.symm
                        (neVM p hpM) (neVM zf hzfM) (neVM c1 hc1M) (neVM c2 hc2M) (neVM q hqM)
                        (neNM u zf huN hzfM) (neNM u c1 huN hc1M) (neNM u c2 huN hc2M)
                        (neNM u q huN hqM) huw
                        hpc1 hpc2 hpqne (neNM w p hwN hpM).symm
                        (neOut zf hzfOut c2 hc2E) (neOut zf hzfOut q hqE) (neNM w zf hwN hzfM).symm
                        hqc1.symm (neNM w c1 hwN hc1M).symm
                        (neNM w c2 hwN hc2M).symm
                  · have setQ1 : G.neighborFinset q ∩ missed = insert c2 ({zp} : Finset V) := by
                      rw [htb] at setQ; exact setQ
                    have setF1 : G.neighborFinset zf ∩ missed = insert c2 ({zp, p} : Finset V) := by
                      rw [htz] at setF; exact setF
                    have np := absent p c1 hc1M _ setP (notPair c1 hc1E)
                    have nq := absent q c1 hc1M _ setQ1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12 h
                      · exact hzpOut ((Finset.mem_singleton.mp h).symm ▸ hc1E))
                    have nzp := absent zp c1 hc1M _ setZp
                      (notTriple c1 hpc1.symm hqc1.symm (neOut zf hzfOut c1 hc1E).symm)
                    have nzf := absent zf c1 hc1M _ setF1 (by
                      intro h
                      rcases Finset.mem_insert.mp h with h | h
                      · exact hc12 h
                      · rcases Finset.mem_insert.mp h with h | h
                        · exact hzpOut (h.symm ▸ hc1E)
                        · exact hpc1 (Finset.mem_singleton.mp h).symm)
                    have hsub := neighSub c1 ({c2} : Finset V) (by
                      intro y hy hadj
                      rcases hcover4 y hy with h | h | h | h | h | h
                      · exact (np ((h ▸ hadj).symm)).elim
                      · exact (nq ((h ▸ hadj).symm)).elim
                      · exact (nzp ((h ▸ hadj).symm)).elim
                      · exact (nzf ((h ▸ hadj).symm)).elim
                      · exact ((h ▸ hadj).ne rfl).elim
                      · exact (by rw [h]; exact Finset.mem_singleton_self c2))
                    have hle := Finset.card_le_card hsub
                    rw [h2c1, Finset.card_singleton] at hle
                    omega
              have branch2 (p q zp zq u w : V)
                  (hpM : p ∈ missed) (hqM : q ∈ missed)
                  (hzpM : zp ∈ missed) (hzqM : zq ∈ missed)
                  (hpE : p ∈ ends) (hqE : q ∈ ends)
                  (hzpOut : zp ∉ ends) (hzqOut : zq ∉ ends)
                  (huN : u ∈ N) (hwN : w ∈ N) (huw : u ≠ w)
                  (hp2 : (G.neighborFinset p ∩ missed).card = 2)
                  (hq2 : (G.neighborFinset q ∩ missed).card = 2)
                  (hzp3 : (G.neighborFinset zp ∩ missed).card = 3)
                  (hzq3 : (G.neighborFinset zq ∩ missed).card = 3)
                  (hpzp : G.Adj p zp) (hqzq : G.Adj q zq)
                  (hnpz : ¬ G.Adj p zq) (hnqz : ¬ G.Adj q zp)
                  (hzpq : G.Adj zp zq) (hpq : ¬ G.Adj p q)
                  (hpqne : p ≠ q) (hzne : zp ≠ zq)
                  (hpc1 : p ≠ c1) (hpc2 : p ≠ c2) (hqc1 : q ≠ c1) (hqc2 : q ≠ c2)
                  (hvu : G.Adj v u) (hup : G.Adj u p) (hvw : G.Adj v w) (hwq : G.Adj w q)
                  (huwA : G.Adj u w)
                  (hcover4 : ∀ y, y ∈ missed →
                    y = p ∨ y = q ∨ y = zp ∨ y = zq ∨ y = c1 ∨ y = c2) :
                  ∃ (k : ℕ) (w0 : V) (c0 : G.Walk w0 w0), 2 ≤ k ∧ c0.IsCycle ∧ c0.length = 2 ^ k := by
                have neOut (z : V) (hzout : z ∉ ends) (y : V) (hy : y ∈ ends) : z ≠ y :=
                  fun h => hzout (h ▸ hy)
                have hpzpne : p ≠ zp := fun h => hzpOut (h ▸ hpE)
                have hpzqne : p ≠ zq := fun h => hzqOut (h ▸ hpE)
                have hqzpne : q ≠ zp := fun h => hzpOut (h ▸ hqE)
                have hqzqne : q ≠ zq := fun h => hzqOut (h ▸ hqE)
                have hzpc1 : zp ≠ c1 := neOut zp hzpOut c1 hc1E
                have hzpc2 : zp ≠ c2 := neOut zp hzpOut c2 hc2E
                have hzqc1 : zq ≠ c1 := neOut zq hzqOut c1 hc1E
                have hzqc2 : zq ≠ c2 := neOut zq hzqOut c2 hc2E
                have hnzp : ¬ G.Adj zp q := fun h => hnqz h.symm
                have hnzq : ¬ G.Adj zq p := fun h => hnpz h.symm
                have hKp : ({zp} : Finset V) ⊆ G.neighborFinset p ∩ missed := by
                  intro t ht
                  rw [Finset.mem_singleton.mp ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset p zp).mpr hpzp, hzpM⟩
                have hKq : ({zq} : Finset V) ⊆ G.neighborFinset q ∩ missed := by
                  intro t ht
                  rw [Finset.mem_singleton.mp ht]
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset q zq).mpr hqzq, hzqM⟩
                have hKZp : ({zq, p} : Finset V) ⊆ G.neighborFinset zp ∩ missed :=
                  twoSub zp zq p hzpq hpzp.symm hzqM hpM
                have hKZq : ({zp, q} : Finset V) ⊆ G.neighborFinset zq ∩ missed :=
                  twoSub zq zp q hzpq.symm hqzq.symm hzpM hqM
                have hcardp : (G.neighborFinset p ∩ missed).card = ({zp} : Finset V).card + 1 := by
                  rw [hp2, Finset.card_singleton]
                have hcardq : (G.neighborFinset q ∩ missed).card = ({zq} : Finset V).card + 1 := by
                  rw [hq2, Finset.card_singleton]
                have hcardZp : (G.neighborFinset zp ∩ missed).card = ({zq, p} : Finset V).card + 1 := by
                  rw [hzp3, pairCard zq p hpzqne.symm]
                have hcardZq : (G.neighborFinset zq ∩ missed).card = ({zp, q} : Finset V).card + 1 := by
                  rw [hzq3, pairCard zp q hqzpne.symm]
                have hdisjP : Disjoint ({zp} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rw [Finset.mem_singleton.mp ht] at hc
                  rcases Finset.mem_insert.mp hc with hc | hc
                  · exact hzpc1 hc
                  · exact hzpc2 (Finset.mem_singleton.mp hc)
                have hdisjQ : Disjoint ({zq} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rw [Finset.mem_singleton.mp ht] at hc
                  rcases Finset.mem_insert.mp hc with hc | hc
                  · exact hzqc1 hc
                  · exact hzqc2 (Finset.mem_singleton.mp hc)
                have hdisjZp : Disjoint ({zq, p} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hzqc1 hc
                    · exact hzqc2 (Finset.mem_singleton.mp hc)
                  · rw [Finset.mem_singleton.mp ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hpc1 hc
                    · exact hpc2 (Finset.mem_singleton.mp hc)
                have hdisjZq : Disjoint ({zp, q} : Finset V) ({c1, c2} : Finset V) := by
                  rw [Finset.disjoint_left]
                  intro t ht hc
                  rcases Finset.mem_insert.mp ht with ht | ht
                  · rw [ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hzpc1 hc
                    · exact hzpc2 (Finset.mem_singleton.mp hc)
                  · rw [Finset.mem_singleton.mp ht] at hc
                    rcases Finset.mem_insert.mp hc with hc | hc
                    · exact hqc1 hc
                    · exact hqc2 (Finset.mem_singleton.mp hc)
                have hsubP : G.neighborFinset p ∩ missed ⊆ ({zp} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub p _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact (hpq (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_singleton_self zp))
                    · exact (hnpz (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                have hsubQ : G.neighborFinset q ∩ missed ⊆ ({zq} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub q _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact (hpq ((h ▸ hadj).symm)).elim
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact (hnqz (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_singleton_self zq))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                have hsubZp : G.neighborFinset zp ∩ missed ⊆ ({zq, p} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub zp _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self p))))
                    · exact (hnzp (h ▸ hadj)).elim
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert_self zq ({p} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                have hsubZq : G.neighborFinset zq ∩ missed ⊆ ({zp, q} : Finset V) ∪ ({c1, c2} : Finset V) :=
                  neighSub zq _ (by
                    intro y hy hadj
                    rcases hcover4 y hy with h | h | h | h | h | h
                    · exact (hnzq (h ▸ hadj)).elim
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self q))))
                    · exact Finset.mem_union.mpr (Or.inl (by rw [h]; exact Finset.mem_insert_self zp ({q} : Finset V)))
                    · exact ((h ▸ hadj).ne rfl).elim
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert_self c1 ({c2} : Finset V)))
                    · exact Finset.mem_union.mpr (Or.inr (by rw [h]; exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self c2)))))
                obtain ⟨tp, htp, setP⟩ := extra p hpM ({zp} : Finset V) hKp hcardp hsubP hdisjP
                obtain ⟨tq, htq, setQ⟩ := extra q hqM ({zq} : Finset V) hKq hcardq hsubQ hdisjQ
                obtain ⟨tzp, htzp, setZp⟩ := extra zp hzpM ({zq, p} : Finset V) hKZp hcardZp hsubZp hdisjZp
                obtain ⟨tzq, htzq, setZq⟩ := extra zq hzqM ({zp, q} : Finset V) hKZq hcardZq hsubZq hdisjZq
                have onC {x : V} {K : Finset V} {tx : V} (ci : V) (hx : tx = ci)
                    (hset : G.neighborFinset x ∩ missed = insert tx K) : G.Adj x ci := by
                      rw [hx] at hset
                      exact edgeAt x ci (insert ci K) hset (Finset.mem_insert_self ci K)
                have heavy (ci : V) (hci : (G.neighborFinset ci ∩ missed).card = 2)
                    (x y z : V) (hx : G.Adj ci x) (hy : G.Adj ci y) (hz0 : G.Adj ci z)
                    (hxM : x ∈ missed) (hyM : y ∈ missed) (hzM : z ∈ missed)
                    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : False := by
                      have hle := Finset.card_le_card (threeSub ci x y z hx hy hz0 hxM hyM hzM)
                      rw [hci, tripleCard x y z hxy hxz hyz] at hle
                      omega
                have cycleA (ci cj : V) (hciM : ci ∈ missed) (hcjM : cj ∈ missed) (hcij : ci ≠ cj)
                    (hpci : G.Adj p ci) (hcizp : G.Adj ci zp) (hzqcj : G.Adj zq cj) (hcjq : G.Adj cj q)
                    (hpcj : p ≠ cj) (hzpcj : zp ≠ cj) (hzqci : zq ≠ ci) (hqci : q ≠ ci) :
                    ∃ (k : ℕ) (w0 : V) (c0 : G.Walk w0 w0),
                      2 ≤ k ∧ c0.IsCycle ∧ c0.length = 2 ^ k :=
                  give8 hup hpci hcizp hzpq hzqcj hcjq hwq.symm huwA.symm
                    (neNM u ci huN hciM) (neNM u zp huN hzpM) (neNM u zq huN hzqM)
                    (neNM u cj huN hcjM) (neNM u q huN hqM)
                    hpzpne hpzqne hpcj hpqne (neNM w p hwN hpM).symm
                    hzqci.symm hcij hqci.symm (neNM w ci hwN hciM).symm
                    hzpcj hqzpne.symm (neNM w zp hwN hzpM).symm
                    hqzqne.symm (neNM w zq hwN hzqM).symm
                    (neNM w cj hwN hcjM).symm
                have cycleB (cj : V) (hcjM : cj ∈ missed)
                    (hzpcj : G.Adj zp cj) (hcjzq : G.Adj cj zq)
                    (hpcj : p ≠ cj) (hqj : q ≠ cj) :
                    ∃ (k : ℕ) (w0 : V) (c0 : G.Walk w0 w0),
                      2 ≤ k ∧ c0.IsCycle ∧ c0.length = 2 ^ k :=
                  give8 hvu hup hpzp hzpcj hcjzq hqzq.symm hwq.symm hvw.symm
                    (neVM p hpM) (neVM zp hzpM) (neVM cj hcjM) (neVM zq hzqM) (neVM q hqM)
                    (neNM u zp huN hzpM) (neNM u cj huN hcjM) (neNM u zq huN hzqM)
                    (neNM u q huN hqM) huw
                    hpcj hpzqne hpqne (neNM w p hwN hpM).symm
                    hzne hqzpne.symm (neNM w zp hwN hzpM).symm
                    hqj.symm (neNM w cj hwN hcjM).symm
                    (neNM w zq hwN hzqM).symm
                have cycleC (ci : V) (hpci : G.Adj p ci) (hcizq : G.Adj ci zq) (hzpci : zp ≠ ci) :
                    ∃ (k : ℕ) (w0 : V) (c0 : G.Walk w0 w0),
                      2 ≤ k ∧ c0.IsCycle ∧ c0.length = 2 ^ k :=
                  give4 hpzp.symm hpci hcizq hzpq.symm hzpci hpzqne
                rcases htp with htp | htp
                · rcases htzp with htzp | htzp
                  · rcases htq with htq | htq
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c1 htp setP
                        have hzx := onC c1 htzp setZp
                        have hqx := onC c1 htq setQ
                        exact (heavy c1 h2c1 p zp q hpx.symm hzx.symm hqx.symm hpM hzpM hqM
                          hpzpne hpqne hqzpne.symm).elim
                      · have hpx := onC c1 htp setP
                        have hzx := onC c1 htzp setZp
                        have hqx := onC c1 htq setQ
                        exact (heavy c1 h2c1 p zp q hpx.symm hzx.symm hqx.symm hpM hzpM hqM
                          hpzpne hpqne hqzpne.symm).elim
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c1 htp setP
                        have hzx := onC c1 htzp setZp
                        have hqx := onC c1 htzq setZq
                        exact (heavy c1 h2c1 p zp zq hpx.symm hzx.symm hqx.symm hpM hzpM hzqM
                          hpzpne hpzqne hzne).elim
                      · have hpx := onC c1 htp setP
                        have hzx := onC c1 htzp setZp
                        have hqx := onC c2 htq setQ
                        have hzxq := onC c2 htzq setZq
                        exact cycleA c1 c2 hc1M hc2M hc12 hpx hzx.symm hzxq hqx.symm
                          hpc2 hzpc2 hzqc1 hqc1
                  · rcases htq with htq | htq
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c1 htp setP
                        have hqx := onC c1 htq setQ
                        have hzxq := onC c1 htzq setZq
                        exact (heavy c1 h2c1 p q zq hpx.symm hqx.symm hzxq.symm hpM hqM hzqM
                          hpqne hpzqne hqzqne).elim
                      · have hpx := onC c1 htp setP
                        have hzx := onC c2 htzp setZp
                        have hqx := onC c1 htq setQ
                        have hzxq := onC c2 htzq setZq
                        exact cycleB c2 hc2M hzx hzxq.symm hpc2 hqc2
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c1 htp setP
                        have hzxq := onC c1 htzq setZq
                        exact cycleC c1 hpx hzxq.symm hzpc1
                      · have hzx := onC c2 htzp setZp
                        have hqx := onC c2 htq setQ
                        have hzxq := onC c2 htzq setZq
                        exact (heavy c2 h2c2 zp q zq hzx.symm hqx.symm hzxq.symm hzpM hqM hzqM
                          hqzpne.symm hzne hqzqne).elim
                · rcases htzp with htzp | htzp
                  · rcases htq with htq | htq
                    · rcases htzq with htzq | htzq
                      · have hzx := onC c1 htzp setZp
                        have hqx := onC c1 htq setQ
                        have hzxq := onC c1 htzq setZq
                        exact (heavy c1 h2c1 zp q zq hzx.symm hqx.symm hzxq.symm hzpM hqM hzqM
                          hqzpne.symm hzne hqzqne).elim
                      · have hpx := onC c2 htp setP
                        have hzxq := onC c2 htzq setZq
                        exact cycleC c2 hpx hzxq.symm hzpc2
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c2 htp setP
                        have hzx := onC c1 htzp setZp
                        have hqx := onC c2 htq setQ
                        have hzxq := onC c1 htzq setZq
                        exact cycleB c1 hc1M hzx hzxq.symm hpc1 hqc1
                      · have hpx := onC c2 htp setP
                        have hqx := onC c2 htq setQ
                        have hzxq := onC c2 htzq setZq
                        exact (heavy c2 h2c2 p q zq hpx.symm hqx.symm hzxq.symm hpM hqM hzqM
                          hpqne hpzqne hqzqne).elim
                  · rcases htq with htq | htq
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c2 htp setP
                        have hzx := onC c2 htzp setZp
                        have hqx := onC c1 htq setQ
                        have hzxq := onC c1 htzq setZq
                        exact cycleA c2 c1 hc2M hc1M hc12.symm hpx hzx.symm hzxq hqx.symm
                          hpc1 hzpc1 hzqc2 hqc2
                      · have hpx := onC c2 htp setP
                        have hzx := onC c2 htzp setZp
                        have hzxq := onC c2 htzq setZq
                        exact (heavy c2 h2c2 p zp zq hpx.symm hzx.symm hzxq.symm hpM hzpM hzqM
                          hpzpne hpzqne hzne).elim
                    · rcases htzq with htzq | htzq
                      · have hpx := onC c2 htp setP
                        have hzx := onC c2 htzp setZp
                        have hqx := onC c2 htq setQ
                        exact (heavy c2 h2c2 p zp q hpx.symm hzx.symm hqx.symm hpM hzpM hqM
                          hpzpne hpqne hqzpne.symm).elim
                      · have hpx := onC c2 htp setP
                        have hzx := onC c2 htzp setZp
                        have hqx := onC c2 htq setQ
                        exact (heavy c2 h2c2 p zp q hpx.symm hzx.symm hqx.symm hpM hzpM hqM
                          hpzpne hpqne hqzpne.symm).elim
              by_cases haz1 : G.Adj a' z1
              · by_cases haz2 : G.Adj a' z2
                · by_cases hbz1 : G.Adj b' z1
                  · by_cases hbz2 : G.Adj b' z2
                    · exact (allFour haz1 haz2 hbz1 hbz2).elim
                    · exact branch3 a' b' z1 z2 a b ha'M hb'M hz1M hz2M ha'E hb'E hz1out hz2out
                        haN hbN hba.symm h2a' h2b' h3z1 h3z2 haz1 haz2 hbz1 hbz2 hz hab' ha'b' hz12
                        ha'c1 ha'c2 hb'c1 hb'c2 hva haa' hvb hbb' cover_ab12
                  · by_cases hbz2 : G.Adj b' z2
                    · exact branch3 a' b' z2 z1 a b ha'M hb'M hz2M hz1M ha'E hb'E hz2out hz1out
                        haN hbN hba.symm h2a' h2b' h3z2 h3z1 haz2 haz1 hbz2 hbz1 hz.symm hab' ha'b'
                        hz12.symm ha'c1 ha'c2 hb'c1 hb'c2 hva haa' hvb hbb' cover_ab21
                    · exact (noZb hbz1 hbz2).elim
                · by_cases hbz1 : G.Adj b' z1
                  · by_cases hbz2 : G.Adj b' z2
                    · exact branch3 b' a' z1 z2 b a hb'M ha'M hz1M hz2M hb'E ha'E hz1out hz2out
                        hbN haN hba h2b' h2a' h3z1 h3z2 hbz1 hbz2 haz1 haz2 hz habSym ha'b'.symm hz12
                        hb'c1 hb'c2 ha'c1 ha'c2 hvb hbb' hva haa' cover_ba12
                    · exact (noPz2 (fun h => haz2 h.symm) (fun h => hbz2 h.symm)).elim
                  · by_cases hbz2 : G.Adj b' z2
                    · exact branch2 a' b' z1 z2 a b ha'M hb'M hz1M hz2M ha'E hb'E hz1out hz2out
                        haN hbN hba.symm h2a' h2b' h3z1 h3z2 haz1 hbz2 haz2 hbz1 hz hab' ha'b' hz12
                        ha'c1 ha'c2 hb'c1 hb'c2 hva haa' hvb hbb' hab cover_ab12
                    · exact (noZb hbz1 hbz2).elim
              · by_cases haz2 : G.Adj a' z2
                · by_cases hbz1 : G.Adj b' z1
                  · by_cases hbz2 : G.Adj b' z2
                    · exact branch3 b' a' z2 z1 b a hb'M ha'M hz2M hz1M hb'E ha'E hz2out hz1out
                        hbN haN hba h2b' h2a' h3z2 h3z1 hbz2 hbz1 haz2 haz1 hz.symm habSym ha'b'.symm
                        hz12.symm hb'c1 hb'c2 ha'c1 ha'c2 hvb hbb' hva haa' cover_ba21
                    · exact branch2 a' b' z2 z1 a b ha'M hb'M hz2M hz1M ha'E hb'E hz2out hz1out
                        haN hbN hba.symm h2a' h2b' h3z2 h3z1 haz2 hbz1 haz1 hbz2 hz.symm hab' ha'b'
                        hz12.symm ha'c1 ha'c2 hb'c1 hb'c2 hva haa' hvb hbb' hab cover_ab21
                  · by_cases hbz2 : G.Adj b' z2
                    · exact (noPz1 (fun h => haz1 h.symm) (fun h => hbz1 h.symm)).elim
                    · exact (noZb hbz1 hbz2).elim
                · exact (noZa haz1 haz2).elim
            · have hzsym : ¬ G.Adj z2 z1 := fun h => hz h.symm
              obtain ⟨ha'z1, hb'z1⟩ := linkBoth z1 hz1M (subZ1 hz) h3z1 (notBoth z1 hz1in)
              obtain ⟨ha'z2, hb'z2⟩ := linkBoth z2 hz2M (subZ2 hzsym) h3z2 (notBoth z2 hz2in)
              exact give4 ha'z1.symm hb'z1 hb'z2.symm ha'z2 ha'b' hz12

lemma cycle_eleven_degree_five (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : G.degree v = 5) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hNeq : N = G.neighborFinset v := rfl
  have hN : N.card = 5 := by rw [hNeq, card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 5 := by
    have hraw : missed.card = 11 - 1 - 5 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm (by rwa [hNeq] at h2)
  · push Not at hhit
    have hits_le (t : V) (ht : t ∈ missed) : (G.neighborFinset t ∩ N).card ≤ 1 := by
      have hnot := hhit t ht
      omega
    by_cases htwoN : ∃ d ∈ N, 2 ≤ (G.neighborFinset d ∩ N).card
    · obtain ⟨d, hdN, h2⟩ := htwoN
      have hdv : G.Adj v d := (G.mem_neighborFinset v d).mp hdN
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset d ∩ N).card)
      have hresta : 0 < ((G.neighborFinset d ∩ N).erase a).card := by
        rw [Finset.card_erase_of_mem ha]; omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp hresta
      have ha' := Finset.mem_inter.mp ha
      have hb' := Finset.mem_inter.mp (Finset.mem_of_mem_erase hb)
      have hab : a ≠ b := (Finset.mem_erase.mp hb).1.symm
      have hae : G.Adj d a := (G.mem_neighborFinset d a).mp ha'.1
      have hbe : G.Adj d b := (G.mem_neighborFinset d b).mp hb'.1
      have hav : G.Adj v a := (G.mem_neighborFinset v a).mp ha'.2
      have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp hb'.2
      obtain ⟨cyc, hcyc, hlen⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hav hae.symm hbe hbv.symm hdv.ne hab
      exact of_cycle4 hcyc hlen
    · push Not at htwoN
      have hleN (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card ≤ 1 := by
        have hnot := htwoN d hd
        omega
      have deg_parts (d : V) (hd : d ∈ N) :
          G.degree d = 1 + (G.neighborFinset d ∩ N).card +
            (G.neighborFinset d ∩ missed).card := by
        have hvN : v ∉ N := by
          intro hvv
          exact ((G.mem_neighborFinset v v).mp hvv).ne rfl
        have hvM : v ∉ missed := by
          intro hvm
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hvm).1).1 rfl
        have hdisj : Disjoint (G.neighborFinset d ∩ N) (G.neighborFinset d ∩ missed) := by
          rw [Finset.disjoint_left]
          intro t ht hm
          exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp hm).2).2 (Finset.mem_inter.mp ht).2
        have hvU : v ∉ (G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed) := by
          intro h
          rcases Finset.mem_union.mp h with h | h
          · exact hvN (Finset.mem_inter.mp h).2
          · exact hvM (Finset.mem_inter.mp h).2
        have hunion : G.neighborFinset d =
            insert v ((G.neighborFinset d ∩ N) ∪ (G.neighborFinset d ∩ missed)) := by
          ext t
          constructor
          · intro ht
            by_cases htv : t = v
            · exact Finset.mem_insert.mpr (Or.inl htv)
            · by_cases htN : t ∈ N
              · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                  (Or.inl (Finset.mem_inter.mpr ⟨ht, htN⟩))))
              · have htm : t ∈ missed :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨htv, Finset.mem_univ t⟩, htN⟩
                exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr
                  (Or.inr (Finset.mem_inter.mpr ⟨ht, htm⟩))))
          · intro ht
            rcases Finset.mem_insert.mp ht with htv | ht
            · rw [htv]
              exact (G.mem_neighborFinset d v).mpr ((G.mem_neighborFinset v d).mp hd).symm
            · rcases Finset.mem_union.mp ht with ht | ht
              · exact (Finset.mem_inter.mp ht).1
              · exact (Finset.mem_inter.mp ht).1
        have hcardu := congrArg Finset.card hunion
        rw [Finset.card_insert_of_notMem hvU, Finset.card_union_of_disjoint hdisj,
          card_neighborFinset_eq_degree] at hcardu
        omega
      have edge_swap :
          ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
            ∑ x ∈ missed, (G.neighborFinset x ∩ N).card := by
        have left_sum (d : V) :
            (G.neighborFinset d ∩ missed).card =
              ∑ x ∈ missed, if G.Adj d x then (1 : ℕ) else 0 := by
          have hfilter :
              (G.neighborFinset d ∩ missed).card =
                (missed.filter fun x => G.Adj d x).card := by
            apply congrArg Finset.card
            ext x
            simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
            exact and_comm
          rw [hfilter]
          exact (Finset.sum_boole (fun x => G.Adj d x) missed).symm
        have right_sum (x : V) :
            (G.neighborFinset x ∩ N).card =
              ∑ d ∈ N, if G.Adj x d then (1 : ℕ) else 0 := by
          have hfilter :
              (G.neighborFinset x ∩ N).card =
                (N.filter fun d => G.Adj x d).card := by
            apply congrArg Finset.card
            ext d
            simp only [Finset.mem_filter, Finset.mem_inter, G.mem_neighborFinset]
            exact and_comm
          rw [hfilter]
          exact (Finset.sum_boole (fun d => G.Adj x d) N).symm
        have hflip (a b : V) :
            (if G.Adj a b then (1 : ℕ) else 0) = (if G.Adj b a then 1 else 0) := by
          by_cases h : G.Adj a b
          · simp [h, h.symm]
          · have hba : ¬ G.Adj b a := fun hba => h hba.symm
            simp [h, hba]
        rw [show ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
            ∑ d ∈ N, ∑ x ∈ missed, if G.Adj d x then (1 : ℕ) else 0 by
          apply Finset.sum_congr rfl
          intro d _
          exact left_sum d]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro x hx
        rw [right_sum x]
        apply Finset.sum_congr rfl
        intro d _
        exact hflip d x
      let H := G.induce (N : Set V)
      have hdegH (d : {x // x ∈ (N : Set V)}) :
          H.degree d = (G.neighborFinset d.val ∩ N).card := by
        rw [← card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun (x : {y // y ∈ (N : Set V)}) (_ : x ∈ H.neighborFinset d) =>
          x.val)
        · intro x hx
          have hadj : G.Adj d.val x.val := (H.mem_neighborFinset d x).mp hx
          exact Finset.mem_inter.mpr
            ⟨(G.mem_neighborFinset d.val x.val).mpr hadj, x.prop⟩
        · intro x _ y _ h
          exact Subtype.ext h
        · intro a ha
          have ha' := Finset.mem_inter.mp ha
          have hadj : G.Adj d.val a := (G.mem_neighborFinset d.val a).mp ha'.1
          exact ⟨⟨a, ha'.2⟩, (H.mem_neighborFinset d ⟨a, ha'.2⟩).mpr hadj, rfl⟩
      have hsumN : ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 2 * H.edgeFinset.card := by
        have hsumH := H.sum_degrees_eq_twice_card_edges
        rw [← hsumH]
        symm
        apply Finset.sum_bij'
          (fun (d : {x // x ∈ (N : Set V)}) (_ : d ∈ Finset.univ) => d.val)
          (fun (a : V) (ha : a ∈ N) => (⟨a, ha⟩ : {x // x ∈ (N : Set V)}))
          (fun d _ => d.prop)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ => Subtype.ext rfl)
          (fun _ _ => rfl)
          (fun d _ => hdegH d)
      have hlow (d : V) (hd : d ∈ N) :
          2 - (G.neighborFinset d ∩ N).card ≤ (G.neighborFinset d ∩ missed).card := by
        have hdegd := deg_parts d hd
        have hmin := hdeg.trans (G.minDegree_le_degree d)
        have hle := hleN d hd
        omega
      have hge : ∑ d ∈ N, (2 - (G.neighborFinset d ∩ N).card) ≤
          ∑ d ∈ N, (G.neighborFinset d ∩ missed).card :=
        Finset.sum_le_sum fun d hd => hlow d hd
      have hpoint (d : V) (hd : d ∈ N) :
          (2 - (G.neighborFinset d ∩ N).card) + (G.neighborFinset d ∩ N).card = 2 := by
        have hle := hleN d hd
        omega
      have hsplit : ∑ d ∈ N, (2 - (G.neighborFinset d ∩ N).card) +
          ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 10 := by
        have hsum2 : ∑ d ∈ N, ((2 - (G.neighborFinset d ∩ N).card) +
            (G.neighborFinset d ∩ N).card) = ∑ d ∈ N, (2 : ℕ) :=
          Finset.sum_congr rfl hpoint
        rw [Finset.sum_add_distrib] at hsum2
        rw [hsum2]
        rw [Finset.sum_const, hN]
        norm_num
      have hmiss_le : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card ≤ 5 := by
        rw [edge_swap]
        have hle : ∑ x ∈ missed, (G.neighborFinset x ∩ N).card ≤ ∑ x ∈ missed, (1 : ℕ) :=
          Finset.sum_le_sum fun x hx => hits_le x hx
        have hone : ∑ x ∈ missed, (1 : ℕ) = 5 := by
          rw [Finset.sum_const, hM]
          norm_num
        omega
      have hN_le : ∑ d ∈ N, (G.neighborFinset d ∩ N).card ≤ 5 := by
        have hle : ∑ d ∈ N, (G.neighborFinset d ∩ N).card ≤ ∑ d ∈ N, (1 : ℕ) :=
          Finset.sum_le_sum fun d hd => hleN d hd
        have hone : ∑ d ∈ N, (1 : ℕ) = 5 := by
          rw [Finset.sum_const, hN]
          norm_num
        omega
      have hfive : ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 5 := by
        omega
      have heven : Even (∑ d ∈ N, (G.neighborFinset d ∩ N).card) := by
        refine ⟨H.edgeFinset.card, ?_⟩
        rw [hsumN, two_mul]
      rw [hfive] at heven
      obtain ⟨k, hk⟩ := heven
      omega

lemma eleven_has_high_degree (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11) :
    ∃ u : V, 4 ≤ G.degree u := by
  classical
  by_contra hnone
  push Not at hnone
  have h3 : ∀ u : V, G.degree u = 3 := by
    intro u
    have hlow : 3 ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
    have hlt : G.degree u < 4 := hnone u
    omega
  have hconst : ∑ u : V, G.degree u = Fintype.card V * 3 := by
    rw [Finset.sum_congr rfl (fun u _ => h3 u)]
    simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htwice := G.sum_degrees_eq_twice_card_edges
  rw [hconst, hcard] at htwice
  omega

lemma eleven_degree_at_least_six (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : 6 ≤ G.degree v) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  cycle_of_majority (v := v) hdeg (by rw [hcard]; omega)



lemma cycle_on_twelve_high (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 12) {v : V}
    (hv : 6 ≤ G.degree v) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k :=
  cycle_of_majority (v := v) hdeg (by rw [hcard]; omega)

lemma ten_case (hdeg : 3 ≤ G.minDegree) (h10 : Fintype.card V = 10) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  by_cases hhi : ∃ u : V, 4 ≤ G.degree u
  · obtain ⟨u, hu⟩ := hhi
    by_cases hwide : ∃ w : V, 5 ≤ G.degree w
    · obtain ⟨w, hw⟩ := hwide
      have hhalf : Fintype.card V ≤ 2 * G.degree w := by
        rw [h10]
        omega
      exact cycle_of_majority hdeg hhalf
    · push Not at hwide
      have hmax : ∀ w : V, G.degree w ≤ 4 := by
        intro w
        have hnot := hwide w
        omega
      have hu4 : G.degree u = 4 := by
        have hlt := hmax u
        omega
      exact cycle_deg4_ten hdeg h10 hmax hu4
  · push Not at hhi
    have hcub : ∀ u : V, G.degree u = 3 := by
      intro u
      have hlow : 3 ≤ G.degree u := hdeg.trans (G.minDegree_le_degree u)
      have hlt : G.degree u < 4 := hhi u
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp
      (by rw [Finset.card_univ, h10]; omega : 0 < (Finset.univ : Finset V).card)
    exact cycle_cubic_ten hdeg h10 hcub v

lemma card_at_most_ten (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V ≤ 10) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  by_cases h9 : Fintype.card V ≤ 9
  · exact small_order hdeg h9
  · exact ten_case hdeg (by omega : Fintype.card V = 10)


theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro small dense far V G _ _ hdeg hcut hfar
  classical
  by_cases hsmall : Fintype.card V ≤ 11
  · exact small V G hdeg hsmall
  · by_cases hk : ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        5 ≤ (if G.Adj a b then 1 else 0) + (if G.Adj a c then 1 else 0) +
          (if G.Adj a d then 1 else 0) + (if G.Adj b c then 1 else 0) +
          (if G.Adj b d then 1 else 0) + (if G.Adj c d then 1 else 0)
    · exact dense V G hdeg hk
    · have hbig : 12 ≤ Fintype.card V := by
        by_contra hlt
        exact hsmall (by omega)
      exact far V G hdeg hcut hfar hbig hk

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
