import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Graphs on at most five vertices, and graphs containing a clique of size four,
have a 4-cycle when the minimum degree is at least 3. The 2-connected case with
six or more vertices, no 4-clique, and some pair at distance greater than 2
stays open. -/

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph

def H1 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    Fintype.card V ≤ 5 →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H2 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∃ s : Finset V, s.card = 4 ∧ G.IsClique (s : Set V)) →
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k

def H3 : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj],
    3 ≤ G.minDegree →
    (∀ (a : V) (S : Set V), a ∈ S → (∃ x ∈ S, x ≠ a) → (∃ y : V, y ∉ S) →
      ∃ x ∈ S, x ≠ a ∧ ∃ y ∉ S, G.Adj x y) →
    ¬ (∀ u v : V, ∃ p : G.Walk u v, p.length ≤ 2) →
    6 ≤ Fintype.card V →
    ¬ (∃ s : Finset V, s.card = 4 ∧ G.IsClique (s : Set V)) →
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

theorem four_clique : H2 := by
  intro V G _ _ _ hs
  obtain ⟨s, hcard, hcl⟩ := hs
  exact clique_cycle hcard hcl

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

theorem small_order (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V ≤ 5) :
    ∃ (k : ℕ) (v : V) (c : G.Walk v v), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  have h4 := card_ge_four hdeg
  have hsplit : Fintype.card V = 4 ∨ Fintype.card V = 5 := by omega
  rcases hsplit with h4 | h5
  · classical
    have hcl : G.IsClique (Set.univ : Set V) := by
      intro x _ y _ hxy
      have hx : G.degree x = Fintype.card V - 1 := by
        have hlow := hdeg.trans (G.minDegree_le_degree x)
        have hlt := G.degree_lt_card_verts x
        omega
      exact ((G.degree_eq_card_sub_one x).mp hx) hxy
    have hs : (Finset.univ : Finset V).card = 4 := by
      simp [h4]
    exact clique_cycle hs (by simpa using hcl)
  · exact cycle_on_five hdeg h5

theorem at_most_five : H1 := by
  intro V G _ _ hdeg hcard
  exact small_order hdeg hcard

theorem main : H1 → H2 → H3 → OMA.R_Erdos64_erdos_64_R3_H1_R3.H2 := by
  intro small cliqued far V G _ _ hdeg hcut hfar
  classical
  by_cases hcard : Fintype.card V ≤ 5
  · exact small V G hdeg hcard
  · by_cases hk : ∃ s : Finset V, s.card = 4 ∧ G.IsClique (s : Set V)
    · exact cliqued V G hdeg hk
    · exact far V G hdeg hcut hfar (by omega) hk

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1
