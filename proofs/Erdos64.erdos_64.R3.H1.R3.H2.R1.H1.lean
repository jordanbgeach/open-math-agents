import OMAReductions.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

namespace OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

open SimpleGraph

variable {V : Type} {G : SimpleGraph V}

section DegreeFourEleven
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]


set_option maxHeartbeats 800000 in
lemma cycle_two_matching_singletons
    (f : Fin 11 → V) (hf : Function.Bijective f)
    (hdeg : 3 ≤ G.minDegree) (hmax : ∀ u : V, G.degree u ≤ 4)
    (hN : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (h12 : G.Adj (f 1) (f 2)) (h34 : G.Adj (f 3) (f 4))
    (h13 : ¬ G.Adj (f 1) (f 3)) (h14 : ¬ G.Adj (f 1) (f 4))
    (h23 : ¬ G.Adj (f 2) (f 3)) (h24 : ¬ G.Adj (f 2) (f 4))
    (h15 : G.Adj (f 1) (f 5)) (h26 : G.Adj (f 2) (f 6))
    (h37 : G.Adj (f 3) (f 7)) (h48 : G.Adj (f 4) (f 8))
    (honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 4 ∧ j = 8))
    (h56 : ¬ G.Adj (f 5) (f 6)) (h78 : ¬ G.Adj (f 7) (f 8)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neq (i j : Fin 11) (hij : i ≠ j) : f i ≠ f j := hf.injective.ne hij
  have memN (i : Fin 11) (hi : f i ∈ ({f 1, f 2, f 3, f 4} : Finset V)) :
      G.Adj (f 0) (f i) :=
    (G.mem_neighborFinset (f 0) (f i)).mp (hN.symm ▸ hi)
  have h01 : G.Adj (f 0) (f 1) := memN 1 (Finset.mem_insert_self _ _)
  have h02 : G.Adj (f 0) (f 2) := memN 2 <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h03 : G.Adj (f 0) (f 3) :=
    memN 3 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h04 : G.Adj (f 0) (f 4) :=
    memN 4 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  let I : Finset (Fin 11) := {5, 6, 7, 8, 9, 10}
  have hI : I.card = 6 := by decide
  let S : Finset V := I.image f
  have hS : S.card = 6 := by rw [Finset.card_image_of_injective I hf.injective, hI]
  let L : Finset V := {f 5, f 6}
  let R : Finset V := {f 7, f 8}
  let PQ : Finset V := {f 9, f 10}
  let four : Finset V := {f 5, f 6, f 7, f 8}
  let r (i : Fin 11) : ℕ := (G.neighborFinset (f i) ∩ S).card
  have notOuter (j : Fin 11) (hj : j ∈ ({0, 1, 2, 3, 4} : Finset (Fin 11))) :
      f j ∉ S := by
    intro h
    obtain ⟨i, hi, hfi⟩ := Finset.mem_image.mp h
    have hij : i = j := hf.injective hfi
    have : j ∈ I := hij ▸ hi
    have : j ∉ ({0, 1, 2, 3, 4} : Finset (Fin 11)) := by
      intro hjI
      have hbad : j ∈ I ∩ ({0, 1, 2, 3, 4} : Finset (Fin 11)) := Finset.mem_inter.mpr ⟨this, hjI⟩
      simp [I, Finset.mem_insert, Finset.mem_singleton] at hbad
    exact this hj
  have inS (x : V) (hx0 : x ≠ f 0) (hx1 : x ≠ f 1) (hx2 : x ≠ f 2)
      (hx3 : x ≠ f 3) (hx4 : x ≠ f 4) : x ∈ S := by
    by_cases hx : x ∈ S
    · exact hx
    · have hcomp : x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
      have houtside : Finset.univ \ S = ({0, 1, 2, 3, 4} : Finset (Fin 11)).image f := by
        have hcover : (Finset.univ : Finset (Fin 11)).image f = Finset.univ := by
          ext y
          constructor
          · intro _; exact Finset.mem_univ y
          · intro _
            obtain ⟨i, hi⟩ := hf.surjective y
            exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
        have hcompI : (Finset.univ : Finset (Fin 11)) \ I = {0, 1, 2, 3, 4} := by decide
        have hsdiff := Finset.image_sdiff (Finset.univ : Finset (Fin 11)) I hf.injective
        rw [hcompI, hcover] at hsdiff
        simpa [S] using hsdiff.symm
      rw [houtside] at hcomp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hcomp
      have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        simpa [Finset.mem_insert, Finset.mem_singleton] using hi
      rcases hi' with rfl | rfl | rfl | rfl | rfl
      · exact (hx0 rfl).elim
      · exact (hx1 rfl).elim
      · exact (hx2 rfl).elim
      · exact (hx3 rfl).elim
      · exact (hx4 rfl).elim
  have noSpoke (i j : Fin 11) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 11)))
      (hj : j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)))
      (hbad : ¬ ((i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 4 ∧ j = 8))) :
      ¬ G.Adj (f i) (f j) := by
    intro h
    exact hbad (honly i hi j hj h)
  have hr5 : 2 ≤ r 5 ∧ r 5 ≤ 3 := by
    have hmem : f 1 ∈ G.neighborFinset (f 5) := (G.mem_neighborFinset _ _).mpr h15.symm
    have hnot : f 1 ∉ G.neighborFinset (f 5) ∩ S := fun h =>
      notOuter 1 (by decide) (Finset.mem_inter.mp h).2
    have hEq : G.neighborFinset (f 5) = insert (f 1) (G.neighborFinset (f 5) ∩ S) := by
      ext x
      constructor
      · intro hx
        by_cases hxj : x = f 1
        · exact Finset.mem_insert.mpr (Or.inl hxj)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, ?_⟩))
          have hadj : G.Adj (f 5) x := (G.mem_neighborFinset _ _).mp hx
          apply inS x
          · intro h0
            have hback : G.Adj (f 0) (f 5) := by rw [h0] at hadj; exact hadj.symm
            have hmem0 : f 5 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
            rw [hN] at hmem0
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
            rcases hmem0 with h | h | h | h
            · exact neq 5 1 (by decide) h
            · exact neq 5 2 (by decide) h
            · exact neq 5 3 (by decide) h
            · exact neq 5 4 (by decide) h
          · intro hk
            exact hxj hk
          · intro hk
            exact noSpoke 2 5 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 3 5 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 4 5 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
      · intro hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx]; exact hmem
        · exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 5))
    have hhi := hmax (f 5)
    have hcard : 2 ≤ (G.neighborFinset (f 5) ∩ S).card ∧
        (G.neighborFinset (f 5) ∩ S).card ≤ 3 := by omega
    simpa [r] using hcard
  have hr6 : 2 ≤ r 6 ∧ r 6 ≤ 3 := by
    have hmem : f 2 ∈ G.neighborFinset (f 6) := (G.mem_neighborFinset _ _).mpr h26.symm
    have hnot : f 2 ∉ G.neighborFinset (f 6) ∩ S := fun h =>
      notOuter 2 (by decide) (Finset.mem_inter.mp h).2
    have hEq : G.neighborFinset (f 6) = insert (f 2) (G.neighborFinset (f 6) ∩ S) := by
      ext x
      constructor
      · intro hx
        by_cases hxj : x = f 2
        · exact Finset.mem_insert.mpr (Or.inl hxj)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, ?_⟩))
          have hadj : G.Adj (f 6) x := (G.mem_neighborFinset _ _).mp hx
          apply inS x
          · intro h0
            have hback : G.Adj (f 0) (f 6) := by rw [h0] at hadj; exact hadj.symm
            have hmem0 : f 6 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
            rw [hN] at hmem0
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
            rcases hmem0 with h | h | h | h
            · exact neq 6 1 (by decide) h
            · exact neq 6 2 (by decide) h
            · exact neq 6 3 (by decide) h
            · exact neq 6 4 (by decide) h
          · intro hk
            exact noSpoke 1 6 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact hxj hk
          · intro hk
            exact noSpoke 3 6 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 4 6 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
      · intro hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx]; exact hmem
        · exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 6))
    have hhi := hmax (f 6)
    have hcard : 2 ≤ (G.neighborFinset (f 6) ∩ S).card ∧
        (G.neighborFinset (f 6) ∩ S).card ≤ 3 := by omega
    simpa [r] using hcard
  have hr7 : 2 ≤ r 7 ∧ r 7 ≤ 3 := by
    have hmem : f 3 ∈ G.neighborFinset (f 7) := (G.mem_neighborFinset _ _).mpr h37.symm
    have hnot : f 3 ∉ G.neighborFinset (f 7) ∩ S := fun h =>
      notOuter 3 (by decide) (Finset.mem_inter.mp h).2
    have hEq : G.neighborFinset (f 7) = insert (f 3) (G.neighborFinset (f 7) ∩ S) := by
      ext x
      constructor
      · intro hx
        by_cases hxj : x = f 3
        · exact Finset.mem_insert.mpr (Or.inl hxj)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, ?_⟩))
          have hadj : G.Adj (f 7) x := (G.mem_neighborFinset _ _).mp hx
          apply inS x
          · intro h0
            have hback : G.Adj (f 0) (f 7) := by rw [h0] at hadj; exact hadj.symm
            have hmem0 : f 7 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
            rw [hN] at hmem0
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
            rcases hmem0 with h | h | h | h
            · exact neq 7 1 (by decide) h
            · exact neq 7 2 (by decide) h
            · exact neq 7 3 (by decide) h
            · exact neq 7 4 (by decide) h
          · intro hk
            exact noSpoke 1 7 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 2 7 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact hxj hk
          · intro hk
            exact noSpoke 4 7 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
      · intro hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx]; exact hmem
        · exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 7))
    have hhi := hmax (f 7)
    have hcard : 2 ≤ (G.neighborFinset (f 7) ∩ S).card ∧
        (G.neighborFinset (f 7) ∩ S).card ≤ 3 := by omega
    simpa [r] using hcard
  have hr8 : 2 ≤ r 8 ∧ r 8 ≤ 3 := by
    have hmem : f 4 ∈ G.neighborFinset (f 8) := (G.mem_neighborFinset _ _).mpr h48.symm
    have hnot : f 4 ∉ G.neighborFinset (f 8) ∩ S := fun h =>
      notOuter 4 (by decide) (Finset.mem_inter.mp h).2
    have hEq : G.neighborFinset (f 8) = insert (f 4) (G.neighborFinset (f 8) ∩ S) := by
      ext x
      constructor
      · intro hx
        by_cases hxj : x = f 4
        · exact Finset.mem_insert.mpr (Or.inl hxj)
        · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_inter.mpr ⟨hx, ?_⟩))
          have hadj : G.Adj (f 8) x := (G.mem_neighborFinset _ _).mp hx
          apply inS x
          · intro h0
            have hback : G.Adj (f 0) (f 8) := by rw [h0] at hadj; exact hadj.symm
            have hmem0 : f 8 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
            rw [hN] at hmem0
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
            rcases hmem0 with h | h | h | h
            · exact neq 8 1 (by decide) h
            · exact neq 8 2 (by decide) h
            · exact neq 8 3 (by decide) h
            · exact neq 8 4 (by decide) h
          · intro hk
            exact noSpoke 1 8 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 2 8 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact noSpoke 3 8 (by decide) (by decide) (by decide)
              (by rw [hk] at hadj; exact hadj.symm)
          · intro hk
            exact hxj hk
      · intro hx
        rcases Finset.mem_insert.mp hx with hx | hx
        · rw [hx]; exact hmem
        · exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [Finset.card_insert_of_notMem hnot, card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 8))
    have hhi := hmax (f 8)
    have hcard : 2 ≤ (G.neighborFinset (f 8) ∩ S).card ∧
        (G.neighborFinset (f 8) ∩ S).card ≤ 3 := by omega
    simpa [r] using hcard
  have hr9 : 3 ≤ r 9 ∧ r 9 ≤ 4 := by
    have hEq : G.neighborFinset (f 9) = G.neighborFinset (f 9) ∩ S := by
      ext x
      constructor
      · intro hx
        refine Finset.mem_inter.mpr ⟨hx, ?_⟩
        have hadj : G.Adj (f 9) x := (G.mem_neighborFinset _ _).mp hx
        apply inS x
        · intro h0
          have hback : G.Adj (f 0) (f 9) := by rw [h0] at hadj; exact hadj.symm
          have hmem0 : f 9 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
          rw [hN] at hmem0
          simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
          rcases hmem0 with h | h | h | h
          · exact neq 9 1 (by decide) h
          · exact neq 9 2 (by decide) h
          · exact neq 9 3 (by decide) h
          · exact neq 9 4 (by decide) h
        · intro hk
          exact noSpoke 1 9 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 2 9 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 3 9 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 4 9 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
      · intro hx
        exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 9))
    have hhi := hmax (f 9)
    have hcard : 3 ≤ (G.neighborFinset (f 9) ∩ S).card ∧
        (G.neighborFinset (f 9) ∩ S).card ≤ 4 := by omega
    simpa [r] using hcard
  have hr10 : 3 ≤ r 10 ∧ r 10 ≤ 4 := by
    have hEq : G.neighborFinset (f 10) = G.neighborFinset (f 10) ∩ S := by
      ext x
      constructor
      · intro hx
        refine Finset.mem_inter.mpr ⟨hx, ?_⟩
        have hadj : G.Adj (f 10) x := (G.mem_neighborFinset _ _).mp hx
        apply inS x
        · intro h0
          have hback : G.Adj (f 0) (f 10) := by rw [h0] at hadj; exact hadj.symm
          have hmem0 : f 10 ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr hback
          rw [hN] at hmem0
          simp [Finset.mem_insert, Finset.mem_singleton] at hmem0
          rcases hmem0 with h | h | h | h
          · exact neq 10 1 (by decide) h
          · exact neq 10 2 (by decide) h
          · exact neq 10 3 (by decide) h
          · exact neq 10 4 (by decide) h
        · intro hk
          exact noSpoke 1 10 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 2 10 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 3 10 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
        · intro hk
          exact noSpoke 4 10 (by decide) (by decide) (by decide)
            (by rw [hk] at hadj; exact hadj.symm)
      · intro hx
        exact (Finset.mem_inter.mp hx).1
    have hc := congrArg Finset.card hEq
    rw [card_neighborFinset_eq_degree] at hc
    have hlow := hdeg.trans (G.minDegree_le_degree (f 10))
    have hhi := hmax (f 10)
    have hcard : 3 ≤ (G.neighborFinset (f 10) ∩ S).card ∧
        (G.neighborFinset (f 10) ∩ S).card ≤ 4 := by omega
    simpa [r] using hcard
  have c8of (a b c d e g h i : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c)) (hcd : G.Adj (f c) (f d))
      (hde : G.Adj (f d) (f e)) (heg : G.Adj (f e) (f g)) (hgh : G.Adj (f g) (f h))
      (hhi : G.Adj (f h) (f i)) (hia : G.Adj (f i) (f a))
      (n02 : a ≠ c) (n03 : a ≠ d) (n04 : a ≠ e) (n05 : a ≠ g) (n06 : a ≠ h)
      (n13 : b ≠ d) (n14 : b ≠ e) (n15 : b ≠ g) (n16 : b ≠ h) (n17 : b ≠ i)
      (n24 : c ≠ e) (n25 : c ≠ g) (n26 : c ≠ h) (n27 : c ≠ i)
      (n35 : d ≠ g) (n36 : d ≠ h) (n37 : d ≠ i)
      (n46 : e ≠ h) (n47 : e ≠ i)
      (n57 : g ≠ i) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde heg hgh hhi hia
        (neq a c n02) (neq a d n03) (neq a e n04) (neq a g n05) (neq a h n06)
        (neq b d n13) (neq b e n14) (neq b g n15) (neq b h n16) (neq b i n17)
        (neq c e n24) (neq c g n25) (neq c h n26) (neq c i n27)
        (neq d g n35) (neq d h n36) (neq d i n37)
        (neq e h n46) (neq e i n47) (neq g i n57)
    exact of_cycle8 hcyc hlen
  by_cases h4 : ∃ a b c d : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a ∧ a ≠ c ∧ b ≠ d
  · obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd⟩ := h4
    obtain ⟨w, hw, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda hac hbd
    exact of_cycle4 hw hlen
  · have forbid (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
        (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False :=
      h4 ⟨a, b, c, d, hab, hbc, hcd, hda, hac, hbd⟩
    let Hgr := G.induce (S : Set V)
    have hdegH (d : {x // x ∈ (S : Set V)}) :
        Hgr.degree d = (G.neighborFinset d.val ∩ S).card := by
      rw [← card_neighborFinset_eq_degree]
      apply Finset.card_bij (fun (x : {y // y ∈ (S : Set V)}) (_ : x ∈ Hgr.neighborFinset d) =>
        x.val)
      · intro x hx
        have hadj : G.Adj d.val x.val := (Hgr.mem_neighborFinset d x).mp hx
        exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset d.val x.val).mpr hadj, x.prop⟩
      · intro x _ y _ h
        exact Subtype.ext h
      · intro a ha
        have ha' := Finset.mem_inter.mp ha
        have hadj : G.Adj d.val a := (G.mem_neighborFinset d.val a).mp ha'.1
        exact ⟨⟨a, ha'.2⟩, (Hgr.mem_neighborFinset d ⟨a, ha'.2⟩).mpr hadj, rfl⟩
    have hsumS : ∑ x ∈ S, (G.neighborFinset x ∩ S).card = 2 * Hgr.edgeFinset.card := by
      have hsumH := Hgr.sum_degrees_eq_twice_card_edges
      rw [← hsumH]
      symm
      apply Finset.sum_bij'
        (fun (d : {x // x ∈ (S : Set V)}) (_ : d ∈ Finset.univ) => d.val)
        (fun (a : V) (ha : a ∈ S) => (⟨a, ha⟩ : {x // x ∈ (S : Set V)}))
        (fun d _ => d.prop)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ => Subtype.ext rfl)
        (fun _ _ => rfl)
        (fun d _ => hdegH d)
    have hsumI : ∑ x ∈ S, (G.neighborFinset x ∩ S).card =
        ∑ i ∈ I, (G.neighborFinset (f i) ∩ S).card := by
      simpa [S] using Finset.sum_image (f := fun x => (G.neighborFinset x ∩ S).card)
        (hf.injective.injOn : Set.InjOn f I)
    have hsum6 : ∑ i ∈ I, r i = 2 * Hgr.edgeFinset.card := by
      have hrI : ∑ i ∈ I, r i = ∑ i ∈ I, (G.neighborFinset (f i) ∩ S).card := by
        simp [r]
      rw [hrI, ← hsumI, hsumS]
    have hlist : ∑ i ∈ I, r i = r 5 + (r 6 + (r 7 + (r 8 + (r 9 + r 10)))) := by
      simp [I, Finset.sum_insert, Finset.sum_singleton]
    let P2 := S.powersetCard 2
    let W := (I ×ˢ P2).filter fun t => t.2 ⊆ G.neighborFinset (f t.1) ∩ S
    have hP2 : P2.card = 15 := by
      rw [Finset.card_powersetCard, hS]
      decide
    have hWmem (t : Fin 11 × Finset V) :
        t ∈ W ↔ t.1 ∈ I ∧ t.2 ∈ P2 ∧ t.2 ⊆ G.neighborFinset (f t.1) ∩ S := by
      constructor
      · intro ht
        have h := Finset.mem_filter.mp ht
        have hp := Finset.mem_product.mp h.1
        exact ⟨hp.1, hp.2, h.2⟩
      · intro h
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩, h.2.2⟩
    have hfiber (i : Fin 11) (hi : i ∈ I) :
        ({t ∈ W | t.1 = i} : Finset _).card = (r i).choose 2 := by
      let N := G.neighborFinset (f i) ∩ S
      have hNsub : N ⊆ S := Finset.inter_subset_right
      have hfilt : (P2.filter fun p => p ⊆ N) = N.powersetCard 2 := by
        ext p
        constructor
        · intro hp
          have hp' := Finset.mem_filter.mp hp
          have hp2 := Finset.mem_powersetCard.mp hp'.1
          exact Finset.mem_powersetCard.mpr ⟨hp'.2, hp2.2⟩
        · intro hp
          have hp2 := Finset.mem_powersetCard.mp hp
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨hp2.1.trans hNsub, hp2.2⟩, hp2.1⟩
      have hbij : ({t ∈ W | t.1 = i} : Finset _).card = (P2.filter fun p => p ⊆ N).card := by
        apply Finset.card_bij (fun (t : Fin 11 × Finset V) (_ : t ∈ {t ∈ W | t.1 = i}) => t.2)
        · intro t ht
          have ht' := Finset.mem_filter.mp ht
          have hW := (hWmem t).mp ht'.1
          refine Finset.mem_filter.mpr ⟨hW.2.1, ?_⟩
          have hsub : t.2 ⊆ G.neighborFinset (f t.1) ∩ S := hW.2.2
          rw [ht'.2] at hsub
          exact hsub
        · intro t1 h1 t2 h2 h
          have h1' := (Finset.mem_filter.mp h1).2
          have h2' := (Finset.mem_filter.mp h2).2
          exact Prod.ext (h1'.trans h2'.symm) h
        · intro p hp
          have hp' := Finset.mem_filter.mp hp
          refine ⟨(i, p), ?_, rfl⟩
          refine Finset.mem_filter.mpr ⟨?_, rfl⟩
          exact (hWmem (i, p)).mpr ⟨hi, hp'.1, hp'.2⟩
      rw [hbij, hfilt, Finset.card_powersetCard]
    have hWcard : W.card = ∑ i ∈ I, (r i).choose 2 := by
      have hfib := Finset.sum_card_fiberwise_eq_card_filter W I
        (fun t : Fin 11 × Finset V => t.1)
      have hall : ({t ∈ W | t.1 ∈ I} : Finset _).card = W.card := by
        apply congrArg Finset.card
        apply Finset.filter_eq_self.mpr
        intro t ht
        exact ((hWmem t).mp ht).1
      rw [← hall, ← hfib]
      apply Finset.sum_congr rfl
      intro i hi
      exact hfiber i hi
    have hinj : Set.InjOn (fun t : Fin 11 × Finset V => t.2) (W : Set _) := by
      intro t1 ht1 t2 ht2 heq
      apply Prod.ext
      · by_contra hne
        have h1 := (hWmem t1).mp ht1
        have h2 := (hWmem t2).mp ht2
        have hcard : t1.2.card = 2 := (Finset.mem_powersetCard.mp h1.2.1).2
        obtain ⟨a, b, hab, hpair⟩ := Finset.card_eq_two.mp hcard
        have ha1 : a ∈ G.neighborFinset (f t1.1) ∩ S := by
          rw [hpair] at h1
          exact Finset.mem_of_subset h1.2.2 (Finset.mem_insert_self _ _)
        have hb1 : b ∈ G.neighborFinset (f t1.1) ∩ S := by
          rw [hpair] at h1
          exact Finset.mem_of_subset h1.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hpair2 : t2.2 = {a, b} := heq.symm.trans hpair
        have ha2 : a ∈ G.neighborFinset (f t2.1) ∩ S :=
          Finset.mem_of_subset h2.2.2 (hpair2.symm ▸ Finset.mem_insert_self a {b})
        have hb2 : b ∈ G.neighborFinset (f t2.1) ∩ S :=
          Finset.mem_of_subset h2.2.2
            (hpair2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
        exact forbid (f t1.1) a (f t2.1) b
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha1).1)
          (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp ha2).1).symm)
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb2).1)
          (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hb1).1).symm)
          (hf.injective.ne hne) hab
      · exact heq
    have hwedge : ∑ i ∈ I, (r i).choose 2 ≤ 15 := by
      rw [← hWcard]
      have hle := Finset.card_le_card_of_injOn (fun t : Fin 11 × Finset V => t.2)
        (show Set.MapsTo (fun t : Fin 11 × Finset V => t.2) W P2 from
          fun t ht => ((hWmem t).mp ht).2.1)
        hinj
      rw [hP2] at hle
      exact hle
    have hch (n : ℕ) (hlo : 2 ≤ n) (hhi : n ≤ 3) : n.choose 2 = 1 + 2 * (n - 2) := by
      rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl <;> decide
    have hchq (n : ℕ) (hlo : 3 ≤ n) (hhi : n ≤ 4) : n.choose 2 = 3 + 3 * (n - 3) := by
      rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl <;> decide
    have hchlist : ∑ i ∈ I, (r i).choose 2 =
        (r 5).choose 2 + ((r 6).choose 2 + ((r 7).choose 2 +
          ((r 8).choose 2 + ((r 9).choose 2 + (r 10).choose 2)))) := by
      simp [I, Finset.sum_insert, Finset.sum_singleton]
    have h5c := hch (r 5) hr5.1 hr5.2
    have h6c := hch (r 6) hr6.1 hr6.2
    have h7c := hch (r 7) hr7.1 hr7.2
    have h8c := hch (r 8) hr8.1 hr8.2
    have h9c := hchq (r 9) hr9.1 hr9.2
    have h10c := hchq (r 10) hr10.1 hr10.2
    have hbound : 2 * ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
        3 * ((r 9 - 3) + (r 10 - 3)) ≤ 5 := by
      rw [hchlist, h5c, h6c, h7c, h8c, h9c, h10c] at hwedge
      omega
    have htot : r 5 + (r 6 + (r 7 + (r 8 + (r 9 + r 10)))) =
        14 + ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
          ((r 9 - 3) + (r 10 - 3)) := by omega
    have heven : Even (((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
        ((r 9 - 3) + (r 10 - 3))) := by
      rw [hlist, htot] at hsum6
      have hpair : Even (14 + ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
          ((r 9 - 3) + (r 10 - 3))) :=
        ⟨Hgr.edgeFinset.card, by rw [← Nat.two_mul, hsum6]⟩
      have hassoc : 14 + ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
          ((r 9 - 3) + (r 10 - 3)) =
          14 + (((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2)))) +
            ((r 9 - 3) + (r 10 - 3))) := by omega
      rw [hassoc] at hpair
      exact (Nat.even_add.mp hpair).mp (by decide : Even 14)
    have hsplit :
        (r 5 = 2 ∧ r 6 = 2 ∧ r 7 = 2 ∧ r 8 = 2 ∧ r 9 = 3 ∧ r 10 = 3) ∨
        ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2))) = 2 ∧ r 9 = 3 ∧ r 10 = 3) ∨
        ((r 5 - 2) + ((r 6 - 2) + ((r 7 - 2) + (r 8 - 2))) = 1 ∧
          (r 9 = 4 ∧ r 10 = 3 ∨ r 9 = 3 ∧ r 10 = 4)) := by
      omega
    let J : Finset (Fin 11) := {5, 6, 7, 8}
    let Four : Finset V := J.image f
    have hFour : Four.card = 4 := by
      rw [Finset.card_image_of_injective J hf.injective]
      decide
    have hSsplit : S = Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
      have hIU : I = J ∪ {9, 10} := by decide
      dsimp only [S, Four]
      rw [hIU, Finset.image_union]
    have decomp5 : r 5 =
        (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card +
          (G.neighborFinset (f 5) ∩ ({f 9, f 10} : Finset V)).card := by
      let C : Finset V := {f 7, f 8}
      let E : Finset V := {f 9, f 10}
      have hdisj : Disjoint (G.neighborFinset (f 5) ∩ C) (G.neighborFinset (f 5) ∩ E) := by
        rw [Finset.disjoint_left]
        intro x hx hxe
        have hxC := (Finset.mem_inter.mp hx).2
        have hxE := (Finset.mem_inter.mp hxe).2
        simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
        rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
        · exact neq 7 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 7 10 (by decide) (hxC.symm.trans hxE)
        · exact neq 8 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 8 10 (by decide) (hxC.symm.trans hxE)
      have hcover : G.neighborFinset (f 5) ∩ S ⊆ C ∪ E := by
        intro x hx
        have hxN := (Finset.mem_inter.mp hx).1
        have hxS := (Finset.mem_inter.mp hx).2
        have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
          rwa [hSsplit] at hxS
        rcases Finset.mem_union.mp hxS' with hx4 | hxij
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl
          · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
          · exact (h56 ((G.mem_neighborFinset _ _).mp hxN)).elim
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
          have hk' : k = 9 ∨ k = 10 := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : (G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E) ⊆ G.neighborFinset (f 5) ∩ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxE
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, (by
            have hxC' := (Finset.mem_inter.mp hxC).2
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hxC'
            rcases hxC' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, (by
            have hxE' := (Finset.mem_inter.mp hxE).2
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hxE'
            rcases hxE' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩)⟩
      have hsup : G.neighborFinset (f 5) ∩ S ⊆ (G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E) := by
        intro x hx
        rcases Finset.mem_union.mp (hcover hx) with hC | hE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
      have hcardU : ((G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E)).card =
          (G.neighborFinset (f 5) ∩ C).card + (G.neighborFinset (f 5) ∩ E).card :=
        Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have hge := Finset.card_le_card hsup
      have hS' : (G.neighborFinset (f 5) ∩ S).card = r 5 := rfl
      simp only [C, E] at hcardU hle hge
      omega
    have decomp6 : r 6 =
        (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card +
          (G.neighborFinset (f 6) ∩ ({f 9, f 10} : Finset V)).card := by
      let C : Finset V := {f 7, f 8}
      let E : Finset V := {f 9, f 10}
      have hdisj : Disjoint (G.neighborFinset (f 6) ∩ C) (G.neighborFinset (f 6) ∩ E) := by
        rw [Finset.disjoint_left]
        intro x hx hxe
        have hxC := (Finset.mem_inter.mp hx).2
        have hxE := (Finset.mem_inter.mp hxe).2
        simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
        rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
        · exact neq 7 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 7 10 (by decide) (hxC.symm.trans hxE)
        · exact neq 8 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 8 10 (by decide) (hxC.symm.trans hxE)
      have hcover : G.neighborFinset (f 6) ∩ S ⊆ C ∪ E := by
        intro x hx
        have hxN := (Finset.mem_inter.mp hx).1
        have hxS := (Finset.mem_inter.mp hx).2
        have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
          rwa [hSsplit] at hxS
        rcases Finset.mem_union.mp hxS' with hx4 | hxij
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl
          · exact (h56 ((G.mem_neighborFinset _ _).mp hxN).symm).elim
          · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
          have hk' : k = 9 ∨ k = 10 := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : (G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E) ⊆ G.neighborFinset (f 6) ∩ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxE
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, (by
            have hxC' := (Finset.mem_inter.mp hxC).2
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hxC'
            rcases hxC' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, (by
            have hxE' := (Finset.mem_inter.mp hxE).2
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hxE'
            rcases hxE' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩)⟩
      have hsup : G.neighborFinset (f 6) ∩ S ⊆ (G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E) := by
        intro x hx
        rcases Finset.mem_union.mp (hcover hx) with hC | hE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
      have hcardU : ((G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E)).card =
          (G.neighborFinset (f 6) ∩ C).card + (G.neighborFinset (f 6) ∩ E).card :=
        Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have hge := Finset.card_le_card hsup
      have hS' : (G.neighborFinset (f 6) ∩ S).card = r 6 := rfl
      simp only [C, E] at hcardU hle hge
      omega
    have decomp7 : r 7 =
        (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card +
          (G.neighborFinset (f 7) ∩ ({f 9, f 10} : Finset V)).card := by
      let C : Finset V := {f 5, f 6}
      let E : Finset V := {f 9, f 10}
      have hdisj : Disjoint (G.neighborFinset (f 7) ∩ C) (G.neighborFinset (f 7) ∩ E) := by
        rw [Finset.disjoint_left]
        intro x hx hxe
        have hxC := (Finset.mem_inter.mp hx).2
        have hxE := (Finset.mem_inter.mp hxe).2
        simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
        rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
        · exact neq 5 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 5 10 (by decide) (hxC.symm.trans hxE)
        · exact neq 6 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 6 10 (by decide) (hxC.symm.trans hxE)
      have hcover : G.neighborFinset (f 7) ∩ S ⊆ C ∪ E := by
        intro x hx
        have hxN := (Finset.mem_inter.mp hx).1
        have hxS := (Finset.mem_inter.mp hx).2
        have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
          rwa [hSsplit] at hxS
        rcases Finset.mem_union.mp hxS' with hx4 | hxij
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
          · exact (h78 ((G.mem_neighborFinset _ _).mp hxN)).elim
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
          have hk' : k = 9 ∨ k = 10 := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : (G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E) ⊆ G.neighborFinset (f 7) ∩ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxE
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, (by
            have hxC' := (Finset.mem_inter.mp hxC).2
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hxC'
            rcases hxC' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, (by
            have hxE' := (Finset.mem_inter.mp hxE).2
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hxE'
            rcases hxE' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩)⟩
      have hsup : G.neighborFinset (f 7) ∩ S ⊆ (G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E) := by
        intro x hx
        rcases Finset.mem_union.mp (hcover hx) with hC | hE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
      have hcardU : ((G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E)).card =
          (G.neighborFinset (f 7) ∩ C).card + (G.neighborFinset (f 7) ∩ E).card :=
        Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have hge := Finset.card_le_card hsup
      have hS' : (G.neighborFinset (f 7) ∩ S).card = r 7 := rfl
      simp only [C, E] at hcardU hle hge
      omega
    have decomp8 : r 8 =
        (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card +
          (G.neighborFinset (f 8) ∩ ({f 9, f 10} : Finset V)).card := by
      let C : Finset V := {f 5, f 6}
      let E : Finset V := {f 9, f 10}
      have hdisj : Disjoint (G.neighborFinset (f 8) ∩ C) (G.neighborFinset (f 8) ∩ E) := by
        rw [Finset.disjoint_left]
        intro x hx hxe
        have hxC := (Finset.mem_inter.mp hx).2
        have hxE := (Finset.mem_inter.mp hxe).2
        simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
        rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
        · exact neq 5 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 5 10 (by decide) (hxC.symm.trans hxE)
        · exact neq 6 9 (by decide) (hxC.symm.trans hxE)
        · exact neq 6 10 (by decide) (hxC.symm.trans hxE)
      have hcover : G.neighborFinset (f 8) ∩ S ⊆ C ∪ E := by
        intro x hx
        have hxN := (Finset.mem_inter.mp hx).1
        have hxS := (Finset.mem_inter.mp hx).2
        have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
          rwa [hSsplit] at hxS
        rcases Finset.mem_union.mp hxS' with hx4 | hxij
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          · exact (h78 ((G.mem_neighborFinset _ _).mp hxN).symm).elim
          · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
          have hk' : k = 9 ∨ k = 10 := by
            simpa [Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
          · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hsub : (G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E) ⊆ G.neighborFinset (f 8) ∩ S := by
        intro x hx
        rcases Finset.mem_union.mp hx with hxC | hxE
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, (by
            have hxC' := (Finset.mem_inter.mp hxC).2
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hxC'
            rcases hxC' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩)⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, (by
            have hxE' := (Finset.mem_inter.mp hxE).2
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hxE'
            rcases hxE' with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩)⟩
      have hsup : G.neighborFinset (f 8) ∩ S ⊆ (G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E) := by
        intro x hx
        rcases Finset.mem_union.mp (hcover hx) with hC | hE
        · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
      have hcardU : ((G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E)).card =
          (G.neighborFinset (f 8) ∩ C).card + (G.neighborFinset (f 8) ∩ E).card :=
        Finset.card_union_of_disjoint hdisj
      have hle := Finset.card_le_card hsub
      have hge := Finset.card_le_card hsup
      have hS' : (G.neighborFinset (f 8) ∩ S).card = r 8 := rfl
      simp only [C, E] at hcardU hle hge
      omega
    have pairCard (i a b : Fin 11) (hab : a ≠ b) :
        (G.neighborFinset (f i) ∩ ({f a, f b} : Finset V)).card =
          (if G.Adj (f i) (f a) then 1 else 0) +
            (if G.Adj (f i) (f b) then 1 else 0) := by
      have hEq : G.neighborFinset (f i) ∩ ({f a, f b} : Finset V) =
          ({f a, f b} : Finset V).filter (fun x => G.Adj (f i) x) := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          exact ⟨hx.2, (G.mem_neighborFinset _ _).mp hx.1⟩
        · intro hx
          exact ⟨(G.mem_neighborFinset _ _).mpr hx.2, hx.1⟩
      rw [hEq, Finset.card_eq_sum_ones, Finset.sum_filter,
        Finset.sum_insert (by
          intro h
          simp [Finset.mem_singleton] at h
          exact neq a b hab h), Finset.sum_singleton]
    rcases hsplit with hzero | htwo | hone
    · rcases hzero with ⟨hr5e, hr6e, hr7e, hr8e, hr9e, hr10e⟩
      by_cases hpq : G.Adj (f 9) (f 10)
      · have notFour (k : Fin 11) (hk : k ∈ J) (j : Fin 11) (hj : j = 9 ∨ j = 10)
          (hfk : f k = f j) : False := by
            rcases hj with rfl | rfl
            · rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk) with rfl | rfl | rfl | rfl
              · exact neq 5 9 (by decide) hfk
              · exact neq 6 9 (by decide) hfk
              · exact neq 7 9 (by decide) hfk
              · exact neq 8 9 (by decide) hfk
            · rcases (show k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk) with rfl | rfl | rfl | rfl
              · exact neq 5 10 (by decide) hfk
              · exact neq 6 10 (by decide) hfk
              · exact neq 7 10 (by decide) hfk
              · exact neq 8 10 (by decide) hfk
        have h10out : f 10 ∉ Four := by
          intro h
          obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp h
          exact notFour k hk 10 (Or.inr rfl) hfk
        have h9out : f 9 ∉ Four := by
          intro h
          obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp h
          exact notFour k hk 9 (Or.inl rfl) hfk
        have hFourS : Four ⊆ S := by
          rw [hSsplit]
          exact Finset.subset_union_left
        have h9S : f 9 ∈ S := Finset.mem_image.mpr ⟨9, by decide, rfl⟩
        have h10S : f 10 ∈ S := Finset.mem_image.mpr ⟨10, by decide, rfl⟩
        have cover9 : G.neighborFinset (f 9) ∩ S ⊆ insert (f 10) Four := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxS := (Finset.mem_inter.mp hx).2
          have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
            rwa [hSsplit] at hxS
          rcases Finset.mem_union.mp hxS' with hx4 | hxij
          · exact Finset.mem_insert_of_mem hx4
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
            have hk' : k = 9 ∨ k = 10 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hk
            rcases hk' with rfl | rfl
            · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
            · exact Finset.mem_insert_self _ _
        have cover10 : G.neighborFinset (f 10) ∩ S ⊆ insert (f 9) Four := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxS := (Finset.mem_inter.mp hx).2
          have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
            rwa [hSsplit] at hxS
          rcases Finset.mem_union.mp hxS' with hx4 | hxij
          · exact Finset.mem_insert_of_mem hx4
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
            have hk' : k = 9 ∨ k = 10 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hk
            rcases hk' with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
        have twoCard (i j : Fin 11) (hri : r i = 3) (hadj : G.Adj (f i) (f j))
            (hout : f j ∉ Four) (hinS : f j ∈ S)
            (hcover : G.neighborFinset (f i) ∩ S ⊆ insert (f j) Four) :
            (G.neighborFinset (f i) ∩ Four).card = 2 := by
          have hmem : f j ∈ G.neighborFinset (f i) := (G.mem_neighborFinset _ _).mpr hadj
          have hnot : f j ∉ G.neighborFinset (f i) ∩ Four := fun h => hout (Finset.mem_inter.mp h).2
          have hEq : G.neighborFinset (f i) ∩ S =
              insert (f j) (G.neighborFinset (f i) ∩ Four) := by
            ext x
            constructor
            · intro hx
              rcases Finset.mem_insert.mp (hcover hx) with hxj | hx4
              · exact Finset.mem_insert.mpr (Or.inl hxj)
              · exact Finset.mem_insert.mpr (Or.inr
                  (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
            · intro hx
              rcases Finset.mem_insert.mp hx with hxj | hx4
              · rw [hxj]
                exact Finset.mem_inter.mpr ⟨hmem, hinS⟩
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                  hFourS (Finset.mem_inter.mp hx4).2⟩
          have hc := congrArg Finset.card hEq
          rw [Finset.card_insert_of_notMem hnot] at hc
          have hcard : (G.neighborFinset (f i) ∩ S).card = 3 := hri
          omega
        have hP := twoCard 9 10 hr9e hpq h10out h10S cover9
        have hQ := twoCard 10 9 hr10e hpq.symm h9out h9S cover10
        have q57 (h5 : G.Adj (f 10) (f 5)) (h7 : G.Adj (f 10) (f 7)) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          exact c8of 0 2 1 5 10 7 3 4
            h02 h12.symm h15 h5.symm h7 h37.symm h34 h04.symm
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
        have q58 (h5 : G.Adj (f 10) (f 5)) (h8 : G.Adj (f 10) (f 8)) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          exact c8of 0 2 1 5 10 8 4 3
            h02 h12.symm h15 h5.symm h8 h48.symm h34.symm h03.symm
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
        have q67 (h6 : G.Adj (f 10) (f 6)) (h7 : G.Adj (f 10) (f 7)) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          exact c8of 0 1 2 6 10 7 3 4
            h01 h12 h26 h6.symm h7 h37.symm h34 h04.symm
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
        have q68 (h6 : G.Adj (f 10) (f 6)) (h8 : G.Adj (f 10) (f 8)) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          exact c8of 0 1 2 6 10 8 4 3
            h01 h12 h26 h6.symm h8 h48.symm h34.symm h03.symm
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
        have split5 : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card +
            (G.neighborFinset (f 5) ∩ ({f 9, f 10} : Finset V)).card = 2 := by
          let C : Finset V := {f 7, f 8}
          let E : Finset V := {f 9, f 10}
          have hdisj : Disjoint (G.neighborFinset (f 5) ∩ C) (G.neighborFinset (f 5) ∩ E) := by
            rw [Finset.disjoint_left]
            intro x hx hxe
            have hxC := (Finset.mem_inter.mp hx).2
            have hxE := (Finset.mem_inter.mp hxe).2
            simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
            rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
            · exact neq 7 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 7 10 (by decide) (hxC.symm.trans hxE)
            · exact neq 8 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 8 10 (by decide) (hxC.symm.trans hxE)
          have hCS : C ⊆ S := by
            intro x hx
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩
          have hES : E ⊆ S := by
            intro x hx
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩
          have hcover : G.neighborFinset (f 5) ∩ S ⊆ C ∪ E := by
            intro x hx
            have hxN := (Finset.mem_inter.mp hx).1
            have hxS := (Finset.mem_inter.mp hx).2
            have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
              rwa [hSsplit] at hxS
            rcases Finset.mem_union.mp hxS' with hx4 | hxij
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl | rfl | rfl
              · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              · exact (h56 ((G.mem_neighborFinset _ _).mp hxN)).elim
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inl
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
              have hk' : k = 9 ∨ k = 10 := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inr
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hsub : (G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E) ⊆
              G.neighborFinset (f 5) ∩ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxC | hxE
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, hCS (Finset.mem_inter.mp hxC).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, hES (Finset.mem_inter.mp hxE).2⟩
          have hsup : G.neighborFinset (f 5) ∩ S ⊆
              (G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E) := by
            intro x hx
            rcases Finset.mem_union.mp (hcover hx) with hC | hE
            · exact Finset.mem_union.mpr (Or.inl
                (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
            · exact Finset.mem_union.mpr (Or.inr
                (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
          have hcardU : ((G.neighborFinset (f 5) ∩ C) ∪ (G.neighborFinset (f 5) ∩ E)).card =
              (G.neighborFinset (f 5) ∩ C).card + (G.neighborFinset (f 5) ∩ E).card :=
            Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          have hge := Finset.card_le_card hsup
          have hS : (G.neighborFinset (f 5) ∩ S).card = 2 := hr5e
          simp only [C, E] at hcardU hle hge
          omega
        have split6 : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card +
            (G.neighborFinset (f 6) ∩ ({f 9, f 10} : Finset V)).card = 2 := by
          let C : Finset V := {f 7, f 8}
          let E : Finset V := {f 9, f 10}
          have hdisj : Disjoint (G.neighborFinset (f 6) ∩ C) (G.neighborFinset (f 6) ∩ E) := by
            rw [Finset.disjoint_left]
            intro x hx hxe
            have hxC := (Finset.mem_inter.mp hx).2
            have hxE := (Finset.mem_inter.mp hxe).2
            simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
            rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
            · exact neq 7 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 7 10 (by decide) (hxC.symm.trans hxE)
            · exact neq 8 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 8 10 (by decide) (hxC.symm.trans hxE)
          have hCS : C ⊆ S := by
            intro x hx
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩
          have hES : E ⊆ S := by
            intro x hx
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩
          have hcover : G.neighborFinset (f 6) ∩ S ⊆ C ∪ E := by
            intro x hx
            have hxN := (Finset.mem_inter.mp hx).1
            have hxS := (Finset.mem_inter.mp hx).2
            have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
              rwa [hSsplit] at hxS
            rcases Finset.mem_union.mp hxS' with hx4 | hxij
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl | rfl | rfl
              · exact (h56 ((G.mem_neighborFinset _ _).mp hxN).symm).elim
              · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
              have hk' : k = 9 ∨ k = 10 := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hsub : (G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E) ⊆
              G.neighborFinset (f 6) ∩ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxC | hxE
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, hCS (Finset.mem_inter.mp hxC).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, hES (Finset.mem_inter.mp hxE).2⟩
          have hsup : G.neighborFinset (f 6) ∩ S ⊆
              (G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E) := by
            intro x hx
            rcases Finset.mem_union.mp (hcover hx) with hC | hE
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
          have hcardU : ((G.neighborFinset (f 6) ∩ C) ∪ (G.neighborFinset (f 6) ∩ E)).card =
              (G.neighborFinset (f 6) ∩ C).card + (G.neighborFinset (f 6) ∩ E).card :=
            Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          have hge := Finset.card_le_card hsup
          have hS : (G.neighborFinset (f 6) ∩ S).card = 2 := hr6e
          simp only [C, E] at hcardU hle hge
          omega
        have split7 : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card +
            (G.neighborFinset (f 7) ∩ ({f 9, f 10} : Finset V)).card = 2 := by
          let C : Finset V := {f 5, f 6}
          let E : Finset V := {f 9, f 10}
          have hdisj : Disjoint (G.neighborFinset (f 7) ∩ C) (G.neighborFinset (f 7) ∩ E) := by
            rw [Finset.disjoint_left]
            intro x hx hxe
            have hxC := (Finset.mem_inter.mp hx).2
            have hxE := (Finset.mem_inter.mp hxe).2
            simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
            rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
            · exact neq 5 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 5 10 (by decide) (hxC.symm.trans hxE)
            · exact neq 6 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 6 10 (by decide) (hxC.symm.trans hxE)
          have hCS : C ⊆ S := by
            intro x hx
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩
          have hES : E ⊆ S := by
            intro x hx
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩
          have hcover : G.neighborFinset (f 7) ∩ S ⊆ C ∪ E := by
            intro x hx
            have hxN := (Finset.mem_inter.mp hx).1
            have hxS := (Finset.mem_inter.mp hx).2
            have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
              rwa [hSsplit] at hxS
            rcases Finset.mem_union.mp hxS' with hx4 | hxij
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl | rfl | rfl
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              · exact (h78 ((G.mem_neighborFinset _ _).mp hxN)).elim
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
              have hk' : k = 9 ∨ k = 10 := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hsub : (G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E) ⊆
              G.neighborFinset (f 7) ∩ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxC | hxE
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, hCS (Finset.mem_inter.mp hxC).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, hES (Finset.mem_inter.mp hxE).2⟩
          have hsup : G.neighborFinset (f 7) ∩ S ⊆
              (G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E) := by
            intro x hx
            rcases Finset.mem_union.mp (hcover hx) with hC | hE
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
          have hcardU : ((G.neighborFinset (f 7) ∩ C) ∪ (G.neighborFinset (f 7) ∩ E)).card =
              (G.neighborFinset (f 7) ∩ C).card + (G.neighborFinset (f 7) ∩ E).card :=
            Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          have hge := Finset.card_le_card hsup
          have hS : (G.neighborFinset (f 7) ∩ S).card = 2 := hr7e
          simp only [C, E] at hcardU hle hge
          omega
        have split8 : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card +
            (G.neighborFinset (f 8) ∩ ({f 9, f 10} : Finset V)).card = 2 := by
          let C : Finset V := {f 5, f 6}
          let E : Finset V := {f 9, f 10}
          have hdisj : Disjoint (G.neighborFinset (f 8) ∩ C) (G.neighborFinset (f 8) ∩ E) := by
            rw [Finset.disjoint_left]
            intro x hx hxe
            have hxC := (Finset.mem_inter.mp hx).2
            have hxE := (Finset.mem_inter.mp hxe).2
            simp [C, E, Finset.mem_insert, Finset.mem_singleton] at hxC hxE
            rcases hxC with hxC | hxC <;> rcases hxE with hxE | hxE
            · exact neq 5 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 5 10 (by decide) (hxC.symm.trans hxE)
            · exact neq 6 9 (by decide) (hxC.symm.trans hxE)
            · exact neq 6 10 (by decide) (hxC.symm.trans hxE)
          have hCS : C ⊆ S := by
            intro x hx
            simp [C, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩
          have hES : E ⊆ S := by
            intro x hx
            simp [E, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            · exact Finset.mem_image.mpr ⟨10, by decide, rfl⟩
          have hcover : G.neighborFinset (f 8) ∩ S ⊆ C ∪ E := by
            intro x hx
            have hxN := (Finset.mem_inter.mp hx).1
            have hxS := (Finset.mem_inter.mp hx).2
            have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
              rwa [hSsplit] at hxS
            rcases Finset.mem_union.mp hxS' with hx4 | hxij
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx4
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl | rfl | rfl
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · exact (h78 ((G.mem_neighborFinset _ _).mp hxN).symm).elim
              · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
            · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
              have hk' : k = 9 ∨ k = 10 := by
                simpa [Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
          have hsub : (G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E) ⊆
              G.neighborFinset (f 8) ∩ S := by
            intro x hx
            rcases Finset.mem_union.mp hx with hxC | hxE
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxC).1, hCS (Finset.mem_inter.mp hxC).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxE).1, hES (Finset.mem_inter.mp hxE).2⟩
          have hsup : G.neighborFinset (f 8) ∩ S ⊆
              (G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E) := by
            intro x hx
            rcases Finset.mem_union.mp (hcover hx) with hC | hE
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hC⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hE⟩))
          have hcardU : ((G.neighborFinset (f 8) ∩ C) ∪ (G.neighborFinset (f 8) ∩ E)).card =
              (G.neighborFinset (f 8) ∩ C).card + (G.neighborFinset (f 8) ∩ E).card :=
            Finset.card_union_of_disjoint hdisj
          have hle := Finset.card_le_card hsub
          have hge := Finset.card_le_card hsup
          have hS : (G.neighborFinset (f 8) ∩ S).card = 2 := hr8e
          simp only [C, E] at hcardU hle hge
          omega
        have countP : (G.neighborFinset (f 9) ∩ Four).card =
            (if G.Adj (f 9) (f 5) then 1 else 0) +
              ((if G.Adj (f 9) (f 6) then 1 else 0) +
                ((if G.Adj (f 9) (f 7) then 1 else 0) +
                  (if G.Adj (f 9) (f 8) then 1 else 0))) := by
          have hEq : G.neighborFinset (f 9) ∩ Four =
              ({f 5, f 6, f 7, f 8} : Finset V).filter (fun x => G.Adj (f 9) x) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hx
              refine ⟨?_, (G.mem_neighborFinset _ _).mp hx.1⟩
              obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx.2
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hk' with rfl | rfl | rfl | rfl <;> simp
            · intro hx
              refine ⟨(G.mem_neighborFinset _ _).mpr hx.2, ?_⟩
              rcases hx.1 with rfl | rfl | rfl | rfl
              · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
              · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩
              · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
              · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩
          rw [hEq, Finset.card_eq_sum_ones, Finset.sum_filter]
          have hnot (a b c d : Fin 11) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) :
              f a ∉ ({f b, f c, f d} : Finset V) := by
            intro h
            simp [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h
            · exact neq a b hab h
            · exact neq a c hac h
            · exact neq a d had h
          rw [Finset.sum_insert (hnot 5 6 7 8 (by decide) (by decide) (by decide))]
          rw [Finset.sum_insert (by
            intro h
            simp [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact neq 6 7 (by decide) h
            · exact neq 6 8 (by decide) h)]
          rw [Finset.sum_insert (by
            intro h
            simp [Finset.mem_singleton] at h
            exact neq 7 8 (by decide) h), Finset.sum_singleton]
        have pairCard (i a b : Fin 11) (hab : a ≠ b) :
            (G.neighborFinset (f i) ∩ ({f a, f b} : Finset V)).card =
              (if G.Adj (f i) (f a) then 1 else 0) +
                (if G.Adj (f i) (f b) then 1 else 0) := by
          have hEq : G.neighborFinset (f i) ∩ ({f a, f b} : Finset V) =
              ({f a, f b} : Finset V).filter (fun x => G.Adj (f i) x) := by
            ext x
            simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_insert,
              Finset.mem_singleton]
            constructor
            · intro hx
              exact ⟨hx.2, (G.mem_neighborFinset _ _).mp hx.1⟩
            · intro hx
              exact ⟨(G.mem_neighborFinset _ _).mpr hx.2, hx.1⟩
          rw [hEq, Finset.card_eq_sum_ones, Finset.sum_filter,
            Finset.sum_insert (by
              intro h
              simp [Finset.mem_singleton] at h
              exact neq a b hab h), Finset.sum_singleton]
        have same56 (h5 : G.Adj (f 10) (f 5)) (h6 : G.Adj (f 10) (f 6))
            (hp : G.neighborFinset (f 10) ∩ Four = {f 5, f 6}) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          have n107 : ¬ G.Adj (f 10) (f 7) := by
            intro h
            have hmem : f 7 ∈ G.neighborFinset (f 10) ∩ Four :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                Finset.mem_image.mpr ⟨7, by decide, rfl⟩⟩
            rw [hp] at hmem
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact neq 7 5 (by decide) h
            · exact neq 7 6 (by decide) h
          have n108 : ¬ G.Adj (f 10) (f 8) := by
            intro h
            have hmem : f 8 ∈ G.neighborFinset (f 10) ∩ Four :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                Finset.mem_image.mpr ⟨8, by decide, rfl⟩⟩
            rw [hp] at hmem
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact neq 8 5 (by decide) h
            · exact neq 8 6 (by decide) h
          have bad57 (ha : G.Adj (f 9) (f 5)) (hb : ¬ G.Adj (f 9) (f 6))
              (hc : G.Adj (f 9) (f 7)) (hd : ¬ G.Adj (f 9) (f 8)) : False := by
            have sU := pairCard 5 9 10 (by decide)
            rw [if_pos ha.symm, if_pos h5.symm] at sU
            have cU : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 0 := by
              have hs := split5
              omega
            have nUv : ¬ G.Adj (f 5) (f 7) := by
              intro h
              have : f 7 ∈ G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 5) (f 8) := by
              intro h
              have : f 8 ∈ G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 7 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n107 h.symm)] at sV
            have cV : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
              have hs := split7
              omega
            have hUpV : G.Adj (f 6) (f 7) := by
              by_cases hvu : G.Adj (f 7) (f 5)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 7) (f 6)
                · exact hvup.symm
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg hvu, if_neg hvup] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 6) (f 8) := by
              intro h
              have pc := pairCard 6 7 8 (by decide)
              rw [if_pos hUpV, if_pos h] at pc
              have sp := pairCard 6 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos h6.symm] at sp
              have hs := split6
              omega
            have sVp := pairCard 8 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n108 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 2 := by
              have hs := split8
              omega
            have hVpU : G.Adj (f 8) (f 5) := by
              by_cases hu : G.Adj (f 8) (f 5)
              · exact hu
              · by_cases hup : G.Adj (f 8) (f 6)
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_neg hu, if_pos hup] at pc
                  omega
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_neg hu, if_neg hup] at pc
                  omega
            exact nUvp hVpU.symm
          have bad58 (ha : G.Adj (f 9) (f 5)) (hb : ¬ G.Adj (f 9) (f 6))
              (hc : G.Adj (f 9) (f 8)) (hd : ¬ G.Adj (f 9) (f 7)) : False := by
            have sU := pairCard 5 9 10 (by decide)
            rw [if_pos ha.symm, if_pos h5.symm] at sU
            have cU : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 0 := by
              have hs := split5
              omega
            have nUv : ¬ G.Adj (f 5) (f 8) := by
              intro h
              have : f 8 ∈ G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 5) (f 7) := by
              intro h
              have : f 7 ∈ G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 8 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n108 h.symm)] at sV
            have cV : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
              have hs := split8
              omega
            have hUpV : G.Adj (f 6) (f 8) := by
              by_cases hvu : G.Adj (f 8) (f 5)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 8) (f 6)
                · exact hvup.symm
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_neg hvu, if_neg hvup] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 6) (f 7) := by
              intro h
              have pc := pairCard 6 7 8 (by decide)
              rw [if_pos h, if_pos hUpV] at pc
              have sp := pairCard 6 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos h6.symm] at sp
              have hs := split6
              omega
            have sVp := pairCard 7 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n107 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 2 := by
              have hs := split7
              omega
            have hVpU : G.Adj (f 7) (f 5) := by
              by_cases hu : G.Adj (f 7) (f 5)
              · exact hu
              · by_cases hup : G.Adj (f 7) (f 6)
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg hu, if_pos hup] at pc
                  omega
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg hu, if_neg hup] at pc
                  omega
            exact nUvp hVpU.symm
          have bad67 (ha : G.Adj (f 9) (f 6)) (hb : ¬ G.Adj (f 9) (f 5))
              (hc : G.Adj (f 9) (f 7)) (hd : ¬ G.Adj (f 9) (f 8)) : False := by
            have sU := pairCard 6 9 10 (by decide)
            rw [if_pos ha.symm, if_pos h6.symm] at sU
            have cU : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 0 := by
              have hs := split6
              omega
            have nUv : ¬ G.Adj (f 6) (f 7) := by
              intro h
              have : f 7 ∈ G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 6) (f 8) := by
              intro h
              have : f 8 ∈ G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 7 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n107 h.symm)] at sV
            have cV : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
              have hs := split7
              omega
            have hUpV : G.Adj (f 5) (f 7) := by
              by_cases hvu : G.Adj (f 7) (f 6)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 7) (f 5)
                · exact hvup.symm
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg hvup, if_neg hvu] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 5) (f 8) := by
              intro h
              have pc := pairCard 5 7 8 (by decide)
              rw [if_pos hUpV, if_pos h] at pc
              have sp := pairCard 5 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos h5.symm] at sp
              have hs := split5
              omega
            have sVp := pairCard 8 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n108 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 2 := by
              have hs := split8
              omega
            have hVpU : G.Adj (f 8) (f 6) := by
              by_cases hu : G.Adj (f 8) (f 6)
              · exact hu
              · by_cases hup : G.Adj (f 8) (f 5)
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_pos hup, if_neg hu] at pc
                  omega
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_neg hup, if_neg hu] at pc
                  omega
            exact nUvp hVpU.symm
          have bad68 (ha : G.Adj (f 9) (f 6)) (hb : ¬ G.Adj (f 9) (f 5))
              (hc : G.Adj (f 9) (f 8)) (hd : ¬ G.Adj (f 9) (f 7)) : False := by
            have sU := pairCard 6 9 10 (by decide)
            rw [if_pos ha.symm, if_pos h6.symm] at sU
            have cU : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 0 := by
              have hs := split6
              omega
            have nUv : ¬ G.Adj (f 6) (f 8) := by
              intro h
              have : f 8 ∈ G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 6) (f 7) := by
              intro h
              have : f 7 ∈ G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 8 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n108 h.symm)] at sV
            have cV : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
              have hs := split8
              omega
            have hUpV : G.Adj (f 5) (f 8) := by
              by_cases hvu : G.Adj (f 8) (f 6)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 8) (f 5)
                · exact hvup.symm
                · have pc := pairCard 8 5 6 (by decide)
                  rw [if_neg hvup, if_neg hvu] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 5) (f 7) := by
              intro h
              have pc := pairCard 5 7 8 (by decide)
              rw [if_pos h, if_pos hUpV] at pc
              have sp := pairCard 5 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos h5.symm] at sp
              have hs := split5
              omega
            have sVp := pairCard 7 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n107 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 2 := by
              have hs := split7
              omega
            have hVpU : G.Adj (f 7) (f 6) := by
              by_cases hu : G.Adj (f 7) (f 6)
              · exact hu
              · by_cases hup : G.Adj (f 7) (f 5)
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_pos hup, if_neg hu] at pc
                  omega
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg hup, if_neg hu] at pc
                  omega
            exact nUvp hVpU.symm
          have goodCase (a5 : ¬ G.Adj (f 9) (f 5)) (a6 : ¬ G.Adj (f 9) (f 6))
              (a7 : G.Adj (f 9) (f 7)) (a8 : G.Adj (f 9) (f 8)) :
              ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
            have s5 := pairCard 5 9 10 (by decide)
            rw [if_neg (fun h => a5 h.symm), if_pos h5.symm] at s5
            have c5 : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
              have hs := split5
              omega
            by_cases h57 : G.Adj (f 5) (f 7)
            · have n58 : ¬ G.Adj (f 5) (f 8) := by
                intro h
                have pc := pairCard 5 7 8 (by decide)
                rw [if_pos h57, if_pos h] at pc
                omega
              have h68 : G.Adj (f 8) (f 6) := by
                have s8 := pairCard 8 9 10 (by decide)
                rw [if_pos a8.symm, if_neg (fun h => n108 h.symm)] at s8
                have c8 : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
                  have hs := split8
                  omega
                by_cases h85 : G.Adj (f 8) (f 5)
                · exact (n58 h85.symm).elim
                · by_cases h86 : G.Adj (f 8) (f 6)
                  · exact h86
                  · have pc := pairCard 8 5 6 (by decide)
                    rw [if_neg h85, if_neg h86] at pc
                    omega
              exact c8of 0 1 5 10 6 8 4 3
                h01 h15 h5.symm h6 h68.symm h48.symm h34.symm h03.symm
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
            · have h58 : G.Adj (f 5) (f 8) := by
                by_cases h : G.Adj (f 5) (f 8)
                · exact h
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg h57, if_neg h] at pc
                  omega
              have h67 : G.Adj (f 7) (f 6) := by
                have s7 := pairCard 7 9 10 (by decide)
                rw [if_pos a7.symm, if_neg (fun h => n107 h.symm)] at s7
                have c7 : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
                  have hs := split7
                  omega
                by_cases h75 : G.Adj (f 7) (f 5)
                · exact (h57 h75.symm).elim
                · by_cases h76 : G.Adj (f 7) (f 6)
                  · exact h76
                  · have pc := pairCard 7 5 6 (by decide)
                    rw [if_neg h75, if_neg h76] at pc
                    omega
              exact c8of 0 1 5 10 6 7 3 4
                h01 h15 h5.symm h6 h67.symm h37.symm h34 h04.symm
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
          by_cases a5 : G.Adj (f 9) (f 5) <;>
            by_cases a6 : G.Adj (f 9) (f 6) <;>
            by_cases a7 : G.Adj (f 9) (f 7) <;>
            by_cases a8 : G.Adj (f 9) (f 8)
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_pos a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_neg a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact (forbid (f 9) (f 5) (f 10) (f 6) a5 h5.symm h6 a6.symm
              (neq 9 10 (by decide)) (neq 5 6 (by decide))).elim
          · have hcount := countP
            rw [if_pos a5, if_neg a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact (bad57 a5 a6 a7 a8).elim
          · exact (bad58 a5 a6 a8 a7).elim
          · have hcount := countP
            rw [if_pos a5, if_neg a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_pos a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact (bad67 a6 a5 a7 a8).elim
          · exact (bad68 a6 a5 a8 a7).elim
          · have hcount := countP
            rw [if_neg a5, if_pos a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · exact goodCase a5 a6 a7 a8
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_pos a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_neg a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
        have same78 (hq7 : G.Adj (f 10) (f 7)) (hq8 : G.Adj (f 10) (f 8))
            (hp78 : G.neighborFinset (f 10) ∩ Four = {f 7, f 8}) :
            ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
          have n105 : ¬ G.Adj (f 10) (f 5) := by
            intro h
            have hmem : f 5 ∈ G.neighborFinset (f 10) ∩ Four :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                Finset.mem_image.mpr ⟨5, by decide, rfl⟩⟩
            rw [hp78] at hmem
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact neq 5 7 (by decide) h
            · exact neq 5 8 (by decide) h
          have n106 : ¬ G.Adj (f 10) (f 6) := by
            intro h
            have hmem : f 6 ∈ G.neighborFinset (f 10) ∩ Four :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                Finset.mem_image.mpr ⟨6, by decide, rfl⟩⟩
            rw [hp78] at hmem
            simp [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact neq 6 7 (by decide) h
            · exact neq 6 8 (by decide) h
          have bad75 (ha : G.Adj (f 9) (f 7)) (hb : ¬ G.Adj (f 9) (f 8))
              (hc : G.Adj (f 9) (f 5)) (hd : ¬ G.Adj (f 9) (f 6)) : False := by
            have sU := pairCard 7 9 10 (by decide)
            rw [if_pos ha.symm, if_pos hq7.symm] at sU
            have cU : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 0 := by
              have hs := split7
              omega
            have nUv : ¬ G.Adj (f 7) (f 5) := by
              intro h
              have : f 5 ∈ G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 7) (f 6) := by
              intro h
              have : f 6 ∈ G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 5 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n105 h.symm)] at sV
            have cV : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
              have hs := split5
              omega
            have hUpV : G.Adj (f 8) (f 5) := by
              by_cases hvu : G.Adj (f 5) (f 7)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 5) (f 8)
                · exact hvup.symm
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg hvu, if_neg hvup] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 8) (f 6) := by
              intro h
              have pc := pairCard 8 5 6 (by decide)
              rw [if_pos hUpV, if_pos h] at pc
              have sp := pairCard 8 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos hq8.symm] at sp
              have hs := split8
              omega
            have sVp := pairCard 6 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n106 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 2 := by
              have hs := split6
              omega
            have hVpU : G.Adj (f 6) (f 7) := by
              by_cases hu : G.Adj (f 6) (f 7)
              · exact hu
              · by_cases hup : G.Adj (f 6) (f 8)
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_neg hu, if_pos hup] at pc
                  omega
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_neg hu, if_neg hup] at pc
                  omega
            exact nUvp hVpU.symm
          have bad76 (ha : G.Adj (f 9) (f 7)) (hb : ¬ G.Adj (f 9) (f 8))
              (hc : G.Adj (f 9) (f 6)) (hd : ¬ G.Adj (f 9) (f 5)) : False := by
            have sU := pairCard 7 9 10 (by decide)
            rw [if_pos ha.symm, if_pos hq7.symm] at sU
            have cU : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 0 := by
              have hs := split7
              omega
            have nUv : ¬ G.Adj (f 7) (f 6) := by
              intro h
              have : f 6 ∈ G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 7) (f 5) := by
              intro h
              have : f 5 ∈ G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 6 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n106 h.symm)] at sV
            have cV : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
              have hs := split6
              omega
            have hUpV : G.Adj (f 8) (f 6) := by
              by_cases hvu : G.Adj (f 6) (f 7)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 6) (f 8)
                · exact hvup.symm
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_neg hvu, if_neg hvup] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 8) (f 5) := by
              intro h
              have pc := pairCard 8 5 6 (by decide)
              rw [if_pos h, if_pos hUpV] at pc
              have sp := pairCard 8 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos hq8.symm] at sp
              have hs := split8
              omega
            have sVp := pairCard 5 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n105 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 2 := by
              have hs := split5
              omega
            have hVpU : G.Adj (f 5) (f 7) := by
              by_cases hu : G.Adj (f 5) (f 7)
              · exact hu
              · by_cases hup : G.Adj (f 5) (f 8)
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg hu, if_pos hup] at pc
                  omega
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg hu, if_neg hup] at pc
                  omega
            exact nUvp hVpU.symm
          have bad85 (ha : G.Adj (f 9) (f 8)) (hb : ¬ G.Adj (f 9) (f 7))
              (hc : G.Adj (f 9) (f 5)) (hd : ¬ G.Adj (f 9) (f 6)) : False := by
            have sU := pairCard 8 9 10 (by decide)
            rw [if_pos ha.symm, if_pos hq8.symm] at sU
            have cU : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 0 := by
              have hs := split8
              omega
            have nUv : ¬ G.Adj (f 8) (f 5) := by
              intro h
              have : f 5 ∈ G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 8) (f 6) := by
              intro h
              have : f 6 ∈ G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 5 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n105 h.symm)] at sV
            have cV : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
              have hs := split5
              omega
            have hUpV : G.Adj (f 7) (f 5) := by
              by_cases hvu : G.Adj (f 5) (f 8)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 5) (f 7)
                · exact hvup.symm
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg hvup, if_neg hvu] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 7) (f 6) := by
              intro h
              have pc := pairCard 7 5 6 (by decide)
              rw [if_pos hUpV, if_pos h] at pc
              have sp := pairCard 7 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos hq7.symm] at sp
              have hs := split7
              omega
            have sVp := pairCard 6 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n106 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 2 := by
              have hs := split6
              omega
            have hVpU : G.Adj (f 6) (f 8) := by
              by_cases hu : G.Adj (f 6) (f 8)
              · exact hu
              · by_cases hup : G.Adj (f 6) (f 7)
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_pos hup, if_neg hu] at pc
                  omega
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_neg hup, if_neg hu] at pc
                  omega
            exact nUvp hVpU.symm
          have bad86 (ha : G.Adj (f 9) (f 8)) (hb : ¬ G.Adj (f 9) (f 7))
              (hc : G.Adj (f 9) (f 6)) (hd : ¬ G.Adj (f 9) (f 5)) : False := by
            have sU := pairCard 8 9 10 (by decide)
            rw [if_pos ha.symm, if_pos hq8.symm] at sU
            have cU : (G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V)).card = 0 := by
              have hs := split8
              omega
            have nUv : ¬ G.Adj (f 8) (f 6) := by
              intro h
              have : f 6 ∈ G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have nUvp : ¬ G.Adj (f 8) (f 5) := by
              intro h
              have : f 5 ∈ G.neighborFinset (f 8) ∩ ({f 5, f 6} : Finset V) :=
                Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h, Finset.mem_insert_self _ _⟩
              simp [Finset.card_eq_zero.mp cU] at this
            have sV := pairCard 6 9 10 (by decide)
            rw [if_pos hc.symm, if_neg (fun h => n106 h.symm)] at sV
            have cV : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
              have hs := split6
              omega
            have hUpV : G.Adj (f 7) (f 6) := by
              by_cases hvu : G.Adj (f 6) (f 8)
              · exact (nUv hvu.symm).elim
              · by_cases hvup : G.Adj (f 6) (f 7)
                · exact hvup.symm
                · have pc := pairCard 6 7 8 (by decide)
                  rw [if_neg hvup, if_neg hvu] at pc
                  omega
            have nUpVp : ¬ G.Adj (f 7) (f 5) := by
              intro h
              have pc := pairCard 7 5 6 (by decide)
              rw [if_pos h, if_pos hUpV] at pc
              have sp := pairCard 7 9 10 (by decide)
              rw [if_neg (fun hadj => hb hadj.symm), if_pos hq7.symm] at sp
              have hs := split7
              omega
            have sVp := pairCard 5 9 10 (by decide)
            rw [if_neg (fun h => hd h.symm), if_neg (fun h => n105 h.symm)] at sVp
            have cVp : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 2 := by
              have hs := split5
              omega
            have hVpU : G.Adj (f 5) (f 8) := by
              by_cases hu : G.Adj (f 5) (f 8)
              · exact hu
              · by_cases hup : G.Adj (f 5) (f 7)
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_pos hup, if_neg hu] at pc
                  omega
                · have pc := pairCard 5 7 8 (by decide)
                  rw [if_neg hup, if_neg hu] at pc
                  omega
            exact nUvp hVpU.symm
          have good78 (a5 : G.Adj (f 9) (f 5)) (a6 : G.Adj (f 9) (f 6))
              (a7 : ¬ G.Adj (f 9) (f 7)) (a8 : ¬ G.Adj (f 9) (f 8)) :
              ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
            have s7 := pairCard 7 9 10 (by decide)
            rw [if_neg (fun h => a7 h.symm), if_pos hq7.symm] at s7
            have c7 : (G.neighborFinset (f 7) ∩ ({f 5, f 6} : Finset V)).card = 1 := by
              have hs := split7
              omega
            by_cases h75 : G.Adj (f 7) (f 5)
            · have n76 : ¬ G.Adj (f 7) (f 6) := by
                intro h
                have pc := pairCard 7 5 6 (by decide)
                rw [if_pos h75, if_pos h] at pc
                omega
              have h86 : G.Adj (f 8) (f 6) := by
                have s6 := pairCard 6 9 10 (by decide)
                rw [if_pos a6.symm, if_neg (fun h => n106 h.symm)] at s6
                have c6 : (G.neighborFinset (f 6) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
                  have hs := split6
                  omega
                by_cases h67 : G.Adj (f 6) (f 7)
                · exact (n76 h67.symm).elim
                · by_cases h68 : G.Adj (f 6) (f 8)
                  · exact h68.symm
                  · have pc := pairCard 6 7 8 (by decide)
                    rw [if_neg h67, if_neg h68] at pc
                    omega
              exact c8of 0 1 5 7 10 8 6 2
                h01 h15 h75.symm hq7.symm hq8 h86 h26.symm h02.symm
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
            · have h76 : G.Adj (f 7) (f 6) := by
                by_cases h : G.Adj (f 7) (f 6)
                · exact h
                · have pc := pairCard 7 5 6 (by decide)
                  rw [if_neg h75, if_neg h] at pc
                  omega
              have h85 : G.Adj (f 8) (f 5) := by
                have s5 := pairCard 5 9 10 (by decide)
                rw [if_pos a5.symm, if_neg (fun h => n105 h.symm)] at s5
                have c5 : (G.neighborFinset (f 5) ∩ ({f 7, f 8} : Finset V)).card = 1 := by
                  have hs := split5
                  omega
                by_cases h57 : G.Adj (f 5) (f 7)
                · exact (h75 h57.symm).elim
                · by_cases h58 : G.Adj (f 5) (f 8)
                  · exact h58.symm
                  · have pc := pairCard 5 7 8 (by decide)
                    rw [if_neg h57, if_neg h58] at pc
                    omega
              exact c8of 0 1 5 8 10 7 6 2
                h01 h15 h85.symm hq8.symm hq7 h76 h26.symm h02.symm
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide)
          by_cases a5 : G.Adj (f 9) (f 5) <;>
            by_cases a6 : G.Adj (f 9) (f 6) <;>
            by_cases a7 : G.Adj (f 9) (f 7) <;>
            by_cases a8 : G.Adj (f 9) (f 8)
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_pos a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_pos a5, if_pos a6, if_neg a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact good78 a5 a6 a7 a8
          · have hcount := countP
            rw [if_pos a5, if_neg a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact (bad75 a7 a8 a5 a6).elim
          · exact (bad85 a8 a7 a5 a6).elim
          · have hcount := countP
            rw [if_pos a5, if_neg a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_pos a6, if_pos a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · exact (bad76 a7 a8 a6 a5).elim
          · exact (bad86 a8 a7 a6 a5).elim
          · have hcount := countP
            rw [if_neg a5, if_pos a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · exact (forbid (f 9) (f 7) (f 10) (f 8) a7 hq7.symm hq8 a8.symm
              (neq 9 10 (by decide)) (neq 7 8 (by decide))).elim
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_pos a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_neg a7, if_pos a8] at hcount
            rw [hP] at hcount
            omega
          · have hcount := countP
            rw [if_neg a5, if_neg a6, if_neg a7, if_neg a8] at hcount
            rw [hP] at hcount
            omega
        obtain ⟨x, y, hxy, hpair⟩ := Finset.card_eq_two.mp hQ
        have hxmem : x ∈ G.neighborFinset (f 10) ∩ Four := by
          rw [hpair]; exact Finset.mem_insert_self _ _
        have hymem : y ∈ G.neighborFinset (f 10) ∩ Four := by
          rw [hpair]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hxadj : G.Adj (f 10) x := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hxmem).1
        have hyadj : G.Adj (f 10) y := (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hymem).1
        have hx4 : x = f 5 ∨ x = f 6 ∨ x = f 7 ∨ x = f 8 := by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hxmem).2
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl <;> simp
        have hy4 : y = f 5 ∨ y = f 6 ∨ y = f 7 ∨ y = f 8 := by
          obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hymem).2
          have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
            simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
          rcases hk' with rfl | rfl | rfl | rfl <;> simp
        rcases hx4 with rfl | rfl | rfl | rfl <;> rcases hy4 with rfl | rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact same56 hxadj hyadj hpair
        · exact q57 hxadj hyadj
        · exact q58 hxadj hyadj
        · exact same56 hyadj hxadj (by simpa [Finset.pair_comm] using hpair)
        · exact (hxy rfl).elim
        · exact q67 hxadj hyadj
        · exact q68 hxadj hyadj
        · exact q57 hyadj hxadj
        · exact q67 hyadj hxadj
        · exact (hxy rfl).elim
        · exact same78 hxadj hyadj hpair
        · exact q58 hyadj hxadj
        · exact q68 hyadj hxadj
        · exact same78 hyadj hxadj (by simpa [Finset.pair_comm] using hpair)
        · exact (hxy rfl).elim
      · have hFourS : Four ⊆ S := by
          rw [hSsplit]
          exact Finset.subset_union_left
        have subset9 : G.neighborFinset (f 9) ∩ S ⊆ Four := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxS := (Finset.mem_inter.mp hx).2
          have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
            rwa [hSsplit] at hxS
          rcases Finset.mem_union.mp hxS' with hx4 | hxij
          · exact hx4
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
            have hk' : k = 9 ∨ k = 10 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hk
            rcases hk' with rfl | rfl
            · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
            · exact (hpq ((G.mem_neighborFinset _ _).mp hxN)).elim
        have subset10 : G.neighborFinset (f 10) ∩ S ⊆ Four := by
          intro x hx
          have hxN := (Finset.mem_inter.mp hx).1
          have hxS := (Finset.mem_inter.mp hx).2
          have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
            rwa [hSsplit] at hxS
          rcases Finset.mem_union.mp hxS' with hx4 | hxij
          · exact hx4
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
            have hk' : k = 9 ∨ k = 10 := by
              simpa [Finset.mem_insert, Finset.mem_singleton] using hk
            rcases hk' with rfl | rfl
            · exact (hpq (((G.mem_neighborFinset _ _).mp hxN).symm)).elim
            · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
        have cardOf (i : Fin 11) (hri : r i = 3)
            (hsub : G.neighborFinset (f i) ∩ S ⊆ Four) :
            (G.neighborFinset (f i) ∩ Four).card = 3 := by
          have hle : (G.neighborFinset (f i) ∩ Four).card ≤ (G.neighborFinset (f i) ∩ S).card :=
            Finset.card_le_card (fun x hx =>
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
                hFourS (Finset.mem_inter.mp hx).2⟩)
          have hge : (G.neighborFinset (f i) ∩ S).card ≤ (G.neighborFinset (f i) ∩ Four).card :=
            Finset.card_le_card (fun x hx =>
              Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hsub hx⟩)
          have hcard : (G.neighborFinset (f i) ∩ S).card = 3 := hri
          omega
        have hP := cardOf 9 hr9e subset9
        have hQ := cardOf 10 hr10e subset10
        let A := G.neighborFinset (f 9) ∩ Four
        let B := G.neighborFinset (f 10) ∩ Four
        have hinter : 2 ≤ (A ∩ B).card := by
          have hsum := Finset.card_union_add_card_inter A B
          have hle : (A ∪ B).card ≤ 4 := by
            have h := Finset.card_le_card
              (Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                (Finset.inter_subset_right : B ⊆ Four))
            rwa [hFour] at h
          rw [show A.card = 3 from hP, show B.card = 3 from hQ] at hsum
          omega
        obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
        exact (forbid (f 9) a (f 10) b
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1)
          (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1).symm)
          ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1)
          (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1).symm)
          (neq 9 10 (by decide)) hab).elim
    · rcases htwo with ⟨hex, hr9e, hr10e⟩
      by_cases hpq : G.Adj (f 9) (f 10)
      · have hpos : False :=
          by
            have hFourS : Four ⊆ S := by
              rw [hSsplit]
              exact Finset.subset_union_left
            have hout (j : Fin 11) (hj : j = 9 ∨ j = 10) : f j ∉ Four := by
              intro h
              obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp h
              have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
              rcases hj with rfl | rfl
              · rcases hk' with rfl | rfl | rfl | rfl
                · exact neq 5 9 (by decide) hfk
                · exact neq 6 9 (by decide) hfk
                · exact neq 7 9 (by decide) hfk
                · exact neq 8 9 (by decide) hfk
              · rcases hk' with rfl | rfl | rfl | rfl
                · exact neq 5 10 (by decide) hfk
                · exact neq 6 10 (by decide) hfk
                · exact neq 7 10 (by decide) hfk
                · exact neq 8 10 (by decide) hfk
            have h9out : f 9 ∉ Four := hout 9 (by decide : (9 : Fin 11) = 9 ∨ (9 : Fin 11) = 10)
            have h10out : f 10 ∉ Four := hout 10 (by decide : (10 : Fin 11) = 9 ∨ (10 : Fin 11) = 10)
            have h9S : f 9 ∈ S := Finset.mem_image.mpr ⟨9, by decide, rfl⟩
            have h10S : f 10 ∈ S := Finset.mem_image.mpr ⟨10, by decide, rfl⟩
            have cover9 : G.neighborFinset (f 9) ∩ S ⊆ insert (f 10) Four := by
              intro x hx
              have hxN := (Finset.mem_inter.mp hx).1
              have hxS := (Finset.mem_inter.mp hx).2
              have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                rwa [hSsplit] at hxS
              rcases Finset.mem_union.mp hxS' with hx4 | hxij
              · exact Finset.mem_insert_of_mem hx4
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                have hk' : k = 9 ∨ k = 10 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl
                · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                · exact Finset.mem_insert_self _ _
            have cover10 : G.neighborFinset (f 10) ∩ S ⊆ insert (f 9) Four := by
              intro x hx
              have hxN := (Finset.mem_inter.mp hx).1
              have hxS := (Finset.mem_inter.mp hx).2
              have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                rwa [hSsplit] at hxS
              rcases Finset.mem_union.mp hxS' with hx4 | hxij
              · exact Finset.mem_insert_of_mem hx4
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                have hk' : k = 9 ∨ k = 10 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl
                · exact Finset.mem_insert_self _ _
                · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
            have c9 : (G.neighborFinset (f 9) ∩ Four).card = 2 := by
              have hmem : f 10 ∈ G.neighborFinset (f 9) := (G.mem_neighborFinset _ _).mpr (hpq)
              have hnot : f 10 ∉ G.neighborFinset (f 9) ∩ Four := fun h => h10out (Finset.mem_inter.mp h).2
              have hEq : G.neighborFinset (f 9) ∩ S = insert (f 10) (G.neighborFinset (f 9) ∩ Four) := by
                ext x
                constructor
                · intro hx
                  rcases Finset.mem_insert.mp (cover9 hx) with hxj | hx4
                  · exact Finset.mem_insert.mpr (Or.inl hxj)
                  · exact Finset.mem_insert.mpr (Or.inr
                    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                · intro hx
                  rcases Finset.mem_insert.mp hx with hxj | hx4
                  · rw [hxj]
                    exact Finset.mem_inter.mpr ⟨hmem, h10S⟩
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                    hFourS (Finset.mem_inter.mp hx4).2⟩
              have hc := congrArg Finset.card hEq
              rw [Finset.card_insert_of_notMem hnot] at hc
              have hcard : (G.neighborFinset (f 9) ∩ S).card = 3 := hr9e
              omega
            have c10 : (G.neighborFinset (f 10) ∩ Four).card = 2 := by
              have hmem : f 9 ∈ G.neighborFinset (f 10) := (G.mem_neighborFinset _ _).mpr (hpq.symm)
              have hnot : f 9 ∉ G.neighborFinset (f 10) ∩ Four := fun h => h9out (Finset.mem_inter.mp h).2
              have hEq : G.neighborFinset (f 10) ∩ S = insert (f 9) (G.neighborFinset (f 10) ∩ Four) := by
                ext x
                constructor
                · intro hx
                  rcases Finset.mem_insert.mp (cover10 hx) with hxj | hx4
                  · exact Finset.mem_insert.mpr (Or.inl hxj)
                  · exact Finset.mem_insert.mpr (Or.inr
                    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                · intro hx
                  rcases Finset.mem_insert.mp hx with hxj | hx4
                  · rw [hxj]
                    exact Finset.mem_inter.mpr ⟨hmem, h9S⟩
                  · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                    hFourS (Finset.mem_inter.mp hx4).2⟩
              have hc := congrArg Finset.card hEq
              rw [Finset.card_insert_of_notMem hnot] at hc
              have hcard : (G.neighborFinset (f 10) ∩ S).card = 3 := hr10e
              omega
            let A := G.neighborFinset (f 9) ∩ Four
            let B := G.neighborFinset (f 10) ∩ Four
            have hAcard : A.card = 2 := c9
            have hBcard : B.card = 2 := c10
            have noAB (x y : V) (hx : x ∈ A) (hy : y ∈ B) (hxy : x ≠ y) : ¬ G.Adj x y := by
              intro h
              exact forbid (f 9) x y (f 10)
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)
                h
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1).symm
                hpq.symm
                (by intro hEq; exact h9out (hEq.symm ▸ (Finset.mem_inter.mp hy).2))
                (by intro hEq; exact h10out (hEq ▸ (Finset.mem_inter.mp hx).2))
            have hFourLR : Four = L ∪ R := by
              ext x
              constructor
              · intro hx
                obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
                have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                  simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl | rfl | rfl
                · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_self _ _))
                · exact Finset.mem_union.mpr (Or.inl (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
                · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
                · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
              · intro hx
                rcases Finset.mem_union.mp hx with hxL | hxR
                · simp [L, Finset.mem_insert, Finset.mem_singleton] at hxL
                  rcases hxL with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨5, by decide, rfl⟩
                  · exact Finset.mem_image.mpr ⟨6, by decide, rfl⟩
                · simp [R, Finset.mem_insert, Finset.mem_singleton] at hxR
                  rcases hxR with rfl | rfl
                  · exact Finset.mem_image.mpr ⟨7, by decide, rfl⟩
                  · exact Finset.mem_image.mpr ⟨8, by decide, rfl⟩
            have hLRdisj : Disjoint L R := by
              rw [Finset.disjoint_left]
              intro x hxL hxR
              simp [L, R, Finset.mem_insert, Finset.mem_singleton] at hxL hxR
              rcases hxL with hxL | hxL <;> rcases hxR with hxR | hxR
              · exact neq 5 7 (by decide) (hxL.symm.trans hxR)
              · exact neq 5 8 (by decide) (hxL.symm.trans hxR)
              · exact neq 6 7 (by decide) (hxL.symm.trans hxR)
              · exact neq 6 8 (by decide) (hxL.symm.trans hxR)
            have hsum9 :
                (∑ i ∈ J, (if G.Adj (f i) (f 9) then 1 else 0)) = A.card := by
              have hpred : ∀ i ∈ J, G.Adj (f i) (f 9) ↔ f i ∈ A := by
                intro i hi
                constructor
                · intro h
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,
                    Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
                · intro h
                  exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1).symm
              have hfilt : J.filter (fun i => G.Adj (f i) (f 9)) =
                  J.filter (fun i => f i ∈ A) := by
                ext i
                constructor
                · intro hi
                  have hmem := Finset.mem_filter.mp hi
                  exact Finset.mem_filter.mpr ⟨hmem.1, (hpred i hmem.1).mp hmem.2⟩
                · intro hi
                  have hmem := Finset.mem_filter.mp hi
                  exact Finset.mem_filter.mpr ⟨hmem.1, (hpred i hmem.1).mpr hmem.2⟩
              have hbij : (J.filter (fun i => f i ∈ A)).card = A.card := by
                refine Finset.card_bij (fun i (hi : i ∈ J.filter (fun i => f i ∈ A)) => f i)
                  ?_ ?_ ?_
                · intro i hi
                  exact (Finset.mem_filter.mp hi).2
                · intro i hi j hj h
                  exact hf.injective h
                · intro b hb
                  have hb4 : b ∈ Four := Finset.inter_subset_right hb
                  obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hb4
                  refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, hkEq⟩
                  rw [hkEq]
                  exact hb
              have hsum := (Finset.sum_filter (s := J)
                  (p := fun i => G.Adj (f i) (f 9)) (f := fun _ => (1 : ℕ))).symm
              rw [hsum]
              rw [(Finset.card_eq_sum_ones (J.filter (fun i => G.Adj (f i) (f 9)))).symm]
              rw [hfilt, hbij]
            have hsum10 :
                (∑ i ∈ J, (if G.Adj (f i) (f 10) then 1 else 0)) = B.card := by
              have hpred : ∀ i ∈ J, G.Adj (f i) (f 10) ↔ f i ∈ B := by
                intro i hi
                constructor
                · intro h
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm,
                    Finset.mem_image.mpr ⟨i, hi, rfl⟩⟩
                · intro h
                  exact ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp h).1).symm
              have hfilt : J.filter (fun i => G.Adj (f i) (f 10)) =
                  J.filter (fun i => f i ∈ B) := by
                ext i
                constructor
                · intro hi
                  have hmem := Finset.mem_filter.mp hi
                  exact Finset.mem_filter.mpr ⟨hmem.1, (hpred i hmem.1).mp hmem.2⟩
                · intro hi
                  have hmem := Finset.mem_filter.mp hi
                  exact Finset.mem_filter.mpr ⟨hmem.1, (hpred i hmem.1).mpr hmem.2⟩
              have hbij : (J.filter (fun i => f i ∈ B)).card = B.card := by
                refine Finset.card_bij (fun i (hi : i ∈ J.filter (fun i => f i ∈ B)) => f i)
                  ?_ ?_ ?_
                · intro i hi
                  exact (Finset.mem_filter.mp hi).2
                · intro i hi j hj h
                  exact hf.injective h
                · intro b hb
                  have hb4 : b ∈ Four := Finset.inter_subset_right hb
                  obtain ⟨k, hk, hkEq⟩ := Finset.mem_image.mp hb4
                  refine ⟨k, Finset.mem_filter.mpr ⟨hk, ?_⟩, hkEq⟩
                  rw [hkEq]
                  exact hb
              have hsum := (Finset.sum_filter (s := J)
                  (p := fun i => G.Adj (f i) (f 10)) (f := fun _ => (1 : ℕ))).symm
              rw [hsum]
              rw [(Finset.card_eq_sum_ones (J.filter (fun i => G.Adj (f i) (f 10)))).symm]
              rw [hfilt, hbij]
            have hadd :
                (∑ i ∈ J, ((if G.Adj (f i) (f 9) then 1 else 0) + (if G.Adj (f i) (f 10) then 1 else 0))) =
                  (∑ i ∈ J, (if G.Adj (f i) (f 9) then 1 else 0)) +
                    ∑ i ∈ J, (if G.Adj (f i) (f 10) then 1 else 0) := by
              exact Finset.sum_add_distrib (s := J)
                (f := fun i => if G.Adj (f i) (f 9) then 1 else 0)
                (g := fun i => if G.Adj (f i) (f 10) then 1 else 0)
            have hcongr :
                (∑ i ∈ J, (G.neighborFinset (f i) ∩ ({f 9, f 10} : Finset V)).card) =
                  (∑ i ∈ J, ((if G.Adj (f i) (f 9) then 1 else 0) +
                    (if G.Adj (f i) (f 10) then 1 else 0))) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              exact pairCard i 9 10 (by decide)
            have hunfold : (G.neighborFinset (f 5) ∩ ({f 9, f 10} : Finset V)).card + ((G.neighborFinset (f 6) ∩ ({f 9, f 10} : Finset V)).card + ((G.neighborFinset (f 7) ∩ ({f 9, f 10} : Finset V)).card + (G.neighborFinset (f 8) ∩ ({f 9, f 10} : Finset V)).card)) =
                ∑ i ∈ J, (G.neighborFinset (f i) ∩ ({f 9, f 10} : Finset V)).card := by
              have hJ : J = insert (5 : Fin 11) (insert 6 (insert 7 ({8} : Finset (Fin 11)))) := by decide
              rw [hJ]
              rw [Finset.sum_insert (by decide : (5 : Fin 11) ∉ insert 6 (insert 7 ({8} : Finset (Fin 11))))]
              rw [Finset.sum_insert (by decide : (6 : Fin 11) ∉ insert 7 ({8} : Finset (Fin 11)))]
              rw [Finset.sum_insert (by decide : (7 : Fin 11) ∉ (({8} : Finset (Fin 11)) : Finset (Fin 11)))]
              rw [Finset.sum_singleton]
            have hspokeCards : (G.neighborFinset (f 5) ∩ ({f 9, f 10} : Finset V)).card + ((G.neighborFinset (f 6) ∩ ({f 9, f 10} : Finset V)).card + ((G.neighborFinset (f 7) ∩ ({f 9, f 10} : Finset V)).card + (G.neighborFinset (f 8) ∩ ({f 9, f 10} : Finset V)).card)) = 4 := by
              rw [hunfold, hcongr, hadd, hsum9, hsum10, hAcard, hBcard]
            have hsym (i j : Fin 11) :
                (if G.Adj (f i) (f j) then 1 else 0) = (if G.Adj (f j) (f i) then 1 else 0) := by
              by_cases h : G.Adj (f i) (f j)
              · rw [if_pos h, if_pos h.symm]
              · rw [if_neg h, if_neg (fun h' => h h'.symm)]
            have er5 : r 5 = ((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 5) (f 8) then 1 else 0)) + ((if G.Adj (f 5) (f 9) then 1 else 0) + (if G.Adj (f 5) (f 10) then 1 else 0)) := by
              have d := decomp5
              rw [pairCard 5 7 8 (by decide), pairCard 5 9 10 (by decide)] at d
              exact d
            have er6 : r 6 = ((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)) + ((if G.Adj (f 6) (f 9) then 1 else 0) + (if G.Adj (f 6) (f 10) then 1 else 0)) := by
              have d := decomp6
              rw [pairCard 6 7 8 (by decide), pairCard 6 9 10 (by decide)] at d
              exact d
            have er7 : r 7 = ((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 7) then 1 else 0)) + ((if G.Adj (f 7) (f 9) then 1 else 0) + (if G.Adj (f 7) (f 10) then 1 else 0)) := by
              have d := decomp7
              have c := pairCard 7 5 6 (by decide)
              rw [hsym 7 5, hsym 7 6] at c
              rw [c, pairCard 7 9 10 (by decide)] at d
              exact d
            have er8 : r 8 = ((if G.Adj (f 5) (f 8) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)) + ((if G.Adj (f 8) (f 9) then 1 else 0) + (if G.Adj (f 8) (f 10) then 1 else 0)) := by
              have d := decomp8
              have c := pairCard 8 5 6 (by decide)
              rw [hsym 8 5, hsym 8 6] at c
              rw [c, pairCard 8 9 10 (by decide)] at d
              exact d
            have hspokeIf : ((if G.Adj (f 5) (f 9) then 1 else 0) + (if G.Adj (f 5) (f 10) then 1 else 0)) + (((if G.Adj (f 6) (f 9) then 1 else 0) + (if G.Adj (f 6) (f 10) then 1 else 0)) + (((if G.Adj (f 7) (f 9) then 1 else 0) + (if G.Adj (f 7) (f 10) then 1 else 0)) + ((if G.Adj (f 8) (f 9) then 1 else 0) + (if G.Adj (f 8) (f 10) then 1 else 0)))) = 4 := by
              have p5 := pairCard 5 9 10 (by decide)
              have p6 := pairCard 6 9 10 (by decide)
              have p7 := pairCard 7 9 10 (by decide)
              have p8 := pairCard 8 9 10 (by decide)
              have h := hspokeCards
              rw [p5, p6, p7, p8] at h
              exact h
            have hsumr : r 5 + (r 6 + (r 7 + r 8)) = 10 := by
              have h5 := hr5.1
              have h6 := hr6.1
              have h7 := hr7.1
              have h8 := hr8.1
              omega
            have heq3 : (if G.Adj (f 5) (f 7) then 1 else 0) + ((if G.Adj (f 5) (f 8) then 1 else 0) + ((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0))) = 3 := by
              have hcross : ((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 5) (f 8) then 1 else 0)) + (((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)) + (((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 7) then 1 else 0)) + ((if G.Adj (f 5) (f 8) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)))) = 6 := by
                have h := hsumr
                rw [er5, er6, er7, er8] at h
                omega
              have htwoe : ((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 5) (f 8) then 1 else 0)) + (((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)) + (((if G.Adj (f 5) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 7) then 1 else 0)) + ((if G.Adj (f 5) (f 8) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)))) = 2 * ((if G.Adj (f 5) (f 7) then 1 else 0) + ((if G.Adj (f 5) (f 8) then 1 else 0) + ((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0)))) := by
                omega
              omega
            have hcap : (A ∩ B).card ≤ 1 := by
              by_contra hgt
              obtain ⟨u, v, hu, hv, huv⟩ :=
                Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
              exact forbid (f 9) u (f 10) v
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1).symm)
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).symm)
                (neq 9 10 (by decide)) huv
            have atMost (T : Finset V) (hsub : T ⊆ Four) (hc : T.card = 2) :
                (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) + ((if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) + ((if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) + (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0))) ≤ 1 := by
              have hTLR : T ⊆ L ∪ R := by
                intro x hx
                have hx4 : x ∈ Four := hsub hx
                rw [hFourLR] at hx4
                exact hx4
              have hdisj : Disjoint (T ∩ L) (T ∩ R) := by
                rw [Finset.disjoint_left]
                intro x hx hx'
                exact Finset.disjoint_left.mp hLRdisj (Finset.mem_inter.mp hx).2
                  (Finset.mem_inter.mp hx').2
              have hU : (T ∩ L) ∪ (T ∩ R) = T := by
                have h1 : (T ∩ L) ∪ (T ∩ R) = T ∩ (L ∪ R) := by
                  exact (Finset.inter_union_distrib_left T L R).symm
                have h2 : T ∩ (L ∪ R) = T := by
                  rw [Finset.inter_eq_left]
                  exact hTLR
                rw [h1, h2]
              have hsumc : (T ∩ L).card + (T ∩ R).card = 2 := by
                have h := Finset.card_union_of_disjoint hdisj
                rw [hU, hc] at h
                exact h.symm
              have htri : (T ∩ L).card = 0 ∨ (T ∩ L).card = 1 ∨ (T ∩ L).card = 2 := by
                omega
              rcases htri with h0 | h1 | h2
              · have hem : T ∩ L = ∅ := Finset.card_eq_zero.mp h0
                have hnot5 : f 5 ∉ T := by
                  intro h
                  have hmem : f 5 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                  rw [hem] at hmem
                  exact Finset.notMem_empty _ hmem
                have hnot6 : f 6 ∉ T := by
                  intro h
                  have hmem : f 6 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                  rw [hem] at hmem
                  exact Finset.notMem_empty _ hmem
                have z57 : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot5 h.2.1)]
                have z58 : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot5 h.2.1)]
                have z67 : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot6 h.2.1)]
                have z68 : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot6 h.2.1)]
                omega
              · have hR1 : (T ∩ R).card = 1 := by omega
                obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
                obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hR1
                have hpL : p ∈ L := by
                  have : p ∈ T ∩ L := by rw [hp]; exact Finset.mem_singleton_self _
                  exact (Finset.mem_inter.mp this).2
                have hqR : q ∈ R := by
                  have : q ∈ T ∩ R := by rw [hq]; exact Finset.mem_singleton_self _
                  exact (Finset.mem_inter.mp this).2
                simp [L, Finset.mem_insert, Finset.mem_singleton] at hpL
                simp [R, Finset.mem_insert, Finset.mem_singleton] at hqR
                rcases hpL with rfl | rfl
                · rcases hqR with rfl | rfl
                  ·
                    have hnotL : f 6 ∉ T := by
                      intro h
                      have hmem : f 6 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                      rw [hp] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 6 5 (by decide) hmem
                    have hnotR : f 8 ∉ T := by
                      intro h
                      have hmem : f 8 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                      rw [hq] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 8 7 (by decide) hmem
                    have hle : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) ≤ 1 := by
                      split_ifs <;> omega
                    have z58 : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotR h.2.2)]
                    have z67 : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have z68 : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    omega
                  ·
                    have hnotL : f 6 ∉ T := by
                      intro h
                      have hmem : f 6 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                      rw [hp] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 6 5 (by decide) hmem
                    have hnotR : f 7 ∉ T := by
                      intro h
                      have hmem : f 7 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                      rw [hq] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 7 8 (by decide) hmem
                    have z57 : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotR h.2.2)]
                    have hle : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) ≤ 1 := by
                      split_ifs <;> omega
                    have z67 : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have z68 : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    omega
                · rcases hqR with rfl | rfl
                  ·
                    have hnotL : f 5 ∉ T := by
                      intro h
                      have hmem : f 5 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                      rw [hp] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 5 6 (by decide) hmem
                    have hnotR : f 8 ∉ T := by
                      intro h
                      have hmem : f 8 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                      rw [hq] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 8 7 (by decide) hmem
                    have z57 : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have z58 : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have hle : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) ≤ 1 := by
                      split_ifs <;> omega
                    have z68 : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotR h.2.2)]
                    omega
                  ·
                    have hnotL : f 5 ∉ T := by
                      intro h
                      have hmem : f 5 ∈ T ∩ L := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                      rw [hp] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 5 6 (by decide) hmem
                    have hnotR : f 7 ∉ T := by
                      intro h
                      have hmem : f 7 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                      rw [hq] at hmem
                      simp [Finset.mem_singleton] at hmem
                      exact neq 7 8 (by decide) hmem
                    have z57 : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have z58 : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotL h.2.1)]
                    have z67 : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                      rw [if_neg (fun h => hnotR h.2.2)]
                    have hle : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) ≤ 1 := by
                      split_ifs <;> omega
                    omega
              · have hR0 : (T ∩ R).card = 0 := by omega
                have hem : T ∩ R = ∅ := Finset.card_eq_zero.mp hR0
                have hnot7 : f 7 ∉ T := by
                  intro h
                  have hmem : f 7 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_self _ _⟩
                  rw [hem] at hmem
                  exact Finset.notMem_empty _ hmem
                have hnot8 : f 8 ∉ T := by
                  intro h
                  have hmem : f 8 ∈ T ∩ R := Finset.mem_inter.mpr ⟨h, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                  rw [hem] at hmem
                  exact Finset.notMem_empty _ hmem
                have z57 : (if G.Adj (f 5) (f 7) ∧ f 5 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot7 h.2.2)]
                have z58 : (if G.Adj (f 5) (f 8) ∧ f 5 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot8 h.2.2)]
                have z67 : (if G.Adj (f 6) (f 7) ∧ f 6 ∈ T ∧ f 7 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot7 h.2.2)]
                have z68 : (if G.Adj (f 6) (f 8) ∧ f 6 ∈ T ∧ f 8 ∈ T then 1 else 0) = 0 := by
                  rw [if_neg (fun h => hnot8 h.2.2)]
                omega
            have hor : (A ∩ B).card = 0 ∨ (A ∩ B).card = 1 := by omega
            have hle : (if G.Adj (f 5) (f 7) then 1 else 0) + ((if G.Adj (f 5) (f 8) then 1 else 0) + ((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0))) ≤ 2 := by
              rcases hor with h0 | h1
              · have hempty : A ∩ B = ∅ := Finset.card_eq_zero.mp h0
                have hUc : (A ∪ B).card = 4 := by
                  have hs := Finset.card_union_add_card_inter A B
                  rw [hAcard, hBcard, h0] at hs
                  omega
                have hsubU : A ∪ B ⊆ Four :=
                  Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                    (Finset.inter_subset_right : B ⊆ Four)
                have hEqU : A ∪ B = Four :=
                  Finset.eq_of_subset_of_card_le hsubU (by rw [hFour, hUc])
                have hnotboth (x : V) (hxA : x ∈ A) (hxB : x ∈ B) : False := by
                  have hmem : x ∈ A ∩ B := Finset.mem_inter.mpr ⟨hxA, hxB⟩
                  rw [hempty] at hmem
                  exact Finset.notMem_empty _ hmem
                have edgeIn (i j : Fin 11) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j)
                  (hadj : G.Adj (f i) (f j)) :
                    (f i ∈ A ∧ f j ∈ A) ∨ (f i ∈ B ∧ f j ∈ B) := by
                  have hi4 : f i ∈ Four := Finset.mem_image.mpr ⟨i, hi, rfl⟩
                  have hj4 : f j ∈ Four := Finset.mem_image.mpr ⟨j, hj, rfl⟩
                  have hiU : f i ∈ A ∪ B := by
                    have h := hi4
                    rwa [← hEqU] at h
                  have hjU : f j ∈ A ∪ B := by
                    have h := hj4
                    rwa [← hEqU] at h
                  rcases Finset.mem_union.mp hiU with hiA | hiB
                  · rcases Finset.mem_union.mp hjU with hjA | hjB
                    · exact Or.inl ⟨hiA, hjA⟩
                    · exact (noAB (f i) (f j) hiA hjB (neq i j hij) hadj).elim
                  · rcases Finset.mem_union.mp hjU with hjA | hjB
                    · exact (noAB (f j) (f i) hjA hiB (neq j i hij.symm) hadj.symm).elim
                    · exact Or.inr ⟨hiB, hjB⟩
                have splitEdge (i j : Fin 11) (hi : i ∈ J) (hj : j ∈ J) (hij : i ≠ j) :
                  (if G.Adj (f i) (f j) then 1 else 0) =
                    (if G.Adj (f i) (f j) ∧ f i ∈ A ∧ f j ∈ A then 1 else 0) + (if G.Adj (f i) (f j) ∧ f i ∈ B ∧ f j ∈ B then 1 else 0) := by
                  by_cases h : G.Adj (f i) (f j)
                  · rcases edgeIn i j hi hj hij h with hAB | hBB
                    · have hnot : ¬ (G.Adj (f i) (f j) ∧ f i ∈ B ∧ f j ∈ B) :=
                        by
                          intro hcon
                          exact hnotboth (f i) hAB.1 hcon.2.1
                      rw [if_pos h, if_pos ⟨h, hAB.1, hAB.2⟩, if_neg hnot]
                    · have hnot : ¬ (G.Adj (f i) (f j) ∧ f i ∈ A ∧ f j ∈ A) :=
                        by
                          intro hcon
                          exact hnotboth (f i) hcon.2.1 hBB.1
                      rw [if_pos h, if_neg hnot, if_pos ⟨h, hBB.1, hBB.2⟩]
                  · rw [if_neg h, if_neg (fun hc => h hc.1), if_neg (fun hc => h hc.1)]
                have s57 := splitEdge 5 7 (by decide) (by decide) (by decide)
                have s58 := splitEdge 5 8 (by decide) (by decide) (by decide)
                have s67 := splitEdge 6 7 (by decide) (by decide) (by decide)
                have s68 := splitEdge 6 8 (by decide) (by decide) (by decide)
                have hA := atMost A (Finset.inter_subset_right : A ⊆ Four) hAcard
                have hB := atMost B (Finset.inter_subset_right : B ⊆ Four) hBcard
                have hsplitSum : (if G.Adj (f 5) (f 7) then 1 else 0) + ((if G.Adj (f 5) (f 8) then 1 else 0) + ((if G.Adj (f 6) (f 7) then 1 else 0) + (if G.Adj (f 6) (f 8) then 1 else 0))) = (if G.Adj (f 5) (f 7) ∧ f 5 ∈ A ∧ f 7 ∈ A then 1 else 0) + ((if G.Adj (f 5) (f 8) ∧ f 5 ∈ A ∧ f 8 ∈ A then 1 else 0) + ((if G.Adj (f 6) (f 7) ∧ f 6 ∈ A ∧ f 7 ∈ A then 1 else 0) + (if G.Adj (f 6) (f 8) ∧ f 6 ∈ A ∧ f 8 ∈ A then 1 else 0))) + (if G.Adj (f 5) (f 7) ∧ f 5 ∈ B ∧ f 7 ∈ B then 1 else 0) + ((if G.Adj (f 5) (f 8) ∧ f 5 ∈ B ∧ f 8 ∈ B then 1 else 0) + ((if G.Adj (f 6) (f 7) ∧ f 6 ∈ B ∧ f 7 ∈ B then 1 else 0) + (if G.Adj (f 6) (f 8) ∧ f 6 ∈ B ∧ f 8 ∈ B then 1 else 0))) := by
                  rw [s57, s58, s67, s68]
                  omega
                omega
              ·
                have hcap1 : (A ∩ B).card = 1 := h1
                have hAsd : (A \ B).card = 1 := by
                  have h := Finset.card_sdiff_add_card_inter A B
                  rw [hAcard, hcap1] at h
                  omega
                have hBsd : (B \ A).card = 1 := by
                  have h := Finset.card_sdiff_add_card_inter B A
                  rw [hBcard, Finset.inter_comm, hcap1] at h
                  omega
                have hsubU : A ∪ B ⊆ Four :=
                  Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                    (Finset.inter_subset_right : B ⊆ Four)
                have hUc : (A ∪ B).card = 3 := by
                  have hs := Finset.card_union_add_card_inter A B
                  rw [hAcard, hBcard, hcap1] at hs
                  omega
                have hZc : (Four \ (A ∪ B)).card = 1 := by
                  have h := Finset.card_sdiff_of_subset hsubU
                  rw [hFour, hUc] at h
                  omega
                obtain ⟨σ, hσset⟩ := Finset.card_eq_one.mp hcap1
                obtain ⟨a, haset⟩ := Finset.card_eq_one.mp hAsd
                obtain ⟨b, hbset⟩ := Finset.card_eq_one.mp hBsd
                obtain ⟨z, hzset⟩ := Finset.card_eq_one.mp hZc
                have hσmem : σ ∈ A ∩ B := by rw [hσset]; exact Finset.mem_singleton_self _
                have hσA : σ ∈ A := (Finset.mem_inter.mp hσmem).1
                have hσB : σ ∈ B := (Finset.mem_inter.mp hσmem).2
                have haMem : a ∈ A \ B := by rw [haset]; exact Finset.mem_singleton_self _
                have haA : a ∈ A := (Finset.mem_sdiff.mp haMem).1
                have haBn : a ∉ B := (Finset.mem_sdiff.mp haMem).2
                have hbMem : b ∈ B \ A := by rw [hbset]; exact Finset.mem_singleton_self _
                have hbB : b ∈ B := (Finset.mem_sdiff.mp hbMem).1
                have hbAn : b ∉ A := (Finset.mem_sdiff.mp hbMem).2
                have hzMem : z ∈ Four \ (A ∪ B) := by rw [hzset]; exact Finset.mem_singleton_self _
                have hzF : z ∈ Four := (Finset.mem_sdiff.mp hzMem).1
                have hzN : z ∉ A ∪ B := (Finset.mem_sdiff.mp hzMem).2
                have hzA : z ∉ A := fun h => hzN (Finset.mem_union.mpr (Or.inl h))
                have hzB : z ∉ B := fun h => hzN (Finset.mem_union.mpr (Or.inr h))
                have hσa : σ ≠ a := fun h => haBn (h ▸ hσB)
                have hσb : σ ≠ b := fun h => hbAn (h ▸ hσA)
                have hab : a ≠ b := fun h => hbAn (h ▸ haA)
                have hzσ : z ≠ σ := fun h => hzA (h ▸ hσA)
                have hza : z ≠ a := fun h => hzA (h ▸ haA)
                have hzb : z ≠ b := fun h => hzB (h ▸ hbB)
                have hcard4 : ({z, σ, a, b} : Finset V).card = 4 := by
                  have hEqS : ({z, σ, a, b} : Finset V) =
                      insert z (insert σ (insert a ({b} : Finset V))) := rfl
                  have hn1 : a ∉ ({b} : Finset V) := by
                    intro h
                    simp [Finset.mem_singleton] at h
                    exact hab h
                  have hn2 : σ ∉ insert a ({b} : Finset V) := by
                    intro h
                    simp [Finset.mem_insert, Finset.mem_singleton] at h
                    rcases h with h | h
                    · exact hσa h
                    · exact hσb h
                  have hn3 : z ∉ insert σ (insert a ({b} : Finset V)) := by
                    intro h
                    simp [Finset.mem_insert, Finset.mem_singleton] at h
                    rcases h with h | h | h
                    · exact hzσ h
                    · exact hza h
                    · exact hzb h
                  rw [hEqS, Finset.card_insert_of_notMem hn3, Finset.card_insert_of_notMem hn2,
                    Finset.card_insert_of_notMem hn1, Finset.card_singleton]
                have hsub4 : ({z, σ, a, b} : Finset V) ⊆ Four := by
                  intro x hx
                  simp [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl | rfl
                  · exact hzF
                  · exact Finset.inter_subset_right hσA
                  · exact Finset.inter_subset_right haA
                  · exact Finset.inter_subset_right hbB
                have hEq4 : ({z, σ, a, b} : Finset V) = Four :=
                  Finset.eq_of_subset_of_card_le hsub4 (by rw [hFour, hcard4])
                have inRest (i : Fin 11) (hi : i ∈ J) (hne : f i ≠ z) :
                    f i ∈ ({σ, a, b} : Finset V) := by
                  have hi4 : f i ∈ ({z, σ, a, b} : Finset V) := by
                    have hF : f i ∈ Four := Finset.mem_image.mpr ⟨i, hi, rfl⟩
                    rwa [← hEq4] at hF
                  simp [Finset.mem_insert, Finset.mem_singleton] at hi4
                  rcases hi4 with rfl | rfl | rfl | rfl
                  · exact (hne rfl).elim
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
                have nσa : ¬ G.Adj σ a := fun h => noAB a σ haA hσB hσa.symm h.symm
                have nσb : ¬ G.Adj σ b := fun h => noAB σ b hσA hbB hσb h
                have nab : ¬ G.Adj a b := fun h => noAB a b haA hbB hab h
                have noInner (x y : V) (hx : x ∈ ({σ, a, b} : Finset V))
                    (hy : y ∈ ({σ, a, b} : Finset V)) (hxy : x ≠ y) : ¬ G.Adj x y := by
                  intro h
                  simp [Finset.mem_insert, Finset.mem_singleton] at hx hy
                  rcases hx with rfl | rfl | rfl
                  · rcases hy with rfl | rfl | rfl
                    · exact (hxy rfl).elim
                    · exact nσa h
                    · exact nσb h
                  · rcases hy with rfl | rfl | rfl
                    · exact nσa h.symm
                    · exact (hxy rfl).elim
                    · exact nab h
                  · rcases hy with rfl | rfl | rfl
                    · exact nσb h.symm
                    · exact nab h.symm
                    · exact (hxy rfl).elim
                have ile (i j : Fin 11) :
                    (if G.Adj (f i) (f j) then 1 else 0) ≤ 1 := by
                  split_ifs <;> omega
                obtain ⟨k, hk, hkz⟩ := Finset.mem_image.mp hzF
                have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                  simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl | rfl | rfl
                ·
                  have hzEq : z = f 5 := hkz.symm
                  have hne6 : f 6 ≠ z := by
                    intro h
                    exact neq 6 5 (by decide) (h.trans hzEq)
                  have m6 : f 6 ∈ ({σ, a, b} : Finset V) := inRest 6 (by decide) hne6
                  have hne7 : f 7 ≠ z := by
                    intro h
                    exact neq 7 5 (by decide) (h.trans hzEq)
                  have m7 : f 7 ∈ ({σ, a, b} : Finset V) := inRest 7 (by decide) hne7
                  have hne8 : f 8 ≠ z := by
                    intro h
                    exact neq 8 5 (by decide) (h.trans hzEq)
                  have m8 : f 8 ∈ ({σ, a, b} : Finset V) := inRest 8 (by decide) hne8
                  have z67 : (if G.Adj (f 6) (f 7) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 6) (f 7) m6 m7 (neq 6 7 (by decide)))]
                  have z68 : (if G.Adj (f 6) (f 8) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 6) (f 8) m6 m8 (neq 6 8 (by decide)))]
                  have l57 : (if G.Adj (f 5) (f 7) then 1 else 0) ≤ 1 := ile 5 7
                  have l58 : (if G.Adj (f 5) (f 8) then 1 else 0) ≤ 1 := ile 5 8
                  omega
                ·
                  have hzEq : z = f 6 := hkz.symm
                  have hne5 : f 5 ≠ z := by
                    intro h
                    exact neq 5 6 (by decide) (h.trans hzEq)
                  have m5 : f 5 ∈ ({σ, a, b} : Finset V) := inRest 5 (by decide) hne5
                  have hne7 : f 7 ≠ z := by
                    intro h
                    exact neq 7 6 (by decide) (h.trans hzEq)
                  have m7 : f 7 ∈ ({σ, a, b} : Finset V) := inRest 7 (by decide) hne7
                  have hne8 : f 8 ≠ z := by
                    intro h
                    exact neq 8 6 (by decide) (h.trans hzEq)
                  have m8 : f 8 ∈ ({σ, a, b} : Finset V) := inRest 8 (by decide) hne8
                  have z57 : (if G.Adj (f 5) (f 7) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 5) (f 7) m5 m7 (neq 5 7 (by decide)))]
                  have z58 : (if G.Adj (f 5) (f 8) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 5) (f 8) m5 m8 (neq 5 8 (by decide)))]
                  have l67 : (if G.Adj (f 6) (f 7) then 1 else 0) ≤ 1 := ile 6 7
                  have l68 : (if G.Adj (f 6) (f 8) then 1 else 0) ≤ 1 := ile 6 8
                  omega
                ·
                  have hzEq : z = f 7 := hkz.symm
                  have hne5 : f 5 ≠ z := by
                    intro h
                    exact neq 5 7 (by decide) (h.trans hzEq)
                  have m5 : f 5 ∈ ({σ, a, b} : Finset V) := inRest 5 (by decide) hne5
                  have hne6 : f 6 ≠ z := by
                    intro h
                    exact neq 6 7 (by decide) (h.trans hzEq)
                  have m6 : f 6 ∈ ({σ, a, b} : Finset V) := inRest 6 (by decide) hne6
                  have hne8 : f 8 ≠ z := by
                    intro h
                    exact neq 8 7 (by decide) (h.trans hzEq)
                  have m8 : f 8 ∈ ({σ, a, b} : Finset V) := inRest 8 (by decide) hne8
                  have z58 : (if G.Adj (f 5) (f 8) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 5) (f 8) m5 m8 (neq 5 8 (by decide)))]
                  have z68 : (if G.Adj (f 6) (f 8) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 6) (f 8) m6 m8 (neq 6 8 (by decide)))]
                  have l57 : (if G.Adj (f 5) (f 7) then 1 else 0) ≤ 1 := ile 5 7
                  have l67 : (if G.Adj (f 6) (f 7) then 1 else 0) ≤ 1 := ile 6 7
                  omega
                ·
                  have hzEq : z = f 8 := hkz.symm
                  have hne5 : f 5 ≠ z := by
                    intro h
                    exact neq 5 8 (by decide) (h.trans hzEq)
                  have m5 : f 5 ∈ ({σ, a, b} : Finset V) := inRest 5 (by decide) hne5
                  have hne6 : f 6 ≠ z := by
                    intro h
                    exact neq 6 8 (by decide) (h.trans hzEq)
                  have m6 : f 6 ∈ ({σ, a, b} : Finset V) := inRest 6 (by decide) hne6
                  have hne7 : f 7 ≠ z := by
                    intro h
                    exact neq 7 8 (by decide) (h.trans hzEq)
                  have m7 : f 7 ∈ ({σ, a, b} : Finset V) := inRest 7 (by decide) hne7
                  have z57 : (if G.Adj (f 5) (f 7) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 5) (f 7) m5 m7 (neq 5 7 (by decide)))]
                  have z67 : (if G.Adj (f 6) (f 7) then 1 else 0) = 0 := by
                    rw [if_neg (noInner (f 6) (f 7) m6 m7 (neq 6 7 (by decide)))]
                  have l58 : (if G.Adj (f 5) (f 8) then 1 else 0) ≤ 1 := ile 5 8
                  have l68 : (if G.Adj (f 6) (f 8) then 1 else 0) ≤ 1 := ile 6 8
                  omega
            omega
        exact hpos.elim
      · have hneg : False :=
          by
            have hFourS : Four ⊆ S := by
              rw [hSsplit]
              exact Finset.subset_union_left
            have subset9 : G.neighborFinset (f 9) ∩ S ⊆ Four := by
              intro x hx
              have hxN := (Finset.mem_inter.mp hx).1
              have hxS := (Finset.mem_inter.mp hx).2
              have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                rwa [hSsplit] at hxS
              rcases Finset.mem_union.mp hxS' with hx4 | hxij
              · exact hx4
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                have hk' : k = 9 ∨ k = 10 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl
                · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                · exact (hpq ((G.mem_neighborFinset _ _).mp hxN)).elim
            have subset10 : G.neighborFinset (f 10) ∩ S ⊆ Four := by
              intro x hx
              have hxN := (Finset.mem_inter.mp hx).1
              have hxS := (Finset.mem_inter.mp hx).2
              have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                rwa [hSsplit] at hxS
              rcases Finset.mem_union.mp hxS' with hx4 | hxij
              · exact hx4
              · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                have hk' : k = 9 ∨ k = 10 := by
                  simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hk' with rfl | rfl
                · exact (hpq (((G.mem_neighborFinset _ _).mp hxN).symm)).elim
                · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
            have cardOf (i : Fin 11) (hri : r i = 3)
                (hsub : G.neighborFinset (f i) ∩ S ⊆ Four) :
                (G.neighborFinset (f i) ∩ Four).card = 3 := by
              have hle : (G.neighborFinset (f i) ∩ Four).card ≤ (G.neighborFinset (f i) ∩ S).card :=
                Finset.card_le_card (fun x hx =>
                  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hFourS (Finset.mem_inter.mp hx).2⟩)
              have hge : (G.neighborFinset (f i) ∩ S).card ≤ (G.neighborFinset (f i) ∩ Four).card :=
                Finset.card_le_card (fun x hx =>
                  Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hsub hx⟩)
              have hcard : (G.neighborFinset (f i) ∩ S).card = 3 := hri
              omega
            have hP := cardOf 9 hr9e subset9
            have hQ := cardOf 10 hr10e subset10
            let A := G.neighborFinset (f 9) ∩ Four
            let B := G.neighborFinset (f 10) ∩ Four
            have hinter : 2 ≤ (A ∩ B).card := by
              have hsum := Finset.card_union_add_card_inter A B
              have hle : (A ∪ B).card ≤ 4 := by
                have h := Finset.card_le_card
                  (Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                    (Finset.inter_subset_right : B ⊆ Four))
                rwa [hFour] at h
              rw [show A.card = 3 from hP, show B.card = 3 from hQ] at hsum
              omega
            obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
            exact (forbid (f 9) a (f 10) b
              ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1)
              (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp ha).2).1).symm)
              ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).2).1)
              (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hb).1).1).symm)
              (neq 9 10 (by decide)) hab).elim
        exact hneg.elim
    · rcases hone with ⟨_, hdeg⟩
      rcases hdeg with h93 | h34
      · by_cases hpq : G.Adj (f 9) (f 10)
        · have hpos : False :=
            by
              have hFourS : Four ⊆ S := by
                rw [hSsplit]
                exact Finset.subset_union_left
              have hout (j : Fin 11) (hj : j = 9 ∨ j = 10) : f j ∉ Four := by
                intro h
                obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp h
                have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                  simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hj with rfl | rfl
                · rcases hk' with rfl | rfl | rfl | rfl
                  · exact neq 5 9 (by decide) hfk
                  · exact neq 6 9 (by decide) hfk
                  · exact neq 7 9 (by decide) hfk
                  · exact neq 8 9 (by decide) hfk
                · rcases hk' with rfl | rfl | rfl | rfl
                  · exact neq 5 10 (by decide) hfk
                  · exact neq 6 10 (by decide) hfk
                  · exact neq 7 10 (by decide) hfk
                  · exact neq 8 10 (by decide) hfk
              have hbigOut : f 9 ∉ Four := hout 9 (by decide : (9 : Fin 11) = 9 ∨ (9 : Fin 11) = 10)
              have hsmallOut : f 10 ∉ Four := hout 10 (by decide : (10 : Fin 11) = 9 ∨ (10 : Fin 11) = 10)
              have hbigS : f 9 ∈ S := Finset.mem_image.mpr ⟨9, by decide, rfl⟩
              have hsmallS : f 10 ∈ S := Finset.mem_image.mpr ⟨10, by decide, rfl⟩
              have cover9 : G.neighborFinset (f 9) ∩ S ⊆ insert (f 10) Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact Finset.mem_insert_of_mem hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                  · exact Finset.mem_insert_self _ _
              have cover10 : G.neighborFinset (f 10) ∩ S ⊆ insert (f 9) Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact Finset.mem_insert_of_mem hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              have cBig : (G.neighborFinset (f 9) ∩ Four).card = 3 := by
                have hmem : f 10 ∈ G.neighborFinset (f 9) := (G.mem_neighborFinset _ _).mpr (hpq)
                have hnot : f 10 ∉ G.neighborFinset (f 9) ∩ Four := fun h => hsmallOut (Finset.mem_inter.mp h).2
                have hEq : G.neighborFinset (f 9) ∩ S = insert (f 10) (G.neighborFinset (f 9) ∩ Four) := by
                  ext x
                  constructor
                  · intro hx
                    rcases Finset.mem_insert.mp (cover9 hx) with hxj | hx4
                    · exact Finset.mem_insert.mpr (Or.inl hxj)
                    · exact Finset.mem_insert.mpr (Or.inr
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                  · intro hx
                    rcases Finset.mem_insert.mp hx with hxj | hx4
                    · rw [hxj]
                      exact Finset.mem_inter.mpr ⟨hmem, hsmallS⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                      hFourS (Finset.mem_inter.mp hx4).2⟩
                have hc := congrArg Finset.card hEq
                rw [Finset.card_insert_of_notMem hnot] at hc
                have hcard : (G.neighborFinset (f 9) ∩ S).card = 4 := h93.1
                omega
              have cSmall : (G.neighborFinset (f 10) ∩ Four).card = 2 := by
                have hmem : f 9 ∈ G.neighborFinset (f 10) := (G.mem_neighborFinset _ _).mpr (hpq.symm)
                have hnot : f 9 ∉ G.neighborFinset (f 10) ∩ Four := fun h => hbigOut (Finset.mem_inter.mp h).2
                have hEq : G.neighborFinset (f 10) ∩ S = insert (f 9) (G.neighborFinset (f 10) ∩ Four) := by
                  ext x
                  constructor
                  · intro hx
                    rcases Finset.mem_insert.mp (cover10 hx) with hxj | hx4
                    · exact Finset.mem_insert.mpr (Or.inl hxj)
                    · exact Finset.mem_insert.mpr (Or.inr
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                  · intro hx
                    rcases Finset.mem_insert.mp hx with hxj | hx4
                    · rw [hxj]
                      exact Finset.mem_inter.mpr ⟨hmem, hbigS⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                      hFourS (Finset.mem_inter.mp hx4).2⟩
                have hc := congrArg Finset.card hEq
                rw [Finset.card_insert_of_notMem hnot] at hc
                have hcard : (G.neighborFinset (f 10) ∩ S).card = 3 := h93.2
                omega
              let A := G.neighborFinset (f 9) ∩ Four
              let B := G.neighborFinset (f 10) ∩ Four
              have hAcard : A.card = 3 := cBig
              have hBcard : B.card = 2 := cSmall
              have hcap : (A ∩ B).card ≤ 1 := by
                by_contra hgt
                have hlt : 1 < (A ∩ B).card := by omega
                obtain ⟨u, v, hu, hv, huv⟩ :=
                  Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
                exact forbid (f 9) u (f 10) v
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1)
                  (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1).symm)
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1)
                  (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).symm)
                  (neq 9 10 (by decide)) huv
              have hcapge : 1 ≤ (A ∩ B).card := by
                have hsum := Finset.card_union_add_card_inter A B
                have hle : (A ∪ B).card ≤ 4 := by
                  have h := Finset.card_le_card
                    (Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                      (Finset.inter_subset_right : B ⊆ Four))
                  rwa [hFour] at h
                rw [show A.card = 3 from hAcard, show B.card = 2 from hBcard] at hsum
                omega
              have hcap1 : (A ∩ B).card = 1 := by omega
              have hunionCard : (A ∪ B).card = 4 := by
                have hsum := Finset.card_union_add_card_inter A B
                rw [show A.card = 3 from hAcard, show B.card = 2 from hBcard, hcap1] at hsum
                omega
              have hsubU : A ∪ B ⊆ Four :=
                Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                  (Finset.inter_subset_right : B ⊆ Four)
              have hEqU : A ∪ B = Four :=
                Finset.eq_of_subset_of_card_le hsubU (by rw [hFour, hunionCard])
              have hrest : (Four \ A).card = 1 := by
                have hs : A ⊆ Four := Finset.inter_subset_right
                have h := Finset.card_sdiff_of_subset hs
                rw [hFour, hAcard] at h
                omega
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrest
              have hzMem : z ∈ Four \ A := by
                rw [hz]
                exact Finset.mem_singleton_self _
              have hzF : z ∈ Four := (Finset.mem_sdiff.mp hzMem).1
              have hzA : z ∉ A := (Finset.mem_sdiff.mp hzMem).2
              have hzB : z ∈ B := by
                have hzU : z ∈ A ∪ B := by
                  rw [hEqU]
                  exact hzF
                rcases Finset.mem_union.mp hzU with hA | hB
                · exact (hzA hA).elim
                · exact hB
              obtain ⟨ei, hei, heqi⟩ := Finset.mem_image.mp hzF
              have hother (i : Fin 11) (hi : i ∈ J) (hne : i ≠ ei) : f i ∈ A := by
                by_contra hnot
                have hmiss : f i ∈ Four \ A :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hnot⟩
                have hfi : f i = z := by
                  have hmem : f i ∈ ({z} : Finset V) := by
                    rw [← hz]
                    exact hmiss
                  simpa [Finset.mem_singleton] using hmem
                exact neq i ei hne (hfi.trans heqi.symm)
              have noAB (x y : V) (hx : x ∈ A) (hy : y ∈ B) (hxy : x ≠ y) : ¬ G.Adj x y := by
                intro h
                exact forbid (f 9) x y (f 10)
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)
                  h
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1).symm
                  hpq.symm
                  (by
                    intro hEq
                    exact hbigOut (hEq.symm ▸ (Finset.mem_inter.mp hy).2))
                  (by
                    intro hEq
                    exact hsmallOut (hEq ▸ (Finset.mem_inter.mp hx).2))
              have heiJ : ei = 5 ∨ ei = 6 ∨ ei = 7 ∨ ei = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hei
              rcases heiJ with rfl | rfl | rfl | rfl
              · have heiB : f 5 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 9) (f 5) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨5, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 10) (f 5) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n7 : ¬ G.Adj (f 5) (f 7) := by
                  intro h
                  exact noAB (f 7) (f 5) (hother 7 (by decide) (by decide)) heiB
                    (neq 7 5 (by decide)) h.symm
                have n8 : ¬ G.Adj (f 5) (f 8) := by
                  intro h
                  exact noAB (f 8) (f 5) (hother 8 (by decide) (by decide)) heiB
                    (neq 8 5 (by decide)) h.symm
                have hc := pairCard 5 7 8 (by decide)
                rw [if_neg n7, if_neg n8] at hc
                have hs := pairCard 5 9 10 (by decide)
                rw [if_neg (fun h => hnBig h.symm), if_pos hSmall.symm] at hs
                have hd := decomp5
                have hlo : 2 ≤ r 5 := hr5.1
                omega
              · have heiB : f 6 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 9) (f 6) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨6, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 10) (f 6) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n7 : ¬ G.Adj (f 6) (f 7) := by
                  intro h
                  exact noAB (f 7) (f 6) (hother 7 (by decide) (by decide)) heiB
                    (neq 7 6 (by decide)) h.symm
                have n8 : ¬ G.Adj (f 6) (f 8) := by
                  intro h
                  exact noAB (f 8) (f 6) (hother 8 (by decide) (by decide)) heiB
                    (neq 8 6 (by decide)) h.symm
                have hc := pairCard 6 7 8 (by decide)
                rw [if_neg n7, if_neg n8] at hc
                have hs := pairCard 6 9 10 (by decide)
                rw [if_neg (fun h => hnBig h.symm), if_pos hSmall.symm] at hs
                have hd := decomp6
                have hlo : 2 ≤ r 6 := hr6.1
                omega
              · have heiB : f 7 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 9) (f 7) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨7, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 10) (f 7) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n5 : ¬ G.Adj (f 7) (f 5) := by
                  intro h
                  exact noAB (f 5) (f 7) (hother 5 (by decide) (by decide)) heiB
                    (neq 5 7 (by decide)) h.symm
                have n6 : ¬ G.Adj (f 7) (f 6) := by
                  intro h
                  exact noAB (f 6) (f 7) (hother 6 (by decide) (by decide)) heiB
                    (neq 6 7 (by decide)) h.symm
                have hc := pairCard 7 5 6 (by decide)
                rw [if_neg n5, if_neg n6] at hc
                have hs := pairCard 7 9 10 (by decide)
                rw [if_neg (fun h => hnBig h.symm), if_pos hSmall.symm] at hs
                have hd := decomp7
                have hlo : 2 ≤ r 7 := hr7.1
                omega
              · have heiB : f 8 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 9) (f 8) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨8, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 10) (f 8) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n5 : ¬ G.Adj (f 8) (f 5) := by
                  intro h
                  exact noAB (f 5) (f 8) (hother 5 (by decide) (by decide)) heiB
                    (neq 5 8 (by decide)) h.symm
                have n6 : ¬ G.Adj (f 8) (f 6) := by
                  intro h
                  exact noAB (f 6) (f 8) (hother 6 (by decide) (by decide)) heiB
                    (neq 6 8 (by decide)) h.symm
                have hc := pairCard 8 5 6 (by decide)
                rw [if_neg n5, if_neg n6] at hc
                have hs := pairCard 8 9 10 (by decide)
                rw [if_neg (fun h => hnBig h.symm), if_pos hSmall.symm] at hs
                have hd := decomp8
                have hlo : 2 ≤ r 8 := hr8.1
                omega
          exact hpos.elim
        · have hneg : False :=
            by
              have hFourS : Four ⊆ S := by
                rw [hSsplit]
                exact Finset.subset_union_left
              have subset9 : G.neighborFinset (f 9) ∩ S ⊆ Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                  · exact (hpq ((G.mem_neighborFinset _ _).mp hxN)).elim
              have subset10 : G.neighborFinset (f 10) ∩ S ⊆ Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (hpq ((G.mem_neighborFinset _ _).mp hxN).symm).elim
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              have cBig : (G.neighborFinset (f 9) ∩ Four).card = 4 := by
                have hle : (G.neighborFinset (f 9) ∩ Four).card ≤ (G.neighborFinset (f 9) ∩ S).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hFourS (Finset.mem_inter.mp hx).2⟩)
                have hge : (G.neighborFinset (f 9) ∩ S).card ≤ (G.neighborFinset (f 9) ∩ Four).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, subset9 hx⟩)
                have hcard : (G.neighborFinset (f 9) ∩ S).card = 4 := h93.1
                omega
              have cSmall : (G.neighborFinset (f 10) ∩ Four).card = 3 := by
                have hle : (G.neighborFinset (f 10) ∩ Four).card ≤ (G.neighborFinset (f 10) ∩ S).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hFourS (Finset.mem_inter.mp hx).2⟩)
                have hge : (G.neighborFinset (f 10) ∩ S).card ≤ (G.neighborFinset (f 10) ∩ Four).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, subset10 hx⟩)
                have hcard : (G.neighborFinset (f 10) ∩ S).card = 3 := h93.2
                omega
              let A := G.neighborFinset (f 9) ∩ Four
              let B := G.neighborFinset (f 10) ∩ Four
              have hAcard : A.card = 4 := cBig
              have hBcard : B.card = 3 := cSmall
              have hAeq : A = Four :=
                Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : A ⊆ Four)
                  (by rw [hFour, hAcard])
              have hBsub : B ⊆ A := by
                rw [hAeq]
                exact Finset.inter_subset_right
              have hcapEq : A ∩ B = B := (Finset.inter_eq_right).mpr hBsub
              have hlt : 1 < (A ∩ B).card := by
                rw [hcapEq]
                rw [show B.card = 3 from hBcard]
                decide
              obtain ⟨u, v, hu, hv, huv⟩ :=
                Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
              exact forbid (f 9) u (f 10) v
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1).symm)
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).symm)
                (neq 9 10 (by decide)) huv
          exact hneg.elim
      · by_cases hpq : G.Adj (f 10) (f 9)
        · have hpos : False :=
            by
              have hFourS : Four ⊆ S := by
                rw [hSsplit]
                exact Finset.subset_union_left
              have hout (j : Fin 11) (hj : j = 9 ∨ j = 10) : f j ∉ Four := by
                intro h
                obtain ⟨k, hk, hfk⟩ := Finset.mem_image.mp h
                have hk' : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by
                  simpa [J, Finset.mem_insert, Finset.mem_singleton] using hk
                rcases hj with rfl | rfl
                · rcases hk' with rfl | rfl | rfl | rfl
                  · exact neq 5 9 (by decide) hfk
                  · exact neq 6 9 (by decide) hfk
                  · exact neq 7 9 (by decide) hfk
                  · exact neq 8 9 (by decide) hfk
                · rcases hk' with rfl | rfl | rfl | rfl
                  · exact neq 5 10 (by decide) hfk
                  · exact neq 6 10 (by decide) hfk
                  · exact neq 7 10 (by decide) hfk
                  · exact neq 8 10 (by decide) hfk
              have hbigOut : f 10 ∉ Four := hout 10 (by decide : (10 : Fin 11) = 9 ∨ (10 : Fin 11) = 10)
              have hsmallOut : f 9 ∉ Four := hout 9 (by decide : (9 : Fin 11) = 9 ∨ (9 : Fin 11) = 10)
              have hbigS : f 10 ∈ S := Finset.mem_image.mpr ⟨10, by decide, rfl⟩
              have hsmallS : f 9 ∈ S := Finset.mem_image.mpr ⟨9, by decide, rfl⟩
              have cover10 : G.neighborFinset (f 10) ∩ S ⊆ insert (f 9) Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact Finset.mem_insert_of_mem hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              have cover9 : G.neighborFinset (f 9) ∩ S ⊆ insert (f 10) Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact Finset.mem_insert_of_mem hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                  · exact Finset.mem_insert_self _ _
              have cBig : (G.neighborFinset (f 10) ∩ Four).card = 3 := by
                have hmem : f 9 ∈ G.neighborFinset (f 10) := (G.mem_neighborFinset _ _).mpr (hpq)
                have hnot : f 9 ∉ G.neighborFinset (f 10) ∩ Four := fun h => hsmallOut (Finset.mem_inter.mp h).2
                have hEq : G.neighborFinset (f 10) ∩ S = insert (f 9) (G.neighborFinset (f 10) ∩ Four) := by
                  ext x
                  constructor
                  · intro hx
                    rcases Finset.mem_insert.mp (cover10 hx) with hxj | hx4
                    · exact Finset.mem_insert.mpr (Or.inl hxj)
                    · exact Finset.mem_insert.mpr (Or.inr
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                  · intro hx
                    rcases Finset.mem_insert.mp hx with hxj | hx4
                    · rw [hxj]
                      exact Finset.mem_inter.mpr ⟨hmem, hsmallS⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                      hFourS (Finset.mem_inter.mp hx4).2⟩
                have hc := congrArg Finset.card hEq
                rw [Finset.card_insert_of_notMem hnot] at hc
                have hcard : (G.neighborFinset (f 10) ∩ S).card = 4 := h34.2
                omega
              have cSmall : (G.neighborFinset (f 9) ∩ Four).card = 2 := by
                have hmem : f 10 ∈ G.neighborFinset (f 9) := (G.mem_neighborFinset _ _).mpr (hpq.symm)
                have hnot : f 10 ∉ G.neighborFinset (f 9) ∩ Four := fun h => hbigOut (Finset.mem_inter.mp h).2
                have hEq : G.neighborFinset (f 9) ∩ S = insert (f 10) (G.neighborFinset (f 9) ∩ Four) := by
                  ext x
                  constructor
                  · intro hx
                    rcases Finset.mem_insert.mp (cover9 hx) with hxj | hx4
                    · exact Finset.mem_insert.mpr (Or.inl hxj)
                    · exact Finset.mem_insert.mpr (Or.inr
                      (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hx4⟩))
                  · intro hx
                    rcases Finset.mem_insert.mp hx with hxj | hx4
                    · rw [hxj]
                      exact Finset.mem_inter.mpr ⟨hmem, hbigS⟩
                    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx4).1,
                      hFourS (Finset.mem_inter.mp hx4).2⟩
                have hc := congrArg Finset.card hEq
                rw [Finset.card_insert_of_notMem hnot] at hc
                have hcard : (G.neighborFinset (f 9) ∩ S).card = 3 := h34.1
                omega
              let A := G.neighborFinset (f 10) ∩ Four
              let B := G.neighborFinset (f 9) ∩ Four
              have hAcard : A.card = 3 := cBig
              have hBcard : B.card = 2 := cSmall
              have hcap : (A ∩ B).card ≤ 1 := by
                by_contra hgt
                have hlt : 1 < (A ∩ B).card := by omega
                obtain ⟨u, v, hu, hv, huv⟩ :=
                  Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
                exact forbid (f 10) u (f 9) v
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1)
                  (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1).symm)
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1)
                  (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).symm)
                  (neq 10 9 (by decide)) huv
              have hcapge : 1 ≤ (A ∩ B).card := by
                have hsum := Finset.card_union_add_card_inter A B
                have hle : (A ∪ B).card ≤ 4 := by
                  have h := Finset.card_le_card
                    (Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                      (Finset.inter_subset_right : B ⊆ Four))
                  rwa [hFour] at h
                rw [show A.card = 3 from hAcard, show B.card = 2 from hBcard] at hsum
                omega
              have hcap1 : (A ∩ B).card = 1 := by omega
              have hunionCard : (A ∪ B).card = 4 := by
                have hsum := Finset.card_union_add_card_inter A B
                rw [show A.card = 3 from hAcard, show B.card = 2 from hBcard, hcap1] at hsum
                omega
              have hsubU : A ∪ B ⊆ Four :=
                Finset.union_subset (Finset.inter_subset_right : A ⊆ Four)
                  (Finset.inter_subset_right : B ⊆ Four)
              have hEqU : A ∪ B = Four :=
                Finset.eq_of_subset_of_card_le hsubU (by rw [hFour, hunionCard])
              have hrest : (Four \ A).card = 1 := by
                have hs : A ⊆ Four := Finset.inter_subset_right
                have h := Finset.card_sdiff_of_subset hs
                rw [hFour, hAcard] at h
                omega
              obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hrest
              have hzMem : z ∈ Four \ A := by
                rw [hz]
                exact Finset.mem_singleton_self _
              have hzF : z ∈ Four := (Finset.mem_sdiff.mp hzMem).1
              have hzA : z ∉ A := (Finset.mem_sdiff.mp hzMem).2
              have hzB : z ∈ B := by
                have hzU : z ∈ A ∪ B := by
                  rw [hEqU]
                  exact hzF
                rcases Finset.mem_union.mp hzU with hA | hB
                · exact (hzA hA).elim
                · exact hB
              obtain ⟨ei, hei, heqi⟩ := Finset.mem_image.mp hzF
              have hother (i : Fin 11) (hi : i ∈ J) (hne : i ≠ ei) : f i ∈ A := by
                by_contra hnot
                have hmiss : f i ∈ Four \ A :=
                  Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨i, hi, rfl⟩, hnot⟩
                have hfi : f i = z := by
                  have hmem : f i ∈ ({z} : Finset V) := by
                    rw [← hz]
                    exact hmiss
                  simpa [Finset.mem_singleton] using hmem
                exact neq i ei hne (hfi.trans heqi.symm)
              have noAB (x y : V) (hx : x ∈ A) (hy : y ∈ B) (hxy : x ≠ y) : ¬ G.Adj x y := by
                intro h
                exact forbid (f 10) x y (f 9)
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hx).1)
                  h
                  ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp hy).1).symm
                  hpq.symm
                  (by
                    intro hEq
                    exact hbigOut (hEq.symm ▸ (Finset.mem_inter.mp hy).2))
                  (by
                    intro hEq
                    exact hsmallOut (hEq ▸ (Finset.mem_inter.mp hx).2))
              have heiJ : ei = 5 ∨ ei = 6 ∨ ei = 7 ∨ ei = 8 := by
                simpa [J, Finset.mem_insert, Finset.mem_singleton] using hei
              rcases heiJ with rfl | rfl | rfl | rfl
              · have heiB : f 5 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 10) (f 5) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨5, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 9) (f 5) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n7 : ¬ G.Adj (f 5) (f 7) := by
                  intro h
                  exact noAB (f 7) (f 5) (hother 7 (by decide) (by decide)) heiB
                    (neq 7 5 (by decide)) h.symm
                have n8 : ¬ G.Adj (f 5) (f 8) := by
                  intro h
                  exact noAB (f 8) (f 5) (hother 8 (by decide) (by decide)) heiB
                    (neq 8 5 (by decide)) h.symm
                have hc := pairCard 5 7 8 (by decide)
                rw [if_neg n7, if_neg n8] at hc
                have hs := pairCard 5 9 10 (by decide)
                rw [if_pos hSmall.symm, if_neg (fun h => hnBig h.symm)] at hs
                have hd := decomp5
                have hlo : 2 ≤ r 5 := hr5.1
                omega
              · have heiB : f 6 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 10) (f 6) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨6, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 9) (f 6) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n7 : ¬ G.Adj (f 6) (f 7) := by
                  intro h
                  exact noAB (f 7) (f 6) (hother 7 (by decide) (by decide)) heiB
                    (neq 7 6 (by decide)) h.symm
                have n8 : ¬ G.Adj (f 6) (f 8) := by
                  intro h
                  exact noAB (f 8) (f 6) (hother 8 (by decide) (by decide)) heiB
                    (neq 8 6 (by decide)) h.symm
                have hc := pairCard 6 7 8 (by decide)
                rw [if_neg n7, if_neg n8] at hc
                have hs := pairCard 6 9 10 (by decide)
                rw [if_pos hSmall.symm, if_neg (fun h => hnBig h.symm)] at hs
                have hd := decomp6
                have hlo : 2 ≤ r 6 := hr6.1
                omega
              · have heiB : f 7 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 10) (f 7) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨7, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 9) (f 7) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n5 : ¬ G.Adj (f 7) (f 5) := by
                  intro h
                  exact noAB (f 5) (f 7) (hother 5 (by decide) (by decide)) heiB
                    (neq 5 7 (by decide)) h.symm
                have n6 : ¬ G.Adj (f 7) (f 6) := by
                  intro h
                  exact noAB (f 6) (f 7) (hother 6 (by decide) (by decide)) heiB
                    (neq 6 7 (by decide)) h.symm
                have hc := pairCard 7 5 6 (by decide)
                rw [if_neg n5, if_neg n6] at hc
                have hs := pairCard 7 9 10 (by decide)
                rw [if_pos hSmall.symm, if_neg (fun h => hnBig h.symm)] at hs
                have hd := decomp7
                have hlo : 2 ≤ r 7 := hr7.1
                omega
              · have heiB : f 8 ∈ B := heqi.symm ▸ hzB
                have hnBig : ¬ G.Adj (f 10) (f 8) := by
                  intro h
                  apply (heqi.symm ▸ hzA)
                  exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,
                    Finset.mem_image.mpr ⟨8, by decide, rfl⟩⟩
                have hSmall : G.Adj (f 9) (f 8) :=
                  (G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp heiB).1
                have n5 : ¬ G.Adj (f 8) (f 5) := by
                  intro h
                  exact noAB (f 5) (f 8) (hother 5 (by decide) (by decide)) heiB
                    (neq 5 8 (by decide)) h.symm
                have n6 : ¬ G.Adj (f 8) (f 6) := by
                  intro h
                  exact noAB (f 6) (f 8) (hother 6 (by decide) (by decide)) heiB
                    (neq 6 8 (by decide)) h.symm
                have hc := pairCard 8 5 6 (by decide)
                rw [if_neg n5, if_neg n6] at hc
                have hs := pairCard 8 9 10 (by decide)
                rw [if_pos hSmall.symm, if_neg (fun h => hnBig h.symm)] at hs
                have hd := decomp8
                have hlo : 2 ≤ r 8 := hr8.1
                omega
          exact hpos.elim
        · have hneg : False :=
            by
              have hFourS : Four ⊆ S := by
                rw [hSsplit]
                exact Finset.subset_union_left
              have subset10 : G.neighborFinset (f 10) ∩ S ⊆ Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (hpq ((G.mem_neighborFinset _ _).mp hxN)).elim
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
              have subset9 : G.neighborFinset (f 9) ∩ S ⊆ Four := by
                intro x hx
                have hxN := (Finset.mem_inter.mp hx).1
                have hxS := (Finset.mem_inter.mp hx).2
                have hxS' : x ∈ Four ∪ (({9, 10} : Finset (Fin 11)).image f) := by
                  rwa [hSsplit] at hxS
                rcases Finset.mem_union.mp hxS' with hx4 | hxij
                · exact hx4
                · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hxij
                  have hk' : k = 9 ∨ k = 10 := by
                    simpa [Finset.mem_insert, Finset.mem_singleton] using hk
                  rcases hk' with rfl | rfl
                  · exact (((G.mem_neighborFinset _ _).mp hxN).ne rfl).elim
                  · exact (hpq ((G.mem_neighborFinset _ _).mp hxN).symm).elim
              have cBig : (G.neighborFinset (f 10) ∩ Four).card = 4 := by
                have hle : (G.neighborFinset (f 10) ∩ Four).card ≤ (G.neighborFinset (f 10) ∩ S).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hFourS (Finset.mem_inter.mp hx).2⟩)
                have hge : (G.neighborFinset (f 10) ∩ S).card ≤ (G.neighborFinset (f 10) ∩ Four).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, subset10 hx⟩)
                have hcard : (G.neighborFinset (f 10) ∩ S).card = 4 := h34.2
                omega
              have cSmall : (G.neighborFinset (f 9) ∩ Four).card = 3 := by
                have hle : (G.neighborFinset (f 9) ∩ Four).card ≤ (G.neighborFinset (f 9) ∩ S).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hFourS (Finset.mem_inter.mp hx).2⟩)
                have hge : (G.neighborFinset (f 9) ∩ S).card ≤ (G.neighborFinset (f 9) ∩ Four).card :=
                  Finset.card_le_card (fun x hx =>
                    Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, subset9 hx⟩)
                have hcard : (G.neighborFinset (f 9) ∩ S).card = 3 := h34.1
                omega
              let A := G.neighborFinset (f 10) ∩ Four
              let B := G.neighborFinset (f 9) ∩ Four
              have hAcard : A.card = 4 := cBig
              have hBcard : B.card = 3 := cSmall
              have hAeq : A = Four :=
                Finset.eq_of_subset_of_card_le (Finset.inter_subset_right : A ⊆ Four)
                  (by rw [hFour, hAcard])
              have hBsub : B ⊆ A := by
                rw [hAeq]
                exact Finset.inter_subset_right
              have hcapEq : A ∩ B = B := (Finset.inter_eq_right).mpr hBsub
              have hlt : 1 < (A ∩ B).card := by
                rw [hcapEq]
                rw [show B.card = 3 from hBcard]
                decide
              obtain ⟨u, v, hu, hv, huv⟩ :=
                Finset.one_lt_card_iff.mp (by omega : 1 < (A ∩ B).card)
              exact forbid (f 10) u (f 9) v
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).1).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).1).symm)
                ((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).1)
                (((G.mem_neighborFinset _ _).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).1).symm)
                (neq 10 9 (by decide)) huv
          exact hneg.elim


set_option maxHeartbeats 800000 in
lemma degree_index (f : Fin 11 → V) (hf : Function.Bijective f) (i : Fin 11) :
    G.degree (f i) =
      ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f i) (f j))).card := by
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_bij (fun j (hj : j ∈ ((Finset.univ : Finset (Fin 11)).filter
      (fun k => G.Adj (f i) (f k)))) => f j)
    (fun j hj => (G.mem_neighborFinset (f i) (f j)).mpr (Finset.mem_filter.mp hj).2)
    (fun j _ k _ h => hf.injective h)
    (fun x hx => by
      obtain ⟨j, rfl⟩ := hf.surjective x
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (G.mem_neighborFinset (f i) (f j)).mp hx⟩, rfl⟩)).symm

/-! The three degree-4 configurations on eleven vertices that remain after the
four-private-neighbor matching. Each one has a 4-cycle or an 8-cycle. -/

set_option maxHeartbeats 800000 in
lemma cycle_same_edge_doubles
    (f : Fin 11 → V) (hf : Function.Bijective f)
    (hdeg : 3 ≤ G.minDegree)
    (hN : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (h12 : G.Adj (f 1) (f 2)) (h34 : G.Adj (f 3) (f 4))
    (h15 : G.Adj (f 1) (f 5)) (h16 : G.Adj (f 1) (f 6))
    (h27 : G.Adj (f 2) (f 7)) (h28 : G.Adj (f 2) (f 8))
    (h39 : G.Adj (f 3) (f 9)) (h4t : G.Adj (f 4) (f 10))
    (honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨ (i = 2 ∧ j = 8)
            ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neq (i j : Fin 11) (hij : i ≠ j) : f i ≠ f j := hf.injective.ne hij
  have memN (i : Fin 11) (hi : f i ∈ ({f 1, f 2, f 3, f 4} : Finset V)) :
      G.Adj (f 0) (f i) :=
    (G.mem_neighborFinset (f 0) (f i)).mp (hN.symm ▸ hi)
  have h01 : G.Adj (f 0) (f 1) := memN 1 (Finset.mem_insert_self _ _)
  have h02 : G.Adj (f 0) (f 2) := memN 2 <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h03 : G.Adj (f 0) (f 3) :=
    memN 3 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h04 : G.Adj (f 0) (f 4) :=
    memN 4 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have noSpoke (i j : Fin 11) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 11)))
      (hj : j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)))
      (hbad : ¬ ((i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
        (i = 2 ∧ j = 8) ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10))) :
      ¬ G.Adj (f i) (f j) := fun h => hbad (honly i hi j hj h)
  have notToV (i : Fin 11) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      ¬ G.Adj (f i) (f 0) := by
    intro h
    have hmem : f i ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr h.symm
    rw [hN] at hmem
    simp [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact neq i 1 h1 h
    · exact neq i 2 h2 h
    · exact neq i 3 h3 h
    · exact neq i 4 h4 h
  have c4 (a b c d : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c))
      (hcd : G.Adj (f c) (f d)) (hda : G.Adj (f d) (f a))
      (hac : a ≠ c) (hbd : b ≠ d) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda
        (neq a c hac) (neq b d hbd)
    exact of_cycle4 hcyc hlen
  have c8 (a b c d e g h i : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c)) (hcd : G.Adj (f c) (f d))
      (hde : G.Adj (f d) (f e)) (heg : G.Adj (f e) (f g)) (hgh : G.Adj (f g) (f h))
      (hhi : G.Adj (f h) (f i)) (hia : G.Adj (f i) (f a))
      (n02 : a ≠ c) (n03 : a ≠ d) (n04 : a ≠ e) (n05 : a ≠ g) (n06 : a ≠ h)
      (n13 : b ≠ d) (n14 : b ≠ e) (n15 : b ≠ g) (n16 : b ≠ h) (n17 : b ≠ i)
      (n24 : c ≠ e) (n25 : c ≠ g) (n26 : c ≠ h) (n27 : c ≠ i)
      (n35 : d ≠ g) (n36 : d ≠ h) (n37 : d ≠ i)
      (n46 : e ≠ h) (n47 : e ≠ i)
      (n57 : g ≠ i) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde heg hgh hhi hia
        (neq a c n02) (neq a d n03) (neq a e n04) (neq a g n05) (neq a h n06)
        (neq b d n13) (neq b e n14) (neq b g n15) (neq b h n16) (neq b i n17)
        (neq c e n24) (neq c g n25) (neq c h n26) (neq c i n27)
        (neq d g n35) (neq d h n36) (neq d i n37)
        (neq e h n46) (neq e i n47) (neq g i n57)
    exact of_cycle8 hcyc hlen
  have deg_ge (i : Fin 11) : 3 ≤ G.degree (f i) := hdeg.trans (G.minDegree_le_degree (f i))
  by_cases h910 : G.Adj (f 9) (f 10)
  · exact c4 3 9 10 4 h39 h910 h4t.symm h34.symm (by decide) (by decide)
  · by_cases hboth56 : G.Adj (f 10) (f 5) ∧ G.Adj (f 10) (f 6)
    · exact c4 1 5 10 6 h15 hboth56.1.symm hboth56.2 h16.symm (by decide) (by decide)
    · by_cases hboth78 : G.Adj (f 10) (f 7) ∧ G.Adj (f 10) (f 8)
      · exact c4 2 7 10 8 h27 hboth78.1.symm hboth78.2 h28.symm (by decide) (by decide)
      · have n100 := notToV 10 (by decide) (by decide) (by decide) (by decide)
        have n101 := noSpoke 1 10 (by decide) (by decide) (by decide)
        have n102 := noSpoke 2 10 (by decide) (by decide) (by decide)
        have n103 := noSpoke 3 10 (by decide) (by decide) (by decide)
        have n10self : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
        have only10 (j : Fin 11) (hj : G.Adj (f 10) (f j)) :
            j ∈ ({4, 5, 6, 7, 8} : Finset (Fin 11)) := by
          fin_cases j
          · exact (n100 hj).elim
          · exact (n101 hj.symm).elim
          · exact (n102 hj.symm).elim
          · exact (n103 hj.symm).elim
          · decide
          · decide
          · decide
          · decide
          · decide
          · exact (h910 hj.symm).elim
          · exact (n10self hj).elim
        have hdeg10 := degree_index (G := G) f hf 10
        have hEq10 :
            ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 10) (f j))) =
              (({4, 5, 6, 7, 8} : Finset (Fin 11)).filter (fun j => G.Adj (f 10) (f j))) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro hj
            exact ⟨only10 j hj, hj⟩
          · intro hj
            exact hj.2
        rw [hEq10] at hdeg10
        have hrest : 2 ≤ (({5, 6, 7, 8} : Finset (Fin 11)).filter
            (fun j => G.Adj (f 10) (f j))).card := by
          let rest : Finset (Fin 11) := {5, 6, 7, 8}
          let all : Finset (Fin 11) := insert (4 : Fin 11) rest
          have hall : all = {4, 5, 6, 7, 8} := by decide
          have hdeg' : G.degree (f 10) =
              (all.filter (fun j => G.Adj (f 10) (f j))).card := by
            rw [← hall] at hdeg10
            exact hdeg10
          simp only [all] at hdeg'
          rw [Finset.filter_insert] at hdeg'
          rw [if_pos (h4t.symm : G.Adj (f 10) (f 4))] at hdeg'
          have hnot4 : (4 : Fin 11) ∉ rest.filter (fun j => G.Adj (f 10) (f j)) := by
            intro h
            have : (4 : Fin 11) ∈ rest := (Finset.mem_filter.mp h).1
            simp [rest, Finset.mem_insert, Finset.mem_singleton] at this
          rw [Finset.card_insert_of_notMem hnot4] at hdeg'
          simp only [rest] at hdeg'
          have hlow := deg_ge 10
          omega
        have hhit : G.Adj (f 10) (f 7) ∨ G.Adj (f 10) (f 8) := by
          by_contra hnone
          push Not at hnone
          let four : Finset (Fin 11) := {5, 6, 7, 8}
          let pair : Finset (Fin 11) := {5, 6}
          have hEqF : four.filter (fun j => G.Adj (f 10) (f j)) =
              pair.filter (fun j => G.Adj (f 10) (f j)) := by
            ext j
            simp only [Finset.mem_filter]
            constructor
            · intro hj
              have hmem : j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by
                simpa [four, Finset.mem_insert, Finset.mem_singleton] using hj.1
              rcases hmem with rfl | rfl | rfl | rfl
              · exact ⟨by decide, hj.2⟩
              · exact ⟨by decide, hj.2⟩
              · exact (hnone.1 hj.2).elim
              · exact (hnone.2 hj.2).elim
            · intro hj
              have hsub : ({5, 6} : Finset (Fin 11)) ⊆ {5, 6, 7, 8} := by decide
              exact ⟨hsub hj.1, hj.2⟩
          have hle1 : (pair.filter (fun j => G.Adj (f 10) (f j))).card ≤ 1 := by
            simp only [pair]
            by_contra hgt
            have hcard2 : (({5, 6} : Finset (Fin 11)).filter
                (fun j => G.Adj (f 10) (f j))).card = 2 := by
              have hs : (({5, 6} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 10) (f j))).card ≤ ({5, 6} : Finset (Fin 11)).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
              have hp : ({5, 6} : Finset (Fin 11)).card = 2 := by decide
              omega
            have heqS := Finset.eq_of_subset_of_card_le
              (Finset.filter_subset (fun j : Fin 11 => G.Adj (f 10) (f j))
                ({5, 6} : Finset (Fin 11)))
              (by rw [hcard2]; decide)
            have h5 : (5 : Fin 11) ∈ (({5, 6} : Finset (Fin 11)).filter
                (fun j => G.Adj (f 10) (f j))) := by
              rw [heqS]; decide
            have h6 : (6 : Fin 11) ∈ (({5, 6} : Finset (Fin 11)).filter
                (fun j => G.Adj (f 10) (f j))) := by
              rw [heqS]; decide
            exact hboth56 ⟨(Finset.mem_filter.mp h5).2, (Finset.mem_filter.mp h6).2⟩
          have hbad : (four.filter (fun j => G.Adj (f 10) (f j))).card ≤ 1 := by
            rw [hEqF]; exact hle1
          simp only [four] at hbad
          omega
        by_cases h78 : G.Adj (f 7) (f 8)
        · rcases hhit with h710 | h810
          · exact c8 0 1 2 8 7 10 4 3
              h01 h12 h28 h78.symm h710.symm h4t.symm h34.symm h03.symm
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide)
              (by decide)
          · exact c8 0 1 2 7 8 10 4 3
              h01 h12 h27 h78 h810.symm h4t.symm h34.symm h03.symm
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide)
              (by decide) (by decide)
              (by decide)
        · by_cases h57 : G.Adj (f 5) (f 7)
          · exact c4 1 5 7 2 h15 h57 h27.symm h12.symm (by decide) (by decide)
          · by_cases h58 : G.Adj (f 5) (f 8)
            · exact c4 1 5 8 2 h15 h58 h28.symm h12.symm (by decide) (by decide)
            · by_cases h67 : G.Adj (f 6) (f 7)
              · exact c4 1 6 7 2 h16 h67 h27.symm h12.symm (by decide) (by decide)
              · by_cases h68 : G.Adj (f 6) (f 8)
                · exact c4 1 6 8 2 h16 h68 h28.symm h12.symm (by decide) (by decide)
                · have n70 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                  have n71 := noSpoke 1 7 (by decide) (by decide) (by decide)
                  have n73 := noSpoke 3 7 (by decide) (by decide) (by decide)
                  have n74 := noSpoke 4 7 (by decide) (by decide) (by decide)
                  have n75 : ¬ G.Adj (f 7) (f 5) := fun h => h57 h.symm
                  have n76 : ¬ G.Adj (f 7) (f 6) := fun h => h67 h.symm
                  have n77 : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                  have only7 (j : Fin 11) (hj : G.Adj (f 7) (f j)) :
                      j ∈ ({2, 9, 10} : Finset (Fin 11)) := by
                    fin_cases j
                    · exact (n70 hj).elim
                    · exact (n71 hj.symm).elim
                    · decide
                    · exact (n73 hj.symm).elim
                    · exact (n74 hj.symm).elim
                    · exact (n75 hj).elim
                    · exact (n76 hj).elim
                    · exact (n77 hj).elim
                    · exact (h78 hj).elim
                    · decide
                    · decide
                  have hdeg7 := degree_index (G := G) f hf 7
                  have hEq7 :
                      ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 7) (f j))) =
                        (({2, 9, 10} : Finset (Fin 11)).filter (fun j => G.Adj (f 7) (f j))) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · intro hj
                      exact ⟨only7 j hj, hj⟩
                    · intro hj
                      exact hj.2
                  rw [hEq7] at hdeg7
                  have hfull7 : (({2, 9, 10} : Finset (Fin 11)).filter
                      (fun j => G.Adj (f 7) (f j))) = {2, 9, 10} := by
                    have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 7) (f j))
                      ({2, 9, 10} : Finset (Fin 11))
                    have hle : (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 7) (f j))).card ≤ 3 := by
                      simpa using Finset.card_le_card hsub
                    have hge : 3 ≤ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 7) (f j))).card := by
                      rw [← hdeg7]; exact deg_ge 7
                    have hcard : (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 7) (f j))).card = 3 := by omega
                    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
                  have h79 : G.Adj (f 7) (f 9) := by
                    have hm : (9 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 7) (f j))) := by rw [hfull7]; decide
                    exact (Finset.mem_filter.mp hm).2
                  have h7t : G.Adj (f 7) (f 10) := by
                    have hm : (10 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 7) (f j))) := by rw [hfull7]; decide
                    exact (Finset.mem_filter.mp hm).2
                  have n80 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                  have n81 := noSpoke 1 8 (by decide) (by decide) (by decide)
                  have n83 := noSpoke 3 8 (by decide) (by decide) (by decide)
                  have n84 := noSpoke 4 8 (by decide) (by decide) (by decide)
                  have n85 : ¬ G.Adj (f 8) (f 5) := fun h => h58 h.symm
                  have n86 : ¬ G.Adj (f 8) (f 6) := fun h => h68 h.symm
                  have n87 : ¬ G.Adj (f 8) (f 7) := fun h => h78 h.symm
                  have n88 : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                  have only8 (j : Fin 11) (hj : G.Adj (f 8) (f j)) :
                      j ∈ ({2, 9, 10} : Finset (Fin 11)) := by
                    fin_cases j
                    · exact (n80 hj).elim
                    · exact (n81 hj.symm).elim
                    · decide
                    · exact (n83 hj.symm).elim
                    · exact (n84 hj.symm).elim
                    · exact (n85 hj).elim
                    · exact (n86 hj).elim
                    · exact (n87 hj).elim
                    · exact (n88 hj).elim
                    · decide
                    · decide
                  have hdeg8 := degree_index (G := G) f hf 8
                  have hEq8 :
                      ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 8) (f j))) =
                        (({2, 9, 10} : Finset (Fin 11)).filter (fun j => G.Adj (f 8) (f j))) := by
                    ext j
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    constructor
                    · intro hj
                      exact ⟨only8 j hj, hj⟩
                    · intro hj
                      exact hj.2
                  rw [hEq8] at hdeg8
                  have hfull8 : (({2, 9, 10} : Finset (Fin 11)).filter
                      (fun j => G.Adj (f 8) (f j))) = {2, 9, 10} := by
                    have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 8) (f j))
                      ({2, 9, 10} : Finset (Fin 11))
                    have hle : (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 8) (f j))).card ≤ 3 := by
                      simpa using Finset.card_le_card hsub
                    have hge : 3 ≤ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 8) (f j))).card := by
                      rw [← hdeg8]; exact deg_ge 8
                    have hcard : (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 8) (f j))).card = 3 := by omega
                    exact Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
                  have h89 : G.Adj (f 8) (f 9) := by
                    have hm : (9 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 8) (f j))) := by rw [hfull8]; decide
                    exact (Finset.mem_filter.mp hm).2
                  have h8t : G.Adj (f 8) (f 10) := by
                    have hm : (10 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                        (fun j => G.Adj (f 8) (f j))) := by rw [hfull8]; decide
                    exact (Finset.mem_filter.mp hm).2
                  exact c4 7 9 8 10 h79 h89.symm h8t h7t.symm (by decide) (by decide)

set_option maxHeartbeats 800000 in
lemma cycle_split_doubles
    (f : Fin 11 → V) (hf : Function.Bijective f)
    (hdeg : 3 ≤ G.minDegree)
    (hN : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (h12 : G.Adj (f 1) (f 2)) (h34 : G.Adj (f 3) (f 4))
    (h15 : G.Adj (f 1) (f 5)) (h16 : G.Adj (f 1) (f 6))
    (h27 : G.Adj (f 2) (f 7))
    (h38 : G.Adj (f 3) (f 8)) (h39 : G.Adj (f 3) (f 9))
    (h4t : G.Adj (f 4) (f 10))
    (honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
            (i = 3 ∧ j = 8) ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neq (i j : Fin 11) (hij : i ≠ j) : f i ≠ f j := hf.injective.ne hij
  have memN (i : Fin 11) (hi : f i ∈ ({f 1, f 2, f 3, f 4} : Finset V)) :
      G.Adj (f 0) (f i) :=
    (G.mem_neighborFinset (f 0) (f i)).mp (hN.symm ▸ hi)
  have h01 : G.Adj (f 0) (f 1) := memN 1 (Finset.mem_insert_self _ _)
  have h02 : G.Adj (f 0) (f 2) := memN 2 <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h03 : G.Adj (f 0) (f 3) :=
    memN 3 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h04 : G.Adj (f 0) (f 4) :=
    memN 4 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have noSpoke (i j : Fin 11) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 11)))
      (hj : j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)))
      (hbad : ¬ ((i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
        (i = 3 ∧ j = 8) ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10))) :
      ¬ G.Adj (f i) (f j) := fun h => hbad (honly i hi j hj h)
  have notToV (i : Fin 11) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      ¬ G.Adj (f i) (f 0) := by
    intro h
    have hmem : f i ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr h.symm
    rw [hN] at hmem
    simp [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact neq i 1 h1 h
    · exact neq i 2 h2 h
    · exact neq i 3 h3 h
    · exact neq i 4 h4 h
  have c4 (a b c d : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c))
      (hcd : G.Adj (f c) (f d)) (hda : G.Adj (f d) (f a))
      (hac : a ≠ c) (hbd : b ≠ d) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda
        (neq a c hac) (neq b d hbd)
    exact of_cycle4 hcyc hlen
  have c8 (a b c d e g h i : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c)) (hcd : G.Adj (f c) (f d))
      (hde : G.Adj (f d) (f e)) (heg : G.Adj (f e) (f g)) (hgh : G.Adj (f g) (f h))
      (hhi : G.Adj (f h) (f i)) (hia : G.Adj (f i) (f a))
      (n02 : a ≠ c) (n03 : a ≠ d) (n04 : a ≠ e) (n05 : a ≠ g) (n06 : a ≠ h)
      (n13 : b ≠ d) (n14 : b ≠ e) (n15 : b ≠ g) (n16 : b ≠ h) (n17 : b ≠ i)
      (n24 : c ≠ e) (n25 : c ≠ g) (n26 : c ≠ h) (n27 : c ≠ i)
      (n35 : d ≠ g) (n36 : d ≠ h) (n37 : d ≠ i)
      (n46 : e ≠ h) (n47 : e ≠ i)
      (n57 : g ≠ i) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde heg hgh hhi hia
        (neq a c n02) (neq a d n03) (neq a e n04) (neq a g n05) (neq a h n06)
        (neq b d n13) (neq b e n14) (neq b g n15) (neq b h n16) (neq b i n17)
        (neq c e n24) (neq c g n25) (neq c h n26) (neq c i n27)
        (neq d g n35) (neq d h n36) (neq d i n37)
        (neq e h n46) (neq e i n47) (neq g i n57)
    exact of_cycle8 hcyc hlen
  have deg_ge (i : Fin 11) : 3 ≤ G.degree (f i) := hdeg.trans (G.minDegree_le_degree (f i))
  have fill {i : Fin 11} {s : Finset (Fin 11)}
      (honly : ∀ j, G.Adj (f i) (f j) → j ∈ s) (hc : s.card ≤ 2) : False := by
    have hd := degree_index (G := G) f hf i
    have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f i) (f j))) =
        (s.filter (fun j => G.Adj (f i) (f j))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨honly j hj, hj⟩
      · intro hj
        exact hj.2
    rw [hEq] at hd
    have hle : (s.filter (fun j => G.Adj (f i) (f j))).card ≤ s.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hge : 3 ≤ (s.filter (fun j => G.Adj (f i) (f j))).card := by
      rw [← hd]; exact deg_ge i
    omega
  by_cases h8t : G.Adj (f 8) (f 10)
  · exact c4 3 8 10 4 h38 h8t h4t.symm h34.symm (by decide) (by decide)
  · by_cases h9t : G.Adj (f 9) (f 10)
    · exact c4 3 9 10 4 h39 h9t h4t.symm h34.symm (by decide) (by decide)
    · by_cases hboth56 : G.Adj (f 10) (f 5) ∧ G.Adj (f 10) (f 6)
      · exact c4 1 5 10 6 h15 hboth56.1.symm hboth56.2 h16.symm (by decide) (by decide)
      · have h710 : G.Adj (f 10) (f 7) := by
          by_contra hn
          have n100 := notToV 10 (by decide) (by decide) (by decide) (by decide)
          have n101 := noSpoke 1 10 (by decide) (by decide) (by decide)
          have n102 := noSpoke 2 10 (by decide) (by decide) (by decide)
          have n103 := noSpoke 3 10 (by decide) (by decide) (by decide)
          have n108 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
          have n109 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
          have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
          have only (j : Fin 11) (hj : G.Adj (f 10) (f j)) :
              j ∈ ({4, 5, 6} : Finset (Fin 11)) := by
            fin_cases j
            · exact (n100 hj).elim
            · exact (n101 hj.symm).elim
            · exact (n102 hj.symm).elim
            · exact (n103 hj.symm).elim
            · decide
            · decide
            · decide
            · exact (hn hj).elim
            · exact (n108 hj).elim
            · exact (n109 hj).elim
            · exact (nself hj).elim
          have hd := degree_index (G := G) f hf 10
          have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 10) (f j))) =
              (({4, 5, 6} : Finset (Fin 11)).filter (fun j => G.Adj (f 10) (f j))) := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hj
              exact ⟨only j hj, hj⟩
            · intro hj
              exact hj.2
          rw [hEq] at hd
          have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 10) (f j))
            ({4, 5, 6} : Finset (Fin 11))
          have hle : (({4, 5, 6} : Finset (Fin 11)).filter
              (fun j => G.Adj (f 10) (f j))).card ≤ 3 := by
            simpa using Finset.card_le_card hsub
          have hge : 3 ≤ (({4, 5, 6} : Finset (Fin 11)).filter
              (fun j => G.Adj (f 10) (f j))).card := by
            rw [← hd]; exact deg_ge 10
          have hcard : (({4, 5, 6} : Finset (Fin 11)).filter
              (fun j => G.Adj (f 10) (f j))).card = 3 := by omega
          have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
          have h5 : (5 : Fin 11) ∈ (({4, 5, 6} : Finset (Fin 11)).filter
              (fun j => G.Adj (f 10) (f j))) := by rw [hfull]; decide
          have h6 : (6 : Fin 11) ∈ (({4, 5, 6} : Finset (Fin 11)).filter
              (fun j => G.Adj (f 10) (f j))) := by rw [hfull]; decide
          exact hboth56 ⟨(Finset.mem_filter.mp h5).2, (Finset.mem_filter.mp h6).2⟩
        by_cases h57 : G.Adj (f 5) (f 7)
        · exact c4 1 5 7 2 h15 h57 h27.symm h12.symm (by decide) (by decide)
        · by_cases h67 : G.Adj (f 6) (f 7)
          · exact c4 1 6 7 2 h16 h67 h27.symm h12.symm (by decide) (by decide)
          · by_cases hboth89 : G.Adj (f 7) (f 8) ∧ G.Adj (f 7) (f 9)
            · exact c4 3 8 7 9 h38 hboth89.1.symm hboth89.2 h39.symm (by decide) (by decide)
            · have hhit : G.Adj (f 7) (f 8) ∨ G.Adj (f 7) (f 9) := by
                by_contra hnone
                push Not at hnone
                have n70 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                have n71 := noSpoke 1 7 (by decide) (by decide) (by decide)
                have n73 := noSpoke 3 7 (by decide) (by decide) (by decide)
                have n74 := noSpoke 4 7 (by decide) (by decide) (by decide)
                have n75 : ¬ G.Adj (f 7) (f 5) := fun h => h57 h.symm
                have n76 : ¬ G.Adj (f 7) (f 6) := fun h => h67 h.symm
                have n77 : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                have only (j : Fin 11) (hj : G.Adj (f 7) (f j)) :
                    j ∈ ({2, 10} : Finset (Fin 11)) := by
                  fin_cases j
                  · exact (n70 hj).elim
                  · exact (n71 hj.symm).elim
                  · decide
                  · exact (n73 hj.symm).elim
                  · exact (n74 hj.symm).elim
                  · exact (n75 hj).elim
                  · exact (n76 hj).elim
                  · exact (n77 hj).elim
                  · exact (hnone.1 hj).elim
                  · exact (hnone.2 hj).elim
                  · decide
                exact fill only (by decide)
              by_cases h89 : G.Adj (f 8) (f 9)
              · rcases hhit with h78 | h79
                · exact c8 0 1 2 7 8 9 3 4
                    h01 h12 h27 h78 h89 h39.symm h34 h04.symm
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                    (by decide) (by decide)
                    (by decide)
                · exact c8 0 1 2 7 9 8 3 4
                    h01 h12 h27 h79 h89.symm h38.symm h34 h04.symm
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide) (by decide)
                    (by decide) (by decide) (by decide)
                    (by decide) (by decide)
                    (by decide)
              · by_cases hboth5 : G.Adj (f 5) (f 8) ∧ G.Adj (f 5) (f 9)
                · exact c4 3 8 5 9 h38 hboth5.1.symm hboth5.2 h39.symm (by decide) (by decide)
                · by_cases hboth6 : G.Adj (f 6) (f 8) ∧ G.Adj (f 6) (f 9)
                  · exact c4 3 8 6 9 h38 hboth6.1.symm hboth6.2 h39.symm (by decide) (by decide)
                  · have rest2 (i : Fin 11) (spoke : Fin 11) (hs : G.Adj (f i) (f spoke))
                        (honly : ∀ j, G.Adj (f i) (f j) →
                          j ∈ ({spoke, 5, 6, 7} : Finset (Fin 11)))
                      (hs5 : spoke ≠ 5) (hs6 : spoke ≠ 6) (hs7 : spoke ≠ 7) :
                        2 ≤ (({5, 6, 7} : Finset (Fin 11)).filter
                          (fun j => G.Adj (f i) (f j))).card := by
                      let rest : Finset (Fin 11) := {5, 6, 7}
                      let all : Finset (Fin 11) := insert spoke rest
                      have hall : all = ({spoke, 5, 6, 7} : Finset (Fin 11)) := rfl
                      have hd := degree_index (G := G) f hf i
                      have hEq : ((Finset.univ : Finset (Fin 11)).filter
                          (fun j => G.Adj (f i) (f j))) =
                          (({spoke, 5, 6, 7} : Finset (Fin 11)).filter
                            (fun j => G.Adj (f i) (f j))) := by
                        ext j
                        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                        constructor
                        · intro hj
                          exact ⟨honly j hj, hj⟩
                        · intro hj
                          exact hj.2
                      rw [hEq] at hd
                      have hdeg' : G.degree (f i) =
                          (all.filter (fun j => G.Adj (f i) (f j))).card := by
                        rw [← hall] at hd
                        exact hd
                      simp only [all] at hdeg'
                      rw [Finset.filter_insert] at hdeg'
                      rw [if_pos hs] at hdeg'
                      have hnot : spoke ∉ rest.filter (fun j => G.Adj (f i) (f j)) := by
                        intro h
                        have : spoke ∈ rest := (Finset.mem_filter.mp h).1
                        simp [rest, Finset.mem_insert, Finset.mem_singleton] at this
                        rcases this with h | h | h
                        · exact (hs5 h).elim
                        · exact (hs6 h).elim
                        · exact (hs7 h).elim
                      rw [Finset.card_insert_of_notMem hnot] at hdeg'
                      simp only [rest] at hdeg'
                      have hlow := deg_ge i
                      omega
                    have only8 (j : Fin 11) (hj : G.Adj (f 8) (f j)) :
                        j ∈ ({3, 5, 6, 7} : Finset (Fin 11)) := by
                      have n80 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                      have n81 := noSpoke 1 8 (by decide) (by decide) (by decide)
                      have n82 := noSpoke 2 8 (by decide) (by decide) (by decide)
                      have n84 := noSpoke 4 8 (by decide) (by decide) (by decide)
                      have n88 : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                      have n89 : ¬ G.Adj (f 8) (f 9) := h89
                      have n8t : ¬ G.Adj (f 8) (f 10) := h8t
                      fin_cases j
                      · exact (n80 hj).elim
                      · exact (n81 hj.symm).elim
                      · exact (n82 hj.symm).elim
                      · decide
                      · exact (n84 hj.symm).elim
                      · decide
                      · decide
                      · decide
                      · exact (n88 hj).elim
                      · exact (n89 hj).elim
                      · exact (n8t hj).elim
                    have only9 (j : Fin 11) (hj : G.Adj (f 9) (f j)) :
                        j ∈ ({3, 5, 6, 7} : Finset (Fin 11)) := by
                      have n90 := notToV 9 (by decide) (by decide) (by decide) (by decide)
                      have n91 := noSpoke 1 9 (by decide) (by decide) (by decide)
                      have n92 := noSpoke 2 9 (by decide) (by decide) (by decide)
                      have n94 := noSpoke 4 9 (by decide) (by decide) (by decide)
                      have n98 : ¬ G.Adj (f 9) (f 8) := fun h => h89 h.symm
                      have n99 : ¬ G.Adj (f 9) (f 9) := fun h => h.ne rfl
                      have n9t : ¬ G.Adj (f 9) (f 10) := h9t
                      fin_cases j
                      · exact (n90 hj).elim
                      · exact (n91 hj.symm).elim
                      · exact (n92 hj.symm).elim
                      · decide
                      · exact (n94 hj.symm).elim
                      · decide
                      · decide
                      · decide
                      · exact (n98 hj).elim
                      · exact (n99 hj).elim
                      · exact (n9t hj).elim
                    have h8ge := rest2 8 3 h38.symm only8 (by decide) (by decide) (by decide)
                    have h9ge := rest2 9 3 h39.symm only9 (by decide) (by decide) (by decide)
                    let A : Finset (Fin 11) :=
                      ({5, 6, 7} : Finset (Fin 11)).filter (fun j => G.Adj (f 8) (f j))
                    let B : Finset (Fin 11) :=
                      ({5, 6, 7} : Finset (Fin 11)).filter (fun j => G.Adj (f 9) (f j))
                    have hdisj : Disjoint A B := by
                      rw [Finset.disjoint_left]
                      intro j hjA hjB
                      have hadj8 := (Finset.mem_filter.mp hjA).2
                      have hadj9 := (Finset.mem_filter.mp hjB).2
                      have hmem : j = 5 ∨ j = 6 ∨ j = 7 := by
                        simpa [Finset.mem_insert, Finset.mem_singleton] using
                          (Finset.mem_filter.mp hjA).1
                      rcases hmem with rfl | rfl | rfl
                      · exact (hboth5 ⟨hadj8.symm, hadj9.symm⟩).elim
                      · exact (hboth6 ⟨hadj8.symm, hadj9.symm⟩).elim
                      · exact (hboth89 ⟨hadj8.symm, hadj9.symm⟩).elim
                    have hunion := Finset.card_union_of_disjoint hdisj
                    have hsub : A ∪ B ⊆ ({5, 6, 7} : Finset (Fin 11)) :=
                      Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                    have hle : (A ∪ B).card ≤ 3 := by
                      simpa using Finset.card_le_card hsub
                    have hge : 4 ≤ (A ∪ B).card := by
                      rw [hunion]
                      have hAc : 2 ≤ A.card := h8ge
                      have hBc : 2 ≤ B.card := h9ge
                      omega
                    omega


set_option maxHeartbeats 800000 in
lemma cycle_one_matching
    (f : Fin 11 → V) (hf : Function.Bijective f)
    (hdeg : 3 ≤ G.minDegree)
    (hN : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (h12 : G.Adj (f 1) (f 2))
    (h15 : G.Adj (f 1) (f 5)) (h26 : G.Adj (f 2) (f 6))
    (h37 : G.Adj (f 3) (f 7)) (h38 : G.Adj (f 3) (f 8))
    (h49 : G.Adj (f 4) (f 9)) (h4t : G.Adj (f 4) (f 10))
    (honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 8) ∨
            (i = 4 ∧ j = 9) ∨ (i = 4 ∧ j = 10)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neq (i j : Fin 11) (hij : i ≠ j) : f i ≠ f j := hf.injective.ne hij
  have memN (i : Fin 11) (hi : f i ∈ ({f 1, f 2, f 3, f 4} : Finset V)) :
      G.Adj (f 0) (f i) :=
    (G.mem_neighborFinset (f 0) (f i)).mp (hN.symm ▸ hi)
  have h01 : G.Adj (f 0) (f 1) := memN 1 (Finset.mem_insert_self _ _)
  have h02 : G.Adj (f 0) (f 2) := memN 2 <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h03 : G.Adj (f 0) (f 3) :=
    memN 3 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h04 : G.Adj (f 0) (f 4) :=
    memN 4 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have noSpoke (i j : Fin 11) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 11)))
      (hj : j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)))
      (hbad : ¬ ((i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 8) ∨
        (i = 4 ∧ j = 9) ∨ (i = 4 ∧ j = 10))) :
      ¬ G.Adj (f i) (f j) := fun h => hbad (honly i hi j hj h)
  have notToV (i : Fin 11) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      ¬ G.Adj (f i) (f 0) := by
    intro h
    have hmem : f i ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr h.symm
    rw [hN] at hmem
    simp [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact neq i 1 h1 h
    · exact neq i 2 h2 h
    · exact neq i 3 h3 h
    · exact neq i 4 h4 h
  have c4 (a b c d : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c))
      (hcd : G.Adj (f c) (f d)) (hda : G.Adj (f d) (f a))
      (hac : a ≠ c) (hbd : b ≠ d) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda
        (neq a c hac) (neq b d hbd)
    exact of_cycle4 hcyc hlen
  have c8 (a b c d e g h i : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c)) (hcd : G.Adj (f c) (f d))
      (hde : G.Adj (f d) (f e)) (heg : G.Adj (f e) (f g)) (hgh : G.Adj (f g) (f h))
      (hhi : G.Adj (f h) (f i)) (hia : G.Adj (f i) (f a))
      (n02 : a ≠ c) (n03 : a ≠ d) (n04 : a ≠ e) (n05 : a ≠ g) (n06 : a ≠ h)
      (n13 : b ≠ d) (n14 : b ≠ e) (n15 : b ≠ g) (n16 : b ≠ h) (n17 : b ≠ i)
      (n24 : c ≠ e) (n25 : c ≠ g) (n26 : c ≠ h) (n27 : c ≠ i)
      (n35 : d ≠ g) (n36 : d ≠ h) (n37 : d ≠ i)
      (n46 : e ≠ h) (n47 : e ≠ i)
      (n57 : g ≠ i) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde heg hgh hhi hia
        (neq a c n02) (neq a d n03) (neq a e n04) (neq a g n05) (neq a h n06)
        (neq b d n13) (neq b e n14) (neq b g n15) (neq b h n16) (neq b i n17)
        (neq c e n24) (neq c g n25) (neq c h n26) (neq c i n27)
        (neq d g n35) (neq d h n36) (neq d i n37)
        (neq e h n46) (neq e i n47) (neq g i n57)
    exact of_cycle8 hcyc hlen
  have deg_ge (i : Fin 11) : 3 ≤ G.degree (f i) := hdeg.trans (G.minDegree_le_degree (f i))
  have fill {i : Fin 11} {s : Finset (Fin 11)}
      (honly : ∀ j, G.Adj (f i) (f j) → j ∈ s) (hc : s.card ≤ 2) : False := by
    have hd := degree_index (G := G) f hf i
    have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f i) (f j))) =
        (s.filter (fun j => G.Adj (f i) (f j))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨honly j hj, hj⟩
      · intro hj
        exact hj.2
    rw [hEq] at hd
    have hle : (s.filter (fun j => G.Adj (f i) (f j))).card ≤ s.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hge : 3 ≤ (s.filter (fun j => G.Adj (f i) (f j))).card := by
      rw [← hd]; exact deg_ge i
    omega
  by_cases h56 : G.Adj (f 5) (f 6)
  · exact c4 1 5 6 2 h15 h56 h26.symm h12.symm (by decide) (by decide)
  · by_cases h5A : G.Adj (f 5) (f 7) ∧ G.Adj (f 5) (f 8)
    · exact c4 3 7 5 8 h37 h5A.1.symm h5A.2 h38.symm (by decide) (by decide)
    · by_cases h5B : G.Adj (f 5) (f 9) ∧ G.Adj (f 5) (f 10)
      · exact c4 4 9 5 10 h49 h5B.1.symm h5B.2 h4t.symm (by decide) (by decide)
      · by_cases h6A : G.Adj (f 6) (f 7) ∧ G.Adj (f 6) (f 8)
        · exact c4 3 7 6 8 h37 h6A.1.symm h6A.2 h38.symm (by decide) (by decide)
        · by_cases h6B : G.Adj (f 6) (f 9) ∧ G.Adj (f 6) (f 10)
          · exact c4 4 9 6 10 h49 h6B.1.symm h6B.2 h4t.symm (by decide) (by decide)
          · have h5orA : G.Adj (f 5) (f 7) ∨ G.Adj (f 5) (f 8) := by
              by_contra hn
              push Not at hn
              have n0 := notToV 5 (by decide) (by decide) (by decide) (by decide)
              have n2 := noSpoke 2 5 (by decide) (by decide) (by decide)
              have n3 := noSpoke 3 5 (by decide) (by decide) (by decide)
              have n4 := noSpoke 4 5 (by decide) (by decide) (by decide)
              have nself : ¬ G.Adj (f 5) (f 5) := fun h => h.ne rfl
              have n6 : ¬ G.Adj (f 5) (f 6) := h56
              have only (j : Fin 11) (hj : G.Adj (f 5) (f j)) :
                  j ∈ ({1, 9, 10} : Finset (Fin 11)) := by
                fin_cases j
                · exact (n0 hj).elim
                · decide
                · exact (n2 hj.symm).elim
                · exact (n3 hj.symm).elim
                · exact (n4 hj.symm).elim
                · exact (nself hj).elim
                · exact (n6 hj).elim
                · exact (hn.1 hj).elim
                · exact (hn.2 hj).elim
                · decide
                · decide
              have hd := degree_index (G := G) f hf 5
              have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 5) (f j))) =
                  (({1, 9, 10} : Finset (Fin 11)).filter (fun j => G.Adj (f 5) (f j))) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hj; exact ⟨only j hj, hj⟩
                · intro hj; exact hj.2
              rw [hEq] at hd
              have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 5) (f j))
                ({1, 9, 10} : Finset (Fin 11))
              have hcard : (({1, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))).card = 3 := by
                have hle : (({1, 9, 10} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 5) (f j))).card ≤ 3 := by
                  simpa using Finset.card_le_card hsub
                have hge : 3 ≤ (({1, 9, 10} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 5) (f j))).card := by
                  rw [← hd]; exact deg_ge 5
                omega
              have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
              have h9 : (9 : Fin 11) ∈ (({1, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))) := by rw [hfull]; decide
              have ht : (10 : Fin 11) ∈ (({1, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))) := by rw [hfull]; decide
              exact h5B ⟨(Finset.mem_filter.mp h9).2, (Finset.mem_filter.mp ht).2⟩
            have h5orB : G.Adj (f 5) (f 9) ∨ G.Adj (f 5) (f 10) := by
              by_contra hn
              push Not at hn
              have n0 := notToV 5 (by decide) (by decide) (by decide) (by decide)
              have n2 := noSpoke 2 5 (by decide) (by decide) (by decide)
              have n3 := noSpoke 3 5 (by decide) (by decide) (by decide)
              have n4 := noSpoke 4 5 (by decide) (by decide) (by decide)
              have nself : ¬ G.Adj (f 5) (f 5) := fun h => h.ne rfl
              have n6 : ¬ G.Adj (f 5) (f 6) := h56
              have only (j : Fin 11) (hj : G.Adj (f 5) (f j)) :
                  j ∈ ({1, 7, 8} : Finset (Fin 11)) := by
                fin_cases j
                · exact (n0 hj).elim
                · decide
                · exact (n2 hj.symm).elim
                · exact (n3 hj.symm).elim
                · exact (n4 hj.symm).elim
                · exact (nself hj).elim
                · exact (n6 hj).elim
                · decide
                · decide
                · exact (hn.1 hj).elim
                · exact (hn.2 hj).elim
              have hd := degree_index (G := G) f hf 5
              have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 5) (f j))) =
                  (({1, 7, 8} : Finset (Fin 11)).filter (fun j => G.Adj (f 5) (f j))) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hj; exact ⟨only j hj, hj⟩
                · intro hj; exact hj.2
              rw [hEq] at hd
              have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 5) (f j))
                ({1, 7, 8} : Finset (Fin 11))
              have hcard : (({1, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))).card = 3 := by
                have hle : (({1, 7, 8} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 5) (f j))).card ≤ 3 := by
                  simpa using Finset.card_le_card hsub
                have hge : 3 ≤ (({1, 7, 8} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 5) (f j))).card := by
                  rw [← hd]; exact deg_ge 5
                omega
              have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
              have h7 : (7 : Fin 11) ∈ (({1, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))) := by rw [hfull]; decide
              have h8 : (8 : Fin 11) ∈ (({1, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 5) (f j))) := by rw [hfull]; decide
              exact h5A ⟨(Finset.mem_filter.mp h7).2, (Finset.mem_filter.mp h8).2⟩
            have h6orA : G.Adj (f 6) (f 7) ∨ G.Adj (f 6) (f 8) := by
              by_contra hn
              push Not at hn
              have n0 := notToV 6 (by decide) (by decide) (by decide) (by decide)
              have n1 := noSpoke 1 6 (by decide) (by decide) (by decide)
              have n3 := noSpoke 3 6 (by decide) (by decide) (by decide)
              have n4 := noSpoke 4 6 (by decide) (by decide) (by decide)
              have nself : ¬ G.Adj (f 6) (f 6) := fun h => h.ne rfl
              have n5 : ¬ G.Adj (f 6) (f 5) := fun h => h56 h.symm
              have only (j : Fin 11) (hj : G.Adj (f 6) (f j)) :
                  j ∈ ({2, 9, 10} : Finset (Fin 11)) := by
                fin_cases j
                · exact (n0 hj).elim
                · exact (n1 hj.symm).elim
                · decide
                · exact (n3 hj.symm).elim
                · exact (n4 hj.symm).elim
                · exact (n5 hj).elim
                · exact (nself hj).elim
                · exact (hn.1 hj).elim
                · exact (hn.2 hj).elim
                · decide
                · decide
              have hd := degree_index (G := G) f hf 6
              have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 6) (f j))) =
                  (({2, 9, 10} : Finset (Fin 11)).filter (fun j => G.Adj (f 6) (f j))) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hj; exact ⟨only j hj, hj⟩
                · intro hj; exact hj.2
              rw [hEq] at hd
              have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 6) (f j))
                ({2, 9, 10} : Finset (Fin 11))
              have hcard : (({2, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))).card = 3 := by
                have hle : (({2, 9, 10} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 6) (f j))).card ≤ 3 := by
                  simpa using Finset.card_le_card hsub
                have hge : 3 ≤ (({2, 9, 10} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 6) (f j))).card := by
                  rw [← hd]; exact deg_ge 6
                omega
              have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
              have h9 : (9 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))) := by rw [hfull]; decide
              have ht : (10 : Fin 11) ∈ (({2, 9, 10} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))) := by rw [hfull]; decide
              exact h6B ⟨(Finset.mem_filter.mp h9).2, (Finset.mem_filter.mp ht).2⟩
            have h6orB : G.Adj (f 6) (f 9) ∨ G.Adj (f 6) (f 10) := by
              by_contra hn
              push Not at hn
              have n0 := notToV 6 (by decide) (by decide) (by decide) (by decide)
              have n1 := noSpoke 1 6 (by decide) (by decide) (by decide)
              have n3 := noSpoke 3 6 (by decide) (by decide) (by decide)
              have n4 := noSpoke 4 6 (by decide) (by decide) (by decide)
              have nself : ¬ G.Adj (f 6) (f 6) := fun h => h.ne rfl
              have n5 : ¬ G.Adj (f 6) (f 5) := fun h => h56 h.symm
              have only (j : Fin 11) (hj : G.Adj (f 6) (f j)) :
                  j ∈ ({2, 7, 8} : Finset (Fin 11)) := by
                fin_cases j
                · exact (n0 hj).elim
                · exact (n1 hj.symm).elim
                · decide
                · exact (n3 hj.symm).elim
                · exact (n4 hj.symm).elim
                · exact (n5 hj).elim
                · exact (nself hj).elim
                · decide
                · decide
                · exact (hn.1 hj).elim
                · exact (hn.2 hj).elim
              have hd := degree_index (G := G) f hf 6
              have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f 6) (f j))) =
                  (({2, 7, 8} : Finset (Fin 11)).filter (fun j => G.Adj (f 6) (f j))) := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · intro hj; exact ⟨only j hj, hj⟩
                · intro hj; exact hj.2
              rw [hEq] at hd
              have hsub := Finset.filter_subset (fun j : Fin 11 => G.Adj (f 6) (f j))
                ({2, 7, 8} : Finset (Fin 11))
              have hcard : (({2, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))).card = 3 := by
                have hle : (({2, 7, 8} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 6) (f j))).card ≤ 3 := by
                  simpa using Finset.card_le_card hsub
                have hge : 3 ≤ (({2, 7, 8} : Finset (Fin 11)).filter
                    (fun j => G.Adj (f 6) (f j))).card := by
                  rw [← hd]; exact deg_ge 6
                omega
              have hfull := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
              have h7 : (7 : Fin 11) ∈ (({2, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))) := by rw [hfull]; decide
              have h8 : (8 : Fin 11) ∈ (({2, 7, 8} : Finset (Fin 11)).filter
                  (fun j => G.Adj (f 6) (f j))) := by rw [hfull]; decide
              exact h6A ⟨(Finset.mem_filter.mp h7).2, (Finset.mem_filter.mp h8).2⟩
            rcases h5orA with h57 | h58
            · have hn58 : ¬ G.Adj (f 5) (f 8) := fun h => h5A ⟨h57, h⟩
              rcases h6orA with h67 | h68
              · have hn68 : ¬ G.Adj (f 6) (f 8) := fun h => h6A ⟨h67, h⟩
                rcases h5orB with h59 | h5t
                · rcases h6orB with h69 | h6t
                  · exact c4 5 7 6 9 h57 h67.symm h69 h59.symm (by decide) (by decide)
                  · by_cases h87 : G.Adj (f 8) (f 7)
                    · by_cases h89 : G.Adj (f 8) (f 9)
                      · exact c4 5 7 8 9 h57 h87.symm h89 h59.symm (by decide) (by decide)
                      · by_cases h8t : G.Adj (f 8) (f 10)
                        · exact c4 6 10 8 7 h6t h8t.symm h87 h67.symm (by decide) (by decide)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 7}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · decide
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                    · by_cases h89 : G.Adj (f 8) (f 9)
                      · by_cases h8t : G.Adj (f 8) (f 10)
                        · exact c4 4 9 8 10 h49 h89.symm h8t h4t.symm (by decide) (by decide)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 9}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · decide
                            · exact (nt hj).elim) (by decide)).elim
                      · by_cases h8t : G.Adj (f 8) (f 10)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 10}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · decide) (by decide)).elim
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                · rcases h6orB with h69 | h6t
                  · by_cases h87 : G.Adj (f 8) (f 7)
                    · by_cases h8t : G.Adj (f 8) (f 10)
                      · exact c4 5 7 8 10 h57 h87.symm h8t h5t.symm (by decide) (by decide)
                      · by_cases h89 : G.Adj (f 8) (f 9)
                        · exact c4 6 9 8 7 h69 h89.symm h87 h67.symm (by decide) (by decide)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 7}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · decide
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                    · by_cases h89 : G.Adj (f 8) (f 9)
                      · by_cases h8t : G.Adj (f 8) (f 10)
                        · exact c4 4 9 8 10 h49 h89.symm h8t h4t.symm (by decide) (by decide)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 9}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · decide
                            · exact (nt hj).elim) (by decide)).elim
                      · by_cases h8t : G.Adj (f 8) (f 10)
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3, 10}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · decide) (by decide)).elim
                        · have n0 := notToV 8 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 8 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 8 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 8 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 8) (f 5) := fun h => hn58 h.symm
                          have n6 : ¬ G.Adj (f 8) (f 6) := fun h => hn68 h.symm
                          have n7 : ¬ G.Adj (f 8) (f 7) := h87
                          have n9 : ¬ G.Adj (f 8) (f 9) := h89
                          have nt : ¬ G.Adj (f 8) (f 10) := h8t
                          have nself : ¬ G.Adj (f 8) (f 8) := fun h => h.ne rfl
                          exact (fill (s := {3}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (n7 hj).elim
                            · exact (nself hj).elim
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                  · exact c4 5 7 6 10 h57 h67.symm h6t h5t.symm (by decide) (by decide)
              · exact c8 0 1 5 7 3 8 6 2
                  h01 h15 h57 h37.symm h38 h68.symm h26.symm h02.symm
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)
                  (by decide) (by decide)
                  (by decide)
            · have hn57 : ¬ G.Adj (f 5) (f 7) := fun h => h5A ⟨h, h58⟩
              rcases h6orA with h67 | h68
              · exact c8 0 1 5 8 3 7 6 2
                  h01 h15 h58 h38.symm h37 h67.symm h26.symm h02.symm
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)
                  (by decide) (by decide)
                  (by decide)
              · have hn67 : ¬ G.Adj (f 6) (f 7) := fun h => h6A ⟨h, h68⟩
                rcases h5orB with h59 | h5t
                · rcases h6orB with h69 | h6t
                  · exact c4 5 8 6 9 h58 h68.symm h69 h59.symm (by decide) (by decide)
                  · by_cases h78 : G.Adj (f 7) (f 8)
                    · by_cases h79 : G.Adj (f 7) (f 9)
                      · exact c4 5 8 7 9 h58 h78.symm h79 h59.symm (by decide) (by decide)
                      · by_cases h7t : G.Adj (f 7) (f 10)
                        · exact c4 6 10 7 8 h6t h7t.symm h78 h68.symm (by decide) (by decide)
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n9 : ¬ G.Adj (f 7) (f 9) := h79
                          have nt : ¬ G.Adj (f 7) (f 10) := h7t
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3, 8}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · decide
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                    · by_cases h79 : G.Adj (f 7) (f 9)
                      · by_cases h7t : G.Adj (f 7) (f 10)
                        · exact c4 4 9 7 10 h49 h79.symm h7t h4t.symm (by decide) (by decide)
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n8 : ¬ G.Adj (f 7) (f 8) := h78
                          have nt : ¬ G.Adj (f 7) (f 10) := h7t
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3, 9}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · exact (n8 hj).elim
                            · decide
                            · exact (nt hj).elim) (by decide)).elim
                      · by_cases h7t : G.Adj (f 7) (f 10)
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n8 : ¬ G.Adj (f 7) (f 8) := h78
                          have n9 : ¬ G.Adj (f 7) (f 9) := h79
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3, 10}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · exact (n8 hj).elim
                            · exact (n9 hj).elim
                            · decide) (by decide)).elim
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n8 : ¬ G.Adj (f 7) (f 8) := h78
                          have n9 : ¬ G.Adj (f 7) (f 9) := h79
                          have nt : ¬ G.Adj (f 7) (f 10) := h7t
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · exact (n8 hj).elim
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                · rcases h6orB with h69 | h6t
                  · by_cases h78 : G.Adj (f 7) (f 8)
                    · by_cases h7t : G.Adj (f 7) (f 10)
                      · exact c4 5 8 7 10 h58 h78.symm h7t h5t.symm (by decide) (by decide)
                      · by_cases h79 : G.Adj (f 7) (f 9)
                        · exact c4 6 9 7 8 h69 h79.symm h78 h68.symm (by decide) (by decide)
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n9 : ¬ G.Adj (f 7) (f 9) := h79
                          have nt : ¬ G.Adj (f 7) (f 10) := h7t
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3, 8}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · decide
                            · exact (n9 hj).elim
                            · exact (nt hj).elim) (by decide)).elim
                    · by_cases h79 : G.Adj (f 7) (f 9)
                      · by_cases h7t : G.Adj (f 7) (f 10)
                        · exact c4 4 9 7 10 h49 h79.symm h7t h4t.symm (by decide) (by decide)
                        · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                          have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                          have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                          have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                          have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                          have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                          have n8 : ¬ G.Adj (f 7) (f 8) := h78
                          have nt : ¬ G.Adj (f 7) (f 10) := h7t
                          have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                          exact (fill (s := {3, 9}) (fun j hj => by
                            fin_cases j
                            · exact (n0 hj).elim
                            · exact (n1 hj.symm).elim
                            · exact (n2 hj.symm).elim
                            · decide
                            · exact (n4 hj.symm).elim
                            · exact (n5 hj).elim
                            · exact (n6 hj).elim
                            · exact (nself hj).elim
                            · exact (n8 hj).elim
                            · decide
                            · exact (nt hj).elim) (by decide)).elim
                      · have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
                        have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
                        have n2 := noSpoke 2 7 (by decide) (by decide) (by decide)
                        have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
                        have n5 : ¬ G.Adj (f 7) (f 5) := fun h => hn57 h.symm
                        have n6 : ¬ G.Adj (f 7) (f 6) := fun h => hn67 h.symm
                        have n8 : ¬ G.Adj (f 7) (f 8) := h78
                        have n9 : ¬ G.Adj (f 7) (f 9) := h79
                        have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
                        exact (fill (s := {3, 10}) (fun j hj => by
                          fin_cases j
                          · exact (n0 hj).elim
                          · exact (n1 hj.symm).elim
                          · exact (n2 hj.symm).elim
                          · decide
                          · exact (n4 hj.symm).elim
                          · exact (n5 hj).elim
                          · exact (n6 hj).elim
                          · exact (nself hj).elim
                          · exact (n8 hj).elim
                          · exact (n9 hj).elim
                          · decide) (by decide)).elim
                  · exact c4 5 8 6 10 h58 h68.symm h6t h5t.symm (by decide) (by decide)


/-! Eleven vertices, minimum degree 3, a degree-4 vertex whose neighborhood is a
perfect matching and whose five edges into the missed set are disjoint. -/

set_option maxHeartbeats 800000 in
lemma cycle_odd_cut
    (f : Fin 11 → V) (hf : Function.Bijective f)
    (hdeg : 3 ≤ G.minDegree)
    (hN : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4})
    (h12 : G.Adj (f 1) (f 2)) (h34 : G.Adj (f 3) (f 4))
    (h15 : G.Adj (f 1) (f 5)) (h16 : G.Adj (f 1) (f 6))
    (h27 : G.Adj (f 2) (f 7)) (h38 : G.Adj (f 3) (f 8)) (h49 : G.Adj (f 4) (f 9))
    (honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
            (i = 3 ∧ j = 8) ∨ (i = 4 ∧ j = 9)) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  have neq (i j : Fin 11) (hij : i ≠ j) : f i ≠ f j := hf.injective.ne hij
  have memN (i : Fin 11) (hi : f i ∈ ({f 1, f 2, f 3, f 4} : Finset V)) :
      G.Adj (f 0) (f i) :=
    (G.mem_neighborFinset (f 0) (f i)).mp (hN.symm ▸ hi)
  have h01 : G.Adj (f 0) (f 1) := memN 1 (Finset.mem_insert_self _ _)
  have h02 : G.Adj (f 0) (f 2) := memN 2 <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h03 : G.Adj (f 0) (f 3) :=
    memN 3 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h04 : G.Adj (f 0) (f 4) :=
    memN 4 <| Finset.mem_insert_of_mem <| Finset.mem_insert_of_mem <|
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have noSpoke (i j : Fin 11) (hi : i ∈ ({1, 2, 3, 4} : Finset (Fin 11)))
      (hj : j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)))
      (hbad : ¬ ((i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
        (i = 3 ∧ j = 8) ∨ (i = 4 ∧ j = 9))) :
      ¬ G.Adj (f i) (f j) := fun h => hbad (honly i hi j hj h)
  have notToV (i : Fin 11) (h1 : i ≠ 1) (h2 : i ≠ 2) (h3 : i ≠ 3) (h4 : i ≠ 4) :
      ¬ G.Adj (f i) (f 0) := by
    intro h
    have hmem : f i ∈ G.neighborFinset (f 0) := (G.mem_neighborFinset _ _).mpr h.symm
    rw [hN] at hmem
    simp [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h
    · exact neq i 1 h1 h
    · exact neq i 2 h2 h
    · exact neq i 3 h3 h
    · exact neq i 4 h4 h
  have c4 (a b c d : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c))
      (hcd : G.Adj (f c) (f d)) (hda : G.Adj (f d) (f a))
      (hac : a ≠ c) (hbd : b ≠ d) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 hab hbc hcd hda
        (neq a c hac) (neq b d hbd)
    exact of_cycle4 hcyc hlen
  have c8 (a b c d e g h i : Fin 11)
      (hab : G.Adj (f a) (f b)) (hbc : G.Adj (f b) (f c)) (hcd : G.Adj (f c) (f d))
      (hde : G.Adj (f d) (f e)) (heg : G.Adj (f e) (f g)) (hgh : G.Adj (f g) (f h))
      (hhi : G.Adj (f h) (f i)) (hia : G.Adj (f i) (f a))
      (n02 : a ≠ c) (n03 : a ≠ d) (n04 : a ≠ e) (n05 : a ≠ g) (n06 : a ≠ h)
      (n13 : b ≠ d) (n14 : b ≠ e) (n15 : b ≠ g) (n16 : b ≠ h) (n17 : b ≠ i)
      (n24 : c ≠ e) (n25 : c ≠ g) (n26 : c ≠ h) (n27 : c ≠ i)
      (n35 : d ≠ g) (n36 : d ≠ h) (n37 : d ≠ i)
      (n46 : e ≠ h) (n47 : e ≠ i)
      (n57 : g ≠ i) :
      ∃ (k : ℕ) (w : V) (cv : G.Walk w w), 2 ≤ k ∧ cv.IsCycle ∧ cv.length = 2 ^ k := by
    obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle8 hab hbc hcd hde heg hgh hhi hia
        (neq a c n02) (neq a d n03) (neq a e n04) (neq a g n05) (neq a h n06)
        (neq b d n13) (neq b e n14) (neq b g n15) (neq b h n16) (neq b i n17)
        (neq c e n24) (neq c g n25) (neq c h n26) (neq c i n27)
        (neq d g n35) (neq d h n36) (neq d i n37)
        (neq e h n46) (neq e i n47) (neq g i n57)
    exact of_cycle8 hcyc hlen
  have deg_ge (i : Fin 11) : 3 ≤ G.degree (f i) := hdeg.trans (G.minDegree_le_degree (f i))
  have fill {i : Fin 11} {s : Finset (Fin 11)}
      (honly : ∀ j, G.Adj (f i) (f j) → j ∈ s) (hc : s.card ≤ 2) : False := by
    have hd := degree_index (G := G) f hf i
    have hEq : ((Finset.univ : Finset (Fin 11)).filter (fun j => G.Adj (f i) (f j))) =
        (s.filter (fun j => G.Adj (f i) (f j))) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hj
        exact ⟨honly j hj, hj⟩
      · intro hj
        exact hj.2
    rw [hEq] at hd
    have hle : (s.filter (fun j => G.Adj (f i) (f j))).card ≤ s.card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    have hge : 3 ≤ (s.filter (fun j => G.Adj (f i) (f j))).card := by
      rw [← hd]; exact deg_ge i
    omega
  by_cases h57 : G.Adj (f 5) (f 7)
  ·
    exact c4 1 5 7 2 h15 h57 h27.symm h12.symm (by decide) (by decide)
  ·
    by_cases h67 : G.Adj (f 6) (f 7)
    ·
      exact c4 1 6 7 2 h16 h67 h27.symm h12.symm (by decide) (by decide)
    ·
      by_cases h7t : G.Adj (f 7) (f 10)
      ·
        by_cases h8t : G.Adj (f 8) (f 10)
        ·
          exact c8 0 1 2 7 10 8 3 4
            h01 h12 h27 h7t h8t.symm h38.symm h34 h04.symm
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide) (by decide)
        ·
          by_cases h9t : G.Adj (f 9) (f 10)
          ·
            exact c8 0 1 2 7 10 9 4 3
              h01 h12 h27 h7t h9t.symm h49.symm h34.symm h03.symm
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide)
          ·
            by_cases h5t : G.Adj (f 5) (f 10)
            ·
              by_cases h6t : G.Adj (f 6) (f 10)
              ·
                exact c4 1 5 10 6 h15 h5t h6t.symm h16.symm (by decide) (by decide)
              ·
                have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                exact (fill (s := {5, 7}) (fun j hj => by
                  fin_cases j
                  · exact (n0 hj).elim
                  · exact (n1 hj.symm).elim
                  · exact (n2 hj.symm).elim
                  · exact (n3 hj.symm).elim
                  · exact (n4 hj.symm).elim
                  · decide
                  · exact (n6 hj).elim
                  · decide
                  · exact (n8 hj).elim
                  · exact (n9 hj).elim
                  · exact (nself hj).elim
                  ) (by decide)).elim
            ·
              by_cases h6t : G.Adj (f 6) (f 10)
              ·
                have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                exact (fill (s := {6, 7}) (fun j hj => by
                  fin_cases j
                  · exact (n0 hj).elim
                  · exact (n1 hj.symm).elim
                  · exact (n2 hj.symm).elim
                  · exact (n3 hj.symm).elim
                  · exact (n4 hj.symm).elim
                  · exact (n5 hj).elim
                  · decide
                  · decide
                  · exact (n8 hj).elim
                  · exact (n9 hj).elim
                  · exact (nself hj).elim
                  ) (by decide)).elim
              ·
                have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                exact (fill (s := {7}) (fun j hj => by
                  fin_cases j
                  · exact (n0 hj).elim
                  · exact (n1 hj.symm).elim
                  · exact (n2 hj.symm).elim
                  · exact (n3 hj.symm).elim
                  · exact (n4 hj.symm).elim
                  · exact (n5 hj).elim
                  · exact (n6 hj).elim
                  · decide
                  · exact (n8 hj).elim
                  · exact (n9 hj).elim
                  · exact (nself hj).elim
                  ) (by decide)).elim
      ·
        by_cases h78 : G.Adj (f 7) (f 8)
        ·
          by_cases h79 : G.Adj (f 7) (f 9)
          ·
            by_cases h5t : G.Adj (f 5) (f 10)
            ·
              by_cases h6t : G.Adj (f 6) (f 10)
              ·
                exact c4 1 5 10 6 h15 h5t h6t.symm h16.symm (by decide) (by decide)
              ·
                by_cases h8t : G.Adj (f 8) (f 10)
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    exact c4 7 8 10 9 h78 h8t h9t.symm h79.symm (by decide) (by decide)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := {5, 8}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · decide
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · decide
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    exact (fill (s := {5, 9}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · decide
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · decide
                      · exact (nself hj).elim
                      ) (by decide)).elim
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := {5}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · decide
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
            ·
              by_cases h6t : G.Adj (f 6) (f 10)
              ·
                by_cases h8t : G.Adj (f 8) (f 10)
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    exact c4 7 8 10 9 h78 h8t h9t.symm h79.symm (by decide) (by decide)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := {6, 8}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · decide
                      · exact (n7 hj).elim
                      · decide
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    exact (fill (s := {6, 9}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · decide
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · decide
                      · exact (nself hj).elim
                      ) (by decide)).elim
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := {6}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · decide
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
              ·
                by_cases h8t : G.Adj (f 8) (f 10)
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    exact c4 7 8 10 9 h78 h8t h9t.symm h79.symm (by decide) (by decide)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := {8}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · decide
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
                ·
                  by_cases h9t : G.Adj (f 9) (f 10)
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    exact (fill (s := {9}) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · decide
                      · exact (nself hj).elim
                      ) (by decide)).elim
                  ·
                    have n0 := notToV 10 (by decide) (by decide) (by decide) (by decide)
                    have n1 := noSpoke 1 10 (by decide) (by decide) (by decide)
                    have n2 := noSpoke 2 10 (by decide) (by decide) (by decide)
                    have n3 := noSpoke 3 10 (by decide) (by decide) (by decide)
                    have n4 := noSpoke 4 10 (by decide) (by decide) (by decide)
                    have nself : ¬ G.Adj (f 10) (f 10) := fun h => h.ne rfl
                    have n5 : ¬ G.Adj (f 10) (f 5) := fun h => h5t h.symm
                    have n6 : ¬ G.Adj (f 10) (f 6) := fun h => h6t h.symm
                    have n7 : ¬ G.Adj (f 10) (f 7) := fun h => h7t h.symm
                    have n8 : ¬ G.Adj (f 10) (f 8) := fun h => h8t h.symm
                    have n9 : ¬ G.Adj (f 10) (f 9) := fun h => h9t h.symm
                    exact (fill (s := (∅ : Finset (Fin 11))) (fun j hj => by
                      fin_cases j
                      · exact (n0 hj).elim
                      · exact (n1 hj.symm).elim
                      · exact (n2 hj.symm).elim
                      · exact (n3 hj.symm).elim
                      · exact (n4 hj.symm).elim
                      · exact (n5 hj).elim
                      · exact (n6 hj).elim
                      · exact (n7 hj).elim
                      · exact (n8 hj).elim
                      · exact (n9 hj).elim
                      · exact (nself hj).elim
                      ) (by decide)).elim
          ·
            have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
            have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
            have n3 := noSpoke 3 7 (by decide) (by decide) (by decide)
            have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
            have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
            have n5 : ¬ G.Adj (f 7) (f 5) := fun h => h57 h.symm
            have n6 : ¬ G.Adj (f 7) (f 6) := fun h => h67 h.symm
            have n9 : ¬ G.Adj (f 7) (f 9) := h79
            have n10 : ¬ G.Adj (f 7) (f 10) := h7t
            exact (fill (s := {2, 8}) (fun j hj => by
              fin_cases j
              · exact (n0 hj).elim
              · exact (n1 hj.symm).elim
              · decide
              · exact (n3 hj.symm).elim
              · exact (n4 hj.symm).elim
              · exact (n5 hj).elim
              · exact (n6 hj).elim
              · exact (nself hj).elim
              · decide
              · exact (n9 hj).elim
              · exact (n10 hj).elim
              ) (by decide)).elim
        ·
          by_cases h79 : G.Adj (f 7) (f 9)
          ·
            have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
            have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
            have n3 := noSpoke 3 7 (by decide) (by decide) (by decide)
            have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
            have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
            have n5 : ¬ G.Adj (f 7) (f 5) := fun h => h57 h.symm
            have n6 : ¬ G.Adj (f 7) (f 6) := fun h => h67 h.symm
            have n8 : ¬ G.Adj (f 7) (f 8) := h78
            have n10 : ¬ G.Adj (f 7) (f 10) := h7t
            exact (fill (s := {2, 9}) (fun j hj => by
              fin_cases j
              · exact (n0 hj).elim
              · exact (n1 hj.symm).elim
              · decide
              · exact (n3 hj.symm).elim
              · exact (n4 hj.symm).elim
              · exact (n5 hj).elim
              · exact (n6 hj).elim
              · exact (nself hj).elim
              · exact (n8 hj).elim
              · decide
              · exact (n10 hj).elim
              ) (by decide)).elim
          ·
            have n0 := notToV 7 (by decide) (by decide) (by decide) (by decide)
            have n1 := noSpoke 1 7 (by decide) (by decide) (by decide)
            have n3 := noSpoke 3 7 (by decide) (by decide) (by decide)
            have n4 := noSpoke 4 7 (by decide) (by decide) (by decide)
            have nself : ¬ G.Adj (f 7) (f 7) := fun h => h.ne rfl
            have n5 : ¬ G.Adj (f 7) (f 5) := fun h => h57 h.symm
            have n6 : ¬ G.Adj (f 7) (f 6) := fun h => h67 h.symm
            have n8 : ¬ G.Adj (f 7) (f 8) := h78
            have n9 : ¬ G.Adj (f 7) (f 9) := h79
            have n10 : ¬ G.Adj (f 7) (f 10) := h7t
            exact (fill (s := {2}) (fun j hj => by
              fin_cases j
              · exact (n0 hj).elim
              · exact (n1 hj.symm).elim
              · decide
              · exact (n3 hj.symm).elim
              · exact (n4 hj.symm).elim
              · exact (n5 hj).elim
              · exact (n6 hj).elim
              · exact (nself hj).elim
              · exact (n8 hj).elim
              · exact (n9 hj).elim
              · exact (n10 hj).elim
              ) (by decide)).elim


set_option maxHeartbeats 800000 in
lemma image_fin11 (f : Fin 11 → V) :
    (Finset.univ : Finset (Fin 11)).image f =
      {f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} := by
  ext x
  constructor
  · intro hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    fin_cases i <;> simp
  · intro hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨6, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨7, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨8, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨9, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_image.mpr ⟨10, Finset.mem_univ _, rfl⟩

set_option maxHeartbeats 800000 in
lemma bijective_of_eleven (f : Fin 11 → V) (hcard : Fintype.card V = 11)
    (himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11) :
    Function.Bijective f := by
  have hiu : ((Finset.univ : Finset (Fin 11)).image f).card = 11 := by
    rw [image_fin11]; exact himg
  have hinj : Function.Injective f := by
    have hiff := Finset.card_image_iff (s := (Finset.univ : Finset (Fin 11))) (f := f)
    have hc : ((Finset.univ : Finset (Fin 11)).image f).card =
        (Finset.univ : Finset (Fin 11)).card := by
      rw [hiu, Finset.card_univ]
      simp
    have hon := hiff.mp hc
    intro i j hij
    exact hon (Finset.mem_univ i) (Finset.mem_univ j) hij
  refine ⟨hinj, ?_⟩
  intro y
  have hy : y ∈ (Finset.univ : Finset (Fin 11)).image f := by
    have hsub : (Finset.univ : Finset (Fin 11)).image f ⊆ Finset.univ := Finset.subset_univ _
    have heq : (Finset.univ : Finset (Fin 11)).image f = Finset.univ := by
      apply Finset.eq_of_subset_of_card_le hsub
      rw [hiu, Finset.card_univ, hcard]
    simpa [heq] using Finset.mem_univ y
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨i, rfl⟩


/-! An oriented degree-4 neighborhood on eleven vertices whose missed cut has
five edges: one double and three singletons. -/

set_option maxHeartbeats 800000 in
lemma cycle_sum5_oriented
    (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : G.degree v = 4)
    (n1 n2 n3 n4 : V)
    (h12 : G.Adj n1 n2) (h34 : G.Adj n3 n4)
    (hset : ({n1, n2, n3, n4} : Finset V) = G.neighborFinset v)
    (hne12 : n1 ≠ n2) (hne13 : n1 ≠ n3) (hne14 : n1 ≠ n4)
    (hne23 : n2 ≠ n3) (hne24 : n2 ≠ n4) (hne34 : n3 ≠ n4)
    (hhit : ∀ x ∈ (Finset.univ.erase v) \ G.neighborFinset v,
      (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1)
    (hc1 : (G.neighborFinset n1 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 2)
    (hc2 : (G.neighborFinset n2 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc3 : (G.neighborFinset n3 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc4 : (G.neighborFinset n4 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hN : N.card = 4 := by rw [card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 11 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  have hset' : ({n1, n2, n3, n4} : Finset V) = N := hset
  have hn1N : n1 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_self _ _
  have hn2N : n2 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn3N : n3 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hn4N : n4 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdisj2 {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
      Disjoint (G.neighborFinset x ∩ missed) (G.neighborFinset y ∩ missed) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply False.elim
    have htM : t ∈ missed := (Finset.mem_inter.mp ht1).2
    have hle : (G.neighborFinset t ∩ N).card ≤ 1 := by
      simpa [N] using hhit t htM
    have hge2 : 2 ≤ (G.neighborFinset t ∩ N).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset t ∩ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy
        · rw [hzx]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr
            ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1).1).symm, hx⟩
        · rw [hzy]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr
            ((G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht2).1).symm, hy⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
          Finset.card_singleton]
      exact (Finset.card_le_card hsub).trans' (le_of_eq hc2.symm)
    omega
  let P1 := G.neighborFinset n1 ∩ missed
  let P2 := G.neighborFinset n2 ∩ missed
  let P3 := G.neighborFinset n3 ∩ missed
  let P4 := G.neighborFinset n4 ∩ missed
  have hP1c : P1.card = 2 := hc1
  have hP2c : P2.card = 1 := hc2
  have hP3c : P3.card = 1 := hc3
  have hP4c : P4.card = 1 := hc4
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < P1.card)
  have her5 : 0 < (P1.erase x5).card := by
    rw [Finset.card_erase_of_mem hx5, hP1c]
    omega
  obtain ⟨x6, hx6⟩ := Finset.card_pos.mp her5
  have hx65 : x6 ≠ x5 := (Finset.mem_erase.mp hx6).1
  have hP1eq : P1 = {x5, x6} := by
    have hsub : ({x5, x6} : Finset V) ⊆ P1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx5
      · exact Finset.mem_of_mem_erase hx6
    have hc2 : ({x5, x6} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx65.symm),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hP1c, hc2]))).symm
  obtain ⟨x7, hP2eq⟩ := Finset.card_eq_one.mp hP2c
  obtain ⟨x8, hP3eq⟩ := Finset.card_eq_one.mp hP3c
  obtain ⟨x9, hP4eq⟩ := Finset.card_eq_one.mp hP4c
  have hx7 : x7 ∈ P2 := by rw [hP2eq]; exact Finset.mem_singleton_self x7
  have hx8 : x8 ∈ P3 := by rw [hP3eq]; exact Finset.mem_singleton_self x8
  have hx9 : x9 ∈ P4 := by rw [hP4eq]; exact Finset.mem_singleton_self x9
  let U := P1 ∪ P2 ∪ P3 ∪ P4
  have hUsub : U ⊆ missed := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
  have hUcard : U.card = 5 := by
    have h1 := Finset.card_union_of_disjoint (hdisj2 hn1N hn2N hne12)
    have h2 := Finset.card_union_of_disjoint
      ((Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn3N hne13, hdisj2 hn2N hn3N hne23⟩)
    have h3 := Finset.card_union_of_disjoint ((Finset.disjoint_union_left).mpr
      ⟨(Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn4N hne14, hdisj2 hn2N hn4N hne24⟩,
        hdisj2 hn3N hn4N hne34⟩)
    simp only [U, P1, P2, P3, P4]
    rw [h3, h2, h1, hP1c, hP2c, hP3c, hP4c]
  have hrestc : (missed \ U).card = 1 := by
    rw [Finset.card_sdiff_of_subset hUsub, hM, hUcard]
  obtain ⟨x10, hx10⟩ := Finset.card_eq_one.mp hrestc
  have hx10U : x10 ∉ U := by
    have hx10mem : x10 ∈ missed \ U := by rw [hx10]; exact Finset.mem_singleton_self x10
    exact (Finset.mem_sdiff.mp hx10mem).2
  have hx10M : x10 ∈ missed := by
    have hx10mem : x10 ∈ missed \ U := by rw [hx10]; exact Finset.mem_singleton_self x10
    exact (Finset.mem_sdiff.mp hx10mem).1
  have ne_disj {x y : V} {A B : Finset V}
      (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) : x ≠ y := by
    intro hxy
    exact (Finset.disjoint_left.mp hd) hx (hxy ▸ hy)
  have hD12 := hdisj2 hn1N hn2N hne12
  have hD13 := hdisj2 hn1N hn3N hne13
  have hD14 := hdisj2 hn1N hn4N hne14
  have hD23 := hdisj2 hn2N hn3N hne23
  have hD24 := hdisj2 hn2N hn4N hne24
  have hD34 := hdisj2 hn3N hn4N hne34
  have hx6m : x6 ∈ P1 := Finset.mem_of_mem_erase hx6
  have hx57 : x5 ≠ x7 := ne_disj hx5 hx7 hD12
  have hx58 : x5 ≠ x8 := ne_disj hx5 hx8 hD13
  have hx59 : x5 ≠ x9 := ne_disj hx5 hx9 hD14
  have hx67 : x6 ≠ x7 := ne_disj hx6m hx7 hD12
  have hx68 : x6 ≠ x8 := ne_disj hx6m hx8 hD13
  have hx69 : x6 ≠ x9 := ne_disj hx6m hx9 hD14
  have hx78 : x7 ≠ x8 := ne_disj hx7 hx8 hD23
  have hx79 : x7 ≠ x9 := ne_disj hx7 hx9 hD24
  have hx89 : x8 ≠ x9 := ne_disj hx8 hx9 hD34
  have hx5U : x5 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl hx5)))))
  have hx6U : x6 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl hx6m)))))
  have hx7U : x7 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inr hx7)))))
  have hx8U : x8 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx8)))
  have hx9U : x9 ∈ U := Finset.mem_union.mpr (Or.inr hx9)
  have hx5t : x5 ≠ x10 := fun h => hx10U (h ▸ hx5U)
  have hx6t : x6 ≠ x10 := fun h => hx10U (h ▸ hx6U)
  have hx7t : x7 ≠ x10 := fun h => hx10U (h ▸ hx7U)
  have hx8t : x8 ≠ x10 := fun h => hx10U (h ▸ hx8U)
  have hx9t : x9 ≠ x10 := fun h => hx10U (h ▸ hx9U)
  have hx5_not : x5 ∉ ({x6, x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hx65.symm h
    · exact hx57 h
    · exact hx58 h
    · exact hx59 h
    · exact hx5t h
  have hx6_not : x6 ∉ ({x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hx67 h
    · exact hx68 h
    · exact hx69 h
    · exact hx6t h
  have hx7_not : x7 ∉ ({x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hx78 h
    · exact hx79 h
    · exact hx7t h
  have hx8_not : x8 ∉ ({x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hx89 h
    · exact hx8t h
  have hx9_not : x9 ∉ ({x10} : Finset V) := Finset.notMem_singleton.mpr hx9t
  have hcard6 : ({x5, x6, x7, x8, x9, x10} : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx5_not, Finset.card_insert_of_notMem hx6_not,
      Finset.card_insert_of_notMem hx7_not, Finset.card_insert_of_notMem hx8_not,
      Finset.card_insert_of_notMem hx9_not, Finset.card_singleton]
  have hsub6 : ({x5, x6, x7, x8, x9, x10} : Finset V) ⊆ missed := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_inter.mp hx5).2
    · exact (Finset.mem_inter.mp hx6m).2
    · exact (Finset.mem_inter.mp hx7).2
    · exact (Finset.mem_inter.mp hx8).2
    · exact (Finset.mem_inter.mp hx9).2
    · exact hx10M
  have hsix : ({x5, x6, x7, x8, x9, x10} : Finset V) = missed :=
    Finset.eq_of_subset_of_card_le hsub6 (by rw [hM, hcard6])
  have hNset : N = {n1, n2, n3, n4} := hset'.symm
  let f : Fin 11 → V := ![v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10]
  have hf0 : f 0 = v := by simp [f]
  have hf1 : f 1 = n1 := by simp [f]
  have hf2 : f 2 = n2 := by simp [f]
  have hf3 : f 3 = n3 := by simp [f]
  have hf4 : f 4 = n4 := by simp [f]
  have hf5 : f 5 = x5 := by simp [f]
  have hf6 : f 6 = x6 := by simp [f]
  have hf7 : f 7 = x7 := by simp [f]
  have hf8 : f 8 = x8 := by simp [f]
  have hf9 : f 9 = x9 := by simp [f]
  have hf10 : f 10 = x10 := by simp [f]
  have himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11 := by
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    have hpart : insert v (N ∪ missed) = Finset.univ := by
      ext z
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        by_cases hzv : z = v
        · exact Finset.mem_insert.mpr (Or.inl hzv)
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzN)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzN⟩))))
    have hbig : ({v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10} : Finset V) =
        insert v (N ∪ missed) := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · rcases Finset.mem_union.mp hz with hz | hz
          · have hz' : z ∈ ({n1, n2, n3, n4} : Finset V) := by rw [← hNset]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl <;> simp
          · have hz' : z ∈ ({x5, x6, x7, x8, x9, x10} : Finset V) := by
              rw [hsix]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hbig, hpart, Finset.card_univ, hcard]
  have hfbi := bijective_of_eleven f hcard himg
  have hNf : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
    rw [hf0, hf1, hf2, hf3, hf4, ← hNset]
  have h15 : G.Adj (f 1) (f 5) := by
    rw [hf1, hf5]
    exact (G.mem_neighborFinset n1 x5).mp (Finset.mem_inter.mp hx5).1
  have h16 : G.Adj (f 1) (f 6) := by
    rw [hf1, hf6]
    exact (G.mem_neighborFinset n1 x6).mp (Finset.mem_inter.mp hx6m).1
  have h27 : G.Adj (f 2) (f 7) := by
    rw [hf2, hf7]
    exact (G.mem_neighborFinset n2 x7).mp (Finset.mem_inter.mp hx7).1
  have h38 : G.Adj (f 3) (f 8) := by
    rw [hf3, hf8]
    exact (G.mem_neighborFinset n3 x8).mp (Finset.mem_inter.mp hx8).1
  have h49 : G.Adj (f 4) (f 9) := by
    rw [hf4, hf9]
    exact (G.mem_neighborFinset n4 x9).mp (Finset.mem_inter.mp hx9).1
  have h12f : G.Adj (f 1) (f 2) := by rw [hf1, hf2]; exact h12
  have h34f : G.Adj (f 3) (f 4) := by rw [hf3, hf4]; exact h34
  have honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
            (i = 3 ∧ j = 8) ∨ (i = 4 ∧ j = 9) := by
    intro i hi j hj hadj
    have hjM : f j ∈ missed := by
      rw [← hsix]
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · simp [hf5]
      · simp [hf6]
      · simp [hf7]
      · simp [hf8]
      · simp [hf9]
      · simp [hf10]
    fin_cases i
    · exact absurd hi (by decide)
    · have hmem : f j ∈ P1 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf1] at hadj
        exact (G.mem_neighborFinset n1 (f j)).mpr hadj
      simp only [P1, hP1eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inl ⟨rfl, hfbi.1 (by rw [h, hf5])⟩
      · exact Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf6])⟩)
    · have hmem : f j ∈ P2 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf2] at hadj
        exact (G.mem_neighborFinset n2 (f j)).mpr hadj
      simp only [P2, hP2eq] at hmem
      have : f j = f 7 := by
        rw [hf7]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩))
    · have hmem : f j ∈ P3 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf3] at hadj
        exact (G.mem_neighborFinset n3 (f j)).mpr hadj
      simp only [P3, hP3eq] at hmem
      have : f j = f 8 := by
        rw [hf8]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩)))
    · have hmem : f j ∈ P4 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf4] at hadj
        exact (G.mem_neighborFinset n4 (f j)).mpr hadj
      simp only [P4, hP4eq] at hmem
      have : f j = f 9 := by
        rw [hf9]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hfbi.1 this⟩)))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  exact cycle_odd_cut f hfbi hdeg hNf h12f h34f h15 h16 h27 h38 h49 honly


/-! Six missed edges, both ends of one matched edge doubled. -/


set_option maxHeartbeats 800000 in
lemma cycle_sum6_same_oriented
    (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : G.degree v = 4)
    (n1 n2 n3 n4 : V)
    (h12 : G.Adj n1 n2) (h34 : G.Adj n3 n4)
    (hset : ({n1, n2, n3, n4} : Finset V) = G.neighborFinset v)
    (hne12 : n1 ≠ n2) (hne13 : n1 ≠ n3) (hne14 : n1 ≠ n4)
    (hne23 : n2 ≠ n3) (hne24 : n2 ≠ n4) (hne34 : n3 ≠ n4)
    (hhit : ∀ x ∈ (Finset.univ.erase v) \ G.neighborFinset v,
      (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1)
    (hc1 : (G.neighborFinset n1 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 2)
    (hc2 : (G.neighborFinset n2 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 2)
    (hc3 : (G.neighborFinset n3 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc4 : (G.neighborFinset n4 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hN : N.card = 4 := by rw [card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 11 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  have hset' : ({n1, n2, n3, n4} : Finset V) = N := hset
  have hn1N : n1 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_self _ _
  have hn2N : n2 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn3N : n3 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hn4N : n4 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdisj2 {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
      Disjoint (G.neighborFinset x ∩ missed) (G.neighborFinset y ∩ missed) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply False.elim
    have htM : t ∈ missed := (Finset.mem_inter.mp ht1).2
    have hle : (G.neighborFinset t ∩ N).card ≤ 1 := by
      simpa [N] using hhit t htM
    have hge2 : 2 ≤ (G.neighborFinset t ∩ N).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset t ∩ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy
        · rw [hzx]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr
            ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1).1).symm, hx⟩
        · rw [hzy]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr
            ((G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht2).1).symm, hy⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
          Finset.card_singleton]
      exact (Finset.card_le_card hsub).trans' (le_of_eq hc2.symm)
    omega

  let P1 := G.neighborFinset n1 ∩ missed
  let P2 := G.neighborFinset n2 ∩ missed
  let P3 := G.neighborFinset n3 ∩ missed
  let P4 := G.neighborFinset n4 ∩ missed
  have hP1c : P1.card = 2 := hc1
  have hP2c : P2.card = 2 := hc2
  have hP3c : P3.card = 1 := hc3
  have hP4c : P4.card = 1 := hc4
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < P1.card)
  have her5 : 0 < (P1.erase x5).card := by
    rw [Finset.card_erase_of_mem hx5, hP1c]
    omega
  obtain ⟨x6, hx6⟩ := Finset.card_pos.mp her5
  have hx65 : x6 ≠ x5 := (Finset.mem_erase.mp hx6).1
  have hP1eq : P1 = {x5, x6} := by
    have hsub : ({x5, x6} : Finset V) ⊆ P1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx5
      · exact Finset.mem_of_mem_erase hx6
    have hc2 : ({x5, x6} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx65.symm),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hP1c, hc2]))).symm
  obtain ⟨x7, hx7⟩ := Finset.card_pos.mp (by omega : 0 < P2.card)
  have her7 : 0 < (P2.erase x7).card := by
    rw [Finset.card_erase_of_mem hx7, hP2c]
    omega
  obtain ⟨x8, hx8⟩ := Finset.card_pos.mp her7
  have hx87 : x8 ≠ x7 := (Finset.mem_erase.mp hx8).1
  have hP2eq : P2 = {x7, x8} := by
    have hsub : ({x7, x8} : Finset V) ⊆ P2 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx7
      · exact Finset.mem_of_mem_erase hx8
    have hc2 : ({x7, x8} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx87.symm),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hP2c, hc2]))).symm
  obtain ⟨x9, hP3eq⟩ := Finset.card_eq_one.mp hP3c
  obtain ⟨x10, hP4eq⟩ := Finset.card_eq_one.mp hP4c
  have hx9 : x9 ∈ P3 := by rw [hP3eq]; exact Finset.mem_singleton_self x9
  have hx10 : x10 ∈ P4 := by rw [hP4eq]; exact Finset.mem_singleton_self x10
  have hx6m : x6 ∈ P1 := Finset.mem_of_mem_erase hx6
  have hx8m : x8 ∈ P2 := Finset.mem_of_mem_erase hx8
  let U := P1 ∪ P2 ∪ P3 ∪ P4
  have hUsub : U ⊆ missed := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
  have hUcard : U.card = 6 := by
    have h1 := Finset.card_union_of_disjoint (hdisj2 hn1N hn2N hne12)
    have h2 := Finset.card_union_of_disjoint
      ((Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn3N hne13, hdisj2 hn2N hn3N hne23⟩)
    have h3 := Finset.card_union_of_disjoint ((Finset.disjoint_union_left).mpr
      ⟨(Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn4N hne14, hdisj2 hn2N hn4N hne24⟩,
        hdisj2 hn3N hn4N hne34⟩)
    simp only [U, P1, P2, P3, P4]
    rw [h3, h2, h1, hP1c, hP2c, hP3c, hP4c]
  have ne_disj {x y : V} {A B : Finset V}
      (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) : x ≠ y := by
    intro hxy
    exact (Finset.disjoint_left.mp hd) hx (hxy ▸ hy)
  have hD12 := hdisj2 hn1N hn2N hne12
  have hD13 := hdisj2 hn1N hn3N hne13
  have hD14 := hdisj2 hn1N hn4N hne14
  have hD23 := hdisj2 hn2N hn3N hne23
  have hD24 := hdisj2 hn2N hn4N hne24
  have hD34 := hdisj2 hn3N hn4N hne34
  have hx57 : x5 ≠ x7 := ne_disj hx5 hx7 hD12
  have hx58 : x5 ≠ x8 := ne_disj hx5 hx8m hD12
  have hx59 : x5 ≠ x9 := ne_disj hx5 hx9 hD13
  have hx5t : x5 ≠ x10 := ne_disj hx5 hx10 hD14
  have hx67 : x6 ≠ x7 := ne_disj hx6m hx7 hD12
  have hx68 : x6 ≠ x8 := ne_disj hx6m hx8m hD12
  have hx69 : x6 ≠ x9 := ne_disj hx6m hx9 hD13
  have hx6t : x6 ≠ x10 := ne_disj hx6m hx10 hD14
  have hx79 : x7 ≠ x9 := ne_disj hx7 hx9 hD23
  have hx7t : x7 ≠ x10 := ne_disj hx7 hx10 hD24
  have hx89 : x8 ≠ x9 := ne_disj hx8m hx9 hD23
  have hx8t : x8 ≠ x10 := ne_disj hx8m hx10 hD24
  have hx9t : x9 ≠ x10 := ne_disj hx9 hx10 hD34
  have hx5_not : x5 ∉ ({x6, x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hx65.symm h
    · exact hx57 h
    · exact hx58 h
    · exact hx59 h
    · exact hx5t h
  have hx6_not : x6 ∉ ({x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hx67 h
    · exact hx68 h
    · exact hx69 h
    · exact hx6t h
  have hx7_not : x7 ∉ ({x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hx87.symm h
    · exact hx79 h
    · exact hx7t h
  have hx8_not : x8 ∉ ({x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hx89 h
    · exact hx8t h
  have hx9_not : x9 ∉ ({x10} : Finset V) := Finset.notMem_singleton.mpr hx9t
  have hcard6 : ({x5, x6, x7, x8, x9, x10} : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx5_not, Finset.card_insert_of_notMem hx6_not,
      Finset.card_insert_of_notMem hx7_not, Finset.card_insert_of_notMem hx8_not,
      Finset.card_insert_of_notMem hx9_not, Finset.card_singleton]
  have hsub6 : ({x5, x6, x7, x8, x9, x10} : Finset V) ⊆ missed := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_inter.mp hx5).2
    · exact (Finset.mem_inter.mp hx6m).2
    · exact (Finset.mem_inter.mp hx7).2
    · exact (Finset.mem_inter.mp hx8m).2
    · exact (Finset.mem_inter.mp hx9).2
    · exact (Finset.mem_inter.mp hx10).2
  have hsix : ({x5, x6, x7, x8, x9, x10} : Finset V) = missed :=
    Finset.eq_of_subset_of_card_le hsub6 (by rw [hM, hcard6])
  have hNset : N = {n1, n2, n3, n4} := hset'.symm
  let f : Fin 11 → V := ![v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10]
  have hf0 : f 0 = v := by simp [f]
  have hf1 : f 1 = n1 := by simp [f]
  have hf2 : f 2 = n2 := by simp [f]
  have hf3 : f 3 = n3 := by simp [f]
  have hf4 : f 4 = n4 := by simp [f]
  have hf5 : f 5 = x5 := by simp [f]
  have hf6 : f 6 = x6 := by simp [f]
  have hf7 : f 7 = x7 := by simp [f]
  have hf8 : f 8 = x8 := by simp [f]
  have hf9 : f 9 = x9 := by simp [f]
  have hf10 : f 10 = x10 := by simp [f]
  have himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11 := by
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    have hpart : insert v (N ∪ missed) = Finset.univ := by
      ext z
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        by_cases hzv : z = v
        · exact Finset.mem_insert.mpr (Or.inl hzv)
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzN)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzN⟩))))
    have hbig : ({v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10} : Finset V) =
        insert v (N ∪ missed) := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · rcases Finset.mem_union.mp hz with hz | hz
          · have hz' : z ∈ ({n1, n2, n3, n4} : Finset V) := by rw [← hNset]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl <;> simp
          · have hz' : z ∈ ({x5, x6, x7, x8, x9, x10} : Finset V) := by
              rw [hsix]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hbig, hpart, Finset.card_univ, hcard]
  have hfbi := bijective_of_eleven f hcard himg
  have hNf : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
    rw [hf0, hf1, hf2, hf3, hf4, ← hNset]

  have h15 : G.Adj (f 1) (f 5) := by
    rw [hf1, hf5]
    exact (G.mem_neighborFinset n1 x5).mp (Finset.mem_inter.mp hx5).1
  have h16 : G.Adj (f 1) (f 6) := by
    rw [hf1, hf6]
    exact (G.mem_neighborFinset n1 x6).mp (Finset.mem_inter.mp hx6m).1
  have h27 : G.Adj (f 2) (f 7) := by
    rw [hf2, hf7]
    exact (G.mem_neighborFinset n2 x7).mp (Finset.mem_inter.mp hx7).1
  have h28 : G.Adj (f 2) (f 8) := by
    rw [hf2, hf8]
    exact (G.mem_neighborFinset n2 x8).mp (Finset.mem_inter.mp hx8m).1
  have h39 : G.Adj (f 3) (f 9) := by
    rw [hf3, hf9]
    exact (G.mem_neighborFinset n3 x9).mp (Finset.mem_inter.mp hx9).1
  have h4t : G.Adj (f 4) (f 10) := by
    rw [hf4, hf10]
    exact (G.mem_neighborFinset n4 x10).mp (Finset.mem_inter.mp hx10).1
  have h12f : G.Adj (f 1) (f 2) := by rw [hf1, hf2]; exact h12
  have h34f : G.Adj (f 3) (f 4) := by rw [hf3, hf4]; exact h34
  have honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨ (i = 2 ∧ j = 8) ∨
            (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10) := by
    intro i hi j hj hadj
    have hjM : f j ∈ missed := by
      rw [← hsix]
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · simp [hf5]
      · simp [hf6]
      · simp [hf7]
      · simp [hf8]
      · simp [hf9]
      · simp [hf10]
    fin_cases i
    · exact absurd hi (by decide)
    · have hmem : f j ∈ P1 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf1] at hadj
        exact (G.mem_neighborFinset n1 (f j)).mpr hadj
      simp only [P1, hP1eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inl ⟨rfl, hfbi.1 (by rw [h, hf5])⟩
      · exact Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf6])⟩)
    · have hmem : f j ∈ P2 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf2] at hadj
        exact (G.mem_neighborFinset n2 (f j)).mpr hadj
      simp only [P2, hP2eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf7])⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf8])⟩)))
    · have hmem : f j ∈ P3 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf3] at hadj
        exact (G.mem_neighborFinset n3 (f j)).mpr hadj
      simp only [P3, hP3eq] at hmem
      have : f j = f 9 := by
        rw [hf9]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩))))
    · have hmem : f j ∈ P4 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf4] at hadj
        exact (G.mem_neighborFinset n4 (f j)).mpr hadj
      simp only [P4, hP4eq] at hmem
      have : f j = f 10 := by
        rw [hf10]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hfbi.1 this⟩))))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  exact cycle_same_edge_doubles f hfbi hdeg hNf h12f h34f h15 h16 h27 h28 h39 h4t honly

/-! Six missed edges, the two doubles on different matched edges. -/


set_option maxHeartbeats 800000 in
lemma cycle_sum6_split_oriented
    (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : G.degree v = 4)
    (n1 n2 n3 n4 : V)
    (h12 : G.Adj n1 n2) (h34 : G.Adj n3 n4)
    (hset : ({n1, n2, n3, n4} : Finset V) = G.neighborFinset v)
    (hne12 : n1 ≠ n2) (hne13 : n1 ≠ n3) (hne14 : n1 ≠ n4)
    (hne23 : n2 ≠ n3) (hne24 : n2 ≠ n4) (hne34 : n3 ≠ n4)
    (hhit : ∀ x ∈ (Finset.univ.erase v) \ G.neighborFinset v,
      (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1)
    (hc1 : (G.neighborFinset n1 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 2)
    (hc2 : (G.neighborFinset n2 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc3 : (G.neighborFinset n3 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 2)
    (hc4 : (G.neighborFinset n4 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hN : N.card = 4 := by rw [card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 11 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  have hset' : ({n1, n2, n3, n4} : Finset V) = N := hset
  have hn1N : n1 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_self _ _
  have hn2N : n2 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn3N : n3 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hn4N : n4 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdisj2 {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
      Disjoint (G.neighborFinset x ∩ missed) (G.neighborFinset y ∩ missed) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply False.elim
    have htM : t ∈ missed := (Finset.mem_inter.mp ht1).2
    have hle : (G.neighborFinset t ∩ N).card ≤ 1 := by
      simpa [N] using hhit t htM
    have hge2 : 2 ≤ (G.neighborFinset t ∩ N).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset t ∩ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy
        · rw [hzx]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr
            ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1).1).symm, hx⟩
        · rw [hzy]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr
            ((G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht2).1).symm, hy⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
          Finset.card_singleton]
      exact (Finset.card_le_card hsub).trans' (le_of_eq hc2.symm)
    omega

  let P1 := G.neighborFinset n1 ∩ missed
  let P2 := G.neighborFinset n2 ∩ missed
  let P3 := G.neighborFinset n3 ∩ missed
  let P4 := G.neighborFinset n4 ∩ missed
  have hP1c : P1.card = 2 := hc1
  have hP2c : P2.card = 1 := hc2
  have hP3c : P3.card = 2 := hc3
  have hP4c : P4.card = 1 := hc4
  obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < P1.card)
  have her5 : 0 < (P1.erase x5).card := by
    rw [Finset.card_erase_of_mem hx5, hP1c]
    omega
  obtain ⟨x6, hx6⟩ := Finset.card_pos.mp her5
  have hx65 : x6 ≠ x5 := (Finset.mem_erase.mp hx6).1
  have hP1eq : P1 = {x5, x6} := by
    have hsub : ({x5, x6} : Finset V) ⊆ P1 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx5
      · exact Finset.mem_of_mem_erase hx6
    have hc2 : ({x5, x6} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx65.symm),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hP1c, hc2]))).symm
  obtain ⟨x7, hP2eq⟩ := Finset.card_eq_one.mp hP2c
  have hx7 : x7 ∈ P2 := by rw [hP2eq]; exact Finset.mem_singleton_self x7
  obtain ⟨x8, hx8⟩ := Finset.card_pos.mp (by omega : 0 < P3.card)
  have her8 : 0 < (P3.erase x8).card := by
    rw [Finset.card_erase_of_mem hx8, hP3c]
    omega
  obtain ⟨x9, hx9⟩ := Finset.card_pos.mp her8
  have hx98 : x9 ≠ x8 := (Finset.mem_erase.mp hx9).1
  have hP3eq : P3 = {x8, x9} := by
    have hsub : ({x8, x9} : Finset V) ⊆ P3 := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hx8
      · exact Finset.mem_of_mem_erase hx9
    have hc2 : ({x8, x9} : Finset V).card = 2 := by
      rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx98.symm),
        Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hP3c, hc2]))).symm
  obtain ⟨x10, hP4eq⟩ := Finset.card_eq_one.mp hP4c
  have hx10 : x10 ∈ P4 := by rw [hP4eq]; exact Finset.mem_singleton_self x10
  have hx6m : x6 ∈ P1 := Finset.mem_of_mem_erase hx6
  have hx9m : x9 ∈ P3 := Finset.mem_of_mem_erase hx9
  let U := P1 ∪ P2 ∪ P3 ∪ P4
  have hUsub : U ⊆ missed := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
  have hUcard : U.card = 6 := by
    have h1 := Finset.card_union_of_disjoint (hdisj2 hn1N hn2N hne12)
    have h2 := Finset.card_union_of_disjoint
      ((Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn3N hne13, hdisj2 hn2N hn3N hne23⟩)
    have h3 := Finset.card_union_of_disjoint ((Finset.disjoint_union_left).mpr
      ⟨(Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn4N hne14, hdisj2 hn2N hn4N hne24⟩,
        hdisj2 hn3N hn4N hne34⟩)
    simp only [U, P1, P2, P3, P4]
    rw [h3, h2, h1, hP1c, hP2c, hP3c, hP4c]
  have ne_disj {x y : V} {A B : Finset V}
      (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) : x ≠ y := by
    intro hxy
    exact (Finset.disjoint_left.mp hd) hx (hxy ▸ hy)
  have hD12 := hdisj2 hn1N hn2N hne12
  have hD13 := hdisj2 hn1N hn3N hne13
  have hD14 := hdisj2 hn1N hn4N hne14
  have hD23 := hdisj2 hn2N hn3N hne23
  have hD24 := hdisj2 hn2N hn4N hne24
  have hD34 := hdisj2 hn3N hn4N hne34
  have hx57 : x5 ≠ x7 := ne_disj hx5 hx7 hD12
  have hx58 : x5 ≠ x8 := ne_disj hx5 hx8 hD13
  have hx59 : x5 ≠ x9 := ne_disj hx5 hx9m hD13
  have hx5t : x5 ≠ x10 := ne_disj hx5 hx10 hD14
  have hx67 : x6 ≠ x7 := ne_disj hx6m hx7 hD12
  have hx68 : x6 ≠ x8 := ne_disj hx6m hx8 hD13
  have hx69 : x6 ≠ x9 := ne_disj hx6m hx9m hD13
  have hx6t : x6 ≠ x10 := ne_disj hx6m hx10 hD14
  have hx78 : x7 ≠ x8 := ne_disj hx7 hx8 hD23
  have hx79 : x7 ≠ x9 := ne_disj hx7 hx9m hD23
  have hx7t : x7 ≠ x10 := ne_disj hx7 hx10 hD24
  have hx8t : x8 ≠ x10 := ne_disj hx8 hx10 hD34
  have hx9t : x9 ≠ x10 := ne_disj hx9m hx10 hD34
  have hx5_not : x5 ∉ ({x6, x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hx65.symm h
    · exact hx57 h
    · exact hx58 h
    · exact hx59 h
    · exact hx5t h
  have hx6_not : x6 ∉ ({x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hx67 h
    · exact hx68 h
    · exact hx69 h
    · exact hx6t h
  have hx7_not : x7 ∉ ({x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hx78 h
    · exact hx79 h
    · exact hx7t h
  have hx8_not : x8 ∉ ({x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hx98.symm h
    · exact hx8t h
  have hx9_not : x9 ∉ ({x10} : Finset V) := Finset.notMem_singleton.mpr hx9t
  have hcard6 : ({x5, x6, x7, x8, x9, x10} : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx5_not, Finset.card_insert_of_notMem hx6_not,
      Finset.card_insert_of_notMem hx7_not, Finset.card_insert_of_notMem hx8_not,
      Finset.card_insert_of_notMem hx9_not, Finset.card_singleton]
  have hsub6 : ({x5, x6, x7, x8, x9, x10} : Finset V) ⊆ missed := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_inter.mp hx5).2
    · exact (Finset.mem_inter.mp hx6m).2
    · exact (Finset.mem_inter.mp hx7).2
    · exact (Finset.mem_inter.mp hx8).2
    · exact (Finset.mem_inter.mp hx9m).2
    · exact (Finset.mem_inter.mp hx10).2
  have hsix : ({x5, x6, x7, x8, x9, x10} : Finset V) = missed :=
    Finset.eq_of_subset_of_card_le hsub6 (by rw [hM, hcard6])
  have hNset : N = {n1, n2, n3, n4} := hset'.symm
  let f : Fin 11 → V := ![v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10]
  have hf0 : f 0 = v := by simp [f]
  have hf1 : f 1 = n1 := by simp [f]
  have hf2 : f 2 = n2 := by simp [f]
  have hf3 : f 3 = n3 := by simp [f]
  have hf4 : f 4 = n4 := by simp [f]
  have hf5 : f 5 = x5 := by simp [f]
  have hf6 : f 6 = x6 := by simp [f]
  have hf7 : f 7 = x7 := by simp [f]
  have hf8 : f 8 = x8 := by simp [f]
  have hf9 : f 9 = x9 := by simp [f]
  have hf10 : f 10 = x10 := by simp [f]
  have himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11 := by
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    have hpart : insert v (N ∪ missed) = Finset.univ := by
      ext z
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        by_cases hzv : z = v
        · exact Finset.mem_insert.mpr (Or.inl hzv)
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzN)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzN⟩))))
    have hbig : ({v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10} : Finset V) =
        insert v (N ∪ missed) := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · rcases Finset.mem_union.mp hz with hz | hz
          · have hz' : z ∈ ({n1, n2, n3, n4} : Finset V) := by rw [← hNset]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl <;> simp
          · have hz' : z ∈ ({x5, x6, x7, x8, x9, x10} : Finset V) := by
              rw [hsix]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hbig, hpart, Finset.card_univ, hcard]
  have hfbi := bijective_of_eleven f hcard himg
  have hNf : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
    rw [hf0, hf1, hf2, hf3, hf4, ← hNset]

  have h15 : G.Adj (f 1) (f 5) := by
    rw [hf1, hf5]
    exact (G.mem_neighborFinset n1 x5).mp (Finset.mem_inter.mp hx5).1
  have h16 : G.Adj (f 1) (f 6) := by
    rw [hf1, hf6]
    exact (G.mem_neighborFinset n1 x6).mp (Finset.mem_inter.mp hx6m).1
  have h27 : G.Adj (f 2) (f 7) := by
    rw [hf2, hf7]
    exact (G.mem_neighborFinset n2 x7).mp (Finset.mem_inter.mp hx7).1
  have h38 : G.Adj (f 3) (f 8) := by
    rw [hf3, hf8]
    exact (G.mem_neighborFinset n3 x8).mp (Finset.mem_inter.mp hx8).1
  have h39 : G.Adj (f 3) (f 9) := by
    rw [hf3, hf9]
    exact (G.mem_neighborFinset n3 x9).mp (Finset.mem_inter.mp hx9m).1
  have h4t : G.Adj (f 4) (f 10) := by
    rw [hf4, hf10]
    exact (G.mem_neighborFinset n4 x10).mp (Finset.mem_inter.mp hx10).1
  have h12f : G.Adj (f 1) (f 2) := by rw [hf1, hf2]; exact h12
  have h34f : G.Adj (f 3) (f 4) := by rw [hf3, hf4]; exact h34
  have honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 1 ∧ j = 6) ∨ (i = 2 ∧ j = 7) ∨
            (i = 3 ∧ j = 8) ∨ (i = 3 ∧ j = 9) ∨ (i = 4 ∧ j = 10) := by
    intro i hi j hj hadj
    have hjM : f j ∈ missed := by
      rw [← hsix]
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · simp [hf5]
      · simp [hf6]
      · simp [hf7]
      · simp [hf8]
      · simp [hf9]
      · simp [hf10]
    fin_cases i
    · exact absurd hi (by decide)
    · have hmem : f j ∈ P1 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf1] at hadj
        exact (G.mem_neighborFinset n1 (f j)).mpr hadj
      simp only [P1, hP1eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inl ⟨rfl, hfbi.1 (by rw [h, hf5])⟩
      · exact Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf6])⟩)
    · have hmem : f j ∈ P2 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf2] at hadj
        exact (G.mem_neighborFinset n2 (f j)).mpr hadj
      simp only [P2, hP2eq] at hmem
      have : f j = f 7 := by
        rw [hf7]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩))
    · have hmem : f j ∈ P3 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf3] at hadj
        exact (G.mem_neighborFinset n3 (f j)).mpr hadj
      simp only [P3, hP3eq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf8])⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf9])⟩))))
    · have hmem : f j ∈ P4 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf4] at hadj
        exact (G.mem_neighborFinset n4 (f j)).mpr hadj
      simp only [P4, hP4eq] at hmem
      have : f j = f 10 := by
        rw [hf10]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hfbi.1 this⟩))))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  exact cycle_split_doubles f hfbi hdeg hNf h12f h34f h15 h16 h27 h38 h39 h4t honly


/-! Four missed edges, one private neighbor each. -/


set_option maxHeartbeats 800000 in
lemma cycle_sum4_oriented
    (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    {v : V} (hv : G.degree v = 4)
    (n1 n2 n3 n4 : V)
    (h12 : G.Adj n1 n2) (h34 : G.Adj n3 n4)
    (hset : ({n1, n2, n3, n4} : Finset V) = G.neighborFinset v)
    (hne12 : n1 ≠ n2) (hne13 : n1 ≠ n3) (hne14 : n1 ≠ n4)
    (hne23 : n2 ≠ n3) (hne24 : n2 ≠ n4) (hne34 : n3 ≠ n4)
    (hhit : ∀ x ∈ (Finset.univ.erase v) \ G.neighborFinset v,
      (G.neighborFinset x ∩ G.neighborFinset v).card ≤ 1)
    (hc1 : (G.neighborFinset n1 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc2 : (G.neighborFinset n2 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc3 : (G.neighborFinset n3 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hc4 : (G.neighborFinset n4 ∩ ((Finset.univ.erase v) \ G.neighborFinset v)).card = 1)
    (hmax : ∀ u : V, G.degree u ≤ 4)
    (hn13 : ¬ G.Adj n1 n3) (hn14 : ¬ G.Adj n1 n4)
    (hn23 : ¬ G.Adj n2 n3) (hn24 : ¬ G.Adj n2 n4) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hN : N.card = 4 := by rw [card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 11 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  have hset' : ({n1, n2, n3, n4} : Finset V) = N := hset
  have hn1N : n1 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_self _ _
  have hn2N : n2 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn3N : n3 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hn4N : n4 ∈ N := by
    rw [← hset']
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  have hdisj2 {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
      Disjoint (G.neighborFinset x ∩ missed) (G.neighborFinset y ∩ missed) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    apply False.elim
    have htM : t ∈ missed := (Finset.mem_inter.mp ht1).2
    have hle : (G.neighborFinset t ∩ N).card ≤ 1 := by
      simpa [N] using hhit t htM
    have hge2 : 2 ≤ (G.neighborFinset t ∩ N).card := by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset t ∩ N := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hzx | hzy
        · rw [hzx]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr
            ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1).1).symm, hx⟩
        · rw [hzy]
          exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr
            ((G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht2).1).symm, hy⟩
      have hc2 : ({x, y} : Finset V).card = 2 := by
        rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
          Finset.card_singleton]
      exact (Finset.card_le_card hsub).trans' (le_of_eq hc2.symm)
    omega
  let P1 := G.neighborFinset n1 ∩ missed
  let P2 := G.neighborFinset n2 ∩ missed
  let P3 := G.neighborFinset n3 ∩ missed
  let P4 := G.neighborFinset n4 ∩ missed
  have hP1c : P1.card = 1 := hc1
  have hP2c : P2.card = 1 := hc2
  have hP3c : P3.card = 1 := hc3
  have hP4c : P4.card = 1 := hc4
  obtain ⟨x5, hP1eq⟩ := Finset.card_eq_one.mp hP1c
  obtain ⟨x6, hP2eq⟩ := Finset.card_eq_one.mp hP2c
  obtain ⟨x7, hP3eq⟩ := Finset.card_eq_one.mp hP3c
  obtain ⟨x8, hP4eq⟩ := Finset.card_eq_one.mp hP4c
  have hx5 : x5 ∈ P1 := by rw [hP1eq]; exact Finset.mem_singleton_self x5
  have hx6 : x6 ∈ P2 := by rw [hP2eq]; exact Finset.mem_singleton_self x6
  have hx7 : x7 ∈ P3 := by rw [hP3eq]; exact Finset.mem_singleton_self x7
  have hx8 : x8 ∈ P4 := by rw [hP4eq]; exact Finset.mem_singleton_self x8
  let U := P1 ∪ P2 ∪ P3 ∪ P4
  have hUsub : U ⊆ missed := by
    refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
    · exact Finset.inter_subset_right
  have hUcard : U.card = 4 := by
    have h1 := Finset.card_union_of_disjoint (hdisj2 hn1N hn2N hne12)
    have h2 := Finset.card_union_of_disjoint
      ((Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn3N hne13, hdisj2 hn2N hn3N hne23⟩)
    have h3 := Finset.card_union_of_disjoint ((Finset.disjoint_union_left).mpr
      ⟨(Finset.disjoint_union_left).mpr ⟨hdisj2 hn1N hn4N hne14, hdisj2 hn2N hn4N hne24⟩,
        hdisj2 hn3N hn4N hne34⟩)
    simp only [U, P1, P2, P3, P4]
    rw [h3, h2, h1, hP1c, hP2c, hP3c, hP4c]
  have hrestc : (missed \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset hUsub, hM, hUcard]
  obtain ⟨x9, hx9r⟩ := Finset.card_pos.mp (by omega : 0 < (missed \ U).card)
  have her9 : 0 < ((missed \ U).erase x9).card := by
    rw [Finset.card_erase_of_mem hx9r, hrestc]
    omega
  obtain ⟨x10, hx10r⟩ := Finset.card_pos.mp her9
  have hx109 : x10 ≠ x9 := (Finset.mem_erase.mp hx10r).1
  have hx9M : x9 ∈ missed := (Finset.mem_sdiff.mp hx9r).1
  have hx9U : x9 ∉ U := (Finset.mem_sdiff.mp hx9r).2
  have hx10m : x10 ∈ missed \ U := Finset.mem_of_mem_erase hx10r
  have hx10M : x10 ∈ missed := (Finset.mem_sdiff.mp hx10m).1
  have hx10U : x10 ∉ U := (Finset.mem_sdiff.mp hx10m).2
  have ne_disj {x y : V} {A B : Finset V}
      (hx : x ∈ A) (hy : y ∈ B) (hd : Disjoint A B) : x ≠ y := by
    intro hxy
    exact (Finset.disjoint_left.mp hd) hx (hxy ▸ hy)
  have hD12 := hdisj2 hn1N hn2N hne12
  have hD13 := hdisj2 hn1N hn3N hne13
  have hD14 := hdisj2 hn1N hn4N hne14
  have hD23 := hdisj2 hn2N hn3N hne23
  have hD24 := hdisj2 hn2N hn4N hne24
  have hD34 := hdisj2 hn3N hn4N hne34
  have hx56 : x5 ≠ x6 := ne_disj hx5 hx6 hD12
  have hx57 : x5 ≠ x7 := ne_disj hx5 hx7 hD13
  have hx58 : x5 ≠ x8 := ne_disj hx5 hx8 hD14
  have hx67 : x6 ≠ x7 := ne_disj hx6 hx7 hD23
  have hx68 : x6 ≠ x8 := ne_disj hx6 hx8 hD24
  have hx78 : x7 ≠ x8 := ne_disj hx7 hx8 hD34
  have hx5U : x5 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inl hx5)))))
  have hx6U : x6 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
    (Or.inl (Finset.mem_union.mpr (Or.inr hx6)))))
  have hx7U : x7 ∈ U := Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx7)))
  have hx8U : x8 ∈ U := Finset.mem_union.mpr (Or.inr hx8)
  have ne_out {x y : V} (hx : x ∈ U) (hy : y ∉ U) : x ≠ y := fun h => hy (h ▸ hx)
  have hx59 : x5 ≠ x9 := ne_out hx5U hx9U
  have hx5t : x5 ≠ x10 := ne_out hx5U hx10U
  have hx69 : x6 ≠ x9 := ne_out hx6U hx9U
  have hx6t : x6 ≠ x10 := ne_out hx6U hx10U
  have hx79 : x7 ≠ x9 := ne_out hx7U hx9U
  have hx7t : x7 ≠ x10 := ne_out hx7U hx10U
  have hx89 : x8 ≠ x9 := ne_out hx8U hx9U
  have hx8t : x8 ≠ x10 := ne_out hx8U hx10U
  have hx5_not : x5 ∉ ({x6, x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h
    · exact hx56 h
    · exact hx57 h
    · exact hx58 h
    · exact hx59 h
    · exact hx5t h
  have hx6_not : x6 ∉ ({x7, x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h
    · exact hx67 h
    · exact hx68 h
    · exact hx69 h
    · exact hx6t h
  have hx7_not : x7 ∉ ({x8, x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h
    · exact hx78 h
    · exact hx79 h
    · exact hx7t h
  have hx8_not : x8 ∉ ({x9, x10} : Finset V) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h
    · exact hx89 h
    · exact hx8t h
  have hx9_not : x9 ∉ ({x10} : Finset V) := Finset.notMem_singleton.mpr hx109.symm
  have hcard6 : ({x5, x6, x7, x8, x9, x10} : Finset V).card = 6 := by
    rw [Finset.card_insert_of_notMem hx5_not, Finset.card_insert_of_notMem hx6_not,
      Finset.card_insert_of_notMem hx7_not, Finset.card_insert_of_notMem hx8_not,
      Finset.card_insert_of_notMem hx9_not, Finset.card_singleton]
  have hsub6 : ({x5, x6, x7, x8, x9, x10} : Finset V) ⊆ missed := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Finset.mem_inter.mp hx5).2
    · exact (Finset.mem_inter.mp hx6).2
    · exact (Finset.mem_inter.mp hx7).2
    · exact (Finset.mem_inter.mp hx8).2
    · exact hx9M
    · exact hx10M
  have hsix : ({x5, x6, x7, x8, x9, x10} : Finset V) = missed :=
    Finset.eq_of_subset_of_card_le hsub6 (by rw [hM, hcard6])
  have hNset : N = {n1, n2, n3, n4} := hset'.symm
  let f : Fin 11 → V := ![v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10]
  have hf0 : f 0 = v := by simp [f]
  have hf1 : f 1 = n1 := by simp [f]
  have hf2 : f 2 = n2 := by simp [f]
  have hf3 : f 3 = n3 := by simp [f]
  have hf4 : f 4 = n4 := by simp [f]
  have hf5 : f 5 = x5 := by simp [f]
  have hf6 : f 6 = x6 := by simp [f]
  have hf7 : f 7 = x7 := by simp [f]
  have hf8 : f 8 = x8 := by simp [f]
  have hf9 : f 9 = x9 := by simp [f]
  have hf10 : f 10 = x10 := by simp [f]
  have himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11 := by
    rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
    have hpart : insert v (N ∪ missed) = Finset.univ := by
      ext z
      constructor
      · intro _; exact Finset.mem_univ _
      · intro _
        by_cases hzv : z = v
        · exact Finset.mem_insert.mpr (Or.inl hzv)
        · by_cases hzN : z ∈ N
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzN)))
          · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
              (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzN⟩))))
    have hbig : ({v, n1, n2, n3, n4, x5, x6, x7, x8, x9, x10} : Finset V) =
        insert v (N ∪ missed) := by
      apply Finset.Subset.antisymm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
        · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · simp
        · rcases Finset.mem_union.mp hz with hz | hz
          · have hz' : z ∈ ({n1, n2, n3, n4} : Finset V) := by rw [← hNset]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl <;> simp
          · have hz' : z ∈ ({x5, x6, x7, x8, x9, x10} : Finset V) := by
              rw [hsix]; exact hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [hbig, hpart, Finset.card_univ, hcard]
  have hfbi := bijective_of_eleven f hcard himg
  have hNf : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
    rw [hf0, hf1, hf2, hf3, hf4, ← hNset]

  have h15 : G.Adj (f 1) (f 5) := by
    rw [hf1, hf5]
    exact (G.mem_neighborFinset n1 x5).mp (Finset.mem_inter.mp hx5).1
  have h26 : G.Adj (f 2) (f 6) := by
    rw [hf2, hf6]
    exact (G.mem_neighborFinset n2 x6).mp (Finset.mem_inter.mp hx6).1
  have h37 : G.Adj (f 3) (f 7) := by
    rw [hf3, hf7]
    exact (G.mem_neighborFinset n3 x7).mp (Finset.mem_inter.mp hx7).1
  have h48 : G.Adj (f 4) (f 8) := by
    rw [hf4, hf8]
    exact (G.mem_neighborFinset n4 x8).mp (Finset.mem_inter.mp hx8).1
  have h12f : G.Adj (f 1) (f 2) := by rw [hf1, hf2]; exact h12
  have h34f : G.Adj (f 3) (f 4) := by rw [hf3, hf4]; exact h34
  have h13f : ¬ G.Adj (f 1) (f 3) := by rw [hf1, hf3]; exact hn13
  have h14f : ¬ G.Adj (f 1) (f 4) := by rw [hf1, hf4]; exact hn14
  have h23f : ¬ G.Adj (f 2) (f 3) := by rw [hf2, hf3]; exact hn23
  have h24f : ¬ G.Adj (f 2) (f 4) := by rw [hf2, hf4]; exact hn24
  have honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
      ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
        G.Adj (f i) (f j) →
          (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 4 ∧ j = 8) := by
    intro i hi j hj hadj
    have hjM : f j ∈ missed := by
      rw [← hsix]
      fin_cases j
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · exact absurd hj (by decide)
      · simp [hf5]
      · simp [hf6]
      · simp [hf7]
      · simp [hf8]
      · simp [hf9]
      · simp [hf10]
    fin_cases i
    · exact absurd hi (by decide)
    · have hmem : f j ∈ P1 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf1] at hadj
        exact (G.mem_neighborFinset n1 (f j)).mpr hadj
      simp only [P1, hP1eq] at hmem
      have : f j = f 5 := by
        rw [hf5]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inl ⟨rfl, hfbi.1 this⟩
    · have hmem : f j ∈ P2 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf2] at hadj
        exact (G.mem_neighborFinset n2 (f j)).mpr hadj
      simp only [P2, hP2eq] at hmem
      have : f j = f 6 := by
        rw [hf6]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩)
    · have hmem : f j ∈ P3 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf3] at hadj
        exact (G.mem_neighborFinset n3 (f j)).mpr hadj
      simp only [P3, hP3eq] at hmem
      have : f j = f 7 := by
        rw [hf7]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩))
    · have hmem : f j ∈ P4 := by
        refine Finset.mem_inter.mpr ⟨?_, hjM⟩
        simp [hf4] at hadj
        exact (G.mem_neighborFinset n4 (f j)).mpr hadj
      simp only [P4, hP4eq] at hmem
      have : f j = f 8 := by
        rw [hf8]
        simpa [Finset.mem_singleton] using hmem
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hfbi.1 this⟩))
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
    · exact absurd hi (by decide)
  have raw15 : G.Adj n1 x5 := (G.mem_neighborFinset n1 x5).mp (Finset.mem_inter.mp hx5).1
  have raw26 : G.Adj n2 x6 := (G.mem_neighborFinset n2 x6).mp (Finset.mem_inter.mp hx6).1
  have raw37 : G.Adj n3 x7 := (G.mem_neighborFinset n3 x7).mp (Finset.mem_inter.mp hx7).1
  have raw48 : G.Adj n4 x8 := (G.mem_neighborFinset n4 x8).mp (Finset.mem_inter.mp hx8).1
  have ne_nm {a b : V} (ha : a ∈ N) (hb : b ∈ missed) : a ≠ b := by
    intro h
    exact (Finset.mem_sdiff.mp (h ▸ hb)).2 ha
  by_cases h56 : G.Adj x5 x6
  · obtain ⟨cyc, hcyc, hlen⟩ :=
      OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 raw15 h56 raw26.symm h12.symm
        (ne_nm hn1N (Finset.mem_inter.mp hx6).2) (ne_nm hn2N (Finset.mem_inter.mp hx5).2).symm
    exact of_cycle4 hcyc hlen
  · by_cases h78 : G.Adj x7 x8
    · obtain ⟨cyc, hcyc, hlen⟩ :=
        OMA.R_Erdos64_erdos_64_R3_H1_R3.exists_cycle4 raw37 h78 raw48.symm h34.symm
          (ne_nm hn3N (Finset.mem_inter.mp hx8).2) (ne_nm hn4N (Finset.mem_inter.mp hx7).2).symm
      exact of_cycle4 hcyc hlen
    · have h56f : ¬ G.Adj (f 5) (f 6) := by rw [hf5, hf6]; exact h56
      have h78f : ¬ G.Adj (f 7) (f 8) := by rw [hf7, hf8]; exact h78
      exact cycle_two_matching_singletons f hfbi hdeg hmax hNf h12f h34f h13f h14f h23f h24f
        h15 h26 h37 h48 honly h56f h78f


set_option maxHeartbeats 800000 in
lemma cycle_eleven_bounded (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11)
    (hmax : ∀ u : V, G.degree u ≤ 4) {v : V} (hv : G.degree v = 4) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  let N := G.neighborFinset v
  let missed := (Finset.univ.erase v) \ N
  have hN : N.card = 4 := by rw [card_neighborFinset_eq_degree, hv]
  have hM : missed.card = 6 := by
    have hraw : missed.card = 11 - 1 - 4 := by
      rw [show missed = (Finset.univ.erase v) \ G.neighborFinset v from rfl]
      exact outside_card hv hcard
    omega
  by_cases hhit : ∃ x ∈ missed, 2 ≤ (G.neighborFinset x ∩ N).card
  · obtain ⟨x, hx, h2⟩ := hhit
    have hx1 := Finset.mem_sdiff.mp hx
    exact cycle_from_two_hits ((Finset.mem_erase.mp hx1.1).1).symm h2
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
          ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 8 := by
        have hsum2 : ∑ d ∈ N, ((2 - (G.neighborFinset d ∩ N).card) +
            (G.neighborFinset d ∩ N).card) = ∑ d ∈ N, (2 : ℕ) :=
          Finset.sum_congr rfl hpoint
        rw [Finset.sum_add_distrib] at hsum2
        rw [hsum2]
        rw [Finset.sum_const, hN]
        norm_num
      have hmiss_le : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card ≤ 6 := by
        rw [edge_swap]
        have hle : ∑ x ∈ missed, (G.neighborFinset x ∩ N).card ≤ ∑ x ∈ missed, (1 : ℕ) :=
          Finset.sum_le_sum fun x hx => hits_le x hx
        have hone : ∑ x ∈ missed, (1 : ℕ) = 6 := by
          rw [Finset.sum_const, hM]
          norm_num
        omega
      have hN_le : ∑ d ∈ N, (G.neighborFinset d ∩ N).card ≤ 4 := by
        have hle : ∑ d ∈ N, (G.neighborFinset d ∩ N).card ≤ ∑ d ∈ N, (1 : ℕ) :=
          Finset.sum_le_sum fun d hd => hleN d hd
        have hone : ∑ d ∈ N, (1 : ℕ) = 4 := by
          rw [Finset.sum_const, hN]
          norm_num
        omega
      have hsigma_ge : 2 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ N).card := by
        omega
      have heven : Even (∑ d ∈ N, (G.neighborFinset d ∩ N).card) := by
        refine ⟨H.edgeFinset.card, ?_⟩
        rw [hsumN, two_mul]
      obtain ⟨k, hk⟩ := heven
      have hsplitS : ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 2 ∨
          ∑ d ∈ N, (G.neighborFinset d ∩ N).card = 4 := by
        omega
      rcases hsplitS with hs2 | hs4
      · have hdiff (d : V) (hd : d ∈ N) :
            (G.neighborFinset d ∩ missed).card =
              2 - (G.neighborFinset d ∩ N).card := by
          have hbase : ∑ d ∈ N, (2 - (G.neighborFinset d ∩ N).card) = 6 := by
            have hsum2 := hsplit
            rw [hs2] at hsum2
            omega
          have hsumM : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 6 := by
            have hge6 : 6 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
              simpa [hbase] using hge
            omega
          have happ (d : V) (hd : d ∈ N) :
              (G.neighborFinset d ∩ missed).card =
                (2 - (G.neighborFinset d ∩ N).card) +
                  ((G.neighborFinset d ∩ missed).card -
                    (2 - (G.neighborFinset d ∩ N).card)) := by
            have hlo := hlow d hd
            omega
          have hsumadd :
              ∑ d ∈ N, (G.neighborFinset d ∩ missed).card =
                ∑ d ∈ N, (2 - (G.neighborFinset d ∩ N).card) +
                  ∑ d ∈ N, ((G.neighborFinset d ∩ missed).card -
                    (2 - (G.neighborFinset d ∩ N).card)) := by
            have hcong := Finset.sum_congr rfl happ
            rw [Finset.sum_add_distrib] at hcong
            exact hcong
          have hgap : ∑ d ∈ N, ((G.neighborFinset d ∩ missed).card -
              (2 - (G.neighborFinset d ∩ N).card)) = 0 := by
            rw [hsumM, hbase] at hsumadd
            omega
          have hz := (Finset.sum_eq_zero_iff_of_nonneg
            (fun d (_ : d ∈ N) => Nat.zero_le _)).mp hgap
          have hlo := hlow d hd
          have := hz d hd
          omega
        let matched := N.filter fun d => (G.neighborFinset d ∩ N).card = 1
        have hmatched : matched.card = 2 := by
          have hbit (d : V) (hd : d ∈ N) :
              (G.neighborFinset d ∩ N).card =
                if (G.neighborFinset d ∩ N).card = 1 then (1 : ℕ) else 0 := by
            by_cases h1 : (G.neighborFinset d ∩ N).card = 1
            · simp [h1]
            · have hle := hleN d hd
              have h0 : (G.neighborFinset d ∩ N).card = 0 := by omega
              simp [h0]
          have hsumb : ∑ d ∈ N, (G.neighborFinset d ∩ N).card =
              ∑ d ∈ N, if (G.neighborFinset d ∩ N).card = 1 then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl hbit
          rw [hs2] at hsumb
          rw [Finset.sum_boole (fun d => (G.neighborFinset d ∩ N).card = 1) N] at hsumb
          exact hsumb.symm
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < matched.card)
        have herase : 0 < (matched.erase a).card := by
          rw [Finset.card_erase_of_mem ha, hmatched]; omega
        obtain ⟨b, hb⟩ := Finset.card_pos.mp herase
        have hba : b ≠ a := (Finset.mem_erase.mp hb).1
        have hpair : matched = {a, b} := by
          have hsub : ({a, b} : Finset V) ⊆ matched := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact ha
            · exact Finset.mem_of_mem_erase hb
          have hc2 : ({a, b} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hba.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hmatched, hc2]))).symm
        let isolates := N \ matched
        have hiso : isolates.card = 2 := by
          rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hmatched, hN]
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < isolates.card)
        have herase2 : 0 < (isolates.erase c).card := by
          rw [Finset.card_erase_of_mem hc, hiso]; omega
        obtain ⟨d, hd⟩ := Finset.card_pos.mp herase2
        have hdc : d ≠ c := (Finset.mem_erase.mp hd).1
        have hiso_eq : isolates = {c, d} := by
          have hsub : ({c, d} : Finset V) ⊆ isolates := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hc
            · exact Finset.mem_of_mem_erase hd
          have hc2 : ({c, d} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hdc.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hiso, hc2]))).symm
        have hunion : N = matched ∪ isolates := by
          ext x
          constructor
          · intro hx
            by_cases hp : (G.neighborFinset x ∩ N).card = 1
            · exact Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hx, hp⟩))
            · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,
                fun hm => hp (Finset.mem_filter.mp hm).2⟩))
          · intro hx
            rcases Finset.mem_union.mp hx with hx | hx
            · exact (Finset.mem_filter.mp hx).1
            · exact (Finset.mem_sdiff.mp hx).1
        have hNset : N = {a, b, c, d} := by
          rw [hunion, hpair, hiso_eq]
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
          tauto
        have h12 : G.Adj a b := by
          have ha1 : (G.neighborFinset a ∩ N).card = 1 := (Finset.mem_filter.mp ha).2
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp ha1
          have hxmem : x ∈ G.neighborFinset a ∩ N := by
            rw [hx]; exact Finset.mem_singleton_self x
          have hx' := Finset.mem_inter.mp hxmem
          have hax : G.Adj a x := (G.mem_neighborFinset a x).mp hx'.1
          have hxN : x ∈ N := hx'.2
          have hx1 : (G.neighborFinset x ∩ N).card = 1 := by
            have hmem : a ∈ G.neighborFinset x ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr hax.symm,
                (Finset.mem_filter.mp ha).1⟩
            have hpos : 0 < (G.neighborFinset x ∩ N).card :=
              Finset.card_pos.mpr ⟨a, hmem⟩
            have hle := hleN x hxN
            omega
          have hxm : x ∈ matched := Finset.mem_filter.mpr ⟨hxN, hx1⟩
          have hxab : x = a ∨ x = b := by
            have : x ∈ ({a, b} : Finset V) := by rw [← hpair]; exact hxm
            simpa [Finset.mem_insert, Finset.mem_singleton] using this
          have hxa : x ≠ a := hax.ne.symm
          rcases hxab with h | h
          · exact (hxa h).elim
          · rw [h] at hx
            exact (G.mem_neighborFinset a b).mp (Finset.mem_inter.mp (by
              rw [hx]; exact Finset.mem_singleton_self b)).1
        have eM (d : V) (hd : d ∈ N) (h0 : (G.neighborFinset d ∩ N).card = 0) :
            (G.neighborFinset d ∩ missed).card = 2 := by
          have h := hdiff d hd
          rw [h0] at h
          simpa using h
        have eM1 (d : V) (hd : d ∈ N) (h1 : (G.neighborFinset d ∩ N).card = 1) :
            (G.neighborFinset d ∩ missed).card = 1 := by
          have h := hdiff d hd
          rw [h1] at h
          simpa using h
        have haN : a ∈ N := (Finset.mem_filter.mp ha).1
        have hbN : b ∈ N := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).1
        have hcN : c ∈ N := (Finset.mem_sdiff.mp hc).1
        have hdN : d ∈ N := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).1
        have hc0 : (G.neighborFinset c ∩ N).card = 0 := by
          have hnot : c ∉ matched := (Finset.mem_sdiff.mp hc).2
          by_cases h1 : (G.neighborFinset c ∩ N).card = 1
          · exact (hnot (Finset.mem_filter.mpr ⟨hcN, h1⟩)).elim
          · have hle := hleN c hcN
            omega
        have hd0 : (G.neighborFinset d ∩ N).card = 0 := by
          have hnot : d ∉ matched := (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).2
          by_cases h1 : (G.neighborFinset d ∩ N).card = 1
          · exact (hnot (Finset.mem_filter.mpr ⟨hdN, h1⟩)).elim
          · have hle := hleN d hdN
            omega
        have hPa : (G.neighborFinset a ∩ missed).card = 1 :=
          eM1 a haN (Finset.mem_filter.mp ha).2
        have hPb : (G.neighborFinset b ∩ missed).card = 1 :=
          eM1 b hbN (Finset.mem_filter.mp (Finset.mem_of_mem_erase hb)).2
        have hPc : (G.neighborFinset c ∩ missed).card = 2 := eM c hcN hc0
        have hPd : (G.neighborFinset d ∩ missed).card = 2 := eM d hdN hd0
        obtain ⟨x5, hx5⟩ := Finset.card_eq_one.mp hPa
        obtain ⟨x6, hx6⟩ := Finset.card_eq_one.mp hPb
        obtain ⟨x7, hx7⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset c ∩ missed).card)
        have her7 : 0 < ((G.neighborFinset c ∩ missed).erase x7).card := by
          rw [Finset.card_erase_of_mem hx7, hPc]; omega
        obtain ⟨x8, hx8⟩ := Finset.card_pos.mp her7
        have hx87 : x8 ≠ x7 := (Finset.mem_erase.mp hx8).1
        have hPc_eq : G.neighborFinset c ∩ missed = {x7, x8} := by
          have hsub : ({x7, x8} : Finset V) ⊆ G.neighborFinset c ∩ missed := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hx7
            · exact Finset.mem_of_mem_erase hx8
          have hc2 : ({x7, x8} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx87.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hPc, hc2]))).symm
        obtain ⟨x9, hx9⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset d ∩ missed).card)
        have her9 : 0 < ((G.neighborFinset d ∩ missed).erase x9).card := by
          rw [Finset.card_erase_of_mem hx9, hPd]; omega
        obtain ⟨x10, hx10⟩ := Finset.card_pos.mp her9
        have hx109 : x10 ≠ x9 := (Finset.mem_erase.mp hx10).1
        have hPd_eq : G.neighborFinset d ∩ missed = {x9, x10} := by
          have hsub : ({x9, x10} : Finset V) ⊆ G.neighborFinset d ∩ missed := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hx9
            · exact Finset.mem_of_mem_erase hx10
          have hc2 : ({x9, x10} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hx109.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hPd, hc2]))).symm
        have hab' : a ≠ b := hba.symm
        have hcd : c ≠ d := hdc.symm
        have hac : a ≠ c := fun h => (Finset.mem_sdiff.mp hc).2 (h ▸ ha)
        have had : a ≠ d := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).2 (h ▸ ha)
        have hbc : b ≠ c := fun h =>
          (Finset.mem_sdiff.mp hc).2 (h ▸ Finset.mem_of_mem_erase hb)
        have hbd : b ≠ d := fun h =>
          (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hd)).2 (h ▸ Finset.mem_of_mem_erase hb)
        have hdisj2 {x y : V} (hx : x ∈ N) (hy : y ∈ N) (hne : x ≠ y) :
            Disjoint (G.neighborFinset x ∩ missed) (G.neighborFinset y ∩ missed) := by
          rw [Finset.disjoint_left]
          intro t ht1 ht2
          apply False.elim
          have htM : t ∈ missed := (Finset.mem_inter.mp ht1).2
          have hle := hits_le t htM
          have hge2 : 2 ≤ (G.neighborFinset t ∩ N).card := by
            have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset t ∩ N := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with hzx | hzy
              · rw [hzx]
                exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t x).mpr
                  ((G.mem_neighborFinset x t).mp (Finset.mem_inter.mp ht1).1).symm, hx⟩
              · rw [hzy]
                exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset t y).mpr
                  ((G.mem_neighborFinset y t).mp (Finset.mem_inter.mp ht2).1).symm, hy⟩
            have hc2 : ({x, y} : Finset V).card = 2 := by
              rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
                Finset.card_singleton]
            exact (Finset.card_le_card hsub).trans' (le_of_eq hc2.symm)
          omega
        let Pa := G.neighborFinset a ∩ missed
        let Pb := G.neighborFinset b ∩ missed
        let Pc := G.neighborFinset c ∩ missed
        let Pd := G.neighborFinset d ∩ missed
        have hUcard : (Pa ∪ Pb ∪ Pc ∪ Pd).card = 6 := by
          have hPa' : Pa.card = 1 := hPa
          have hPb' : Pb.card = 1 := hPb
          have hPc' : Pc.card = 2 := hPc
          have hPd' : Pd.card = 2 := hPd
          have h1 := Finset.card_union_of_disjoint (hdisj2 haN hbN hab')
          have h2 := Finset.card_union_of_disjoint
            ((Finset.disjoint_union_left).mpr ⟨hdisj2 haN hcN hac, hdisj2 hbN hcN hbc⟩)
          have h3 := Finset.card_union_of_disjoint ((Finset.disjoint_union_left).mpr
            ⟨(Finset.disjoint_union_left).mpr ⟨hdisj2 haN hdN had, hdisj2 hbN hdN hbd⟩,
              hdisj2 hcN hdN hcd⟩)
          simp only [Pa, Pb, Pc, Pd]
          rw [h3, h2, h1, hPa, hPb, hPc, hPd]
        have hU : Pa ∪ Pb ∪ Pc ∪ Pd = missed := by
          have hsub : Pa ∪ Pb ∪ Pc ∪ Pd ⊆ missed := by
            refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
            · exact Finset.inter_subset_right
            · exact Finset.inter_subset_right
            · exact Finset.inter_subset_right
            · exact Finset.inter_subset_right
          exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hM, hUcard]))
        have hsix : ({x5, x6, x7, x8, x9, x10} : Finset V) = missed := by
          have hsets : ({x5, x6, x7, x8, x9, x10} : Finset V) = Pa ∪ Pb ∪ Pc ∪ Pd := by
            simp only [Pa, Pb, Pc, Pd]
            rw [hx5, hx6, hPc_eq, hPd_eq]
            apply Finset.Subset.antisymm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
                  (Finset.mem_union.mpr (Or.inl (Finset.mem_singleton_self _))))))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
                  (Finset.mem_union.mpr (Or.inr (Finset.mem_singleton_self _))))))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
                  (Finset.mem_insert_self _ _))))
              · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))))
              · exact Finset.mem_union.mpr (Or.inr (Finset.mem_insert_self _ _))
              · exact Finset.mem_union.mpr (Or.inr
                  (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
            · refine Finset.union_subset (Finset.union_subset (Finset.union_subset ?_ ?_) ?_) ?_
              · intro z hz
                simp only [Finset.mem_singleton] at hz
                simp [hz]
              · intro z hz
                simp only [Finset.mem_singleton] at hz
                simp [hz]
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> simp
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> simp
          rw [hsets, hU]
        let f : Fin 11 → V := ![v, a, b, c, d, x5, x6, x7, x8, x9, x10]
        have hf0 : f 0 = v := by simp [f]
        have hf1 : f 1 = a := by simp [f]
        have hf2 : f 2 = b := by simp [f]
        have hf3 : f 3 = c := by simp [f]
        have hf4 : f 4 = d := by simp [f]
        have hf5 : f 5 = x5 := by simp [f]
        have hf6 : f 6 = x6 := by simp [f]
        have hf7 : f 7 = x7 := by simp [f]
        have hf8 : f 8 = x8 := by simp [f]
        have hf9 : f 9 = x9 := by simp [f]
        have hf10 : f 10 = x10 := by simp [f]
        have himg : ({f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9, f 10} : Finset V).card = 11 := by
          rw [hf0, hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10]
          have hpart : insert v (N ∪ missed) = Finset.univ := by
            ext z
            constructor
            · intro _; exact Finset.mem_univ _
            · intro _
              by_cases hzv : z = v
              · exact Finset.mem_insert.mpr (Or.inl hzv)
              · by_cases hzN : z ∈ N
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hzN)))
                · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr
                    (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hzv, Finset.mem_univ z⟩, hzN⟩))))
          have hbig : ({v, a, b, c, d, x5, x6, x7, x8, x9, x10} : Finset V) =
              insert v (N ∪ missed) := by
            apply Finset.Subset.antisymm
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Finset.mem_insert_self _ _
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl (by rw [hNset]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
              · exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr (by rw [← hsix]; simp)))
            · intro z hz
              rcases Finset.mem_insert.mp hz with rfl | hz
              · simp
              · rcases Finset.mem_union.mp hz with hz | hz
                · have hz' : z ∈ ({a, b, c, d} : Finset V) := by rw [← hNset]; exact hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                  rcases hz' with rfl | rfl | rfl | rfl <;> simp
                · have hz' : z ∈ ({x5, x6, x7, x8, x9, x10} : Finset V) := by
                    rw [hsix]; exact hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
                  rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
          rw [hbig, hpart, Finset.card_univ, hcard]
        have hfbi := bijective_of_eleven f hcard himg
        have hNf : G.neighborFinset (f 0) = {f 1, f 2, f 3, f 4} := by
          rw [hf0, hf1, hf2, hf3, hf4, ← hNset]
        have h15 : G.Adj (f 1) (f 5) := by
          rw [hf1, hf5]
          exact (G.mem_neighborFinset a x5).mp
            (Finset.mem_inter.mp (by rw [hx5]; exact Finset.mem_singleton_self x5)).1
        have h26 : G.Adj (f 2) (f 6) := by
          rw [hf2, hf6]
          exact (G.mem_neighborFinset b x6).mp
            (Finset.mem_inter.mp (by rw [hx6]; exact Finset.mem_singleton_self x6)).1
        have h37 : G.Adj (f 3) (f 7) := by
          rw [hf3, hf7]
          exact (G.mem_neighborFinset c x7).mp (Finset.mem_inter.mp hx7).1
        have h38 : G.Adj (f 3) (f 8) := by
          rw [hf3, hf8]
          exact (G.mem_neighborFinset c x8).mp
            (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx8)).1
        have h49 : G.Adj (f 4) (f 9) := by
          rw [hf4, hf9]
          exact (G.mem_neighborFinset d x9).mp (Finset.mem_inter.mp hx9).1
        have h4t : G.Adj (f 4) (f 10) := by
          rw [hf4, hf10]
          exact (G.mem_neighborFinset d x10).mp
            (Finset.mem_inter.mp (Finset.mem_of_mem_erase hx10)).1
        have h12f : G.Adj (f 1) (f 2) := by rw [hf1, hf2]; exact h12
        have honly : ∀ i ∈ ({1, 2, 3, 4} : Finset (Fin 11)),
            ∀ j ∈ ({5, 6, 7, 8, 9, 10} : Finset (Fin 11)),
              G.Adj (f i) (f j) →
                (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨ (i = 3 ∧ j = 7) ∨ (i = 3 ∧ j = 8) ∨
                  (i = 4 ∧ j = 9) ∨ (i = 4 ∧ j = 10) := by
          intro i hi j hj hadj
          have hjM : f j ∈ missed := by
            rw [← hsix]
            fin_cases j
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
            · exact absurd hj (by decide)
            · simp [hf5]
            · simp [hf6]
            · simp [hf7]
            · simp [hf8]
            · simp [hf9]
            · simp [hf10]
          fin_cases i
          · exact absurd hi (by decide)
          · have hmem : f j ∈ Pa := by
              refine Finset.mem_inter.mpr ⟨?_, hjM⟩
              simp [hf1] at hadj
              exact (G.mem_neighborFinset a (f j)).mpr hadj
            simp only [Pa, hx5] at hmem
            have : f j = f 5 := by
              rw [hf5]
              simpa [Finset.mem_singleton] using hmem
            exact Or.inl ⟨rfl, hfbi.1 this⟩
          · have hmem : f j ∈ Pb := by
              refine Finset.mem_inter.mpr ⟨?_, hjM⟩
              simp [hf2] at hadj
              exact (G.mem_neighborFinset b (f j)).mpr hadj
            simp only [Pb, hx6] at hmem
            have : f j = f 6 := by
              rw [hf6]
              simpa [Finset.mem_singleton] using hmem
            exact Or.inr (Or.inl ⟨rfl, hfbi.1 this⟩)
          · have hmem : f j ∈ Pc := by
              refine Finset.mem_inter.mpr ⟨?_, hjM⟩
              simp [hf3] at hadj
              exact (G.mem_neighborFinset c (f j)).mpr hadj
            simp only [Pc, hPc_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf7])⟩))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf8])⟩)))
          · have hmem : f j ∈ Pd := by
              refine Finset.mem_inter.mpr ⟨?_, hjM⟩
              simp [hf4] at hadj
              exact (G.mem_neighborFinset d (f j)).mpr hadj
            simp only [Pd, hPd_eq] at hmem
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with h | h
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hfbi.1 (by rw [h, hf9])⟩))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hfbi.1 (by rw [h, hf10])⟩))))
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
          · exact absurd hi (by decide)
        exact cycle_one_matching f hfbi hdeg hNf h12f h15 h26 h37 h38 h49 h4t honly
      · have hone (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ N).card = 1 := by
          have hgap : ∑ x ∈ N, (1 - (G.neighborFinset x ∩ N).card) = 0 := by
            have happ (x : V) (hx : x ∈ N) :
                (1 : ℕ) = (G.neighborFinset x ∩ N).card +
                  (1 - (G.neighborFinset x ∩ N).card) := by
              have hle := hleN x hx
              omega
            have hcong := Finset.sum_congr rfl happ
            rw [Finset.sum_add_distrib] at hcong
            have hone4 : ∑ x ∈ N, (1 : ℕ) = 4 := by
              rw [Finset.sum_const, hN]
              norm_num
            rw [hone4, hs4] at hcong
            omega
          have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hgap
          have hle := hleN d hd
          have := hz d hd
          omega
        have hem (d : V) (hd : d ∈ N) :
            (G.neighborFinset d ∩ missed).card = 1 ∨
              (G.neighborFinset d ∩ missed).card = 2 := by
          have hlo := hlow d hd
          have h1 := hone d hd
          rw [h1] at hlo
          have hdegd := deg_parts d hd
          rw [h1] at hdegd
          have hhi := hmax d
          omega
        have hsumM : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 4 ∨
            ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 5 ∨
              ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 6 := by
          have hge4 : 4 ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
            have hle1 : ∑ d ∈ N, (1 : ℕ) ≤ ∑ d ∈ N, (G.neighborFinset d ∩ missed).card := by
              apply Finset.sum_le_sum
              intro d hd
              rcases hem d hd with h | h
              · omega
              · omega
            have hone4 : ∑ d ∈ N, (1 : ℕ) = 4 := by
              rw [Finset.sum_const, hN]
              norm_num
            omega
          omega
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < N.card)
        have ha1 := hone a ha
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp ha1
        have hbmem : b ∈ G.neighborFinset a ∩ N := by
          rw [hb]; exact Finset.mem_singleton_self b
        have hb' := Finset.mem_inter.mp hbmem
        have hab : G.Adj a b := (G.mem_neighborFinset a b).mp hb'.1
        have hbN : b ∈ N := hb'.2
        have hba_ne : b ≠ a := hab.ne.symm
        have hNb : G.neighborFinset b ∩ N = {a} := by
          have hb1 := hone b hbN
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hb1
          have hxmem : x ∈ G.neighborFinset b ∩ N := by
            rw [hx]; exact Finset.mem_singleton_self x
          have hx' := Finset.mem_inter.mp hxmem
          have hbx : G.Adj b x := (G.mem_neighborFinset b x).mp hx'.1
          have hxa : x = a := by
            have hain : a ∈ G.neighborFinset b ∩ N :=
              Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b a).mpr hab.symm, ha⟩
            have ha_eq : a ∈ ({x} : Finset V) := by rw [← hx]; exact hain
            have hax : a = x := by simpa [Finset.mem_singleton] using ha_eq
            exact hax.symm
          simpa [hxa] using hx
        let rest := (N.erase a).erase b
        have hrest : rest.card = 2 := by
          have hae : a ∈ N := ha
          rw [Finset.card_erase_of_mem (by
            rw [Finset.mem_erase]
            exact ⟨hba_ne, hbN⟩), Finset.card_erase_of_mem hae, hN]
        obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < rest.card)
        have herc : 0 < (rest.erase c).card := by
          rw [Finset.card_erase_of_mem hc, hrest]; omega
        obtain ⟨d0, hd0⟩ := Finset.card_pos.mp herc
        have hdc : d0 ≠ c := (Finset.mem_erase.mp hd0).1
        have hrest_eq : rest = {c, d0} := by
          have hsub : ({c, d0} : Finset V) ⊆ rest := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact hc
            · exact Finset.mem_of_mem_erase hd0
          have hc2 : ({c, d0} : Finset V).card = 2 := by
            rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hdc.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hrest, hc2]))).symm
        have hcN : c ∈ N := by
          have hce := Finset.mem_of_mem_erase hc
          exact (Finset.mem_erase.mp hce).2
        have hdN : d0 ∈ N := by
          have hde := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd0)
          exact (Finset.mem_erase.mp hde).2
        have hcd_edge : G.neighborFinset c ∩ N = {d0} := by
          have hc1 := hone c hcN
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc1
          have hxmem : x ∈ G.neighborFinset c ∩ N := by
            rw [hx]; exact Finset.mem_singleton_self x
          have hx' := Finset.mem_inter.mp hxmem
          have hcx : G.Adj c x := (G.mem_neighborFinset c x).mp hx'.1
          have hxN : x ∈ N := hx'.2
          have hxne : x ≠ c := hcx.ne.symm
          have hx_not_a : x ≠ a := by
            intro h
            have : c ∈ ({b} : Finset V) := by
              rw [← hb]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset a c).mpr (h ▸ hcx.symm), hcN⟩
            have : c = b := by simpa [Finset.mem_singleton] using this
            exact (Finset.mem_erase.mp hc).1 this
          have hx_not_b : x ≠ b := by
            intro h
            have : c ∈ ({a} : Finset V) := by
              rw [← hNb]
              exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset b c).mpr (h ▸ hcx.symm), hcN⟩
            have : c = a := by simpa [Finset.mem_singleton] using this
            exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1 this
          have hxrest : x ∈ rest := by
            rw [Finset.mem_erase, Finset.mem_erase]
            exact ⟨hx_not_b, hx_not_a, hxN⟩
          have hxcd : x = c ∨ x = d0 := by
            have : x ∈ ({c, d0} : Finset V) := by rw [← hrest_eq]; exact hxrest
            simpa [Finset.mem_insert, Finset.mem_singleton] using this
          rcases hxcd with h | h
          · exact (hxne h).elim
          · simpa [h] using hx
        have h34 : G.Adj c d0 := (G.mem_neighborFinset c d0).mp
          (Finset.mem_inter.mp (by rw [hcd_edge]; exact Finset.mem_singleton_self d0)).1
        have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc)).1
        have hd0a : d0 ≠ a :=
          (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hd0))).1
        have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
        have hd0b : d0 ≠ b := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hd0)).1
        have hd0c : d0 ≠ c := hdc
        have hNset4 : N = {a, b, c, d0} := by
          have hsub : ({a, b, c, d0} : Finset V) ⊆ N := by
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact ha
            · exact hbN
            · exact hcN
            · exact hdN
          have ha_not : a ∉ ({b, c, d0} : Finset V) := by
            intro h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h | h
            · exact hba_ne.symm h
            · exact hca.symm h
            · exact hd0a.symm h
          have hb_not : b ∉ ({c, d0} : Finset V) := by
            intro h
            simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h | h
            · exact hcb h.symm
            · exact hd0b h.symm
          have hcard : ({a, b, c, d0} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
              Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hd0c.symm),
              Finset.card_singleton]
          exact (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hN, hcard]))).symm
        have honlyN (x y : V) (hx : x ∈ N) (hy : G.neighborFinset x ∩ N = {y})
            (z : V) (hz : z ∈ N) (hzne : z ≠ y) : ¬ G.Adj x z := by
          intro hxz
          have hzset : z ∈ ({y} : Finset V) := by
            rw [← hy]
            exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset x z).mpr hxz, hz⟩
          exact hzne (by simpa [Finset.mem_singleton] using hzset)
        have h13 : ¬ G.Adj a c := honlyN a b ha hb c hcN hcb
        have h14 : ¬ G.Adj a d0 := honlyN a b ha hb d0 hdN hd0b
        have h23 : ¬ G.Adj b c := honlyN b a hbN hNb c hcN hca
        have h24 : ¬ G.Adj b d0 := honlyN b a hbN hNb d0 hdN hd0a
        let bigs := N.filter (fun d => (G.neighborFinset d ∩ missed).card = 2)
        have hsumbig : ∑ d ∈ N, (G.neighborFinset d ∩ missed).card = 4 + bigs.card := by
          have hbit (d : V) (hd : d ∈ N) :
              (G.neighborFinset d ∩ missed).card =
                1 + (if (G.neighborFinset d ∩ missed).card = 2 then (1 : ℕ) else 0) := by
            rcases hem d hd with h | h
            · rw [h]; simp
            · rw [h]; simp
          have hcong := Finset.sum_congr rfl hbit
          rw [Finset.sum_add_distrib] at hcong
          have hone4 : ∑ d ∈ N, (1 : ℕ) = 4 := by
            rw [Finset.sum_const, hN]
            norm_num
          have hfilter :
              ∑ d ∈ N, (if (G.neighborFinset d ∩ missed).card = 2 then (1 : ℕ) else 0) =
                bigs.card := by
            simpa [bigs] using (Finset.sum_boole
              (fun d => (G.neighborFinset d ∩ missed).card = 2) N).symm
          rw [hone4, hfilter] at hcong
          exact hcong
        rcases hsumM with hsm4 | hsm5 | hsm6
        · have hbig0 : bigs.card = 0 := by
            rw [hsm4] at hsumbig
            omega
          have hem1 (d : V) (hd : d ∈ N) : (G.neighborFinset d ∩ missed).card = 1 := by
            rcases hem d hd with h | h
            · exact h
            · have hlow (x : V) (hx : x ∈ N) : 1 ≤ (G.neighborFinset x ∩ missed).card := by
                rcases hem x hx with h1 | h2
                · omega
                · omega
              have hsplit := Finset.sum_erase_add N
                (fun x => (G.neighborFinset x ∩ missed).card) hd
              have hrest : 3 ≤ ∑ x ∈ N.erase d, (G.neighborFinset x ∩ missed).card := by
                have hle : ∑ x ∈ N.erase d, (1 : ℕ) ≤
                    ∑ x ∈ N.erase d, (G.neighborFinset x ∩ missed).card :=
                  Finset.sum_le_sum fun x hx => hlow x (Finset.mem_of_mem_erase hx)
                have hone : ∑ x ∈ N.erase d, (1 : ℕ) = 3 := by
                  rw [Finset.sum_const, Finset.card_erase_of_mem hd, hN]
                  norm_num
                omega
              rw [h, hsm4] at hsplit
              omega
          exact cycle_sum4_oriented hdeg hcard hv a b c d0 hab h34 hNset4.symm
            hba_ne.symm hca.symm hd0a.symm hcb.symm hd0b.symm hd0c.symm hits_le
            (hem1 a ha) (hem1 b hbN) (hem1 c hcN) (hem1 d0 hdN) hmax h13 h14 h23 h24
        · have hbig1 : bigs.card = 1 := by
            rw [hsm5] at hsumbig
            omega
          obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hbig1
          have hp_mem : p ∈ bigs := by rw [hp]; exact Finset.mem_singleton_self p
          have hpN : p ∈ N := (Finset.mem_filter.mp hp_mem).1
          have hp2 : (G.neighborFinset p ∩ missed).card = 2 := (Finset.mem_filter.mp hp_mem).2
          have hem1 (d : V) (hd : d ∈ N) (hne : d ≠ p) :
              (G.neighborFinset d ∩ missed).card = 1 := by
            rcases hem d hd with h | h
            · exact h
            · have hdB : d ∈ bigs := Finset.mem_filter.mpr ⟨hd, h⟩
              have hd_eq : d = p := by
                have : d ∈ ({p} : Finset V) := by rw [← hp]; exact hdB
                simpa [Finset.mem_singleton] using this
              exact (hne hd_eq).elim
          have hp4 : p ∈ ({a, b, c, d0} : Finset V) := by rw [← hNset4]; exact hpN
          simp only [Finset.mem_insert, Finset.mem_singleton] at hp4
          have hba : ({b, a, c, d0} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          have hcd : ({c, d0, a, b} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          have hdc0 : ({d0, c, a, b} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          rcases hp4 with hpa | hpb | hpc | hpd
          · subst hpa
            exact cycle_sum5_oriented hdeg hcard hv p b c d0 hab h34 hNset4.symm
              hba_ne.symm hca.symm hd0a.symm hcb.symm hd0b.symm hd0c.symm hits_le hp2
              (hem1 b hbN hba_ne) (hem1 c hcN hca) (hem1 d0 hdN hd0a)
          · subst hpb
            exact cycle_sum5_oriented hdeg hcard hv p a c d0 hab.symm h34
              (hba.trans hNset4.symm)
              hba_ne hcb.symm hd0b.symm hca.symm hd0a.symm hd0c.symm hits_le hp2
              (hem1 a ha hba_ne.symm) (hem1 c hcN hcb) (hem1 d0 hdN hd0b)
          · subst hpc
            exact cycle_sum5_oriented hdeg hcard hv p d0 a b h34 hab
              (hcd.trans hNset4.symm) hd0c.symm hca hcb hd0a hd0b
              hba_ne.symm hits_le hp2
              (hem1 d0 hdN hd0c) (hem1 a ha hca.symm) (hem1 b hbN hcb.symm)
          · subst hpd
            exact cycle_sum5_oriented hdeg hcard hv p c a b h34.symm hab
              (hdc0.trans hNset4.symm) hd0c hd0a hd0b hca hcb
              hba_ne.symm hits_le hp2
              (hem1 c hcN hd0c.symm) (hem1 a ha hd0a.symm) (hem1 b hbN hd0b.symm)
        · have hbig2 : bigs.card = 2 := by
            rw [hsm6] at hsumbig
            omega
          have hdouble (d : V) (hd : d ∈ bigs) :
              (G.neighborFinset d ∩ missed).card = 2 := (Finset.mem_filter.mp hd).2
          have hsingle (d : V) (hd : d ∈ N) (hn : d ∉ bigs) :
              (G.neighborFinset d ∩ missed).card = 1 := by
            rcases hem d hd with h | h
            · exact h
            · exact (hn (Finset.mem_filter.mpr ⟨hd, h⟩)).elim
          have not3 (x y z : V) (hx : x ∈ bigs) (hy : y ∈ bigs) (hxy : x ≠ y)
              (hz : z ∈ bigs) (hxz : z ≠ x) (hyz : z ≠ y) : False := by
            have hsub : ({x, y, z} : Finset V) ⊆ bigs := by
              intro t ht
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl | rfl
              · exact hx
              · exact hy
              · exact hz
            have hy_not : y ∉ ({z} : Finset V) := Finset.notMem_singleton.mpr hyz.symm
            have hx_not : x ∉ ({y, z} : Finset V) := by
              intro hmem
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
              rcases hmem with hmem | hmem
              · exact hxy hmem
              · exact hxz.symm hmem
            have hcard3 : ({x, y, z} : Finset V).card = 3 := by
              rw [Finset.card_insert_of_notMem hx_not,
                Finset.card_insert_of_notMem hy_not, Finset.card_singleton]
            have hle := Finset.card_le_card hsub
            rw [hcard3, hbig2] at hle
            omega
          have p_bacd : ({b, a, c, d0} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          have p_cdab : ({c, d0, a, b} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          have p_abdc : ({a, b, d0, c} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          have p_badc : ({b, a, d0, c} : Finset V) = {a, b, c, d0} := by
            ext t
            simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              rcases h with h | h | h | h <;> simp [h]
            · intro h
              rcases h with h | h | h | h <;> simp [h]
          by_cases haB : a ∈ bigs
          · by_cases hbB : b ∈ bigs
            · have hcOut : c ∉ bigs := by
                intro h
                exact (not3 a b c haB hbB hba_ne.symm h hca hcb).elim
              have hdOut : d0 ∉ bigs := by
                intro h
                exact (not3 a b d0 haB hbB hba_ne.symm h hd0a hd0b).elim
              exact cycle_sum6_same_oriented hdeg hcard hv a b c d0 hab h34 hNset4.symm
                hba_ne.symm hca.symm hd0a.symm hcb.symm hd0b.symm hd0c.symm hits_le
                (hdouble a haB) (hdouble b hbB) (hsingle c hcN hcOut) (hsingle d0 hdN hdOut)
            · by_cases hcB : c ∈ bigs
              · have hdOut : d0 ∉ bigs := by
                  intro h
                  exact (not3 a c d0 haB hcB hca.symm h hd0a hd0c).elim
                exact cycle_sum6_split_oriented hdeg hcard hv a b c d0 hab h34 hNset4.symm
                  hba_ne.symm hca.symm hd0a.symm hcb.symm hd0b.symm hd0c.symm hits_le
                  (hdouble a haB) (hsingle b hbN hbB) (hdouble c hcB) (hsingle d0 hdN hdOut)
              · have hdB : d0 ∈ bigs := by
                  have hpos : 0 < (bigs.erase a).card := by
                    rw [Finset.card_erase_of_mem haB, hbig2]
                    omega
                  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
                  have hqne : q ≠ a := (Finset.mem_erase.mp hq).1
                  have hqB : q ∈ bigs := Finset.mem_of_mem_erase hq
                  have hqN : q ∈ N := (Finset.mem_filter.mp hqB).1
                  have hq4 : q ∈ ({a, b, c, d0} : Finset V) := by
                    rw [← hNset4]
                    exact hqN
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq4
                  rcases hq4 with hqa | hqb | hqc | hqd
                  · exact (hqne hqa).elim
                  · exact (hbB (hqb ▸ hqB)).elim
                  · exact (hcB (hqc ▸ hqB)).elim
                  · exact hqd ▸ hqB
                exact cycle_sum6_split_oriented hdeg hcard hv a b d0 c hab h34.symm
                  (p_abdc.trans hNset4.symm)
                  hba_ne.symm hd0a.symm hca.symm hd0b.symm hcb.symm hd0c hits_le
                  (hdouble a haB) (hsingle b hbN hbB) (hdouble d0 hdB) (hsingle c hcN hcB)
          · by_cases hbB : b ∈ bigs
            · by_cases hcB : c ∈ bigs
              · have hdOut : d0 ∉ bigs := by
                  intro h
                  exact (not3 b c d0 hbB hcB hcb.symm h hd0b hd0c).elim
                exact cycle_sum6_split_oriented hdeg hcard hv b a c d0 hab.symm h34
                  (p_bacd.trans hNset4.symm)
                  hba_ne hcb.symm hd0b.symm hca.symm hd0a.symm hd0c.symm hits_le
                  (hdouble b hbB) (hsingle a ha haB) (hdouble c hcB) (hsingle d0 hdN hdOut)
              · have hdB : d0 ∈ bigs := by
                  have hpos : 0 < (bigs.erase b).card := by
                    rw [Finset.card_erase_of_mem hbB, hbig2]
                    omega
                  obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
                  have hqne : q ≠ b := (Finset.mem_erase.mp hq).1
                  have hqB : q ∈ bigs := Finset.mem_of_mem_erase hq
                  have hqN : q ∈ N := (Finset.mem_filter.mp hqB).1
                  have hq4 : q ∈ ({a, b, c, d0} : Finset V) := by
                    rw [← hNset4]
                    exact hqN
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hq4
                  rcases hq4 with hqa | hqb | hqc | hqd
                  · exact (haB (hqa ▸ hqB)).elim
                  · exact (hqne hqb).elim
                  · exact (hcB (hqc ▸ hqB)).elim
                  · exact hqd ▸ hqB
                exact cycle_sum6_split_oriented hdeg hcard hv b a d0 c hab.symm h34.symm
                  (p_badc.trans hNset4.symm)
                  hba_ne hd0b.symm hcb.symm hd0a.symm hca.symm hd0c hits_le
                  (hdouble b hbB) (hsingle a ha haB) (hdouble d0 hdB) (hsingle c hcN hcB)
            · have hsubB : bigs ⊆ ({c, d0} : Finset V) := by
                intro z hz
                have hzN : z ∈ N := (Finset.mem_filter.mp hz).1
                have hz4 : z ∈ ({a, b, c, d0} : Finset V) := by
                  rw [← hNset4]
                  exact hzN
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
                rcases hz4 with rfl | rfl | rfl | rfl
                · exact (haB hz).elim
                · exact (hbB hz).elim
                · exact Finset.mem_insert_self _ _
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              have hpair : ({c, d0} : Finset V).card = 2 := by
                rw [Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hd0c.symm),
                  Finset.card_singleton]
              have hEq : bigs = {c, d0} :=
                Finset.eq_of_subset_of_card_le hsubB (by rw [hbig2, hpair])
              have hcB : c ∈ bigs := by
                rw [hEq]
                exact Finset.mem_insert_self _ _
              have hdB : d0 ∈ bigs := by
                rw [hEq]
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              exact cycle_sum6_same_oriented hdeg hcard hv c d0 a b h34 hab
                (p_cdab.trans hNset4.symm)
                hd0c.symm hca hcb hd0a hd0b hba_ne.symm hits_le
                (hdouble c hcB) (hdouble d0 hdB) (hsingle a ha haB) (hsingle b hbN hbB)

/-! Every graph of minimum degree at least 3 on eleven vertices has a cycle of
length 4 or 8. Degree at least 5 is the earlier lemma. The degree-4 remainder
is a matching in the neighborhood, and each matching shape was checked on its own. -/

set_option maxHeartbeats 800000 in
lemma cycle_on_eleven (hdeg : 3 ≤ G.minDegree) (hcard : Fintype.card V = 11) :
    ∃ (k : ℕ) (w : V) (c : G.Walk w w), 2 ≤ k ∧ c.IsCycle ∧ c.length = 2 ^ k := by
  classical
  by_cases hwide : ∃ u : V, 5 ≤ G.degree u
  · obtain ⟨u, hu⟩ := hwide
    by_cases h6 : 6 ≤ G.degree u
    · exact eleven_degree_at_least_six (v := u) hdeg hcard h6
    · have h5 : G.degree u = 5 := by omega
      exact cycle_eleven_degree_five hdeg hcard h5
  · push Not at hwide
    have hmax : ∀ u : V, G.degree u ≤ 4 := by
      intro u
      have hnot := hwide u
      omega
    obtain ⟨u, hu⟩ := eleven_has_high_degree hdeg hcard
    have hu4 : G.degree u = 4 := by
      have hhi := hmax u
      omega
    exact cycle_eleven_bounded hdeg hcard hmax hu4

end DegreeFourEleven

end OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1.H1 := by
  intro V G _ _ hdeg hcard
  classical
  by_cases h10 : Fintype.card V ≤ 10
  · exact OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1.card_at_most_ten hdeg h10
  · exact OMA.R_Erdos64_erdos_64_R3_H1_R3_H2_R1.cycle_on_eleven hdeg
      (by omega : Fintype.card V = 11)
