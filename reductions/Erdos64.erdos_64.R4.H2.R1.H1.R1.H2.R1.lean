import OMAReductions.R_Erdos64_erdos_64_R4_H2_R1_H1_R1
import Mathlib

/-!
# Normal-form, sphere-intersection, and group-variety reduction of high-girth bipartite VT cubic graphs

Step `H2` of `Erdos64.erdos_64.R4.H2.R1.H1.R1` concerns connected bridgeless cubic vertex-transitive
bipartite graphs `G` of girth at least `10` (`¬ C_{2m+1}`, `¬ C4`, `¬ C6`, `¬ C8`), even order
`|V| ≥ 66` (`|V| ≠ 2^k`, `|V| ≠ 2p`), and no transitive-commuting involution.

Assuming `¬ cycleGraph 16 ⊑ G` (otherwise `k = 4` immediately satisfies the target), this reduction
proves four unconditional structural theorems in Lean 4 and splits the remaining branch into
exact girth `10` (`H1`) and girth at least `12` (`H2`):

1. **Canonical `3`-matching normal form and universal short-word/commutation freeness**:
   By Hall's Marriage Theorem applied three times to the cubic bipartition `V = L ⊔ R`, `G` is
   isomorphic (`G₀ ≃g G`) to the canonical bipartite `3`-matching graph `G₀` on `Bool × Fin m`
   (`|V| = 2m`, `m ≠ 2^j`, `¬ m.Prime`) with matchings `1`, `p`, `q : Equiv.Perm (Fin m)`.
   Every closed locally non-backtracking walk of length `3 ≤ L ≤ 9` yields an even simple cycle of
   length `4`, `6`, or `8`, forcing `p (q x) ≠ q (p x)`, `p (q⁻¹ x) ≠ q⁻¹ (p x)`, and
   `h^[r] x ≠ x` for all `h ∈ {p, q, p⁻¹ * q}`, `1 ≤ r ≤ 4`, and `x : Fin m`.
2. **Closed `16`-walk simplicity, class-`2` nilpotent elimination, and metabelian square exclusion**:
   In any bipartite `{C4, C6, C8}`-free graph, every closed locally non-backtracking walk of length
   `16` is automatically injective (`cycleGraph 16 ⊑ G₀`), since any vertex repetition produces a
   simple cycle of length `d ≤ 16 / 2 = 8`. Applying this to the `16`-step Heisenberg identity
   eliminates `Commute p ⁅p, q⁆ ∧ Commute q ⁅p, q⁆`, and applying it to `S₃`-permuted `16`-step
   metabelian involution words proves that for every abelian subgroup `N ≤ ⟨p, q⟩` containing all
   commutators `⁅u, v⁆`, none of `p^2`, `q^2`, `(p⁻¹ * q)^2` belongs to `N`.
3. **Depth-`5` sphere-intersection bound `44 ≤ m` (`88 ≤ |V|`) at girth `10`**:
   Around `(false, 0)`, the odd-distance spheres `S₁` (`3` vertices) and `S₃` (`12` vertices) are
   disjoint from the three depth-`5` branch sets `M₀, M₁, M₂` (`|Mᵢ| = 16`, split into half-branches
   `M_{i, false}, M_{i, true}` of size `8`). Every cell `M_{i, a} ∩ M_{j, b}` (`i ≠ j`) has size at
   most `4`, and any two diagonal nonempty cells `M_{i, a} ∩ M_{j, b}` and `M_{i, !a} ∩ M_{j, !b}`
   concatenate into a closed locally non-backtracking `16`-walk (`cycleGraph 16 ⊑ G₀`). Excluding
   diagonal pairs forces `|M₀ ∪ M₁ ∪ M₂| ≥ 28`, hence `m ≥ 3 + 12 + 28 = 43`; since `43` is prime
   (`|V| ≠ 2 · 43`), `44 ≤ m` (`88 ≤ |V|`), eliminating all `(3, 10)`-cages on `70` vertices and
   all orders `66 ≤ |V| ≤ 86`.
4. **Depth-`5` Moore bound `63 ≤ m` (`126 ≤ |V|`) at girth `≥ 12`**:
   When `¬ cycleGraph 10 ⊑ G₀`, no closed locally non-backtracking walk of length `≤ 10` exists, so
   all `3 + 12 + 48 = 63` odd-depth non-backtracking paths of lengths `1, 3, 5` from `(false, 0)`
   land at pairwise distinct `true`-vertices, proving `63 ≤ m` (`126 ≤ |V|`).
-/

namespace OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1

open SimpleGraph Finset Function

/-- Exact girth-`10` branch (`cycleGraph 10 ⊑ G`, `44 ≤ m`, i.e. `88 ≤ |V|`) in canonical
`3`-matching normal form `(1, p, q)` on `Bool × Fin m` with universal decagon coverage, universal
non-commutation, short-period freeness, non-class-`2`-nilpotency, and metabelian square exclusion. -/
def H1 : Prop :=
  ∀ (m : ℕ) (p q : Equiv.Perm (Fin m)),
    let G : SimpleGraph (Bool × Fin m) :=
      SimpleGraph.fromRel (fun u v =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
    let K : Subgroup (Equiv.Perm (Fin m)) :=
      Subgroup.closure ({p, q} : Set (Equiv.Perm (Fin m)))
    44 ≤ m →
    (∀ j : ℕ, m ≠ 2 ^ j) →
    ¬ m.Prime →
    G.Connected →
    (∀ u v : Bool × Fin m, ∃ φ : G ≃g G, φ u = v) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ¬ cycleGraph 4 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    cycleGraph 10 ⊑ G →
    (∀ v : Bool × Fin m, ∃ c : (cycleGraph 10).Copy G, c 0 = v) →
    (∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    (∀ x : Fin m, p (q x) ≠ q (p x) ∧ p (q⁻¹ x) ≠ q⁻¹ (p x)) →
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ x : Fin m,
      (p^[r]) x ≠ x ∧ (q^[r]) x ≠ x ∧ ((p⁻¹ * q)^[r]) x ≠ x) →
    (∀ x y : Fin m, ∃ g ∈ K, g x = y) →
    ¬ (Commute p (p * q * p⁻¹ * q⁻¹) ∧ Commute q (p * q * p⁻¹ * q⁻¹)) →
    (∀ N : Subgroup K, (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      (∀ u v : K, u * v * u⁻¹ * v⁻¹ ∈ N) →
      ∀ g ∈ ({p, q, p⁻¹ * q} : Set (Equiv.Perm (Fin m))), ∀ hg : g ∈ K,
        (⟨g, hg⟩ : K) ^ 2 ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

/-- Girth-`≥ 12` branch (`¬ cycleGraph 10 ⊑ G`, `63 ≤ m`, i.e. `126 ≤ |V|`) in canonical
`3`-matching normal form `(1, p, q)` on `Bool × Fin m` with universal non-commutation, short-period
freeness, non-class-`2`-nilpotency, and metabelian square exclusion. -/
def H2 : Prop :=
  ∀ (m : ℕ) (p q : Equiv.Perm (Fin m)),
    let G : SimpleGraph (Bool × Fin m) :=
      SimpleGraph.fromRel (fun u v =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
    let K : Subgroup (Equiv.Perm (Fin m)) :=
      Subgroup.closure ({p, q} : Set (Equiv.Perm (Fin m)))
    63 ≤ m →
    (∀ j : ℕ, m ≠ 2 ^ j) →
    ¬ m.Prime →
    G.Connected →
    (∀ u v : Bool × Fin m, ∃ φ : G ≃g G, φ u = v) →
    (¬ ∃ σ : G ≃g G, σ ≠ 1 ∧ (∀ x, σ (σ x) = x) ∧
      (∀ x y, ∃ g : G ≃g G, g x = y ∧ ∀ z, g (σ z) = σ (g z))) →
    ¬ cycleGraph 4 ⊑ G →
    ¬ cycleGraph 6 ⊑ G →
    ¬ cycleGraph 8 ⊑ G →
    ¬ cycleGraph 10 ⊑ G →
    (∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) →
    (∀ x : Fin m, p (q x) ≠ q (p x) ∧ p (q⁻¹ x) ≠ q⁻¹ (p x)) →
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ x : Fin m,
      (p^[r]) x ≠ x ∧ (q^[r]) x ≠ x ∧ ((p⁻¹ * q)^[r]) x ≠ x) →
    (∀ x y : Fin m, ∃ g ∈ K, g x = y) →
    ¬ (Commute p (p * q * p⁻¹ * q⁻¹) ∧ Commute q (p * q * p⁻¹ * q⁻¹)) →
    (∀ N : Subgroup K, (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      (∀ u v : K, u * v * u⁻¹ * v⁻¹ ∈ N) →
      ∀ g ∈ ({p, q, p⁻¹ * q} : Set (Equiv.Perm (Fin m))), ∀ hg : g ∈ K,
        (⟨g, hg⟩ : K) ^ 2 ∉ N) →
    ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ G

open scoped Classical

section HallNormalization

private lemma regular_hall {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) [DecidableRel R]
    {d : ℕ} (hd : 0 < d)
    (hrow : ∀ x, (univ.filter (R x)).card = d)
    (hcol : ∀ y, (univ.filter (fun x => R x y)).card = d) :
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, R x (f x) := by
  let B := fun x => univ.filter (R x)
  suffices hall : ∀ s : Finset X, s.card ≤ (s.biUnion B).card by
    obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective B).mp hall
    exact ⟨f, hinj, fun x => (mem_filter.mp (hf x)).2⟩
  intro s
  have total := sum_card_eq_sum_biUnion_card B s
  have le : ∀ y, (s.filter fun x => y ∈ B x).card ≤ d := by
    intro y
    rw [← hcol y]
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (mem_filter.mp hx).2).2⟩
  have bound := sum_le_sum (s := s.biUnion B) (fun y _ => le y)
  have hrow' (x : X) : (B x).card = d := hrow x
  simp only [hrow', sum_const, smul_eq_mul] at total
  have same (y : Y) : (univ.filter fun x => x ∈ s ∧ y ∈ B x) = s.filter (fun x => y ∈ B x) := by
    ext
    simp
  simp_rw [same] at total
  rw [sum_const, smul_eq_mul, ← total] at bound
  exact Nat.le_of_mul_le_mul_right bound hd

private lemma regular_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) [DecidableRel R]
    {d : ℕ} (hd : 0 < d)
    (hrow : ∀ x, (univ.filter (R x)).card = d)
    (hcol : ∀ y, (univ.filter (fun x => R x y)).card = d) :
    ∃ f : X ≃ Y, ∀ x, R x (f x) := by
  obtain ⟨f, hf, hR⟩ := regular_hall R hd hrow hcol
  obtain ⟨g, hg, _⟩ := regular_hall (fun y x => R x y) hd hcol hrow
  have hcard := Nat.le_antisymm (Fintype.card_le_of_injective f hf)
    (Fintype.card_le_of_injective g hg)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, hcard⟩), hR⟩

private lemma remove_matching {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) [DecidableRel R] (f : X ≃ Y) (hf : ∀ x, R x (f x))
    (d : ℕ)
    (hrow : ∀ x, (univ.filter (R x)).card = d + 1)
    (hcol : ∀ y, (univ.filter (fun x => R x y)).card = d + 1) :
    (∀ x, (univ.filter fun y => R x y ∧ y ≠ f x).card = d) ∧
    (∀ y, (univ.filter fun x => R x y ∧ y ≠ f x).card = d) := by
  constructor
  · intro x
    have h : (univ.filter fun y => R x y ∧ y ≠ f x) = (univ.filter (R x)).erase (f x) := by
      ext
      simp [and_comm]
    rw [h, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hf x⟩), hrow]
    omega
  · intro y
    have h : (univ.filter fun x => R x y ∧ y ≠ f x) =
        (univ.filter fun x => R x y).erase (f.symm y) := by
      ext x
      simp [ne_comm, Equiv.eq_symm_apply, and_comm]
    rw [h, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, by simpa using hf (f.symm y)⟩), hcol]
    omega

private lemma cubic_matchings {X Y : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Prop) [DecidableRel R]
    (hrow : ∀ x, (univ.filter (R x)).card = 3)
    (hcol : ∀ y, (univ.filter (fun x => R x y)).card = 3) :
    ∃ f g h : X ≃ Y, ∀ x, R x (f x) ∧ R x (g x) ∧ R x (h x) ∧
      g x ≠ f x ∧ h x ≠ f x ∧ h x ≠ g x := by
  obtain ⟨f, hf⟩ := regular_equiv R (by decide : 0 < 3) hrow hcol
  obtain ⟨r, c⟩ := remove_matching R f hf 2 hrow hcol
  let S := fun x y => R x y ∧ y ≠ f x
  obtain ⟨g, hg⟩ := regular_equiv S (by decide : 0 < 2) r c
  obtain ⟨r', c'⟩ := remove_matching S g hg 1 r c
  obtain ⟨h, hh⟩ := regular_equiv (fun x y => S x y ∧ y ≠ g x) (by decide : 0 < 1) r' c'
  exact ⟨f, g, h, fun x => ⟨hf x, (hg x).1, (hh x).1.1, (hg x).2, (hh x).1.2, (hh x).2⟩⟩

private lemma count_side {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] (x : V) (h : ∀ y, G.Adj x y → y ∈ S) :
    (univ.filter (fun y : S => G.Adj x y.val)).card = G.degree x := by
  rw [← card_neighborFinset_eq_degree]
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact (G.mem_neighborFinset x y.val).mpr (mem_filter.mp hy).2
  · intro a _ b _ e
    exact Subtype.ext e
  · intro y hy
    have adj := (G.mem_neighborFinset x y).mp hy
    exact ⟨⟨y, h y adj⟩, mem_filter.mpr ⟨mem_univ _, adj⟩, rfl⟩

private lemma cubic_bipartite_iso_normal_form {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hconn : G.Connected) (hbip : G.IsBipartite) (hdeg : ∀ v, G.degree v = 3) :
    ∃ (m : ℕ) (p q : Equiv.Perm (Fin m)),
      Fintype.card V = 2 * m ∧
      (∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) ∧
      Nonempty ((SimpleGraph.fromRel (fun u v : Bool × Fin m =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) ≃g G) := by
  obtain ⟨L, R, b⟩ := hbip.exists_isBipartiteWith
  obtain ⟨v₀⟩ := hconn.nonempty
  have hpos₀ : 0 < (G.neighborFinset v₀).card := by
    rw [card_neighborFinset_eq_degree, hdeg v₀]
    decide
  obtain ⟨w₀, hw₀⟩ := card_pos.mp hpos₀
  have hL_ne : Nonempty L := by
    rcases b.mem_of_adj ((G.mem_neighborFinset v₀ w₀).mp hw₀) with hv | hv
    · exact ⟨⟨v₀, hv.1⟩⟩
    · exact ⟨⟨w₀, hv.2⟩⟩
  let r := fun (x : L) (y : R) => G.Adj x.val y.val
  have row (x : L) : (univ.filter (r x)).card = 3 :=
    (count_side G R x.val fun _ adj => b.mem_of_mem_adj x.property adj).trans (hdeg x.val)
  have col (y : R) : (univ.filter (fun x => r x y)).card = 3 := by
    have t := count_side G L y.val (fun _ adj => b.symm.mem_of_mem_adj y.property adj)
    simpa only [r, G.adj_comm y.val] using t.trans (hdeg y.val)
  obtain ⟨a, d, e, he⟩ := cubic_matchings r row col
  let m : ℕ := Fintype.card L
  let eL : Fin m ≃ L := (Fintype.equivFin L).symm
  have : Nonempty (Fin m) := eL.nonempty_congr.mpr hL_ne
  let p : Equiv.Perm (Fin m) := eL.trans ((d.trans a.symm).trans eL.symm)
  let q : Equiv.Perm (Fin m) := eL.trans ((e.trans a.symm).trans eL.symm)
  let fn : Bool × Fin m → V := fun z => if z.1 then (a (eL z.2)).val else (eL z.2).val
  have fn_inj : Function.Injective fn := by
    rintro ⟨i, x⟩ ⟨j, y⟩ hij
    cases i <;> cases j <;> simp [fn] at hij ⊢
    · exact eL.injective (Subtype.ext hij)
    · exact (Set.disjoint_left.mp b.disjoint (eL x).property (hij ▸ (a (eL y)).property)).elim
    · exact (Set.disjoint_left.mp b.disjoint (eL y).property (hij ▸ (a (eL x)).property)).elim
    · exact eL.injective (a.injective (Subtype.ext hij))
  have fn_surj : Function.Surjective fn := by
    intro v
    have hpos : 0 < (G.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree, hdeg v]
      decide
    obtain ⟨w, hw⟩ := card_pos.mp hpos
    rcases b.mem_of_adj ((G.mem_neighborFinset v w).mp hw) with hv | hv
    · exact ⟨(false, eL.symm ⟨v, hv.1⟩), by simp [fn]⟩
    · refine ⟨(true, eL.symm (a.symm ⟨v, hv.1⟩)), ?_⟩
      simp [fn]
  let eqv : Bool × Fin m ≃ V := Equiv.ofBijective fn ⟨fn_inj, fn_surj⟩
  have hcard : Fintype.card V = 2 * m := by
    calc Fintype.card V = Fintype.card (Bool × Fin m) := (Fintype.card_congr eqv).symm
      _ = 2 * m := by simp [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
  have hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x := by
    intro x
    obtain ⟨_, _, _, hda, hea, hed⟩ := he (eL x)
    refine ⟨?_, ?_, ?_⟩
    · intro hp
      have h1 : a.symm (d (eL x)) = eL x := eL.symm.injective (by simpa [p] using hp)
      exact hda (a.symm_apply_eq.mp h1)
    · intro hq
      have h1 : a.symm (e (eL x)) = eL x := eL.symm.injective (by simpa [q] using hq)
      exact hea (a.symm_apply_eq.mp h1)
    · intro hpq
      have h1 : a.symm (d (eL x)) = a.symm (e (eL x)) :=
        eL.symm.injective (by simpa [p, q] using hpq)
      exact hed (a.symm.injective h1).symm
  have hadj_fp : ∀ x : Fin m,
      G.Adj (eqv (false, x)) (eqv (true, x)) ∧
      G.Adj (eqv (false, x)) (eqv (true, p x)) ∧
      G.Adj (eqv (false, x)) (eqv (true, q x)) := by
    intro x
    obtain ⟨ha, hd, he', _, _, _⟩ := he (eL x)
    refine ⟨ha, ?_, ?_⟩
    · change G.Adj (eL x).val (a (eL (eL.symm (a.symm (d (eL x)))))).val
      simpa using hd
    · change G.Adj (eL x).val (a (eL (eL.symm (a.symm (e (eL x)))))).val
      simpa using he'
  refine ⟨m, p, q, hcard, hsep, ⟨⟨eqv, ?_⟩⟩⟩
  intro u v
  constructor
  · intro hadjG
    rcases u with ⟨bu, xu⟩
    rcases v with ⟨bv, xv⟩
    cases bu <;> cases bv
    · exfalso
      have hmem := b.mem_of_adj hadjG
      rcases hmem with ⟨_, hR⟩ | ⟨hR, _⟩
      · exact Set.disjoint_left.mp b.disjoint (eL xv).property hR
      · exact Set.disjoint_left.mp b.disjoint (eL xu).property hR
    · refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
      let S3 : Finset V := {eqv (true, xu), eqv (true, p xu), eqv (true, q xu)}
      have hsub : S3 ⊆ G.neighborFinset (eqv (false, xu)) := by
        intro z hz
        simp only [S3, mem_insert, mem_singleton] at hz
        rw [G.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (hadj_fp xu).1
        · exact (hadj_fp xu).2.1
        · exact (hadj_fp xu).2.2
      obtain ⟨hp0, hq0, hpq0⟩ := hsep xu
      have hne01 : eqv (true, xu) ≠ eqv (true, p xu) :=
        fun h => hp0 (Prod.mk.inj (eqv.injective h)).2.symm
      have hne02 : eqv (true, xu) ≠ eqv (true, q xu) :=
        fun h => hq0 (Prod.mk.inj (eqv.injective h)).2.symm
      have hne12 : eqv (true, p xu) ≠ eqv (true, q xu) :=
        fun h => hpq0 (Prod.mk.inj (eqv.injective h)).2
      have hcardS3 : S3.card = 3 := by
        simp [S3, hne01, hne02, hne12]
      have heqS : S3 = G.neighborFinset (eqv (false, xu)) :=
        eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg, hcardS3])
      have hmemS : eqv (true, xv) ∈ S3 := by
        rw [heqS, G.mem_neighborFinset]
        exact hadjG
      simp only [S3, mem_insert, mem_singleton] at hmemS
      rcases hmemS with h | h | h
      · exact Or.inl (Prod.mk.inj (eqv.injective h)).2
      · exact Or.inr (Or.inl (Prod.mk.inj (eqv.injective h)).2)
      · exact Or.inr (Or.inr (Prod.mk.inj (eqv.injective h)).2)
    · refine ⟨by simp, Or.inr ⟨rfl, rfl, ?_⟩⟩
      let S3 : Finset V := {eqv (true, xv), eqv (true, p xv), eqv (true, q xv)}
      have hsub : S3 ⊆ G.neighborFinset (eqv (false, xv)) := by
        intro z hz
        simp only [S3, mem_insert, mem_singleton] at hz
        rw [G.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        · exact (hadj_fp xv).1
        · exact (hadj_fp xv).2.1
        · exact (hadj_fp xv).2.2
      obtain ⟨hp0, hq0, hpq0⟩ := hsep xv
      have hne01 : eqv (true, xv) ≠ eqv (true, p xv) :=
        fun h => hp0 (Prod.mk.inj (eqv.injective h)).2.symm
      have hne02 : eqv (true, xv) ≠ eqv (true, q xv) :=
        fun h => hq0 (Prod.mk.inj (eqv.injective h)).2.symm
      have hne12 : eqv (true, p xv) ≠ eqv (true, q xv) :=
        fun h => hpq0 (Prod.mk.inj (eqv.injective h)).2
      have hcardS3 : S3.card = 3 := by
        simp [S3, hne01, hne02, hne12]
      have heqS : S3 = G.neighborFinset (eqv (false, xv)) :=
        eq_of_subset_of_card_le hsub (by rw [card_neighborFinset_eq_degree, hdeg, hcardS3])
      have hmemS : eqv (true, xu) ∈ S3 := by
        rw [heqS, G.mem_neighborFinset]
        exact hadjG.symm
      simp only [S3, mem_insert, mem_singleton] at hmemS
      rcases hmemS with h | h | h
      · exact Or.inl (Prod.mk.inj (eqv.injective h)).2
      · exact Or.inr (Or.inl (Prod.mk.inj (eqv.injective h)).2)
      · exact Or.inr (Or.inr (Prod.mk.inj (eqv.injective h)).2)
    · exfalso
      have hmem := b.mem_of_adj hadjG
      rcases hmem with ⟨hL, _⟩ | ⟨_, hL⟩
      · exact Set.disjoint_left.mp b.disjoint hL (a (eL xu)).property
      · exact Set.disjoint_left.mp b.disjoint hL (a (eL xv)).property
  · intro hadj0
    rcases u with ⟨bu, xu⟩
    rcases v with ⟨bv, xv⟩
    rcases hadj0.2 with ⟨hu, hv, he⟩ | ⟨hv, hu, he⟩
    · cases bu <;> cases bv <;> try simp at hu hv
      dsimp at he
      rcases he with h | h | h <;> rw [h]
      · exact (hadj_fp xu).1
      · exact (hadj_fp xu).2.1
      · exact (hadj_fp xu).2.2
    · cases bu <;> cases bv <;> try simp at hu hv
      dsimp at he
      rcases he with h | h | h <;> rw [h]
      · exact (hadj_fp xv).1.symm
      · exact (hadj_fp xv).2.1.symm
      · exact (hadj_fp xv).2.2.symm

end HallNormalization

section NonBacktrackingEngine

private lemma copy_cycle_of_injective {W : Type*} {H : SimpleGraph W}
    {d : ℕ} (hd : 3 ≤ d) (w : Fin d → W) (hinj : Function.Injective w)
    (hnext : ∀ i : Fin d, H.Adj (w i) (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    cycleGraph d ⊑ H := by
  let : NeZero d := ⟨by omega⟩
  have pos : 1 < d := by omega
  have next' (i : Fin d) : H.Adj (w i) (w (i + 1)) := by
    have hval : (i + 1 : Fin d) = ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt pos]
    rw [hval]
    exact hnext i
  refine ⟨⟨⟨w, ?_⟩, hinj⟩⟩
  intro i j adj
  have diff : i - j = 1 ∨ j - i = 1 := by
    simpa only [Fin.ext_iff, Fin.val_one', Nat.mod_eq_of_lt pos] using cycleGraph_adj'.mp adj
  rcases diff with h | h
  · have eq : i = j + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using (next' j).symm
  · have eq : j = i + 1 := by simpa [add_comm] using sub_eq_iff_eq_add.mp h
    simpa only [eq] using next' i

private lemma even_of_bipartite_closed_walk {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ ⦃a b⦄, H.Adj a b → col a ≠ col b)
    {d : ℕ} (hd : 1 ≤ d) (w : Fin d → W)
    (hnext : ∀ i : Fin d, H.Adj (w i) (w ⟨(i.1 + 1) % d, Nat.mod_lt _ (by omega)⟩)) :
    Even d := by
  have hnot : ∀ ⦃a b⦄, H.Adj a b → col b = !(col a) := by
    intro a b hadj
    have hne := hcol hadj
    cases ha : col a <;> cases hb : col b <;> simp_all
  have hpar : ∀ (k : ℕ) (hk : k < d),
      col (w ⟨k, hk⟩) = if k % 2 = 0 then col (w ⟨0, hd⟩) else !(col (w ⟨0, hd⟩)) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk1
      have hk : k < d := by omega
      have hstep := hnext ⟨k, hk⟩
      have hmod : (k + 1) % d = k + 1 := Nat.mod_eq_of_lt hk1
      have heq : (⟨(k + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨k + 1, hk1⟩ := by
        ext
        exact hmod
      rw [heq] at hstep
      rw [hnot hstep, ih hk]
      by_cases he : k % 2 = 0
      · have ho : (k + 1) % 2 ≠ 0 := by omega
        simp [he, ho]
      · have he1 : (k + 1) % 2 = 0 := by omega
        simp [he, he1]
  by_contra hodd
  have hd_mod : d % 2 = 1 := by
    rcases Nat.even_or_odd d with hev | hod
    · exact (hodd hev).elim
    · obtain ⟨k, rfl⟩ := hod
      omega
  have hlast : (d - 1) % 2 = 0 := by omega
  have hc_last : col (w ⟨d - 1, by omega⟩) = col (w ⟨0, hd⟩) := by
    simpa [hlast] using hpar (d - 1) (by omega)
  have hstep_last := hnext ⟨d - 1, by omega⟩
  have hwrap : (⟨(d - 1 + 1) % d, Nat.mod_lt _ (by omega)⟩ : Fin d) = ⟨0, hd⟩ := by
    ext
    have h1 : d - 1 + 1 = d := by omega
    simp [h1]
  rw [hwrap] at hstep_last
  exact hcol hstep_last hc_last

/-- Master cycle extraction from any closed locally non-backtracking walk in a bipartite graph:
either `v` is already a simple `L`-cycle (`Even L`), or a non-injective collision yields an even
simple cycle of length `4 ≤ d ≤ L / 2`. -/
private lemma closed_nbt_walk_dichotomy {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ ⦃a b⦄, H.Adj a b → col a ≠ col b)
    {L : ℕ} (hL : 3 ≤ L) (v : Fin L → W)
    (hadj : ∀ i : Fin L, H.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hnbt : ∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) :
    (Function.Injective v ∧ Even L ∧ cycleGraph L ⊑ H) ∨
    (∃ d : ℕ, 4 ≤ d ∧ d ≤ L / 2 ∧ Even d ∧ cycleGraph d ⊑ H) := by
  by_cases hinj : Function.Injective v
  · exact Or.inl ⟨hinj, even_of_bipartite_closed_walk col hcol (by omega) v hadj,
      copy_cycle_of_injective hL v hinj hadj⟩
  · right
    have hex_pair : ∃ i j : Fin L, i ≠ j ∧ v i = v j := by
      by_contra hall
      exact hinj (fun i j hij => by_contra fun hne => hall ⟨i, j, hne, hij⟩)
    obtain ⟨i₁, j₁, hne₁, hv₁⟩ := hex_pair
    have hex_arc : ∃ d : ℕ, 1 ≤ d ∧ d ≤ L / 2 ∧
        ∃ i : Fin L, v ⟨(i.1 + d) % L, Nat.mod_lt _ (by omega)⟩ = v i := by
      by_cases hij : i₁.1 < j₁.1
      · let d₁ := j₁.1 - i₁.1
        let d₂ := L - d₁
        by_cases hd₁ : d₁ ≤ L / 2
        · refine ⟨d₁, by omega, hd₁, i₁, ?_⟩
          have hm : (i₁.1 + d₁) % L = j₁.1 := by
            have hs : i₁.1 + d₁ = j₁.1 := by omega
            rw [hs, Nat.mod_eq_of_lt j₁.2]
          have hfin : (⟨(i₁.1 + d₁) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j₁ := Fin.ext hm
          rw [hfin]
          exact hv₁.symm
        · refine ⟨d₂, by omega, by omega, j₁, ?_⟩
          have hm : (j₁.1 + d₂) % L = i₁.1 := by
            have hs : j₁.1 + d₂ = i₁.1 + L := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt i₁.2]
          have hfin : (⟨(j₁.1 + d₂) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i₁ := Fin.ext hm
          rw [hfin]
          exact hv₁
      · have hji : j₁.1 < i₁.1 := by
          have hval_ne : i₁.1 ≠ j₁.1 := fun h => hne₁ (Fin.ext h)
          omega
        let d₁ := i₁.1 - j₁.1
        let d₂ := L - d₁
        by_cases hd₁ : d₁ ≤ L / 2
        · refine ⟨d₁, by omega, hd₁, j₁, ?_⟩
          have hm : (j₁.1 + d₁) % L = i₁.1 := by
            have hs : j₁.1 + d₁ = i₁.1 := by omega
            rw [hs, Nat.mod_eq_of_lt i₁.2]
          have hfin : (⟨(j₁.1 + d₁) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i₁ := Fin.ext hm
          rw [hfin]
          exact hv₁
        · refine ⟨d₂, by omega, by omega, i₁, ?_⟩
          have hm : (i₁.1 + d₂) % L = j₁.1 := by
            have hs : i₁.1 + d₂ = j₁.1 + L := by omega
            rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt j₁.2]
          have hfin : (⟨(i₁.1 + d₂) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j₁ := Fin.ext hm
          rw [hfin]
          exact hv₁.symm
    let d₀ := Nat.find hex_arc
    obtain ⟨hd1, hd_half, i₀, hi₀⟩ := Nat.find_spec hex_arc
    change v ⟨(i₀.1 + d₀) % L, Nat.mod_lt _ (by omega)⟩ = v i₀ at hi₀
    have hd_ne1 : d₀ ≠ 1 := by
      intro h1
      have hfin : (⟨(i₀.1 + d₀) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i₀.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [h1]
      exact (hadj i₀).ne (hfin ▸ hi₀).symm
    have hd_ne2 : d₀ ≠ 2 := by
      intro h2
      have hfin : (⟨(i₀.1 + d₀) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i₀.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
        ext
        simp [h2]
      exact hnbt i₀ (hfin ▸ hi₀).symm
    have hd3 : 3 ≤ d₀ := by omega
    let w : Fin d₀ → W := fun a => v ⟨(i₀.1 + a.1) % L, Nat.mod_lt _ (by omega)⟩
    have hw_inj : Function.Injective w := by
      intro a b hab
      by_contra hne
      have hlt_or : a.1 < b.1 ∨ b.1 < a.1 := by
        have hv_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
        omega
      rcases hlt_or with hlt | hlt
      · let d' := b.1 - a.1
        have hd'_lt : d' < d₀ := by omega
        refine Nat.find_min hex_arc hd'_lt ⟨by omega, by omega,
          ⟨(i₀.1 + a.1) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
        have hm : ((i₀.1 + a.1) % L + d') % L = (i₀.1 + b.1) % L := by
          rw [Nat.mod_add_mod]
          congr 1
          omega
        have hfin : (⟨((i₀.1 + a.1) % L + d') % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i₀.1 + b.1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hm
        rw [hfin]
        exact hab.symm
      · let d' := a.1 - b.1
        have hd'_lt : d' < d₀ := by omega
        refine Nat.find_min hex_arc hd'_lt ⟨by omega, by omega,
          ⟨(i₀.1 + b.1) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
        have hm : ((i₀.1 + b.1) % L + d') % L = (i₀.1 + a.1) % L := by
          rw [Nat.mod_add_mod]
          congr 1
          omega
        have hfin : (⟨((i₀.1 + b.1) % L + d') % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i₀.1 + a.1) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hm
        rw [hfin]
        exact hab
    have hw_next : ∀ a : Fin d₀, H.Adj (w a) (w ⟨(a.1 + 1) % d₀, Nat.mod_lt _ (by omega)⟩) := by
      intro a
      have hstep := hadj ⟨(i₀.1 + a.1) % L, Nat.mod_lt _ (by omega)⟩
      have hm1 : ((i₀.1 + a.1) % L + 1) % L = (i₀.1 + (a.1 + 1)) % L := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      have hfin1 : (⟨((i₀.1 + a.1) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
          ⟨(i₀.1 + (a.1 + 1)) % L, Nat.mod_lt _ (by omega)⟩ := Fin.ext hm1
      rw [hfin1] at hstep
      by_cases ha_last : a.1 + 1 < d₀
      · have hmod_a : (a.1 + 1) % d₀ = a.1 + 1 := Nat.mod_eq_of_lt ha_last
        simpa only [w, hmod_a] using hstep
      · have ha_eq : a.1 + 1 = d₀ := by omega
        have hmod_a : (a.1 + 1) % d₀ = 0 := by simp [ha_eq]
        have hfin_end : (⟨(i₀.1 + (a.1 + 1)) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
            ⟨(i₀.1 + d₀) % L, Nat.mod_lt _ (by omega)⟩ := by
          ext
          simp [ha_eq]
        rw [hfin_end, hi₀] at hstep
        have hw0 : w ⟨(a.1 + 1) % d₀, Nat.mod_lt _ (by omega)⟩ = v i₀ := by
          dsimp only [w]
          congr 1
          ext
          simp [hmod_a, Nat.mod_eq_of_lt i₀.2]
        rwa [hw0]
    have hev : Even d₀ := even_of_bipartite_closed_walk col hcol (by omega) w hw_next
    have hd4 : 4 ≤ d₀ := by
      obtain ⟨k, hk⟩ := hev
      omega
    exact ⟨d₀, hd4, hd_half, hev, copy_cycle_of_injective hd3 w hw_inj hw_next⟩

private lemma no_closed_nbt_walk_le_9 {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ ⦃a b⦄, H.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ H) (hc6 : ¬ cycleGraph 6 ⊑ H) (hc8 : ¬ cycleGraph 8 ⊑ H)
    {L : ℕ} (hL3 : 3 ≤ L) (hL9 : L ≤ 9) (v : Fin L → W)
    (hadj : ∀ i : Fin L, H.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hnbt : ∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) : False := by
  rcases closed_nbt_walk_dichotomy col hcol hL3 v hadj hnbt with
    ⟨_, ⟨k, rfl⟩, hcyc⟩ | ⟨d, hd4, hd_half, ⟨k, rfl⟩, hcyc⟩
  · have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact hc4 hcyc
    · exact hc6 hcyc
    · exact hc8 hcyc
  · have hk : k = 2 := by omega
    subst hk
    exact hc4 hcyc

private lemma no_closed_nbt_walk_le_11 {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ ⦃a b⦄, H.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ H) (hc6 : ¬ cycleGraph 6 ⊑ H)
    (hc8 : ¬ cycleGraph 8 ⊑ H) (hc10 : ¬ cycleGraph 10 ⊑ H)
    {L : ℕ} (hL3 : 3 ≤ L) (hL11 : L ≤ 11) (v : Fin L → W)
    (hadj : ∀ i : Fin L, H.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩))
    (hnbt : ∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) : False := by
  rcases closed_nbt_walk_dichotomy col hcol hL3 v hadj hnbt with
    ⟨_, ⟨k, rfl⟩, hcyc⟩ | ⟨d, hd4, hd_half, ⟨k, rfl⟩, hcyc⟩
  · have hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hk with rfl | rfl | rfl | rfl
    · exact hc4 hcyc
    · exact hc6 hcyc
    · exact hc8 hcyc
    · exact hc10 hcyc
  · have hk : k = 2 := by omega
    subst hk
    exact hc4 hcyc

private lemma c16_of_closed_nbt_walk_16 {W : Type*} {H : SimpleGraph W}
    (col : W → Bool) (hcol : ∀ ⦃a b⦄, H.Adj a b → col a ≠ col b)
    (hc4 : ¬ cycleGraph 4 ⊑ H) (hc6 : ¬ cycleGraph 6 ⊑ H) (hc8 : ¬ cycleGraph 8 ⊑ H)
    (v : Fin 16 → W)
    (hadj : ∀ i : Fin 16, H.Adj (v i) (v ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩))
    (hnbt : ∀ i : Fin 16, v i ≠ v ⟨(i.1 + 2) % 16, Nat.mod_lt _ (by decide)⟩) :
    cycleGraph 16 ⊑ H := by
  rcases closed_nbt_walk_dichotomy col hcol (by decide : 3 ≤ 16) v hadj hnbt with
    ⟨_, _, hcyc⟩ | ⟨d, hd4, hd_half, ⟨k, rfl⟩, hcyc⟩
  · exact hcyc
  · have hk : k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases hk with rfl | rfl | rfl
    · exact (hc4 hcyc).elim
    · exact (hc6 hcyc).elim
    · exact (hc8 hcyc).elim

/-- Uniqueness of open locally non-backtracking paths of total length `r + t ≤ B` when `H` has no
closed locally non-backtracking walk of length `3 ≤ L ≤ B`. -/
private lemma open_nbt_paths_unique {W : Type*} {H : SimpleGraph W}
    (B : ℕ)
    (hno_closed : ∀ (L : ℕ) (hL3 : 3 ≤ L), L ≤ B →
      ∀ (v : Fin L → W),
        (∀ i : Fin L, H.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
        (∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) → False) :
    ∀ (S : ℕ) {r t : ℕ}, r + t = S → S ≤ B →
      ∀ (p₁ p₂ : ℕ → W),
        p₁ 0 = p₂ 0 →
        p₁ r = p₂ t →
        (∀ k, k < r → H.Adj (p₁ k) (p₁ (k + 1))) →
        (∀ k, k + 2 ≤ r → p₁ k ≠ p₁ (k + 2)) →
        (∀ k, k < t → H.Adj (p₂ k) (p₂ (k + 1))) →
        (∀ k, k + 2 ≤ t → p₂ k ≠ p₂ (k + 2)) →
        r = t ∧ ∀ k, k ≤ r → p₁ k = p₂ k := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro r t hsum hSB p₁ p₂ h0 hrt hadj₁ hnbt₁ hadj₂ hnbt₂
    by_cases hr0 : r = 0
    · subst hr0
      by_cases ht0 : t = 0
      · subst ht0
        refine ⟨rfl, fun k hk => ?_⟩
        have hk0 : k = 0 := by omega
        rw [hk0]
        exact h0
      · exfalso
        have hp2_end : p₂ t = p₂ 0 := hrt.symm.trans h0
        by_cases ht1 : t = 1
        · subst ht1
          exact (hadj₂ 0 (by omega)).ne hp2_end.symm
        · by_cases ht2 : t = 2
          · subst ht2
            exact hnbt₂ 0 (by omega) hp2_end.symm
          · have ht3 : 3 ≤ t := by omega
            by_cases h1_end : p₂ 1 = p₂ (t - 1)
            · have hsub := ih (t - 2) (by omega) (r := t - 2) (t := 0) (by omega) (by omega)
                (fun k => p₂ (k + 1)) (fun _ => p₂ 1) rfl
                (by
                  have hsub1 : t - 2 + 1 = t - 1 := by omega
                  rw [hsub1]
                  exact h1_end.symm)
                (fun k hk => hadj₂ (k + 1) (by omega))
                (fun k hk => hnbt₂ (k + 1) (by omega))
                (fun _ hk => by omega)
                (fun _ hk => by omega)
              omega
            · refine hno_closed t ht3 (by omega) (fun i => p₂ i.1) ?_ ?_
              · intro i
                dsimp only []
                by_cases hi : i.1 + 1 < t
                · rw [Nat.mod_eq_of_lt hi]
                  exact hadj₂ i.1 i.2
                · have hieq : i.1 = t - 1 := by omega
                  have hmod : (i.1 + 1) % t = 0 := by
                    have hs : i.1 + 1 = t := by omega
                    simp [hs]
                  rw [hmod, hieq]
                  have hadj_last := hadj₂ (t - 1) (by omega)
                  have htsub : t - 1 + 1 = t := by omega
                  rwa [htsub, hp2_end] at hadj_last
              · intro i
                dsimp only []
                by_cases hi2 : i.1 + 2 < t
                · rw [Nat.mod_eq_of_lt hi2]
                  exact hnbt₂ i.1 (by omega)
                · by_cases hi1 : i.1 + 2 = t
                  · have hmod : (i.1 + 2) % t = 0 := by simp [hi1]
                    rw [hmod]
                    have hn := hnbt₂ i.1 (by omega)
                    rwa [hi1, hp2_end] at hn
                  · have hieq : i.1 = t - 1 := by omega
                    have hmod : (i.1 + 2) % t = 1 := by
                      have hs : i.1 + 2 = 1 + t := by omega
                      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < t)]
                    rw [hmod, hieq]
                    exact Ne.symm h1_end
    · by_cases ht0 : t = 0
      · subst ht0
        exfalso
        have hp1_end : p₁ r = p₁ 0 := hrt.trans h0.symm
        by_cases hr1 : r = 1
        · subst hr1
          exact (hadj₁ 0 (by omega)).ne hp1_end.symm
        · by_cases hr2 : r = 2
          · subst hr2
            exact hnbt₁ 0 (by omega) hp1_end.symm
          · have hr3 : 3 ≤ r := by omega
            by_cases h1_end : p₁ 1 = p₁ (r - 1)
            · have hsub := ih (r - 2) (by omega) (r := r - 2) (t := 0) (by omega) (by omega)
                (fun k => p₁ (k + 1)) (fun _ => p₁ 1) rfl
                (by
                  have hsub1 : r - 2 + 1 = r - 1 := by omega
                  rw [hsub1]
                  exact h1_end.symm)
                (fun k hk => hadj₁ (k + 1) (by omega))
                (fun k hk => hnbt₁ (k + 1) (by omega))
                (fun _ hk => by omega)
                (fun _ hk => by omega)
              omega
            · refine hno_closed r hr3 (by omega) (fun i => p₁ i.1) ?_ ?_
              · intro i
                dsimp only []
                by_cases hi : i.1 + 1 < r
                · rw [Nat.mod_eq_of_lt hi]
                  exact hadj₁ i.1 i.2
                · have hieq : i.1 = r - 1 := by omega
                  have hmod : (i.1 + 1) % r = 0 := by
                    have hs : i.1 + 1 = r := by omega
                    simp [hs]
                  rw [hmod, hieq]
                  have hadj_last := hadj₁ (r - 1) (by omega)
                  have hrsub : r - 1 + 1 = r := by omega
                  rwa [hrsub, hp1_end] at hadj_last
              · intro i
                dsimp only []
                by_cases hi2 : i.1 + 2 < r
                · rw [Nat.mod_eq_of_lt hi2]
                  exact hnbt₁ i.1 (by omega)
                · by_cases hi1 : i.1 + 2 = r
                  · have hmod : (i.1 + 2) % r = 0 := by simp [hi1]
                    rw [hmod]
                    have hn := hnbt₁ i.1 (by omega)
                    rwa [hi1, hp1_end] at hn
                  · have hieq : i.1 = r - 1 := by omega
                    have hmod : (i.1 + 2) % r = 1 := by
                      have hs : i.1 + 2 = 1 + r := by omega
                      rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < r)]
                    rw [hmod, hieq]
                    exact Ne.symm h1_end
      · have hr1_pos : 1 ≤ r := by omega
        have ht1_pos : 1 ≤ t := by omega
        by_cases hlast_eq : p₁ (r - 1) = p₂ (t - 1)
        · obtain ⟨heq_len, heq_fn⟩ := ih (r - 1 + (t - 1)) (by omega)
            (r := r - 1) (t := t - 1) rfl (by omega) p₁ p₂ h0 hlast_eq
            (fun k hk => hadj₁ k (by omega))
            (fun k hk => hnbt₁ k (by omega))
            (fun k hk => hadj₂ k (by omega))
            (fun k hk => hnbt₂ k (by omega))
          have hrt_len : r = t := by omega
          refine ⟨hrt_len, fun k hk => ?_⟩
          by_cases hkr : k ≤ r - 1
          · exact heq_fn k hkr
          · have hkeq : k = r := by omega
            subst hkeq hrt_len
            exact hrt
        · by_cases hfirst_eq : p₁ 1 = p₂ 1
          · obtain ⟨heq_len, heq_fn⟩ := ih (r - 1 + (t - 1)) (by omega)
              (r := r - 1) (t := t - 1) rfl (by omega)
              (fun k => p₁ (k + 1)) (fun k => p₂ (k + 1)) hfirst_eq
              (by
                have hr_s : r - 1 + 1 = r := by omega
                have ht_s : t - 1 + 1 = t := by omega
                rw [hr_s, ht_s]
                exact hrt)
              (fun k hk => hadj₁ (k + 1) (by omega))
              (fun k hk => hnbt₁ (k + 1) (by omega))
              (fun k hk => hadj₂ (k + 1) (by omega))
              (fun k hk => hnbt₂ (k + 1) (by omega))
            have hrt_len : r = t := by omega
            refine ⟨hrt_len, fun k hk => ?_⟩
            cases k with
            | zero => exact h0
            | succ k' => exact heq_fn k' (by omega)
          · exfalso
            have hS3 : 3 ≤ r + t := by
              by_contra hlt3
              have hr_one : r = 1 := by omega
              have ht_one : t = 1 := by omega
              subst hr_one ht_one
              exact hfirst_eq hrt
            let L := r + t
            let u : ℕ → W := fun k =>
              if k ≤ r then p₁ k else if k < r + t then p₂ (r + t - k) else p₁ (k - (r + t))
            let v : Fin L → W := fun i => u i.1
            have hv_step1 : ∀ i : Fin L, v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ = u (i.1 + 1) := by
              intro i
              change u ((i.1 + 1) % L) = u (i.1 + 1)
              by_cases hi : i.1 + 1 < L
              · rw [Nat.mod_eq_of_lt hi]
              · have hieq : i.1 + 1 = L := by omega
                have hmod : (i.1 + 1) % L = 0 := by simp [hieq]
                rw [hmod, hieq]
                simp [u, L, show ¬ r + t ≤ r by omega]
            have hv_step2 : ∀ i : Fin L, v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ = u (i.1 + 2) := by
              intro i
              change u ((i.1 + 2) % L) = u (i.1 + 2)
              by_cases hi : i.1 + 2 < L
              · rw [Nat.mod_eq_of_lt hi]
              · by_cases hi_eq : i.1 + 2 = L
                · have hmod : (i.1 + 2) % L = 0 := by simp [hi_eq]
                  rw [hmod, hi_eq]
                  simp [u, L, show ¬ r + t ≤ r by omega]
                · have hi1 : i.1 + 2 = L + 1 := by omega
                  have hmod : (i.1 + 2) % L = 1 := by
                    have hs : i.1 + 2 = 1 + L := by omega
                    rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < L)]
                  rw [hmod, hi1]
                  simp [u, L, hr1_pos, show ¬ r + t + 1 ≤ r by omega,
                    show ¬ r + t + 1 < r + t by omega, show r + t + 1 - (r + t) = 1 by omega]
            refine hno_closed L hS3 (by omega) v ?_ ?_
            · intro i
              rw [hv_step1 i]
              change H.Adj (u i.1) (u (i.1 + 1))
              rcases i with ⟨k, hkL⟩
              dsimp only []
              by_cases hk_lt_r : k < r
              · simp only [u, show k ≤ r by omega, show k + 1 ≤ r by omega, ↓reduceIte]
                exact hadj₁ k hk_lt_r
              · by_cases hk_eq_r : k = r
                · subst k
                  by_cases ht1 : t = 1
                  · subst t
                    simp only [u, le_refl, show ¬ r + 1 ≤ r by omega,
                      show ¬ r + 1 < r + 1 by omega, Nat.sub_self, ↓reduceIte]
                    rw [hrt, h0]
                    exact (hadj₂ 0 (by omega)).symm
                  · simp only [u, le_refl, show ¬ r + 1 ≤ r by omega,
                      show r + 1 < r + t by omega, show r + t - (r + 1) = t - 1 by omega, ↓reduceIte]
                    rw [hrt]
                    have hadj_t := hadj₂ (t - 1) (by omega)
                    have hts : t - 1 + 1 = t := by omega
                    rw [hts] at hadj_t
                    exact hadj_t.symm
                · by_cases hk_last : k + 1 < r + t
                  · simp only [u, show ¬ k ≤ r by omega, show k < r + t by omega,
                      show ¬ k + 1 ≤ r by omega, hk_last, ↓reduceIte]
                    have hadj_m := hadj₂ (r + t - (k + 1)) (by omega)
                    have hms : r + t - (k + 1) + 1 = r + t - k := by omega
                    rw [hms] at hadj_m
                    exact hadj_m.symm
                  · simp only [u, show ¬ k ≤ r by omega, show k < r + t by omega,
                      show ¬ k + 1 ≤ r by omega, show ¬ k + 1 < r + t by omega,
                      show r + t - k = 1 by omega, show k + 1 - (r + t) = 0 by omega, ↓reduceIte]
                    rw [h0]
                    exact (hadj₂ 0 (by omega)).symm
            · intro i
              rw [hv_step2 i]
              change u i.1 ≠ u (i.1 + 2)
              rcases i with ⟨k, hkL⟩
              dsimp only []
              by_cases hk2_le_r : k + 2 ≤ r
              · simp only [u, show k ≤ r by omega, hk2_le_r, ↓reduceIte]
                exact hnbt₁ k hk2_le_r
              · by_cases hk_rm1 : k = r - 1
                · subst k
                  by_cases ht1 : t = 1
                  · subst t
                    simp only [u, show r - 1 ≤ r by omega, hk2_le_r,
                      show ¬ r - 1 + 2 < r + 1 by omega, show r - 1 + 2 - (r + 1) = 0 by omega,
                      ↓reduceIte]
                    rw [h0]
                    exact hlast_eq
                  · simp only [u, show r - 1 ≤ r by omega, hk2_le_r,
                      show r - 1 + 2 < r + t by omega, show r + t - (r - 1 + 2) = t - 1 by omega,
                      ↓reduceIte]
                    exact hlast_eq
                · by_cases hk_eq_r : k = r
                  · subst k
                    by_cases ht1 : t = 1
                    · subst t
                      simp only [u, le_refl, show ¬ r + 2 ≤ r by omega,
                        show ¬ r + 2 < r + 1 by omega, show r + 2 - (r + 1) = 1 by omega, ↓reduceIte]
                      rw [hrt]
                      exact Ne.symm hfirst_eq
                    · by_cases ht2 : t = 2
                      · subst t
                        simp only [u, le_refl, show ¬ r + 2 ≤ r by omega,
                          show ¬ r + 2 < r + 2 by omega, Nat.sub_self, ↓reduceIte]
                        rw [hrt, h0]
                        exact Ne.symm (hnbt₂ 0 (by omega))
                      · simp only [u, le_refl, show ¬ r + 2 ≤ r by omega,
                          show r + 2 < r + t by omega, show r + t - (r + 2) = t - 2 by omega, ↓reduceIte]
                        rw [hrt]
                        have hn := hnbt₂ (t - 2) (by omega)
                        have hts : t - 2 + 2 = t := by omega
                        rw [hts] at hn
                        exact Ne.symm hn
                  · by_cases hk2_lt : k + 2 < r + t
                    · simp only [u, show ¬ k ≤ r by omega, show k < r + t by omega,
                        hk2_le_r, hk2_lt, ↓reduceIte]
                      have hn := hnbt₂ (r + t - (k + 2)) (by omega)
                      have hts : r + t - (k + 2) + 2 = r + t - k := by omega
                      rw [hts] at hn
                      exact Ne.symm hn
                    · by_cases hk2_eq : k + 2 = r + t
                      · simp only [u, show ¬ k ≤ r by omega, show k < r + t by omega,
                          hk2_le_r, show ¬ k + 2 < r + t by omega,
                          show r + t - k = 2 by omega, show k + 2 - (r + t) = 0 by omega, ↓reduceIte]
                        rw [h0]
                        exact Ne.symm (hnbt₂ 0 (by omega))
                      · simp only [u, show ¬ k ≤ r by omega, show k < r + t by omega,
                          hk2_le_r, show ¬ k + 2 < r + t by omega,
                          show r + t - k = 1 by omega, show k + 2 - (r + t) = 1 by omega, ↓reduceIte]
                        exact Ne.symm hfirst_eq

end NonBacktrackingEngine

section MatchingGraphProperties

private lemma matching_graph_bip {m : ℕ} (p q : Equiv.Perm (Fin m)) :
    ∀ ⦃u v : Bool × Fin m⦄,
      (SimpleGraph.fromRel (fun u v : Bool × Fin m =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))).Adj u v →
      u.1 ≠ v.1 := by
  rintro ⟨bu, xu⟩ ⟨bv, xv⟩ hadj
  rcases hadj.2 with ⟨hu, hv, _⟩ | ⟨hv, hu, _⟩ <;> simp_all

private lemma matching_step_adj {m : ℕ} (p q : Equiv.Perm (Fin m))
    (s : Fin 3 → Equiv.Perm (Fin m))
    (hs0 : s 0 = 1) (hs1 : s 1 = p) (hs2 : s 2 = q)
    (c : Fin 3) (x : Fin m) :
    (SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))).Adj
      (false, x) (true, s c x) := by
  refine ⟨by simp, Or.inl ⟨rfl, rfl, ?_⟩⟩
  fin_cases c
  · left; simp [hs0]
  · right; left; simp [hs1]
  · right; right; simp [hs2]

private lemma matching_inv_step_adj {m : ℕ} (p q : Equiv.Perm (Fin m))
    (s : Fin 3 → Equiv.Perm (Fin m))
    (hs0 : s 0 = 1) (hs1 : s 1 = p) (hs2 : s 2 = q)
    (c : Fin 3) (y : Fin m) :
    (SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))).Adj
      (true, y) (false, (s c)⁻¹ y) := by
  have h := matching_step_adj p q s hs0 hs1 hs2 c ((s c)⁻¹ y)
  simpa using h.symm

private lemma matching_sep_of_sep {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (s : Fin 3 → Equiv.Perm (Fin m))
    (hs0 : s 0 = 1) (hs1 : s 1 = p) (hs2 : s 2 = q) :
    ∀ (x : Fin m) (i j : Fin 3), s i x = s j x → i = j := by
  intro x i j hij
  obtain ⟨hp, hq, hpq⟩ := hsep x
  fin_cases i <;> fin_cases j
  · rfl
  · change s 0 x = s 1 x at hij; rw [hs0, hs1] at hij; exact (hp hij.symm).elim
  · change s 0 x = s 2 x at hij; rw [hs0, hs2] at hij; exact (hq hij.symm).elim
  · change s 1 x = s 0 x at hij; rw [hs1, hs0] at hij; exact (hp hij).elim
  · rfl
  · change s 1 x = s 2 x at hij; rw [hs1, hs2] at hij; exact (hpq hij).elim
  · change s 2 x = s 0 x at hij; rw [hs2, hs0] at hij; exact (hq hij).elim
  · change s 2 x = s 1 x at hij; rw [hs2, hs1] at hij; exact (hpq hij.symm).elim
  · rfl

private lemma matching_inv_sep_of_sep {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (s : Fin 3 → Equiv.Perm (Fin m))
    (hs0 : s 0 = 1) (hs1 : s 1 = p) (hs2 : s 2 = q) :
    ∀ (y : Fin m) (i j : Fin 3), (s i)⁻¹ y = (s j)⁻¹ y → i = j := by
  intro y i j hij
  let x := (s i)⁻¹ y
  have hx : s i x = s j x := by
    calc s i x = y := by simp [x]
      _ = s j ((s j)⁻¹ y) := by simp
      _ = s j x := by rw [← hij]
  exact matching_sep_of_sep hsep s hs0 hs1 hs2 x i j hx

/-- Non-commutation and short-period freeness in girth `≥ 10`. -/
private lemma short_words_and_noncomm {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hc4 : ¬ cycleGraph 4 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) :
    (∀ x : Fin m, p (q x) ≠ q (p x) ∧ p (q⁻¹ x) ≠ q⁻¹ (p x)) ∧
    (∀ r : ℕ, 1 ≤ r → r ≤ 4 → ∀ x : Fin m,
      (p^[r]) x ≠ x ∧ (q^[r]) x ≠ x ∧ ((p⁻¹ * q)^[r]) x ≠ x) := by
  let G₀ := SimpleGraph.fromRel (fun u v : Bool × Fin m =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  let s : Fin 3 → Equiv.Perm (Fin m) := ![1, p, q]
  have hs0 : s 0 = 1 := rfl
  have hs1 : s 1 = p := rfl
  have hs2 : s 2 = q := rfl
  have hbip := matching_graph_bip p q
  have hsep_s := matching_sep_of_sep hsep s hs0 hs1 hs2
  have hsep_inv := matching_inv_sep_of_sep hsep s hs0 hs1 hs2
  have hpq_nc : ∀ x : Fin m, p (q x) ≠ q (p x) := by
    intro x heq
    let v : Fin 6 → Bool × Fin m :=
      ![(false, x), (true, q x), (false, q x), (true, p (q x)), (false, p x), (true, p x)]
    have hadj : ∀ i : Fin 6, G₀.Adj (v i) (v ⟨(i.1 + 1) % 6, Nat.mod_lt _ (by decide)⟩) := by
      intro i
      fin_cases i
      · exact matching_step_adj p q s hs0 hs1 hs2 2 x
      · change G₀.Adj (true, q x) (false, q x)
        have h1 := matching_inv_step_adj p q s hs0 hs1 hs2 0 (q x)
        rwa [hs0, inv_one, Equiv.Perm.coe_one, id_eq] at h1
      · exact matching_step_adj p q s hs0 hs1 hs2 1 (q x)
      · change G₀.Adj (true, p (q x)) (false, p x)
        rw [heq]
        have h3 := matching_inv_step_adj p q s hs0 hs1 hs2 2 (q (p x))
        rw [hs2] at h3
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h3
      · change G₀.Adj (false, p x) (true, p x)
        have h4 := matching_step_adj p q s hs0 hs1 hs2 0 (p x)
        rwa [hs0, Equiv.Perm.coe_one, id_eq] at h4
      · change G₀.Adj (true, p x) (false, x)
        have h5 := matching_inv_step_adj p q s hs0 hs1 hs2 1 (p x)
        rw [hs1] at h5
        simpa only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] using h5
    have hnbt : ∀ i : Fin 6, v i ≠ v ⟨(i.1 + 2) % 6, Nat.mod_lt _ (by decide)⟩ := by
      intro i
      obtain ⟨hp_x, hq_x, hpq_x⟩ := hsep x
      obtain ⟨hp_qx, _, _⟩ := hsep (q x)
      obtain ⟨_, hq_px, _⟩ := hsep (p x)
      fin_cases i
      · change (false, x) ≠ (false, q x)
        exact fun h => hq_x (Prod.mk.inj h).2.symm
      · change (true, q x) ≠ (true, p (q x))
        exact fun h => hp_qx (Prod.mk.inj h).2.symm
      · change (false, q x) ≠ (false, p x)
        exact fun h => hpq_x (Prod.mk.inj h).2.symm
      · change (true, p (q x)) ≠ (true, p x)
        intro h
        have hv := (Prod.mk.inj h).2
        rw [heq] at hv
        exact hq_px hv
      · change (false, p x) ≠ (false, x)
        exact fun h => hp_x (Prod.mk.inj h).2
      · change (true, p x) ≠ (true, q x)
        exact fun h => hpq_x (Prod.mk.inj h).2
    exact no_closed_nbt_walk_le_9 Prod.fst hbip hc4 hc6 hc8 (by decide) (by decide) v hadj hnbt
  have hratio_iter : ∀ (a b : Fin 3), a ≠ b → ∀ (r : ℕ), 1 ≤ r → r ≤ 4 → ∀ x : Fin m,
      (((s b)⁻¹ * s a)^[r]) x ≠ x := by
    intro a b hab r hr1 hr4 x hfix
    let g : Equiv.Perm (Fin m) := (s b)⁻¹ * s a
    by_cases hr_one : r = 1
    · subst hr_one
      have h1 : (s b)⁻¹ (s a x) = x := by simpa [g] using hfix
      have h2 : s a x = s b x := by
        calc s a x = s b ((s b)⁻¹ (s a x)) := by simp
          _ = s b x := by rw [h1]
      exact hab (hsep_s x a b h2)
    · have hr2 : 2 ≤ r := by omega
      let L := 2 * r
      let v : Fin L → Bool × Fin m := fun i =>
        if i.1 % 2 = 0 then (false, (g^[i.1 / 2]) x)
        else (true, s a ((g^[i.1 / 2]) x))
      have hadj : ∀ i : Fin L, G₀.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩) := by
        intro i
        by_cases hev : i.1 % 2 = 0
        · have hi1_lt : i.1 + 1 < L := by omega
          have hmodL : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hi1_lt
          have hod1 : (i.1 + 1) % 2 ≠ 0 := by omega
          have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
          simp only [v, hev, hmodL, hod1, hdiv, ↓reduceIte]
          exact matching_step_adj p q s hs0 hs1 hs2 a ((g^[i.1 / 2]) x)
        · by_cases hi1_lt : i.1 + 1 < L
          · have hmodL : (i.1 + 1) % L = i.1 + 1 := Nat.mod_eq_of_lt hi1_lt
            have hev1 : (i.1 + 1) % 2 = 0 := by omega
            have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
            have hv1 : v i = (true, s a ((g^[i.1 / 2]) x)) := by simp [v, hev]
            have hv2 : v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
                (false, (s b)⁻¹ (s a ((g^[i.1 / 2]) x))) := by
              simp [v, hmodL, hev1, hdiv, Function.iterate_succ_apply', g]
            rw [hv1, hv2]
            exact matching_inv_step_adj p q s hs0 hs1 hs2 b (s a ((g^[i.1 / 2]) x))
          · have hi_last : i.1 + 1 = L := by omega
            have hmodL : (i.1 + 1) % L = 0 := by simp [hi_last]
            have hdiv : i.1 / 2 + 1 = r := by omega
            have hnext_g : (s b)⁻¹ (s a ((g^[i.1 / 2]) x)) = x := by
              have hiter : (g^[i.1 / 2 + 1]) x = x := by rwa [hdiv]
              simpa [g, Function.iterate_succ_apply'] using hiter
            have hv1 : v i = (true, s a ((g^[i.1 / 2]) x)) := by simp [v, hev]
            have hv2 : v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩ =
                (false, (s b)⁻¹ (s a ((g^[i.1 / 2]) x))) := by
              simp [v, hmodL, hnext_g]
            rw [hv1, hv2]
            exact matching_inv_step_adj p q s hs0 hs1 hs2 b (s a ((g^[i.1 / 2]) x))
      have hnbt : ∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩ := by
        intro i
        have hg_ne : ∀ z : Fin m, g z ≠ z := by
          intro z hz
          have h2 : s a z = s b z := by
            calc s a z = s b ((s b)⁻¹ (s a z)) := by simp
              _ = s b z := by
                have hz' : (s b)⁻¹ (s a z) = z := by simpa [g] using hz
                rw [hz']
          exact hab (hsep_s z a b h2)
        by_cases hev : i.1 % 2 = 0
        · by_cases hi2_lt : i.1 + 2 < L
          · have hmodL : (i.1 + 2) % L = i.1 + 2 := Nat.mod_eq_of_lt hi2_lt
            have hev2 : (i.1 + 2) % 2 = 0 := by omega
            have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
            simp only [v, hev, hmodL, hev2, hdiv, ↓reduceIte, Function.iterate_succ_apply',
              ne_eq, Prod.mk.injEq, true_and]
            exact (hg_ne _).symm
          · have hi_eq : i.1 + 2 = L := by omega
            have hmodL : (i.1 + 2) % L = 0 := by simp [hi_eq]
            have hdiv : i.1 / 2 + 1 = r := by omega
            simp only [v, hev, hmodL, Nat.zero_mod, Nat.zero_div, Function.iterate_zero_apply,
              ↓reduceIte, ne_eq, Prod.mk.injEq, true_and]
            intro heq_x
            apply hg_ne ((g^[i.1 / 2]) x)
            have hiter : (g^[i.1 / 2 + 1]) x = x := by rwa [hdiv]
            rw [Function.iterate_succ_apply'] at hiter
            exact hiter.trans heq_x.symm
        · by_cases hi2_lt : i.1 + 2 < L
          · have hmodL : (i.1 + 2) % L = i.1 + 2 := Nat.mod_eq_of_lt hi2_lt
            have hod2 : (i.1 + 2) % 2 ≠ 0 := by omega
            have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
            simp only [v, hev, hmodL, hod2, hdiv, ↓reduceIte, Function.iterate_succ_apply',
              ne_eq, Prod.mk.injEq, true_and]
            intro heq_y
            exact hg_ne _ ((s a).injective heq_y.symm)
          · have hi_eq : i.1 + 2 = L + 1 := by omega
            have hmodL : (i.1 + 2) % L = 1 := by
              have hs : i.1 + 2 = 1 + L := by omega
              rw [hs, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : 1 < L)]
            have hdiv : i.1 / 2 + 1 = r := by omega
            simp only [v, hev, hmodL, show 1 % 2 ≠ 0 by decide, show 1 / 2 = 0 by decide,
              Function.iterate_zero_apply, ↓reduceIte, ne_eq, Prod.mk.injEq, true_and]
            intro heq_y
            have hx_eq : (g^[i.1 / 2]) x = x := (s a).injective heq_y
            apply hg_ne x
            have hiter : (g^[i.1 / 2 + 1]) x = x := by rwa [hdiv]
            rwa [Function.iterate_succ_apply', hx_eq] at hiter
      exact no_closed_nbt_walk_le_9 Prod.fst hbip hc4 hc6 hc8 (by omega) (by omega) v hadj hnbt
  refine ⟨fun x => ⟨hpq_nc x, ?_⟩, fun r hr1 hr4 x => ⟨?_, ?_, ?_⟩⟩
  · intro hinv
    apply hpq_nc (q⁻¹ x)
    calc p (q (q⁻¹ x)) = p x := by simp
      _ = q (q⁻¹ (p x)) := by simp
      _ = q (p (q⁻¹ x)) := by rw [← hinv]
  · simpa [s] using hratio_iter 1 0 (by decide) r hr1 hr4 x
  · simpa [s] using hratio_iter 2 0 (by decide) r hr1 hr4 x
  · simpa [s] using hratio_iter 2 1 (by decide) r hr1 hr4 x

/-- Transitivity of `K = Subgroup.closure {p, q}` on `Fin m` from connectedness of `G₀`. -/
private lemma closure_transitive_of_connected {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hconn : (SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))).Connected) :
    ∀ x y : Fin m,
      ∃ g ∈ Subgroup.closure ({p, q} : Set (Equiv.Perm (Fin m))), g x = y := by
  let G₀ := SimpleGraph.fromRel (fun u v : Bool × Fin m =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  let K := Subgroup.closure ({p, q} : Set (Equiv.Perm (Fin m)))
  have hp_mem : p ∈ K := Subgroup.subset_closure (by simp)
  have hq_mem : q ∈ K := Subgroup.subset_closure (by simp)
  have hedge : ∀ ⦃u v : Bool × Fin m⦄, G₀.Adj u v → ∃ g ∈ K, g u.2 = v.2 := by
    rintro ⟨bu, xu⟩ ⟨bv, xv⟩ hadj
    rcases hadj.2 with ⟨_, _, he⟩ | ⟨_, _, he⟩
    · rcases he with h | h | h
      · exact ⟨1, K.one_mem, h.symm⟩
      · exact ⟨p, hp_mem, h.symm⟩
      · exact ⟨q, hq_mem, h.symm⟩
    · rcases he with h | h | h
      · exact ⟨1, K.one_mem, h⟩
      · refine ⟨p⁻¹, K.inv_mem hp_mem, ?_⟩
        dsimp at h ⊢
        rw [h]
        simp
      · refine ⟨q⁻¹, K.inv_mem hq_mem, ?_⟩
        dsimp at h ⊢
        rw [h]
        simp
  have hwalk : ∀ {u v : Bool × Fin m} (w : G₀.Walk u v), ∃ g ∈ K, g u.2 = v.2 := by
    intro u v w
    induction w with
    | nil => exact ⟨1, K.one_mem, rfl⟩
    | @cons u₁ u₂ u₃ hadj w' ih =>
      obtain ⟨g₁, hg₁, heq₁⟩ := hedge hadj
      obtain ⟨g₂, hg₂, heq₂⟩ := ih
      refine ⟨g₂ * g₁, K.mul_mem hg₂ hg₁, ?_⟩
      simp [Equiv.Perm.mul_apply, heq₁, heq₂]
  intro x y
  obtain ⟨w⟩ := hconn (false, x) (false, y)
  exact hwalk w

/-- Any cyclically non-backtracking `8`-pair matching sequence fixing a point `x₀` produces `C₁₆`. -/
private lemma c16_of_pair_seq {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hc4 : ¬ cycleGraph 4 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (s : Fin 3 → Equiv.Perm (Fin m))
    (hs0 : s 0 = 1) (hs1 : s 1 = p) (hs2 : s 2 = q)
    (seq : Fin 8 → Fin 3 × Fin 3)
    (hfb : ∀ t : Fin 8, (seq t).1 ≠ (seq t).2)
    (hbf : ∀ t : Fin 8, (seq t).2 ≠ (seq ⟨(t.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩).1)
    (x₀ : Fin m)
    (hclose : (((s (seq 7).2)⁻¹ * s (seq 7).1) *
               ((s (seq 6).2)⁻¹ * s (seq 6).1) *
               ((s (seq 5).2)⁻¹ * s (seq 5).1) *
               ((s (seq 4).2)⁻¹ * s (seq 4).1) *
               ((s (seq 3).2)⁻¹ * s (seq 3).1) *
               ((s (seq 2).2)⁻¹ * s (seq 2).1) *
               ((s (seq 1).2)⁻¹ * s (seq 1).1) *
               ((s (seq 0).2)⁻¹ * s (seq 0).1)) x₀ = x₀) :
    cycleGraph 16 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)) := by
  let G₀ := SimpleGraph.fromRel (fun u v : Bool × Fin m =>
    u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  let stepPair : Fin 8 → Equiv.Perm (Fin m) := fun t => (s (seq t).2)⁻¹ * s (seq t).1
  let xpos : ℕ → Fin m := fun k =>
    Nat.rec x₀ (fun j z => stepPair ⟨j % 8, Nat.mod_lt _ (by decide)⟩ z) k
  have hxpos_succ : ∀ k : ℕ, xpos (k + 1) = stepPair ⟨k % 8, Nat.mod_lt _ (by decide)⟩ (xpos k) :=
    fun _ => rfl
  have hxpos_8 : xpos 8 = x₀ := by
    change stepPair 7 (stepPair 6 (stepPair 5 (stepPair 4
      (stepPair 3 (stepPair 2 (stepPair 1 (stepPair 0 x₀))))))) = x₀
    simpa only [stepPair, Equiv.Perm.mul_apply, mul_assoc] using hclose
  have hx8_step : x₀ = (s (seq 7).2)⁻¹ (s (seq 7).1 (xpos 7)) := hxpos_8.symm
  let v : Fin 16 → Bool × Fin m := fun i =>
    if i.1 % 2 = 0 then (false, xpos (i.1 / 2))
    else (true, s (seq ⟨i.1 / 2, by omega⟩).1 (xpos (i.1 / 2)))
  have hadj : ∀ i : Fin 16, G₀.Adj (v i) (v ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩) := by
    intro i
    by_cases hev : i.1 % 2 = 0
    · have hi1 : i.1 + 1 < 16 := by omega
      have hmod : (i.1 + 1) % 16 = i.1 + 1 := Nat.mod_eq_of_lt hi1
      have hod : (i.1 + 1) % 2 ≠ 0 := by omega
      have hdiv : (i.1 + 1) / 2 = i.1 / 2 := by omega
      have hv1 : v i = (false, xpos (i.1 / 2)) := by simp [v, hev]
      have hv2 : v ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩ =
          (true, s (seq ⟨i.1 / 2, by omega⟩).1 (xpos (i.1 / 2))) := by
        simp [v, hmod, hod, hdiv]
      rw [hv1, hv2]
      exact matching_step_adj p q s hs0 hs1 hs2 _ _
    · by_cases hi1 : i.1 + 1 < 16
      · have hmod : (i.1 + 1) % 16 = i.1 + 1 := Nat.mod_eq_of_lt hi1
        have hev1 : (i.1 + 1) % 2 = 0 := by omega
        have hdiv : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
        have ht_lt : i.1 / 2 < 8 := by omega
        have ht_mod : (i.1 / 2) % 8 = i.1 / 2 := Nat.mod_eq_of_lt ht_lt
        have hv1 : v i = (true, s (seq ⟨i.1 / 2, ht_lt⟩).1 (xpos (i.1 / 2))) := by simp [v, hev]
        have hv2 : v ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩ =
            (false, (s (seq ⟨i.1 / 2, ht_lt⟩).2)⁻¹ (s (seq ⟨i.1 / 2, ht_lt⟩).1 (xpos (i.1 / 2)))) := by
          simp [v, hmod, hev1, hdiv, hxpos_succ, stepPair, ht_mod]
        rw [hv1, hv2]
        exact matching_inv_step_adj p q s hs0 hs1 hs2 _ _
      · have hi15 : i.1 = 15 := by omega
        have hmod : (i.1 + 1) % 16 = 0 := by simp [hi15]
        have hv1 : v i = (true, s (seq 7).1 (xpos 7)) := by
          simp [v, hi15]
        have hv2 : v ⟨(i.1 + 1) % 16, Nat.mod_lt _ (by decide)⟩ =
            (false, (s (seq 7).2)⁻¹ (s (seq 7).1 (xpos 7))) := by
          simp [v, hmod, xpos, ← hx8_step]
        rw [hv1, hv2]
        exact matching_inv_step_adj p q s hs0 hs1 hs2 _ _
  have hsep_s := matching_sep_of_sep hsep s hs0 hs1 hs2
  have hsep_inv := matching_inv_sep_of_sep hsep s hs0 hs1 hs2
  have hnbt_even : ∀ (t : Fin 8) (z : Fin m), stepPair t z ≠ z := by
    intro t z hz
    have h1 : (s (seq t).2)⁻¹ (s (seq t).1 z) = z := hz
    have h2 : s (seq t).1 z = s (seq t).2 z := by
      calc s (seq t).1 z = s (seq t).2 ((s (seq t).2)⁻¹ (s (seq t).1 z)) := by simp
        _ = s (seq t).2 z := by rw [h1]
    exact hfb t (hsep_s z _ _ h2)
  have hnbt_odd : ∀ (t : Fin 8) (y : Fin m),
      s (seq ⟨(t.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩).1 ((s (seq t).2)⁻¹ y) ≠ y := by
    intro t y hy
    let t' : Fin 8 := ⟨(t.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩
    have h1 : (s (seq t).2)⁻¹ y = (s (seq t').1)⁻¹ y := by
      calc (s (seq t).2)⁻¹ y = (s (seq t').1)⁻¹ (s (seq t').1 ((s (seq t).2)⁻¹ y)) := by simp
        _ = (s (seq t').1)⁻¹ y := by rw [hy]
    exact hbf t (hsep_inv y _ _ h1)
  have hnbt : ∀ i : Fin 16, v i ≠ v ⟨(i.1 + 2) % 16, Nat.mod_lt _ (by decide)⟩ := by
    intro i
    by_cases hev : i.1 % 2 = 0
    · by_cases hi2 : i.1 + 2 < 16
      · have hmod : (i.1 + 2) % 16 = i.1 + 2 := Nat.mod_eq_of_lt hi2
        have hev2 : (i.1 + 2) % 2 = 0 := by omega
        have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
        have ht_lt : i.1 / 2 < 8 := by omega
        have ht_mod : (i.1 / 2) % 8 = i.1 / 2 := Nat.mod_eq_of_lt ht_lt
        simp only [v, hev, hmod, hev2, hdiv, hxpos_succ, ht_mod, ↓reduceIte, ne_eq, Prod.mk.injEq,
          true_and]
        exact (hnbt_even ⟨i.1 / 2, ht_lt⟩ (xpos (i.1 / 2))).symm
      · have hi14 : i.1 = 14 := by omega
        have hmod : (i.1 + 2) % 16 = 0 := by simp [hi14]
        have hv1 : v i = (false, xpos 7) := by simp [v, hi14]
        have hv2 : v ⟨(i.1 + 2) % 16, Nat.mod_lt _ (by decide)⟩ = (false, xpos 0) := by
          simp [v, hmod]
        rw [hv1, hv2]
        have hx0_eq : xpos 0 = stepPair 7 (xpos 7) := hxpos_8.symm
        rw [hx0_eq]
        exact fun h => hnbt_even 7 (xpos 7) (Prod.mk.inj h).2.symm
    · by_cases hi2 : i.1 + 2 < 16
      · have hmod : (i.1 + 2) % 16 = i.1 + 2 := Nat.mod_eq_of_lt hi2
        have hod2 : (i.1 + 2) % 2 ≠ 0 := by omega
        have hdiv : (i.1 + 2) / 2 = i.1 / 2 + 1 := by omega
        have ht_lt : i.1 / 2 < 8 := by omega
        have ht1_lt : i.1 / 2 + 1 < 8 := by omega
        have ht_mod : (i.1 / 2) % 8 = i.1 / 2 := Nat.mod_eq_of_lt ht_lt
        have ht1_mod : (i.1 / 2 + 1) % 8 = i.1 / 2 + 1 := Nat.mod_eq_of_lt ht1_lt
        simp only [v, hev, hmod, hod2, hdiv, hxpos_succ, ht_mod, ↓reduceIte, ne_eq, Prod.mk.injEq,
          true_and]
        have hodd_t := hnbt_odd ⟨i.1 / 2, ht_lt⟩ (s (seq ⟨i.1 / 2, ht_lt⟩).1 (xpos (i.1 / 2)))
        simpa [stepPair, ht1_mod] using hodd_t.symm
      · have hi15 : i.1 = 15 := by omega
        have hmod : (i.1 + 2) % 16 = 1 := by simp [hi15]
        have hv1 : v i = (true, s (seq 7).1 (xpos 7)) := by simp [v, hi15]
        have hv2 : v ⟨(i.1 + 2) % 16, Nat.mod_lt _ (by decide)⟩ =
            (true, s (seq 0).1 x₀) := by
          simp [v, hmod, xpos]
        rw [hv1, hv2, hx8_step]
        exact fun h => hnbt_odd 7 (s (seq 7).1 (xpos 7)) (Prod.mk.inj h).2.symm
  exact c16_of_closed_nbt_walk_16 Prod.fst (matching_graph_bip p q) hc4 hc6 hc8 v hadj hnbt

/-- Elimination of class-`2` nilpotent actions under `¬ C₁₆`. -/
private lemma not_class2_nilpotent {m : ℕ} (hm : 0 < m) {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hc4 : ¬ cycleGraph 4 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc16 : ¬ cycleGraph 16 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) :
    ¬ (Commute p (p * q * p⁻¹ * q⁻¹) ∧ Commute q (p * q * p⁻¹ * q⁻¹)) := by
  rintro ⟨hp, hq⟩
  apply hc16
  let c := p * q * p⁻¹ * q⁻¹
  change Commute p c at hp
  change Commute q c at hq
  let s : Fin 3 → Equiv.Perm (Fin m) := ![1, p, q]
  refine c16_of_pair_seq hsep hc4 hc6 hc8 s rfl rfl rfl
    (![(2, 0), (1, 0), (1, 2), (0, 1), (2, 1), (0, 1), (0, 2), (1, 0)])
    (by decide) (by decide) ⟨0, hm⟩ ?_
  suffices hid :
      ((s 0)⁻¹ * s 1) *
      ((s 2)⁻¹ * s 0) *
      ((s 1)⁻¹ * s 0) *
      ((s 1)⁻¹ * s 2) *
      ((s 1)⁻¹ * s 0) *
      ((s 2)⁻¹ * s 1) *
      ((s 0)⁻¹ * s 1) *
      ((s 0)⁻¹ * s 2) = 1 by
    change (((s 0)⁻¹ * s 1) *
      ((s 2)⁻¹ * s 0) *
      ((s 1)⁻¹ * s 0) *
      ((s 1)⁻¹ * s 2) *
      ((s 1)⁻¹ * s 0) *
      ((s 2)⁻¹ * s 1) *
      ((s 0)⁻¹ * s 1) *
      ((s 0)⁻¹ * s 2)) ⟨0, hm⟩ = ⟨0, hm⟩
    simp [hid]
  change (1⁻¹ * p) * (q⁻¹ * 1) * (p⁻¹ * 1) * (p⁻¹ * q) * (p⁻¹ * 1) *
      (q⁻¹ * p) * (1⁻¹ * p) * (1⁻¹ * q) = 1
  have hE : q * p⁻¹ * q⁻¹ * p = c := by
    have h1 : p * (q * p⁻¹ * q⁻¹ * p) * p⁻¹ = c := by
      dsimp [c]
      group
    have h2 : p * c * p⁻¹ = c := by
      rw [hp.eq]
      group
    exact mul_left_cancel (mul_right_cancel (h1.trans h2.symm))
  have hD : c * (p * q⁻¹ * p⁻¹ * q) = 1 := by
    have h1 : q⁻¹ * c * q = (p * q⁻¹ * p⁻¹ * q)⁻¹ := by
      dsimp [c]
      group
    have h2 : q⁻¹ * c * q = c := by
      rw [hq.inv_left.eq]
      group
    rw [← h2, h1]
    group
  have hpi_lc : ∀ z, p⁻¹ * (c * z) = c * (p⁻¹ * z) := fun z => by rw [← mul_assoc, hp.inv_left.eq, mul_assoc]
  have hqi_lc : ∀ z, q⁻¹ * (c * z) = c * (q⁻¹ * z) := fun z => by rw [← mul_assoc, hq.inv_left.eq, mul_assoc]
  have hp_lc : ∀ z, p * (c * z) = c * (p * z) := fun z => by rw [← mul_assoc, hp.eq, mul_assoc]
  calc (1⁻¹ * p) * (q⁻¹ * 1) * (p⁻¹ * 1) * (p⁻¹ * q) * (p⁻¹ * 1) *
          (q⁻¹ * p) * (1⁻¹ * p) * (1⁻¹ * q)
      = p * (q⁻¹ * (p⁻¹ * (p⁻¹ * (q * p⁻¹ * q⁻¹ * p * (p * q))))) := by group
    _ = p * (q⁻¹ * (p⁻¹ * (p⁻¹ * (c * (p * q))))) := by rw [hE]
    _ = c * (p * (q⁻¹ * (p⁻¹ * (p⁻¹ * (p * q))))) := by simp only [hpi_lc, hqi_lc, hp_lc]
    _ = c * (p * q⁻¹ * p⁻¹ * q) := by congr 1; group
    _ = 1 := hD

/-- Exclusion of generator-ratio squares from any abelian subgroup `N ≤ ⟨p, q⟩` containing `[K, K]`. -/
private lemma not_metabelian_ratio_sq {m : ℕ} (hm : 0 < m) {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hc4 : ¬ cycleGraph 4 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc16 : ¬ cycleGraph 16 ⊑ SimpleGraph.fromRel (fun u v : Bool × Fin m =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) :
    let K := Subgroup.closure ({p, q} : Set (Equiv.Perm (Fin m)))
    ∀ N : Subgroup K, (∀ u ∈ N, ∀ v ∈ N, u * v = v * u) →
      (∀ u v : K, u * v * u⁻¹ * v⁻¹ ∈ N) →
      ∀ g ∈ ({p, q, p⁻¹ * q} : Set (Equiv.Perm (Fin m))), ∀ hg : g ∈ K,
        (⟨g, hg⟩ : K) ^ 2 ∉ N := by
  intro K N hN_ab hN_comm g hg_set hg_K hg2_N
  let s : Fin 3 → Equiv.Perm (Fin m) := ![1, p, q]
  have hs_mem : ∀ c : Fin 3, s c ∈ K := by
    intro c
    fin_cases c
    · exact K.one_mem
    · exact Subgroup.subset_closure (by simp [s])
    · exact Subgroup.subset_closure (by simp [s])
  have hgen : ∀ (c₀ c₁ c₂ : Fin 3), c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ →
      (⟨(s c₀)⁻¹ * s c₁, K.mul_mem (K.inv_mem (hs_mem c₀)) (hs_mem c₁)⟩ : K) ^ 2 ∈ N → False := by
    intro c₀ c₁ c₂ h01 h02 h12 ha2
    apply hc16
    let seq : Fin 8 → Fin 3 × Fin 3 :=
      ![(c₂, c₀), (c₁, c₂), (c₁, c₀), (c₁, c₀), (c₂, c₁), (c₀, c₂), (c₀, c₁), (c₀, c₁)]
    have hfb : ∀ t : Fin 8, (seq t).1 ≠ (seq t).2 := by
      intro t
      fin_cases t
      · exact h02.symm
      · exact h12
      · exact h01.symm
      · exact h01.symm
      · exact h12.symm
      · exact h02
      · exact h01
      · exact h01
    have hbf : ∀ t : Fin 8, (seq t).2 ≠ (seq ⟨(t.1 + 1) % 8, Nat.mod_lt _ (by decide)⟩).1 := by
      intro t
      fin_cases t
      · exact h01
      · exact h12.symm
      · exact h01
      · exact h02
      · exact h01.symm
      · exact h02.symm
      · exact h01.symm
      · exact h12
    refine c16_of_pair_seq hsep hc4 hc6 hc8 s rfl rfl rfl seq hfb hbf ⟨0, hm⟩ ?_
    let aK : K := ⟨(s c₀)⁻¹ * s c₁, K.mul_mem (K.inv_mem (hs_mem c₀)) (hs_mem c₁)⟩
    let bK : K := ⟨(s c₀)⁻¹ * s c₂, K.mul_mem (K.inv_mem (hs_mem c₀)) (hs_mem c₂)⟩
    have ha2_inv : (aK ^ 2)⁻¹ ∈ N := N.inv_mem ha2
    have hcomm_ab : bK⁻¹ * aK⁻¹ * (bK⁻¹)⁻¹ * (aK⁻¹)⁻¹ ∈ N := hN_comm bK⁻¹ aK⁻¹
    have hcomm_eq : (aK ^ 2)⁻¹ * (bK⁻¹ * aK⁻¹ * (bK⁻¹)⁻¹ * (aK⁻¹)⁻¹) =
        (bK⁻¹ * aK⁻¹ * (bK⁻¹)⁻¹ * (aK⁻¹)⁻¹) * (aK ^ 2)⁻¹ :=
      hN_ab _ ha2_inv _ hcomm_ab
    let A := (s c₀)⁻¹ * s c₁
    let C := ((s c₀)⁻¹ * s c₂)⁻¹ * ((s c₀)⁻¹ * s c₁)⁻¹ * ((s c₀)⁻¹ * s c₂) * ((s c₀)⁻¹ * s c₁)
    have hval_comm : (A * A)⁻¹ * C = C * (A * A)⁻¹ := by
      have hv := congrArg Subtype.val hcomm_eq
      simpa [aK, bK, A, C, pow_two, mul_assoc] using hv
    suffices hid :
        ((s c₁)⁻¹ * s c₀) * ((s c₁)⁻¹ * s c₀) * ((s c₂)⁻¹ * s c₀) *
        ((s c₁)⁻¹ * s c₂) * ((s c₀)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₁) *
        ((s c₂)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₂) = 1 by
      change (((s c₁)⁻¹ * s c₀) * ((s c₁)⁻¹ * s c₀) * ((s c₂)⁻¹ * s c₀) *
        ((s c₁)⁻¹ * s c₂) * ((s c₀)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₁) *
        ((s c₂)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₂)) ⟨0, hm⟩ = ⟨0, hm⟩
      simp [hid]
    calc ((s c₁)⁻¹ * s c₀) * ((s c₁)⁻¹ * s c₀) * ((s c₂)⁻¹ * s c₀) *
            ((s c₁)⁻¹ * s c₂) * ((s c₀)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₁) *
            ((s c₂)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₂)
        = ((A * A)⁻¹ * C) *
            (((s c₀)⁻¹ * s c₁) * ((s c₂)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₂)) := by
              dsimp [A, C]
              group
      _ = (C * (A * A)⁻¹) *
            (((s c₀)⁻¹ * s c₁) * ((s c₂)⁻¹ * s c₁) * ((s c₀)⁻¹ * s c₂)) := by rw [hval_comm]
      _ = 1 := by
            dsimp [A, C]
            group
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg_set
  rcases hg_set with hg | hg | hg
  · refine hgen 0 1 2 (by decide) (by decide) (by decide) ?_
    have heqK : (⟨(s 0)⁻¹ * s 1, K.mul_mem (K.inv_mem (hs_mem 0)) (hs_mem 1)⟩ : K) =
        ⟨g, hg_K⟩ := Subtype.ext (by simp [s, hg])
    rwa [heqK]
  · refine hgen 0 2 1 (by decide) (by decide) (by decide) ?_
    have heqK : (⟨(s 0)⁻¹ * s 2, K.mul_mem (K.inv_mem (hs_mem 0)) (hs_mem 2)⟩ : K) =
        ⟨g, hg_K⟩ := Subtype.ext (by simp [s, hg])
    rwa [heqK]
  · refine hgen 1 2 0 (by decide) (by decide) (by decide) ?_
    have heqK : (⟨(s 1)⁻¹ * s 2, K.mul_mem (K.inv_mem (hs_mem 1)) (hs_mem 2)⟩ : K) =
        ⟨g, hg_K⟩ := Subtype.ext (by simp [s, hg])
    rwa [heqK]

end MatchingGraphProperties

/- ### Section 4: Non-Backtracking Tree Parametrization and Depth-5 Sphere Bounds -/

section Depth5SphereBounds

/-- Canonical rooted non-backtracking tree paths from `(false, x₀)` in the bipartite `3`-matching
graph `G₀` on `Bool × Fin m`. -/
private lemma exists_nbt_tree_paths {m : ℕ} {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x) (x₀ : Fin m) :
    let G₀ : SimpleGraph (Bool × Fin m) :=
      SimpleGraph.fromRel (fun u v =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
    ∃ P : Fin 3 → (ℕ → Bool) → ℕ → Bool × Fin m,
      (∀ c bs, P c bs 0 = (false, x₀)) ∧
      (∀ c bs k, (P c bs (2 * k + 1)).1 = true) ∧
      (∀ c bs k, (P c bs (2 * k)).1 = false) ∧
      (∀ c bs k, G₀.Adj (P c bs k) (P c bs (k + 1))) ∧
      (∀ c bs k, P c bs k ≠ P c bs (k + 2)) ∧
      (∀ c₁ c₂ bs₁ bs₂, P c₁ bs₁ 1 = P c₂ bs₂ 1 ↔ c₁ = c₂) ∧
      (∀ c bs₁ bs₂ r, (∀ j, j + 2 ≤ r → bs₁ j = bs₂ j) → ∀ k ≤ r, P c bs₁ k = P c bs₂ k) ∧
      (∀ c₁ c₂ bs₁ bs₂ r, 1 ≤ r → (∀ k ≤ r, P c₁ bs₁ k = P c₂ bs₂ k) →
        c₁ = c₂ ∧ ∀ j, j + 2 ≤ r → bs₁ j = bs₂ j) ∧
      (∀ c bs₁ bs₂ k, (∀ j < k, bs₁ j = bs₂ j) → bs₁ k ≠ bs₂ k →
        P c bs₁ (k + 2) ≠ P c bs₂ (k + 2)) := by
  intro G₀
  let s : Fin 3 → Equiv.Perm (Fin m) := ![1, p, q]
  let nextChoice : Fin 3 → Bool → Fin 3 :=
    fun c b => if b then ⟨(c.1 + 1) % 3, Nat.mod_lt _ (by decide)⟩
               else ⟨(c.1 + 2) % 3, Nat.mod_lt _ (by decide)⟩
  have hnc_ne : ∀ (c : Fin 3) (b : Bool), nextChoice c b ≠ c := by
    intro c b
    fin_cases c <;> cases b <;> decide
  have hnc_inj : ∀ (c : Fin 3) (b₁ b₂ : Bool), nextChoice c b₁ = nextChoice c b₂ → b₁ = b₂ := by
    intro c b₁ b₂
    fin_cases c <;> cases b₁ <;> cases b₂ <;> decide
  have hsep_s : ∀ (x : Fin m) (i j : Fin 3), s i x = s j x → i = j := by
    intro x i j hij
    fin_cases i <;> fin_cases j <;> simp only [s] at hij ⊢
    · exact ((hsep x).1 hij.symm).elim
    · exact ((hsep x).2.1 hij.symm).elim
    · exact ((hsep x).1 hij).elim
    · exact ((hsep x).2.2 hij).elim
    · exact ((hsep x).2.1 hij).elim
    · exact ((hsep x).2.2 hij.symm).elim
  have hsep_inv : ∀ (y : Fin m) (i j : Fin 3), (s i)⁻¹ y = (s j)⁻¹ y → i = j := by
    intro y i j hij
    by_cases h0 : i = j
    · exact h0
    · exfalso
      let z := (s i)⁻¹ y
      have hsi : s i z = y := Equiv.apply_symm_apply (s i) y
      have hsj : s j z = y := by
        have : z = (s j)⁻¹ y := hij
        rw [this]
        exact Equiv.apply_symm_apply (s j) y
      exact h0 (hsep_s z i j (hsi.trans hsj.symm))
  let ch : Fin 3 → (ℕ → Bool) → ℕ → Fin 3 :=
    fun c₀ bs k => Nat.rec c₀ (fun j c => nextChoice c (bs j)) k
  have hch_zero : ∀ c₀ bs, ch c₀ bs 0 = c₀ := fun _ _ => rfl
  have hch_succ : ∀ c₀ bs k, ch c₀ bs (k + 1) = nextChoice (ch c₀ bs k) (bs k) := fun _ _ _ => rfl
  let stepFn : Fin 3 → Bool × Fin m → Bool × Fin m :=
    fun c u => if u.1 = false then (true, s c u.2) else (false, (s c)⁻¹ u.2)
  let P : Fin 3 → (ℕ → Bool) → ℕ → Bool × Fin m :=
    fun c₀ bs k => Nat.rec (false, x₀) (fun j u => stepFn (ch c₀ bs j) u) k
  have hP_zero : ∀ c₀ bs, P c₀ bs 0 = (false, x₀) := fun _ _ => rfl
  have hP_succ : ∀ c₀ bs k, P c₀ bs (k + 1) = stepFn (ch c₀ bs k) (P c₀ bs k) := fun _ _ _ => rfl
  have hP_fst : ∀ c₀ bs k, (P c₀ bs k).1 = decide (k % 2 = 1) := by
    intro c₀ bs k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hP_succ]
      by_cases hk : k % 2 = 1
      · have hk' : (k + 1) % 2 ≠ 1 := by omega
        have htrue : (P c₀ bs k).1 = true := by simp [ih, hk]
        simp [stepFn, htrue, hk']
      · have hk' : (k + 1) % 2 = 1 := by omega
        have hfalse : (P c₀ bs k).1 = false := by simp [ih, hk]
        simp [stepFn, hfalse, hk']
  have hadj_step : ∀ (c : Fin 3) (u : Bool × Fin m), G₀.Adj u (stepFn c u) := by
    intro c ⟨b, y⟩
    cases b
    · simp only [stepFn, ↓reduceIte]
      refine ⟨by simp [s], Or.inl ⟨rfl, rfl, ?_⟩⟩
      fin_cases c <;> simp [s]
    · simp only [stepFn, Bool.true_eq_false, ↓reduceIte]
      have hne : (true, y) ≠ (false, (s c)⁻¹ y) := by simp
      refine ⟨hne, Or.inr ⟨rfl, rfl, ?_⟩⟩
      fin_cases c
      · simp [s]
      · right; left; simp [s]
      · right; right; simp [s]
  have hstep_inj_c : ∀ (u : Bool × Fin m) (c₁ c₂ : Fin 3),
      stepFn c₁ u = stepFn c₂ u → c₁ = c₂ := by
    intro ⟨b, y⟩ c₁ c₂ heq
    cases b
    · simp only [stepFn, ↓reduceIte, Prod.mk.injEq, true_and] at heq
      exact hsep_s y c₁ c₂ heq
    · simp only [stepFn, Bool.true_eq_false, ↓reduceIte, Prod.mk.injEq, true_and] at heq
      exact hsep_inv y c₁ c₂ heq
  have hnbt_P : ∀ c₀ bs k, P c₀ bs k ≠ P c₀ bs (k + 2) := by
    intro c₀ bs k heq
    have h1 : P c₀ bs (k + 2) = stepFn (ch c₀ bs (k + 1)) (stepFn (ch c₀ bs k) (P c₀ bs k)) := rfl
    rcases hp : P c₀ bs k with ⟨b, y⟩
    rw [hp] at heq h1
    cases b
    · simp only [stepFn, ↓reduceIte, Bool.true_eq_false] at h1
      rw [h1] at heq
      have hy : y = (s (ch c₀ bs (k + 1)))⁻¹ (s (ch c₀ bs k) y) := (Prod.mk.inj heq).2
      have hsy : s (ch c₀ bs (k + 1)) y = s (ch c₀ bs k) y := by
        simpa using congrArg (s (ch c₀ bs (k + 1))) hy
      exact hnc_ne (ch c₀ bs k) (bs k) (hch_succ c₀ bs k ▸ hsep_s y _ _ hsy)
    · simp only [stepFn, Bool.true_eq_false, ↓reduceIte] at h1
      rw [h1] at heq
      have hy : y = s (ch c₀ bs (k + 1)) ((s (ch c₀ bs k))⁻¹ y) := (Prod.mk.inj heq).2
      have hsy : (s (ch c₀ bs (k + 1)))⁻¹ y = (s (ch c₀ bs k))⁻¹ y := by
        simpa using congrArg (⇑(s (ch c₀ bs (k + 1)))⁻¹) hy
      exact hnc_ne (ch c₀ bs k) (bs k) (hch_succ c₀ bs k ▸ hsep_inv y _ _ hsy)
  have hch_pref : ∀ c₀ bs₁ bs₂ k, (∀ j < k, bs₁ j = bs₂ j) → ch c₀ bs₁ k = ch c₀ bs₂ k := by
    intro c₀ bs₁ bs₂ k hagree
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hch_succ, hch_succ, ih (fun j hj => hagree j (by omega)), hagree k (by omega)]
  have hP_pref : ∀ c₀ bs₁ bs₂ r, (∀ j, j + 2 ≤ r → bs₁ j = bs₂ j) →
      ∀ k ≤ r, P c₀ bs₁ k = P c₀ bs₂ k := by
    intro c₀ bs₁ bs₂ r hagree k hkr
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hP_succ, hP_succ, ih (by omega),
        hch_pref c₀ bs₁ bs₂ k (fun j hj => hagree j (by omega))]
  have hP1 : ∀ c₁ c₂ bs₁ bs₂, P c₁ bs₁ 1 = P c₂ bs₂ 1 ↔ c₁ = c₂ := by
    intro c₁ c₂ bs₁ bs₂
    constructor
    · intro h
      exact hstep_inj_c (false, x₀) c₁ c₂ h
    · rintro rfl
      rfl
  have hPrec : ∀ c₁ c₂ bs₁ bs₂ r, 1 ≤ r → (∀ k ≤ r, P c₁ bs₁ k = P c₂ bs₂ k) →
      c₁ = c₂ ∧ ∀ j, j + 2 ≤ r → bs₁ j = bs₂ j := by
    intro c₁ c₂ bs₁ bs₂ r hr1 hall
    have hc12 : c₁ = c₂ := (hP1 c₁ c₂ bs₁ bs₂).mp (hall 1 hr1)
    subst hc12
    refine ⟨rfl, ?_⟩
    have hch_eq : ∀ k, k + 1 ≤ r → ch c₁ bs₁ k = ch c₁ bs₂ k := by
      intro k hkr
      have hpk : P c₁ bs₁ k = P c₁ bs₂ k := hall k (by omega)
      have hpk1 : P c₁ bs₁ (k + 1) = P c₁ bs₂ (k + 1) := hall (k + 1) hkr
      rw [hP_succ, hP_succ, hpk] at hpk1
      exact hstep_inj_c (P c₁ bs₂ k) _ _ hpk1
    intro j hjr
    have hcj : ch c₁ bs₁ j = ch c₁ bs₂ j := hch_eq j (by omega)
    have hcj1 : ch c₁ bs₁ (j + 1) = ch c₁ bs₂ (j + 1) := hch_eq (j + 1) hjr
    rw [hch_succ, hch_succ, hcj] at hcj1
    exact hnc_inj (ch c₁ bs₂ j) (bs₁ j) (bs₂ j) hcj1
  have hPsep : ∀ c bs₁ bs₂ k, (∀ j < k, bs₁ j = bs₂ j) → bs₁ k ≠ bs₂ k →
      P c bs₁ (k + 2) ≠ P c bs₂ (k + 2) := by
    intro c bs₁ bs₂ k hagree hnek heq
    have hpk1 : P c bs₁ (k + 1) = P c bs₂ (k + 1) :=
      hP_pref c bs₁ bs₂ (k + 1) (fun j hj => hagree j (by omega)) (k + 1) le_rfl
    have hck : ch c bs₁ k = ch c bs₂ k := hch_pref c bs₁ bs₂ k hagree
    rw [hP_succ c bs₁ (k + 1), hP_succ c bs₂ (k + 1), hpk1] at heq
    have hck1 : ch c bs₁ (k + 1) = ch c bs₂ (k + 1) := hstep_inj_c (P c bs₂ (k + 1)) _ _ heq
    rw [hch_succ, hch_succ, hck] at hck1
    exact hnek (hnc_inj (ch c bs₂ k) (bs₁ k) (bs₂ k) hck1)
  refine ⟨P, hP_zero, ?_, ?_, ?_, hnbt_P, hP1, hP_pref, hPrec, hPsep⟩
  · intro c bs k
    have hf := hP_fst c bs (2 * k + 1)
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    simpa [hmod] using hf
  · intro c bs k
    have hf := hP_fst c bs (2 * k)
    have hmod : (2 * k) % 2 ≠ 1 := by omega
    simpa [hmod] using hf
  · intro c bs k
    rw [hP_succ]
    exact hadj_step (ch c bs k) (P c bs k)

/-- Three-set inclusion-exclusion identity for finite sets:
`|A ∪ B ∪ C| + |A ∩ B| + |B ∩ C| + |A ∩ C| = |A| + |B| + |C| + |A ∩ B ∩ C|`. -/
private lemma card_union_three_add {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A ∪ B ∪ C).card + (A ∩ B).card + (B ∩ C).card + (A ∩ C).card =
      A.card + B.card + C.card + (A ∩ B ∩ C).card := by
  have h1 : (A ∪ (B ∪ C)).card + (A ∩ (B ∪ C)).card = A.card + (B ∪ C).card :=
    Finset.card_union_add_card_inter A (B ∪ C)
  have h2 : (B ∪ C).card + (B ∩ C).card = B.card + C.card :=
    Finset.card_union_add_card_inter B C
  have hdistr : A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C) := Finset.inter_union_distrib_left A B C
  have hinter3 : (A ∩ B) ∩ (A ∩ C) = A ∩ B ∩ C := by
    ext x
    simp only [Finset.mem_inter]
    tauto
  have h3 : ((A ∩ B) ∪ (A ∩ C)).card + ((A ∩ B) ∩ (A ∩ C)).card =
      (A ∩ B).card + (A ∩ C).card :=
    Finset.card_union_add_card_inter (A ∩ B) (A ∩ C)
  have hassoc : A ∪ (B ∪ C) = A ∪ B ∪ C := (Finset.union_assoc A B C).symm
  rw [hassoc, hdistr] at h1
  rw [hinter3] at h3
  omega

/-- Symmetric Finset union bound Case 1 (`bucket chosen twice`): if `A = A₀ ∪ A₁`, `B = B₀ ∪ B₁`,
`C = C₀ ∪ C₁` are unions of disjoint size-`8` half-sets with `|A_x ∩ B_y| ≤ 4`, `A ∩ B ⊆ A_a`,
`A ∩ C ⊆ A_{a'}`, and `B ∩ C ⊆ B_b`, then `28 ≤ |A ∪ B ∪ C|`. -/
private lemma union_three_ge_28_twice {α : Type*} [DecidableEq α]
    (Af At Bf Bt Cf Ct : Finset α)
    (hAf : Af.card = 8) (hAt : At.card = 8) (hAd : Disjoint Af At)
    (hBf : Bf.card = 8) (hBt : Bt.card = 8) (hBd : Disjoint Bf Bt)
    (hCf : Cf.card = 8) (hCt : Ct.card = 8) (hCd : Disjoint Cf Ct)
    (hAB_cell : ∀ x y : Bool, ((if x then At else Af) ∩ (if y then Bt else Bf)).card ≤ 4)
    (a a' b : Bool)
    (hAB : (Af ∪ At) ∩ (Bf ∪ Bt) ⊆ if a then At else Af)
    (hAC : (Af ∪ At) ∩ (Cf ∪ Ct) ⊆ if a' then At else Af)
    (hBC : (Bf ∪ Bt) ∩ (Cf ∪ Ct) ⊆ if b then Bt else Bf) :
    28 ≤ ((Af ∪ At) ∪ (Bf ∪ Bt) ∪ (Cf ∪ Ct)).card := by
  let A := Af ∪ At
  let B := Bf ∪ Bt
  let C := Cf ∪ Ct
  have hAcard : A.card = 16 := by
    rw [Finset.card_union_of_disjoint hAd, hAf, hAt]
  have hBcard : B.card = 16 := by
    rw [Finset.card_union_of_disjoint hBd, hBf, hBt]
  have hCcard : C.card = 16 := by
    rw [Finset.card_union_of_disjoint hCd, hCf, hCt]
  let Aa : Bool → Finset α := fun x => if x then At else Af
  let Bb : Bool → Finset α := fun x => if x then Bt else Bf
  have hAa_card : ∀ x : Bool, (Aa x).card = 8 := by
    intro x; cases x <;> simp [Aa, hAf, hAt]
  have hBb_card : ∀ x : Bool, (Bb x).card = 8 := by
    intro x; cases x <;> simp [Bb, hBf, hBt]
  have hAa_disj : ∀ x : Bool, Disjoint (Aa x) (Aa (!x)) := by
    intro x; cases x
    · simpa [Aa] using hAd
    · simpa [Aa] using hAd.symm
  have hBC_le : (B ∩ C).card ≤ 8 :=
    (Finset.card_le_card hBC).trans (by rw [hBb_card b])
  by_cases haa : a' = a
  · subst a'
    have hdisj_other : Disjoint (Aa (!a)) (B ∪ C) := by
      rw [Finset.disjoint_left]
      intro z hz_na hz_BC
      have hzA : z ∈ A := by
        cases a <;> simp only [Aa, Bool.not_false, Bool.not_true, ↓reduceIte] at hz_na
        · exact Finset.mem_union_right _ hz_na
        · exact Finset.mem_union_left _ hz_na
      rcases Finset.mem_union.mp hz_BC with hzB | hzC
      · exact Finset.disjoint_left.mp (hAa_disj (!a)) hz_na
          (by simpa [Aa] using hAB (Finset.mem_inter.mpr ⟨hzA, hzB⟩))
      · exact Finset.disjoint_left.mp (hAa_disj (!a)) hz_na
          (by simpa [Aa] using hAC (Finset.mem_inter.mpr ⟨hzA, hzC⟩))
    have hsub : Aa (!a) ∪ (B ∪ C) ⊆ A ∪ B ∪ C := by
      intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · apply Finset.mem_union_left
        apply Finset.mem_union_left
        cases a <;> simp only [Aa, Bool.not_false, Bool.not_true, ↓reduceIte] at hz1
        · exact Finset.mem_union_right _ hz1
        · exact Finset.mem_union_left _ hz1
      · rcases Finset.mem_union.mp hz2 with hzB | hzC
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hzB)
        · exact Finset.mem_union_right _ hzC
    have hcard_u : (Aa (!a) ∪ (B ∪ C)).card = 8 + (B ∪ C).card := by
      rw [Finset.card_union_of_disjoint hdisj_other, hAa_card (!a)]
    have hBC_u : (B ∪ C).card + (B ∩ C).card = 32 := by
      have := Finset.card_union_add_card_inter B C
      omega
    have hle : (Aa (!a) ∪ (B ∪ C)).card ≤ (A ∪ B ∪ C).card := Finset.card_le_card hsub
    change 28 ≤ (A ∪ B ∪ C).card
    omega
  · have ha'_eq : a' = !a := by cases a <;> cases a' <;> simp_all
    subst a'
    have hAC_le : (A ∩ C).card ≤ 8 :=
      (Finset.card_le_card hAC).trans (by rw [hAa_card (!a)])
    have hdisj_Bb : Disjoint (Aa a ∩ Bb b) (B ∩ C) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzC : z ∈ C := (Finset.mem_inter.mp hz2).2
      have hzAa : z ∈ Aa a := (Finset.mem_inter.mp hz1).1
      have hzA : z ∈ A := by
        cases a <;> simp only [Aa, ↓reduceIte] at hzAa
        · exact Finset.mem_union_left _ hzAa
        · exact Finset.mem_union_right _ hzAa
      have hzAna : z ∈ Aa (!a) := hAC (Finset.mem_inter.mpr ⟨hzA, hzC⟩)
      exact Finset.disjoint_left.mp (hAa_disj a) hzAa hzAna
    have hsub_Bb : (Aa a ∩ Bb b) ∪ (B ∩ C) ⊆ Bb b :=
      Finset.union_subset Finset.inter_subset_right hBC
    have hsum_Bb : (Aa a ∩ Bb b).card + (B ∩ C).card ≤ 8 := by
      have hle := Finset.card_le_card hsub_Bb
      rw [Finset.card_union_of_disjoint hdisj_Bb, hBb_card b] at hle
      exact hle
    have hAB_split : A ∩ B ⊆ (Aa a ∩ Bb b) ∪ (Aa a ∩ Bb (!b)) := by
      intro z hz
      have hzAa : z ∈ Aa a := hAB hz
      have hzB : z ∈ B := (Finset.mem_inter.mp hz).2
      rcases Finset.mem_union.mp hzB with hzBf | hzBt
      · cases b
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAa, hzBf⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAa, hzBf⟩)
      · cases b
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAa, hzBt⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAa, hzBt⟩)
    have hAB_le : (A ∩ B).card ≤ (Aa a ∩ Bb b).card + 4 := by
      have h1 := (Finset.card_le_card hAB_split).trans (Finset.card_union_le _ _)
      have h2 : (Aa a ∩ Bb (!b)).card ≤ 4 := hAB_cell a (!b)
      omega
    have hie := card_union_three_add A B C
    change 28 ≤ (A ∪ B ∪ C).card
    omega

/-- Symmetric Finset union bound Case 2 (`cyclic half-branch containment`): if `A ∩ B ⊆ A_a`,
`B ∩ C ⊆ B_b`, and `A ∩ C ⊆ C_c` with all cell intersections `≤ 4`, then `28 ≤ |A ∪ B ∪ C|`. -/
private lemma union_three_ge_28_cyclic {α : Type*} [DecidableEq α]
    (Af At Bf Bt Cf Ct : Finset α)
    (hAf : Af.card = 8) (hAt : At.card = 8) (hAd : Disjoint Af At)
    (hBf : Bf.card = 8) (hBt : Bt.card = 8) (hBd : Disjoint Bf Bt)
    (hCf : Cf.card = 8) (hCt : Ct.card = 8) (hCd : Disjoint Cf Ct)
    (hAB_cell : ∀ x y : Bool, ((if x then At else Af) ∩ (if y then Bt else Bf)).card ≤ 4)
    (hBC_cell : ∀ x y : Bool, ((if x then Bt else Bf) ∩ (if y then Ct else Cf)).card ≤ 4)
    (hAC_cell : ∀ x y : Bool, ((if x then At else Af) ∩ (if y then Ct else Cf)).card ≤ 4)
    (a b c : Bool)
    (hAB : (Af ∪ At) ∩ (Bf ∪ Bt) ⊆ if a then At else Af)
    (hBC : (Bf ∪ Bt) ∩ (Cf ∪ Ct) ⊆ if b then Bt else Bf)
    (hAC : (Af ∪ At) ∩ (Cf ∪ Ct) ⊆ if c then Ct else Cf) :
    28 ≤ ((Af ∪ At) ∪ (Bf ∪ Bt) ∪ (Cf ∪ Ct)).card := by
  let A := Af ∪ At
  let B := Bf ∪ Bt
  let C := Cf ∪ Ct
  have hAcard : A.card = 16 := by rw [Finset.card_union_of_disjoint hAd, hAf, hAt]
  have hBcard : B.card = 16 := by rw [Finset.card_union_of_disjoint hBd, hBf, hBt]
  have hCcard : C.card = 16 := by rw [Finset.card_union_of_disjoint hCd, hCf, hCt]
  let Aa : Bool → Finset α := fun x => if x then At else Af
  let Bb : Bool → Finset α := fun x => if x then Bt else Bf
  let Cc : Bool → Finset α := fun x => if x then Ct else Cf
  have hAa_sub : ∀ x : Bool, Aa x ⊆ A := by
    intro x; cases x <;> simp [Aa, A, Finset.subset_union_left, Finset.subset_union_right]
  have hBb_sub : ∀ x : Bool, Bb x ⊆ B := by
    intro x; cases x <;> simp [Bb, B, Finset.subset_union_left, Finset.subset_union_right]
  have hCc_sub : ∀ x : Bool, Cc x ⊆ C := by
    intro x; cases x <;> simp [Cc, C, Finset.subset_union_left, Finset.subset_union_right]
  have hAa_card : (Aa a).card = 8 := by cases a <;> simp [Aa, hAf, hAt]
  have hBb_card : (Bb b).card = 8 := by cases b <;> simp [Bb, hBf, hBt]
  have hCc_card : (Cc c).card = 8 := by cases c <;> simp [Cc, hCf, hCt]
  -- 1. Inside Aa a: (A ∩ B) and (Aa a ∩ Cc c) have intersection A ∩ B ∩ C
  have hsub_Aa : (A ∩ B) ∪ (Aa a ∩ Cc c) ⊆ Aa a :=
    Finset.union_subset hAB Finset.inter_subset_left
  have hinter_Aa : (A ∩ B) ∩ (Aa a ∩ Cc c) = A ∩ B ∩ C := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨hzA, hzB⟩, ⟨_, hzCc⟩⟩
      exact ⟨⟨hzA, hzB⟩, hCc_sub c hzCc⟩
    · rintro ⟨⟨hzA, hzB⟩, hzC⟩
      exact ⟨⟨hzA, hzB⟩, ⟨hAB (Finset.mem_inter.mpr ⟨hzA, hzB⟩),
        hAC (Finset.mem_inter.mpr ⟨hzA, hzC⟩)⟩⟩
  have hineq_A : (A ∩ B).card + (Aa a ∩ Cc c).card ≤ 8 + (A ∩ B ∩ C).card := by
    have h1 := Finset.card_union_add_card_inter (A ∩ B) (Aa a ∩ Cc c)
    have h2 := Finset.card_le_card hsub_Aa
    rw [hinter_Aa] at h1
    rw [hAa_card] at h2
    omega
  -- 2. Inside Bb b: (B ∩ C) and (Aa a ∩ Bb b) have intersection A ∩ B ∩ C
  have hsub_Bb : (B ∩ C) ∪ (Aa a ∩ Bb b) ⊆ Bb b :=
    Finset.union_subset hBC Finset.inter_subset_right
  have hinter_Bb : (B ∩ C) ∩ (Aa a ∩ Bb b) = A ∩ B ∩ C := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨hzB, hzC⟩, ⟨hzAa, _⟩⟩
      exact ⟨⟨hAa_sub a hzAa, hzB⟩, hzC⟩
    · rintro ⟨⟨hzA, hzB⟩, hzC⟩
      exact ⟨⟨hzB, hzC⟩, ⟨hAB (Finset.mem_inter.mpr ⟨hzA, hzB⟩),
        hBC (Finset.mem_inter.mpr ⟨hzB, hzC⟩)⟩⟩
  have hineq_B : (B ∩ C).card + (Aa a ∩ Bb b).card ≤ 8 + (A ∩ B ∩ C).card := by
    have h1 := Finset.card_union_add_card_inter (B ∩ C) (Aa a ∩ Bb b)
    have h2 := Finset.card_le_card hsub_Bb
    rw [hinter_Bb] at h1
    rw [hBb_card] at h2
    omega
  -- 3. Inside Cc c: (A ∩ C) and (Bb b ∩ Cc c) have intersection A ∩ B ∩ C
  have hsub_Cc : (A ∩ C) ∪ (Bb b ∩ Cc c) ⊆ Cc c :=
    Finset.union_subset hAC Finset.inter_subset_right
  have hinter_Cc : (A ∩ C) ∩ (Bb b ∩ Cc c) = A ∩ B ∩ C := by
    ext z
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨⟨hzA, hzC⟩, ⟨hzBb, _⟩⟩
      exact ⟨⟨hzA, hBb_sub b hzBb⟩, hzC⟩
    · rintro ⟨⟨hzA, hzB⟩, hzC⟩
      exact ⟨⟨hzA, hzC⟩, ⟨hBC (Finset.mem_inter.mpr ⟨hzB, hzC⟩),
        hAC (Finset.mem_inter.mpr ⟨hzA, hzC⟩)⟩⟩
  have hineq_C : (A ∩ C).card + (Bb b ∩ Cc c).card ≤ 8 + (A ∩ B ∩ C).card := by
    have h1 := Finset.card_union_add_card_inter (A ∩ C) (Bb b ∩ Cc c)
    have h2 := Finset.card_le_card hsub_Cc
    rw [hinter_Cc] at h1
    rw [hCc_card] at h2
    omega
  -- 4. Half-branch splits
  have hAB_split : A ∩ B ⊆ (Aa a ∩ Bb b) ∪ (Aa a ∩ Bb (!b)) := by
    intro z hz
    have hzAa : z ∈ Aa a := hAB hz
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hzBf | hzBt
    · cases b
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAa, hzBf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAa, hzBf⟩)
    · cases b
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAa, hzBt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAa, hzBt⟩)
  have hAB_le : (A ∩ B).card ≤ (Aa a ∩ Bb b).card + 4 := by
    have h1 := (Finset.card_le_card hAB_split).trans (Finset.card_union_le _ _)
    have h2 : (Aa a ∩ Bb (!b)).card ≤ 4 := hAB_cell a (!b)
    omega
  have hBC_split : B ∩ C ⊆ (Bb b ∩ Cc c) ∪ (Bb b ∩ Cc (!c)) := by
    intro z hz
    have hzBb : z ∈ Bb b := hBC hz
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).2 with hzCf | hzCt
    · cases c
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzBb, hzCf⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzBb, hzCf⟩)
    · cases c
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzBb, hzCt⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzBb, hzCt⟩)
  have hBC_le : (B ∩ C).card ≤ (Bb b ∩ Cc c).card + 4 := by
    have h1 := (Finset.card_le_card hBC_split).trans (Finset.card_union_le _ _)
    have h2 : (Bb b ∩ Cc (!c)).card ≤ 4 := hBC_cell b (!c)
    omega
  have hAC_split : A ∩ C ⊆ (Aa a ∩ Cc c) ∪ (Aa (!a) ∩ Cc c) := by
    intro z hz
    have hzCc : z ∈ Cc c := hAC hz
    rcases Finset.mem_union.mp (Finset.mem_inter.mp hz).1 with hzAf | hzAt
    · cases a
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAf, hzCc⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAf, hzCc⟩)
    · cases a
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzAt, hzCc⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzAt, hzCc⟩)
  have hAC_le : (A ∩ C).card ≤ (Aa a ∩ Cc c).card + 4 := by
    have h1 := (Finset.card_le_card hAC_split).trans (Finset.card_union_le _ _)
    have h2 : (Aa (!a) ∩ Cc c).card ≤ 4 := hAC_cell (!a) c
    omega
  -- 5. Triple intersection <= 4
  have hT_sub : A ∩ B ∩ C ⊆ Aa a ∩ Bb b := by
    intro z hz
    rcases Finset.mem_inter.mp hz with ⟨hzAB, hzC⟩
    exact Finset.mem_inter.mpr ⟨hAB hzAB,
      hBC (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hzAB).2, hzC⟩)⟩
  have hT_le : (A ∩ B ∩ C).card ≤ 4 :=
    (Finset.card_le_card hT_sub).trans (hAB_cell a b)
  have hie := card_union_three_add A B C
  change 28 ≤ (A ∪ B ∪ C).card
  omega

private lemma union_three_perm {α : Type*} [DecidableEq α] (F : Fin 3 → Finset α)
    (i j k : Fin 3)
    (h0 : (0 : Fin 3) = i ∨ (0 : Fin 3) = j ∨ (0 : Fin 3) = k)
    (h1 : (1 : Fin 3) = i ∨ (1 : Fin 3) = j ∨ (1 : Fin 3) = k)
    (h2 : (2 : Fin 3) = i ∨ (2 : Fin 3) = j ∨ (2 : Fin 3) = k) :
    F i ∪ F j ∪ F k = F 0 ∪ F 1 ∪ F 2 := by
  ext z
  simp only [Finset.mem_union]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at h0 h1 h2 <;> tauto

private lemma depth5_union_ge_28 {α : Type*} [DecidableEq α]
    (M : Fin 3 → Bool → Finset α)
    (hM_card : ∀ (i : Fin 3) (a : Bool), (M i a).card = 8)
    (hM_disj : ∀ i : Fin 3, Disjoint (M i false) (M i true))
    (hcell_le_4 : ∀ {i j : Fin 3}, i ≠ j → ∀ (a b : Bool), (M i a ∩ M j b).card ≤ 4)
    (hdiag_empty : ∀ {i j : Fin 3}, i ≠ j → ∀ (a b : Bool),
      (M i a ∩ M j b).Nonempty → (M i (!a) ∩ M j (!b)).Nonempty → False) :
    28 ≤ ((M 0 false ∪ M 0 true) ∪ (M 1 false ∪ M 1 true) ∪ (M 2 false ∪ M 2 true)).card := by
  let Bset : Fin 3 → Finset α := fun i => M i false ∪ M i true
  have hpair_side : ∀ {i j : Fin 3}, i ≠ j →
      (∃ a : Bool, Bset i ∩ Bset j ⊆ M i a) ∨ (∃ b : Bool, Bset i ∩ Bset j ⊆ M j b) := by
    intro i j hij
    have hd1 : ¬ ((M i false ∩ M j false).Nonempty ∧ (M i true ∩ M j true).Nonempty) :=
      fun ⟨h1, h2⟩ => hdiag_empty hij false false h1 h2
    have hd2 : ¬ ((M i false ∩ M j true).Nonempty ∧ (M i true ∩ M j false).Nonempty) :=
      fun ⟨h1, h2⟩ => hdiag_empty hij false true h1 h2
    rw [not_and_or, Finset.not_nonempty_iff_eq_empty, Finset.not_nonempty_iff_eq_empty] at hd1 hd2
    have hmem : ∀ z, z ∈ Bset i ∩ Bset j →
        z ∈ (M i false ∩ M j false) ∪ (M i false ∩ M j true) ∪
            (M i true ∩ M j false) ∪ (M i true ∩ M j true) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzi, hzj⟩
      rcases Finset.mem_union.mp hzi with hzif | hzit <;>
        rcases Finset.mem_union.mp hzj with hzjf | hzjt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_inter.mpr ⟨hzif, hzjf⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hzif, hzjt⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_inter.mpr ⟨hzit, hzjf⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzit, hzjt⟩)
    rcases hd1 with hff | htt <;> rcases hd2 with hft | htf
    · left; refine ⟨true, fun z hz => ?_⟩
      have hm := hmem z hz
      simp only [hff, hft, Finset.empty_union, Finset.mem_union, Finset.mem_inter] at hm
      rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
    · right; refine ⟨true, fun z hz => ?_⟩
      have hm := hmem z hz
      simp only [hff, htf, Finset.empty_union, Finset.union_empty, Finset.mem_union,
        Finset.mem_inter] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    · right; refine ⟨false, fun z hz => ?_⟩
      have hm := hmem z hz
      simp only [htt, hft, Finset.union_empty, Finset.mem_union, Finset.mem_inter] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
    · left; refine ⟨false, fun z hz => ?_⟩
      have hm := hmem z hz
      simp only [htt, htf, Finset.union_empty, Finset.mem_union, Finset.mem_inter] at hm
      rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h
  have hcell_if : ∀ {i j : Fin 3}, i ≠ j → ∀ x y : Bool,
      ((if x then M i true else M i false) ∩ (if y then M j true else M j false)).card ≤ 4 := by
    intro i j hij x y
    cases x <;> cases y <;> exact hcell_le_4 hij _ _
  have htwice_idx : ∀ (i j k : Fin 3), i ≠ j → i ≠ k → j ≠ k →
      Bset i ∪ Bset j ∪ Bset k = Bset 0 ∪ Bset 1 ∪ Bset 2 →
      (∃ a : Bool, Bset i ∩ Bset j ⊆ M i a) →
      (∃ a' : Bool, Bset i ∩ Bset k ⊆ M i a') →
      (∃ b : Bool, Bset j ∩ Bset k ⊆ M j b) →
      28 ≤ (Bset 0 ∪ Bset 1 ∪ Bset 2).card := by
    intro i j k hij hik hjk heq_u ⟨a, h1⟩ ⟨a', h2⟩ ⟨b, h3⟩
    rw [← heq_u]
    refine union_three_ge_28_twice (M i false) (M i true) (M j false) (M j true)
      (M k false) (M k true)
      (hM_card i false) (hM_card i true) (hM_disj i)
      (hM_card j false) (hM_card j true) (hM_disj j)
      (hM_card k false) (hM_card k true) (hM_disj k)
      (hcell_if hij) a a' b ?_ ?_ ?_
    · cases a <;> exact h1
    · cases a' <;> exact h2
    · cases b <;> exact h3
  have hcyclic_idx : ∀ (i j k : Fin 3), i ≠ j → j ≠ k → i ≠ k →
      Bset i ∪ Bset j ∪ Bset k = Bset 0 ∪ Bset 1 ∪ Bset 2 →
      (∃ a : Bool, Bset i ∩ Bset j ⊆ M i a) →
      (∃ b : Bool, Bset j ∩ Bset k ⊆ M j b) →
      (∃ c : Bool, Bset i ∩ Bset k ⊆ M k c) →
      28 ≤ (Bset 0 ∪ Bset 1 ∪ Bset 2).card := by
    intro i j k hij hjk hik heq_u ⟨a, h1⟩ ⟨b, h2⟩ ⟨c, h3⟩
    rw [← heq_u]
    refine union_three_ge_28_cyclic (M i false) (M i true) (M j false) (M j true)
      (M k false) (M k true)
      (hM_card i false) (hM_card i true) (hM_disj i)
      (hM_card j false) (hM_card j true) (hM_disj j)
      (hM_card k false) (hM_card k true) (hM_disj k)
      (hcell_if hij) (hcell_if hjk) (hcell_if hik) a b c ?_ ?_ ?_
    · cases a <;> exact h1
    · cases b <;> exact h2
    · cases c <;> exact h3
  have hswap : ∀ {i j k : Fin 3}, (∃ a : Bool, Bset i ∩ Bset j ⊆ M k a) →
      (∃ a : Bool, Bset j ∩ Bset i ⊆ M k a) := by
    rintro i j k ⟨a, h⟩
    exact ⟨a, (Finset.inter_comm (Bset j) (Bset i)).trans_subset h⟩
  have hp01 := hpair_side (i := 0) (j := 1) (by decide)
  have hp02 := hpair_side (i := 0) (j := 2) (by decide)
  have hp12 := hpair_side (i := 1) (j := 2) (by decide)
  change 28 ≤ (Bset 0 ∪ Bset 1 ∪ Bset 2).card
  rcases hp01 with h01 | h10 <;> rcases hp02 with h02 | h20 <;> rcases hp12 with h12 | h21
  · exact htwice_idx 0 1 2 (by decide) (by decide) (by decide) rfl h01 h02 h12
  · exact htwice_idx 0 2 1 (by decide) (by decide) (by decide)
      (union_three_perm Bset 0 2 1 (by decide) (by decide) (by decide)) h02 h01 (hswap h21)
  · exact hcyclic_idx 0 1 2 (by decide) (by decide) (by decide) rfl h01 h12 h20
  · exact htwice_idx 2 0 1 (by decide) (by decide) (by decide)
      (union_three_perm Bset 2 0 1 (by decide) (by decide) (by decide))
      (hswap h20) (hswap h21) h01
  · exact htwice_idx 1 0 2 (by decide) (by decide) (by decide)
      (union_three_perm Bset 1 0 2 (by decide) (by decide) (by decide))
      (hswap h10) h12 h02
  · exact hcyclic_idx 0 2 1 (by decide) (by decide) (by decide)
      (union_three_perm Bset 0 2 1 (by decide) (by decide) (by decide)) h02 (hswap h21) h10
  · exact htwice_idx 1 2 0 (by decide) (by decide) (by decide)
      (union_three_perm Bset 1 2 0 (by decide) (by decide) (by decide))
      h12 (hswap h10) (hswap h20)
  · exact htwice_idx 2 1 0 (by decide) (by decide) (by decide)
      (union_three_perm Bset 2 1 0 (by decide) (by decide) (by decide))
      (hswap h21) (hswap h20) (hswap h10)

/-- Girth-`10` sphere-intersection bound: if `G₀` is `{C4, C6, C8, C16}`-free and `¬ m.Prime`,
then `44 ≤ m`. -/
private lemma girth10_part_card_ge_44 {m : ℕ} (hm : 0 < m) {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hm_not_prime : ¬ m.Prime)
    (hc4 : ¬ cycleGraph 4 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc16 : ¬ cycleGraph 16 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) :
    44 ≤ m := by
  let G₀ : SimpleGraph (Bool × Fin m) :=
    SimpleGraph.fromRel (fun u v =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  have hbip : ∀ ⦃u v : Bool × Fin m⦄, G₀.Adj u v → u.1 ≠ v.1 := by
    intro u v ⟨_, huv⟩
    rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
  have hno8 : ∀ (L : ℕ) (hL3 : 3 ≤ L), L ≤ 8 → ∀ (v : Fin L → Bool × Fin m),
      (∀ i : Fin L, G₀.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) → False :=
    fun L hL3 hL8 v hadj hnbt =>
      no_closed_nbt_walk_le_9 Prod.fst hbip hc4 hc6 hc8 hL3 (by omega) v hadj hnbt
  rcases exists_nbt_tree_paths hsep ⟨0, hm⟩ with
    ⟨P, hP0, hPodd, _, hPadj, hPnbt, hP1, hPpref, hPrec, hPsep⟩
  let mkBs : Bool → Bool → Bool → Bool → ℕ → Bool :=
    fun a b₁ b₂ b₃ k =>
      match k with
      | 0 => a
      | 1 => b₁
      | 2 => b₂
      | 3 => b₃
      | _ => false
  let f5 : Fin 3 → Bool → Bool → Bool → Bool → Fin m :=
    fun i a b₁ b₂ b₃ => (P i (mkBs a b₁ b₂ b₃) 5).2
  have hf5_eq : ∀ i a b₁ b₂ b₃, P i (mkBs a b₁ b₂ b₃) 5 = (true, f5 i a b₁ b₂ b₃) := by
    intro i a b₁ b₂ b₃
    exact Prod.ext (hPodd i (mkBs a b₁ b₂ b₃) 2) rfl
  -- Depth-4 endpoints from distinct branches never collide (4 + 4 = 8)
  have hd4_ne : ∀ {i j : Fin 3} (hij : i ≠ j) (bs₁ bs₂ : ℕ → Bool),
      P i bs₁ 4 ≠ P j bs₂ 4 := by
    intro i j hij bs₁ bs₂ heq
    have huniq := open_nbt_paths_unique 8 hno8 8 (r := 4) (t := 4) rfl (by omega)
      (P i bs₁) (P j bs₂) ((hP0 i bs₁).trans (hP0 j bs₂).symm) heq
      (fun k _ => hPadj i bs₁ k) (fun k _ => hPnbt i bs₁ k)
      (fun k _ => hPadj j bs₂ k) (fun k _ => hPnbt j bs₂ k)
    exact hij ((hP1 i j bs₁ bs₂).mp (huniq.2 1 (by omega)))
  -- Within-branch injectivity of f5 i
  have hf5_inj : ∀ i : Fin 3,
      Function.Injective (fun t : Bool × Bool × Bool × Bool => f5 i t.1 t.2.1 t.2.2.1 t.2.2.2) := by
    intro i ⟨a, b₁, b₂, b₃⟩ ⟨a', b₁', b₂', b₃'⟩ heq
    let bs₁ := mkBs a b₁ b₂ b₃
    let bs₂ := mkBs a' b₁' b₂' b₃'
    let q₁ : ℕ → Bool × Fin m := fun k => P i bs₁ (k + 1)
    let q₂ : ℕ → Bool × Fin m := fun k => P i bs₂ (k + 1)
    have hq0 : q₁ 0 = q₂ 0 := (hP1 i i bs₁ bs₂).mpr rfl
    have hq4 : q₁ 4 = q₂ 4 := by
      dsimp only at heq
      change P i bs₁ 5 = P i bs₂ 5
      rw [hf5_eq, hf5_eq, heq]
    have huniq := open_nbt_paths_unique 8 hno8 8 (r := 4) (t := 4) rfl (by omega) q₁ q₂ hq0 hq4
      (fun k _ => hPadj i bs₁ (k + 1)) (fun k _ => hPnbt i bs₁ (k + 1))
      (fun k _ => hPadj i bs₂ (k + 1)) (fun k _ => hPnbt i bs₂ (k + 1))
    have hall5 : ∀ k ≤ 5, P i bs₁ k = P i bs₂ k := by
      intro k hk
      cases k with
      | zero => rw [hP0, hP0]
      | succ k => exact huniq.2 k (by omega)
    have hrec := (hPrec i i bs₁ bs₂ 5 (by omega) hall5).2
    have h0 := hrec 0 (by omega)
    have h1 := hrec 1 (by omega)
    have h2 := hrec 2 (by omega)
    have h3 := hrec 3 (by omega)
    simp only [bs₁, bs₂, mkBs] at h0 h1 h2 h3
    rw [h0, h1, h2, h3]
  -- Define half-branches M i a and subcells Msub i a b₁
  let Msub : Fin 3 → Bool → Bool → Finset (Fin m) :=
    fun i a b₁ => Finset.univ.image (fun p : Bool × Bool => f5 i a b₁ p.1 p.2)
  let M : Fin 3 → Bool → Finset (Fin m) :=
    fun i a => Msub i a false ∪ Msub i a true
  let Bset : Fin 3 → Finset (Fin m) :=
    fun i => M i false ∪ M i true
  have hM_card : ∀ (i : Fin 3) (a : Bool), (M i a).card = 8 := by
    intro i a
    let g : Bool × Bool × Bool → Fin m := fun t => f5 i a t.1 t.2.1 t.2.2
    have hg_inj : Function.Injective g := by
      intro t₁ t₂ h
      have hinj := @hf5_inj i (a, t₁.1, t₁.2.1, t₁.2.2) (a, t₂.1, t₂.2.1, t₂.2.2) h
      simpa using hinj
    have hM_eq : M i a = Finset.univ.image g := by
      ext z
      simp only [M, Msub, g, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists]
      constructor
      · rintro (⟨b₂, b₃, rfl⟩ | ⟨b₂, b₃, rfl⟩)
        · exact ⟨false, b₂, b₃, rfl⟩
        · exact ⟨true, b₂, b₃, rfl⟩
      · rintro ⟨b₁, b₂, b₃, rfl⟩
        cases b₁
        · exact Or.inl ⟨b₂, b₃, rfl⟩
        · exact Or.inr ⟨b₂, b₃, rfl⟩
    rw [hM_eq, Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
    decide
  have hM_disj : ∀ i : Fin 3, Disjoint (M i false) (M i true) := by
    intro i
    rw [Finset.disjoint_left]
    intro z hzf hzt
    simp only [M, Msub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Prod.exists] at hzf hzt
    have hex_f : ∃ b₁ b₂ b₃, f5 i false b₁ b₂ b₃ = z := by
      rcases hzf with ⟨b₂, b₃, h⟩ | ⟨b₂, b₃, h⟩
      · exact ⟨false, b₂, b₃, h⟩
      · exact ⟨true, b₂, b₃, h⟩
    have hex_t : ∃ d₁ d₂ d₃, f5 i true d₁ d₂ d₃ = z := by
      rcases hzt with ⟨d₂, d₃, h⟩ | ⟨d₂, d₃, h⟩
      · exact ⟨false, d₂, d₃, h⟩
      · exact ⟨true, d₂, d₃, h⟩
    rcases hex_f with ⟨b₁, b₂, b₃, h1⟩
    rcases hex_t with ⟨d₁, d₂, d₃, h2⟩
    have hinj := @hf5_inj i (false, b₁, b₂, b₃) (true, d₁, d₂, d₃) (h1.trans h2.symm)
    simp at hinj
  -- Subcell intersection bound <= 1
  have hsubcell_le_1 : ∀ {i j : Fin 3}, i ≠ j → ∀ (a b₁ b d₁ : Bool),
      (Msub i a b₁ ∩ Msub j b d₁).card ≤ 1 := by
    intro i j hij a b₁ b d₁
    rw [Finset.card_le_one]
    intro z₁ hz₁ z₂ hz₂
    rcases Finset.mem_inter.mp hz₁ with ⟨hz₁i, hz₁j⟩
    rcases Finset.mem_inter.mp hz₂ with ⟨hz₂i, hz₂j⟩
    simp only [Msub, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists] at hz₁i hz₁j hz₂i hz₂j
    rcases hz₁i with ⟨b₂, b₃, hb_z₁⟩
    rcases hz₁j with ⟨d₂, d₃, hd_z₁⟩
    rcases hz₂i with ⟨b₂', b₃', hb_z₂⟩
    rcases hz₂j with ⟨d₂', d₃', hd_z₂⟩
    let bsi := mkBs a b₁ b₂ b₃
    let bsj := mkBs b d₁ d₂ d₃
    let bsi' := mkBs a b₁ b₂' b₃'
    let bsj' := mkBs b d₁ d₂' d₃'
    have hPi5 : P i bsi 5 = P j bsj 5 := by
      rw [hf5_eq, hf5_eq, hb_z₁, hd_z₁]
    have hPi5' : P i bsi' 5 = P j bsj' 5 := by
      rw [hf5_eq, hf5_eq, hb_z₂, hd_z₂]
    have hPi3 : P i bsi 3 = P i bsi' 3 := by
      refine hPpref i bsi bsi' 3 (fun t ht => ?_) 3 le_rfl
      have ht1 : t = 0 ∨ t = 1 := by omega
      rcases ht1 with rfl | rfl <;> rfl
    have hPj3 : P j bsj 3 = P j bsj' 3 := by
      refine hPpref j bsj bsj' 3 (fun t ht => ?_) 3 le_rfl
      have ht1 : t = 0 ∨ t = 1 := by omega
      rcases ht1 with rfl | rfl <;> rfl
    let W : ℕ → Bool × Fin m := fun k =>
      match k with
      | 0 => P i bsi 3
      | 1 => P i bsi 4
      | 2 => P i bsi 5
      | 3 => P j bsj 4
      | _ => P j bsj 3
    let W' : ℕ → Bool × Fin m := fun k =>
      match k with
      | 0 => P i bsi' 3
      | 1 => P i bsi' 4
      | 2 => P i bsi' 5
      | 3 => P j bsj' 4
      | _ => P j bsj' 3
    have hWadj : ∀ k < 4, G₀.Adj (W k) (W (k + 1)) := by
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact hPadj i bsi 3
      · exact hPadj i bsi 4
      · change G₀.Adj (P i bsi 5) (P j bsj 4)
        rw [hPi5]
        exact (hPadj j bsj 4).symm
      · exact (hPadj j bsj 3).symm
    have hWadj' : ∀ k < 4, G₀.Adj (W' k) (W' (k + 1)) := by
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl
      · exact hPadj i bsi' 3
      · exact hPadj i bsi' 4
      · change G₀.Adj (P i bsi' 5) (P j bsj' 4)
        rw [hPi5']
        exact (hPadj j bsj' 4).symm
      · exact (hPadj j bsj' 3).symm
    have hWnbt : ∀ k, k + 2 ≤ 4 → W k ≠ W (k + 2) := by
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact hPnbt i bsi 3
      · exact hd4_ne hij bsi bsj
      · change P i bsi 5 ≠ P j bsj 3
        rw [hPi5]
        exact (hPnbt j bsj 3).symm
    have hWnbt' : ∀ k, k + 2 ≤ 4 → W' k ≠ W' (k + 2) := by
      intro k hk
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · exact hPnbt i bsi' 3
      · exact hd4_ne hij bsi' bsj'
      · change P i bsi' 5 ≠ P j bsj' 3
        rw [hPi5']
        exact (hPnbt j bsj' 3).symm
    have huniq := open_nbt_paths_unique 8 hno8 8 (r := 4) (t := 4) rfl (by omega)
      W W' hPi3 hPj3 hWadj hWnbt hWadj' hWnbt'
    have hmid : W 2 = W' 2 := huniq.2 2 (by omega)
    change P i bsi 5 = P i bsi' 5 at hmid
    rw [hf5_eq, hf5_eq, hb_z₁, hb_z₂] at hmid
    exact (Prod.mk.inj hmid).2
  -- Cell intersection bound <= 4
  have hcell_le_4 : ∀ {i j : Fin 3}, i ≠ j → ∀ (a b : Bool),
      (M i a ∩ M j b).card ≤ 4 := by
    intro i j hij a b
    have hcov : M i a ∩ M j b ⊆
        ((Msub i a false ∩ Msub j b false) ∪ (Msub i a false ∩ Msub j b true)) ∪
        ((Msub i a true ∩ Msub j b false) ∪ (Msub i a true ∩ Msub j b true)) := by
      intro z hz
      rcases Finset.mem_inter.mp hz with ⟨hzi, hzj⟩
      rcases Finset.mem_union.mp hzi with hzif | hzit <;>
        rcases Finset.mem_union.mp hzj with hzjf | hzjt
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzif, hzjf⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzif, hzjt⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hzit, hzjf⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hzit, hzjt⟩))
    have hc1 := hsubcell_le_1 hij a false b false
    have hc2 := hsubcell_le_1 hij a false b true
    have hc3 := hsubcell_le_1 hij a true b false
    have hc4 := hsubcell_le_1 hij a true b true
    have hu0 := Finset.card_le_card hcov
    have hu1 := Finset.card_union_le
      ((Msub i a false ∩ Msub j b false) ∪ (Msub i a false ∩ Msub j b true))
      ((Msub i a true ∩ Msub j b false) ∪ (Msub i a true ∩ Msub j b true))
    have hu2 := Finset.card_union_le
      (Msub i a false ∩ Msub j b false) (Msub i a false ∩ Msub j b true)
    have hu3 := Finset.card_union_le
      (Msub i a true ∩ Msub j b false) (Msub i a true ∩ Msub j b true)
    omega
  -- Diagonal 16-cycle exclusion
  have hdiag_empty : ∀ {i j : Fin 3}, i ≠ j → ∀ (a b : Bool),
      (M i a ∩ M j b).Nonempty → (M i (!a) ∩ M j (!b)).Nonempty → False := by
    intro i j hij a b ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩
    apply hc16
    have hexM : ∀ (c : Fin 3) (x : Bool) (z : Fin m), z ∈ M c x →
        ∃ b₁ b₂ b₃ : Bool, f5 c x b₁ b₂ b₃ = z := by
      intro c x z hz
      simp only [M, Msub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists] at hz
      rcases hz with ⟨b₂, b₃, h⟩ | ⟨b₂, b₃, h⟩
      · exact ⟨false, b₂, b₃, h⟩
      · exact ⟨true, b₂, b₃, h⟩
    rcases Finset.mem_inter.mp hz₁ with ⟨hz₁i, hz₁j⟩
    rcases Finset.mem_inter.mp hz₂ with ⟨hz₂i, hz₂j⟩
    rcases hexM i a z₁ hz₁i with ⟨bi1, bi2, bi3, hbi_z₁⟩
    rcases hexM j b z₁ hz₁j with ⟨bj1, bj2, bj3, hbj_z₁⟩
    rcases hexM i (!a) z₂ hz₂i with ⟨bi1', bi2', bi3', hbi_z₂⟩
    rcases hexM j (!b) z₂ hz₂j with ⟨bj1', bj2', bj3', hbj_z₂⟩
    let bsi1 := mkBs a bi1 bi2 bi3
    let bsj1 := mkBs b bj1 bj2 bj3
    let bsi2 := mkBs (!a) bi1' bi2' bi3'
    let bsj2 := mkBs (!b) bj1' bj2' bj3'
    have hz1_eq : P i bsi1 5 = P j bsj1 5 := by
      rw [hf5_eq, hf5_eq, hbi_z₁, hbj_z₁]
    have hz2_eq : P j bsj2 5 = P i bsi2 5 := by
      rw [hf5_eq, hf5_eq, hbj_z₂, hbi_z₂]
    have hri_eq : P i bsi1 1 = P i bsi2 1 := (hP1 i i bsi1 bsi2).mpr rfl
    have hrj_eq : P j bsj1 1 = P j bsj2 1 := (hP1 j j bsj1 bsj2).mpr rfl
    have hsep_i : P i bsi1 2 ≠ P i bsi2 2 :=
      hPsep i bsi1 bsi2 0 (fun _ h => absurd h (by omega)) (by simp [bsi1, bsi2, mkBs])
    have hsep_j : P j bsj1 2 ≠ P j bsj2 2 :=
      hPsep j bsj1 bsj2 0 (fun _ h => absurd h (by omega)) (by simp [bsj1, bsj2, mkBs])
    let v : Fin 16 → Bool × Fin m :=
      ![P i bsi1 1, P i bsi1 2, P i bsi1 3, P i bsi1 4,
        P i bsi1 5, P j bsj1 4, P j bsj1 3, P j bsj1 2,
        P j bsj1 1, P j bsj2 2, P j bsj2 3, P j bsj2 4,
        P j bsj2 5, P i bsi2 4, P i bsi2 3, P i bsi2 2]
    refine c16_of_closed_nbt_walk_16 Prod.fst hbip hc4 hc6 hc8 v ?_ ?_
    · intro k
      fin_cases k
      · exact hPadj i bsi1 1
      · exact hPadj i bsi1 2
      · exact hPadj i bsi1 3
      · exact hPadj i bsi1 4
      · change G₀.Adj (P i bsi1 5) (P j bsj1 4)
        rw [hz1_eq]
        exact (hPadj j bsj1 4).symm
      · exact (hPadj j bsj1 3).symm
      · exact (hPadj j bsj1 2).symm
      · exact (hPadj j bsj1 1).symm
      · change G₀.Adj (P j bsj1 1) (P j bsj2 2)
        rw [hrj_eq]
        exact hPadj j bsj2 1
      · exact hPadj j bsj2 2
      · exact hPadj j bsj2 3
      · exact hPadj j bsj2 4
      · change G₀.Adj (P j bsj2 5) (P i bsi2 4)
        rw [hz2_eq]
        exact (hPadj i bsi2 4).symm
      · exact (hPadj i bsi2 3).symm
      · exact (hPadj i bsi2 2).symm
      · change G₀.Adj (P i bsi2 2) (P i bsi1 1)
        rw [hri_eq]
        exact (hPadj i bsi2 1).symm
    · intro k
      fin_cases k
      · exact hPnbt i bsi1 1
      · exact hPnbt i bsi1 2
      · exact hPnbt i bsi1 3
      · exact hd4_ne hij bsi1 bsj1
      · change P i bsi1 5 ≠ P j bsj1 3
        rw [hz1_eq]
        exact (hPnbt j bsj1 3).symm
      · exact (hPnbt j bsj1 2).symm
      · exact (hPnbt j bsj1 1).symm
      · exact hsep_j
      · change P j bsj1 1 ≠ P j bsj2 3
        rw [hrj_eq]
        exact hPnbt j bsj2 1
      · exact hPnbt j bsj2 2
      · exact hPnbt j bsj2 3
      · exact hd4_ne hij.symm bsj2 bsi2
      · change P j bsj2 5 ≠ P i bsi2 3
        rw [hz2_eq]
        exact (hPnbt i bsi2 3).symm
      · exact (hPnbt i bsi2 2).symm
      · change P i bsi2 3 ≠ P i bsi1 1
        rw [hri_eq]
        exact (hPnbt i bsi2 1).symm
      · exact hsep_i.symm
  have h28 : 28 ≤ (Bset 0 ∪ Bset 1 ∪ Bset 2).card :=
    depth5_union_ge_28 M hM_card hM_disj hcell_le_4 hdiag_empty
  -- S13 (spheres of depth 1 and 3, card = 15) disjoint from depth-5 union
  let eval13 : Fin 3 ⊕ (Fin 3 × Bool × Bool) → Fin m := fun t =>
    match t with
    | Sum.inl i => (P i (fun _ => false) 1).2
    | Sum.inr ⟨i, a, b₁⟩ => (P i (mkBs a b₁ false false) 3).2
  have heval13_inj : Function.Injective eval13 := by
    intro t₁ t₂ heq
    cases t₁ with
    | inl i₁ =>
      cases t₂ with
      | inl i₂ =>
        have hp_eq : P i₁ (fun _ => false) 1 = P i₂ (fun _ => false) 1 :=
          Prod.ext ((hPodd i₁ _ 0).trans (hPodd i₂ _ 0).symm) heq
        exact congrArg Sum.inl ((hP1 i₁ i₂ _ _).mp hp_eq)
      | inr p₂ =>
        rcases p₂ with ⟨i₂, a₂, b₂⟩
        exfalso
        have hp_eq : P i₁ (fun _ => false) 1 = P i₂ (mkBs a₂ b₂ false false) 3 :=
          Prod.ext ((hPodd i₁ _ 0).trans (hPodd i₂ _ 1).symm) heq
        have huniq := open_nbt_paths_unique 8 hno8 4 (r := 1) (t := 3) rfl (by omega)
          (P i₁ (fun _ => false)) (P i₂ (mkBs a₂ b₂ false false))
          ((hP0 i₁ _).trans (hP0 i₂ _).symm) hp_eq
          (fun k _ => hPadj i₁ _ k) (fun k _ => hPnbt i₁ _ k)
          (fun k _ => hPadj i₂ _ k) (fun k _ => hPnbt i₂ _ k)
        exact absurd huniq.1 (by omega)
    | inr p₁ =>
      rcases p₁ with ⟨i₁, a₁, b₁⟩
      cases t₂ with
      | inl i₂ =>
        exfalso
        have hp_eq : P i₁ (mkBs a₁ b₁ false false) 3 = P i₂ (fun _ => false) 1 :=
          Prod.ext ((hPodd i₁ _ 1).trans (hPodd i₂ _ 0).symm) heq
        have huniq := open_nbt_paths_unique 8 hno8 4 (r := 3) (t := 1) rfl (by omega)
          (P i₁ (mkBs a₁ b₁ false false)) (P i₂ (fun _ => false))
          ((hP0 i₁ _).trans (hP0 i₂ _).symm) hp_eq
          (fun k _ => hPadj i₁ _ k) (fun k _ => hPnbt i₁ _ k)
          (fun k _ => hPadj i₂ _ k) (fun k _ => hPnbt i₂ _ k)
        exact absurd huniq.1 (by omega)
      | inr p₂ =>
        rcases p₂ with ⟨i₂, a₂, b₂⟩
        have hp_eq : P i₁ (mkBs a₁ b₁ false false) 3 = P i₂ (mkBs a₂ b₂ false false) 3 :=
          Prod.ext ((hPodd i₁ _ 1).trans (hPodd i₂ _ 1).symm) heq
        have huniq := open_nbt_paths_unique 8 hno8 6 (r := 3) (t := 3) rfl (by omega)
          (P i₁ (mkBs a₁ b₁ false false)) (P i₂ (mkBs a₂ b₂ false false))
          ((hP0 i₁ _).trans (hP0 i₂ _).symm) hp_eq
          (fun k _ => hPadj i₁ _ k) (fun k _ => hPnbt i₁ _ k)
          (fun k _ => hPadj i₂ _ k) (fun k _ => hPnbt i₂ _ k)
        have hrec := hPrec i₁ i₂ _ _ 3 (by omega) huniq.2
        have h0 := hrec.2 0 (by omega)
        have h1 := hrec.2 1 (by omega)
        simp only [mkBs] at h0 h1
        rw [hrec.1, h0, h1]
  let S13 : Finset (Fin m) := Finset.univ.image eval13
  have hS13_card : S13.card = 15 := by
    rw [Finset.card_image_of_injective _ heval13_inj, Finset.card_univ]
    decide
  have hdisj_S13 : Disjoint S13 (Bset 0 ∪ Bset 1 ∪ Bset 2) := by
    rw [Finset.disjoint_left]
    intro z hz13 hz5
    have hex5 : ∃ (j : Fin 3) (a b₁ b₂ b₃ : Bool), f5 j a b₁ b₂ b₃ = z := by
      have hmemB : ∃ j : Fin 3, z ∈ Bset j := by
        rcases Finset.mem_union.mp hz5 with hz01 | hz2
        · rcases Finset.mem_union.mp hz01 with hz0 | hz1
          · exact ⟨0, hz0⟩
          · exact ⟨1, hz1⟩
        · exact ⟨2, hz2⟩
      rcases hmemB with ⟨j, hzj⟩
      simp only [Bset, M, Msub, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.exists] at hzj
      rcases hzj with (⟨b₂, b₃, h⟩ | ⟨b₂, b₃, h⟩) | (⟨b₂, b₃, h⟩ | ⟨b₂, b₃, h⟩)
      · exact ⟨j, false, false, b₂, b₃, h⟩
      · exact ⟨j, false, true, b₂, b₃, h⟩
      · exact ⟨j, true, false, b₂, b₃, h⟩
      · exact ⟨j, true, true, b₂, b₃, h⟩
    rcases hex5 with ⟨j, a, b₁, b₂, b₃, rfl⟩
    simp only [S13, Finset.mem_image, Finset.mem_univ, true_and] at hz13
    rcases hz13 with ⟨t, ht⟩
    cases t with
    | inl i =>
      have hp_eq : P i (fun _ => false) 1 = P j (mkBs a b₁ b₂ b₃) 5 :=
        Prod.ext ((hPodd i _ 0).trans (hPodd j _ 2).symm) ht
      have huniq := open_nbt_paths_unique 8 hno8 6 (r := 1) (t := 5) rfl (by omega)
        (P i (fun _ => false)) (P j (mkBs a b₁ b₂ b₃))
        ((hP0 i _).trans (hP0 j _).symm) hp_eq
        (fun k _ => hPadj i _ k) (fun k _ => hPnbt i _ k)
        (fun k _ => hPadj j _ k) (fun k _ => hPnbt j _ k)
      exact absurd huniq.1 (by omega)
    | inr p₁ =>
      rcases p₁ with ⟨i, a₁, b₁'⟩
      have hp_eq : P i (mkBs a₁ b₁' false false) 3 = P j (mkBs a b₁ b₂ b₃) 5 :=
        Prod.ext ((hPodd i _ 1).trans (hPodd j _ 2).symm) ht
      have huniq := open_nbt_paths_unique 8 hno8 8 (r := 3) (t := 5) rfl (by omega)
        (P i (mkBs a₁ b₁' false false)) (P j (mkBs a b₁ b₂ b₃))
        ((hP0 i _).trans (hP0 j _).symm) hp_eq
        (fun k _ => hPadj i _ k) (fun k _ => hPnbt i _ k)
        (fun k _ => hPadj j _ k) (fun k _ => hPnbt j _ k)
      exact absurd huniq.1 (by omega)
  have hm43 : 43 ≤ m := by
    have hle : (S13 ∪ (Bset 0 ∪ Bset 1 ∪ Bset 2)).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj_S13, hS13_card, Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hm_ne_43 : m ≠ 43 := by
    rintro rfl
    exact hm_not_prime (by decide)
  omega

/-- Girth-`≥ 12` Moore bound: if `G₀` is `{C4, C6, C8, C10}`-free, then `63 ≤ m`. -/
private lemma girth12_part_card_ge_63 {m : ℕ} (hm : 0 < m) {p q : Equiv.Perm (Fin m)}
    (hsep : ∀ x : Fin m, p x ≠ x ∧ q x ≠ x ∧ p x ≠ q x)
    (hc4 : ¬ cycleGraph 4 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc6 : ¬ cycleGraph 6 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc8 : ¬ cycleGraph 8 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2)))
    (hc10 : ¬ cycleGraph 10 ⊑
      SimpleGraph.fromRel (fun (u v : Bool × Fin m) =>
        u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))) :
    63 ≤ m := by
  let G₀ : SimpleGraph (Bool × Fin m) :=
    SimpleGraph.fromRel (fun u v =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  have hbip : ∀ ⦃u v : Bool × Fin m⦄, G₀.Adj u v → u.1 ≠ v.1 := by
    intro u v ⟨_, huv⟩
    rcases huv with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> simp [h1, h2]
  have hno10 : ∀ (L : ℕ) (hL3 : 3 ≤ L), L ≤ 10 → ∀ (v : Fin L → Bool × Fin m),
      (∀ i : Fin L, G₀.Adj (v i) (v ⟨(i.1 + 1) % L, Nat.mod_lt _ (by omega)⟩)) →
      (∀ i : Fin L, v i ≠ v ⟨(i.1 + 2) % L, Nat.mod_lt _ (by omega)⟩) → False :=
    fun L hL3 hL10 v hadj hnbt =>
      no_closed_nbt_walk_le_11 Prod.fst hbip hc4 hc6 hc8 hc10 hL3 (by omega) v hadj hnbt
  rcases exists_nbt_tree_paths hsep ⟨0, hm⟩ with
    ⟨P, hP0, hPodd, _, hPadj, hPnbt, _, _, hPrec, _⟩
  let T := Fin 3 ⊕ ((Fin 3 × Bool × Bool) ⊕ (Fin 3 × Bool × Bool × Bool × Bool))
  let cOf : T → Fin 3 := fun t =>
    match t with
    | Sum.inl i => i
    | Sum.inr (Sum.inl ⟨i, _, _⟩) => i
    | Sum.inr (Sum.inr ⟨i, _, _, _, _⟩) => i
  let bsOf : T → ℕ → Bool := fun t k =>
    match t with
    | Sum.inl _ => false
    | Sum.inr (Sum.inl ⟨_, b₀, b₁⟩) =>
      match k with | 0 => b₀ | 1 => b₁ | _ => false
    | Sum.inr (Sum.inr ⟨_, b₀, b₁, b₂, b₃⟩) =>
      match k with | 0 => b₀ | 1 => b₁ | 2 => b₂ | 3 => b₃ | _ => false
  let rOf : T → ℕ := fun t =>
    match t with
    | Sum.inl _ => 1
    | Sum.inr (Sum.inl _) => 3
    | Sum.inr (Sum.inr _) => 5
  have hr_le : ∀ t : T, rOf t ≤ 5 := by
    rintro (_ | _ | _) <;> simp [rOf]
  have hr_ge : ∀ t : T, 1 ≤ rOf t := by
    rintro (_ | _ | _) <;> simp [rOf]
  have hfst_true : ∀ t : T, (P (cOf t) (bsOf t) (rOf t)).1 = true := by
    rintro (i | ⟨i, b₀, b₁⟩ | ⟨i, b₀, b₁, b₂, b₃⟩)
    · exact hPodd i _ 0
    · exact hPodd i _ 1
    · exact hPodd i _ 2
  let evalT : T → Fin m := fun t => (P (cOf t) (bsOf t) (rOf t)).2
  have hevalT_inj : Function.Injective evalT := by
    intro t₁ t₂ heq
    have hp_eq : P (cOf t₁) (bsOf t₁) (rOf t₁) = P (cOf t₂) (bsOf t₂) (rOf t₂) :=
      Prod.ext ((hfst_true t₁).trans (hfst_true t₂).symm) heq
    have hsum_le : rOf t₁ + rOf t₂ ≤ 10 := by
      have := hr_le t₁
      have := hr_le t₂
      omega
    have huniq := open_nbt_paths_unique 10 hno10 (rOf t₁ + rOf t₂) rfl hsum_le
      (P (cOf t₁) (bsOf t₁)) (P (cOf t₂) (bsOf t₂))
      ((hP0 _ _).trans (hP0 _ _).symm) hp_eq
      (fun k _ => hPadj _ _ k) (fun k _ => hPnbt _ _ k)
      (fun k _ => hPadj _ _ k) (fun k _ => hPnbt _ _ k)
    have hrec := hPrec (cOf t₁) (cOf t₂) (bsOf t₁) (bsOf t₂) (rOf t₁) (hr_ge t₁) huniq.2
    rcases t₁ with i₁ | ⟨i₁, a₁, b₁⟩ | ⟨i₁, a₁, b₁, c₁, d₁⟩ <;>
      rcases t₂ with i₂ | ⟨i₂, a₂, b₂⟩ | ⟨i₂, a₂, b₂, c₂, d₂⟩
    · exact congrArg Sum.inl hrec.1
    · exact absurd huniq.1 (by simp [rOf])
    · exact absurd huniq.1 (by simp [rOf])
    · exact absurd huniq.1 (by simp [rOf])
    · have h0 := hrec.2 0 (by simp [rOf])
      have h1 := hrec.2 1 (by simp [rOf])
      simp only [cOf, bsOf] at hrec h0 h1
      rw [hrec.1, h0, h1]
    · exact absurd huniq.1 (by simp [rOf])
    · exact absurd huniq.1 (by simp [rOf])
    · exact absurd huniq.1 (by simp [rOf])
    · have h0 := hrec.2 0 (by simp [rOf])
      have h1 := hrec.2 1 (by simp [rOf])
      have h2 := hrec.2 2 (by simp [rOf])
      have h3 := hrec.2 3 (by simp [rOf])
      simp only [cOf, bsOf] at hrec h0 h1 h2 h3
      rw [hrec.1, h0, h1, h2, h3]
  have hcardT : Fintype.card T = 63 := by decide
  have hle := Fintype.card_le_of_injective evalT hevalT_inj
  rw [hcardT, Fintype.card_fin] at hle
  exact hle

end Depth5SphereBounds

/- ### Section 5: Main Reduction Proof -/

theorem main : H1 → H2 → OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1.H2 := by
  intro hH1 hH2 V G _ _ hconn _ hdeg hvt hbip _ hc4 hc6 hc8 _ hcard66 hnot2k hnot2p hno_inv
  -- Immediate exit if C16 is already a subgraph of G
  by_cases hc16 : cycleGraph 16 ⊑ G
  · exact ⟨4, by decide, hc16⟩
  -- Normalize G to canonical 3-matching graph G₀ on Bool × Fin m via Hall's Marriage Theorem
  rcases cubic_bipartite_iso_normal_form G hconn hbip hdeg with ⟨m, p, q, hcardV, hsep, ⟨e⟩⟩
  let G₀ : SimpleGraph (Bool × Fin m) :=
    SimpleGraph.fromRel (fun u v =>
      u.1 = false ∧ v.1 = true ∧ (v.2 = u.2 ∨ v.2 = p u.2 ∨ v.2 = q u.2))
  have hm_ge33 : 33 ≤ m := by omega
  have hm_pos : 0 < m := by omega
  have hm_not_2j : ∀ j : ℕ, m ≠ 2 ^ j := by
    intro j hmj
    apply hnot2k (j + 1)
    rw [hcardV, hmj, pow_succ']
  have hm_not_prime : ¬ m.Prime := by
    intro hmp
    exact hnot2p m hmp hcardV
  -- Transport connectivity, vertex-transitivity, no-involution, and cycle-freeness along e : G₀ ≃g G
  have hconn₀ : G₀.Connected := by
    have : Nonempty (Bool × Fin m) := ⟨(false, ⟨0, hm_pos⟩)⟩
    refine SimpleGraph.Connected.mk ?_
    intro u v
    rcases hconn.preconnected (e u) (e v) with ⟨w⟩
    exact ⟨(w.map e.symm.toHom).copy (e.symm_apply_apply u) (e.symm_apply_apply v)⟩
  have hvt₀ : ∀ u v : Bool × Fin m, ∃ φ : G₀ ≃g G₀, φ u = v := by
    intro u v
    rcases hvt (e u) (e v) with ⟨g, hg⟩
    refine ⟨(e.trans g).trans e.symm, ?_⟩
    simp [hg]
  have hno_inv₀ : ¬ ∃ σ₀ : G₀ ≃g G₀, σ₀ ≠ 1 ∧ (∀ x, σ₀ (σ₀ x) = x) ∧
      (∀ x y, ∃ g₀ : G₀ ≃g G₀, g₀ x = y ∧ ∀ z, g₀ (σ₀ z) = σ₀ (g₀ z)) := by
    rintro ⟨σ₀, hσ₀_ne, hσ₀_sq, hσ₀_cent⟩
    apply hno_inv
    let σ : G ≃g G := (e.symm.trans σ₀).trans e
    refine ⟨σ, ?_, ?_, ?_⟩
    · intro hσ1
      apply hσ₀_ne
      refine DFunLike.ext _ _ (fun u => ?_)
      have hu := congrArg e.symm (DFunLike.congr_fun hσ1 (e u))
      simpa [σ] using hu
    · intro x
      simp [σ, hσ₀_sq]
    · intro x y
      rcases hσ₀_cent (e.symm x) (e.symm y) with ⟨g₀, hg₀_xy, hg₀_comm⟩
      refine ⟨(e.symm.trans g₀).trans e, ?_, ?_⟩
      · simp [hg₀_xy]
      · intro z
        simp [σ, hg₀_comm]
  have hc_not₀ : ∀ n : ℕ, ¬ cycleGraph n ⊑ G → ¬ cycleGraph n ⊑ G₀ := by
    intro n hnc ⟨c₀⟩
    exact hnc ⟨e.toCopy.comp c₀⟩
  have hc4₀ : ¬ cycleGraph 4 ⊑ G₀ := hc_not₀ 4 hc4
  have hc6₀ : ¬ cycleGraph 6 ⊑ G₀ := hc_not₀ 6 hc6
  have hc8₀ : ¬ cycleGraph 8 ⊑ G₀ := hc_not₀ 8 hc8
  have hc16₀ : ¬ cycleGraph 16 ⊑ G₀ := hc_not₀ 16 hc16
  -- Extract shared algebraic and group-theoretic properties on (Fin m, p, q)
  have hshort := short_words_and_noncomm hsep hc4₀ hc6₀ hc8₀
  have hK_trans := closure_transitive_of_connected hconn₀
  have hnot_nil2 := not_class2_nilpotent hm_pos hsep hc4₀ hc6₀ hc8₀ hc16₀
  have hnot_meta := not_metabelian_ratio_sq hm_pos hsep hc4₀ hc6₀ hc8₀ hc16₀
  -- Split into exact girth 10 (H1) and girth >= 12 (H2)
  by_cases hc10₀ : cycleGraph 10 ⊑ G₀
  · have hc10_all : ∀ v : Bool × Fin m, ∃ c : (cycleGraph 10).Copy G₀, c 0 = v := by
      intro v
      rcases hc10₀ with ⟨c₀⟩
      rcases hvt₀ (c₀ 0) v with ⟨φ, hφ⟩
      refine ⟨φ.toCopy.comp c₀, ?_⟩
      simpa using hφ
    have hm44 : 44 ≤ m := girth10_part_card_ge_44 hm_pos hsep hm_not_prime hc4₀ hc6₀ hc8₀ hc16₀
    rcases hH1 m p q hm44 hm_not_2j hm_not_prime hconn₀ hvt₀ hno_inv₀
      hc4₀ hc6₀ hc8₀ hc10₀ hc10_all hsep hshort.1 hshort.2 hK_trans hnot_nil2 hnot_meta with
      ⟨k, hk2, ⟨c₀⟩⟩
    exact ⟨k, hk2, ⟨e.toCopy.comp c₀⟩⟩
  · have hm63 : 63 ≤ m := girth12_part_card_ge_63 hm_pos hsep hc4₀ hc6₀ hc8₀ hc10₀
    rcases hH2 m p q hm63 hm_not_2j hm_not_prime hconn₀ hvt₀ hno_inv₀
      hc4₀ hc6₀ hc8₀ hc10₀ hsep hshort.1 hshort.2 hK_trans hnot_nil2 hnot_meta with
      ⟨k, hk2, ⟨c₀⟩⟩
    exact ⟨k, hk2, ⟨e.toCopy.comp c₀⟩⟩

end OMA.R_Erdos64_erdos_64_R4_H2_R1_H1_R1_H2_R1

