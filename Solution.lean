module

public import CharacterTransport

/-!
# Universal fourth-torsion three-character profiles
The 49-bin grid records the real and imaginary coordinates of sums of three
fourth roots of unity. Frequencies, not the complex values, are normalized.
The separating phase models give exactly 23 profiles, or 18 with no neutral
entry. Every ambient fourth-torsion triple reduces to a model, and every
model is realized on its finite character dual. Squared-magnitude formulas
require fourth-torsion only of differences. Rank-dependent profile tables,
graph isomorphism classification, a separate adjacency-eigenvalue theorem,
scientific originality and independent human review are not asserted.
-/

@[expose] public section

noncomputable section
namespace Couret.PalomarFourier

abbrev Phase := ZMod 4 × (ZMod 4 × ZMod 4)
abbrev GridHistogram := Fin 49 → ℚ
def rootReal (u : ZMod 4) : ℤ := ![1,0,-1,0] u
def rootImag (u : ZMod 4) : ℤ := ![0,1,0,-1] u
/-- Real-major 7 by 7 grid: 7*(real+3)+(imag+3). -/
def bin (p : Phase) : ℕ :=
  7 * (rootReal p.1 + rootReal p.2.1 + rootReal p.2.2 + 3).toNat +
    (rootImag p.1 + rootImag p.2.1 + rootImag p.2.2 + 3).toNat
def phaseHistogram (K : AddSubgroup Phase) : GridHistogram := fun b =>
  (Nat.card {p : K // bin p = b.val} : ℚ) / (Nat.card K : ℚ)
def separates (K : AddSubgroup Phase) : Prop :=
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ p.2.1) ∧
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ p.2.2) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.1 ≠ p.2.2)
def noZero (K : AddSubgroup Phase) : Prop :=
  (∃ p : Phase, p ∈ K ∧ p.1 ≠ 0) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.1 ≠ 0) ∧
  (∃ p : Phase, p ∈ K ∧ p.2.2 ≠ 0)
def profileCatalogue : Set GridHistogram :=
  {h | ∃ K : AddSubgroup Phase, separates K ∧ phaseHistogram K = h}
def loopFreeCatalogue : Set GridHistogram :=
  {h | ∃ K : AddSubgroup Phase, separates K ∧ noZero K ∧ phaseHistogram K = h}
def phaseSum (p : Phase) : ℂ :=
  Complex.I ^ p.1.val + Complex.I ^ p.2.1.val + Complex.I ^ p.2.2.val
def phaseFrequency (K : AddSubgroup Phase) (z : ℂ) : ℚ :=
  (Nat.card {p : K // phaseSum p = z} : ℚ) / (Nat.card K : ℚ)
variable {G : Type*} [AddCommGroup G] [Fintype G]
def complexFrequency (s : Fin 3 → G) (z : ℂ) : ℚ :=
  (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) = z} : ℚ) /
    (Fintype.card G : ℚ)
def differenceSubgroup (a b c : G) : AddSubgroup G := AddSubgroup.closure {b-a,c-a}
def powerMultiplicity (a b c : G) (t : ℝ) : ℕ := by
  classical
  exact (Finset.univ.filter fun χ : AddChar G ℂ =>
    Complex.normSq (χ a + χ b + χ c) = t).card

private theorem coordinate_frequency (K : AddSubgroup Phase) (z : ℂ) :
    complexFrequency (Couret.FourierThree.coordinateCharacter K) z = phaseFrequency K z := by
  classical
  let e := (AddChar.doubleDualEquiv : K ≃+ AddChar (AddChar K ℂ) ℂ)
  let ep : {p : K // phaseSum p = z} ≃
      {χ : AddChar (AddChar K ℂ) ℂ //
        χ (Couret.FourierThree.coordinateCharacter K 0) +
        χ (Couret.FourierThree.coordinateCharacter K 1) +
        χ (Couret.FourierThree.coordinateCharacter K 2) = z} :=
    { toFun := fun p => ⟨e p,p.property⟩
      invFun := fun χ => ⟨e.symm χ,by
        have h := χ.property
        have he : e (e.symm χ) = χ := e.apply_symm_apply χ
        rw [← he] at h
        exact h⟩
      left_inv := by intro p; apply Subtype.ext; exact e.symm_apply_apply p
      right_inv := by intro χ; apply Subtype.ext; exact e.apply_symm_apply χ }
  have hc : Fintype.card (AddChar K ℂ) = Nat.card K := by
    letI : Fintype K := Fintype.ofFinite _
    simp [AddChar.card_eq,Nat.card_eq_fintype_card]
  unfold complexFrequency phaseFrequency
  rw [← Nat.card_congr ep,hc]

/-- Exactly 23 normalized complex profiles occur on separating phase subgroups. -/
theorem phase_profile_count : Nat.card profileCatalogue = 23 := by
  exact Couret.FourierThree.allPhaseSubgroupHistogramSet_count

/-- Exactly 18 profiles remain when no entry is the neutral element. -/
theorem loop_free_phase_profile_count : Nat.card loopFreeCatalogue = 18 := by
  exact Couret.FourierThree.allLoopFreePhaseSubgroupHistogramSet_count

/-- All sums lie in the 49-bin grid, which loses no distinctions between complex values. -/
theorem phase_grid_faithful (p q : Phase) :
    bin p < 49 ∧ bin q < 49 ∧ (phaseSum p = phaseSum q ↔ bin p = bin q) := by
  refine ⟨Couret.FourierThree.gaussianPhaseBin_lt p,
    Couret.FourierThree.gaussianPhaseBin_lt q, ?_⟩
  simp only [phaseSum, Couret.FourierThree.discretePhase_complex_sum]
  exact (Couret.FourierThree.gaussian_complex_eq_iff
    (Couret.FourierThree.phaseGaussianValue p) (Couret.FourierThree.phaseGaussianValue q)).trans
      (Couret.FourierThree.gaussianPhaseBin_eq_iff p q).symm

/-- Every distinct fourth-torsion triple in any finite abelian group has a separating phase model.
Only the three entries, not the whole ambient group, must be annihilated by four. -/
theorem ambient_phase_reduction (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) :
    ∃ K : AddSubgroup Phase, separates K ∧ ((∀ i, s i ≠ 0) → noZero K) ∧ ∀ z : ℂ,
      complexFrequency s z = phaseFrequency K z := by
  classical
  let f := Couret.FourierThree.ambientPhaseHom s hs
  let K := f.range
  refine ⟨K, Couret.FourierThree.ambient_image_separates s hs hinj,
    (fun hnz => Couret.FourierThree.ambient_image_no_zero s hs hnz), ?_⟩
  letI : Fintype K := Fintype.ofFinite _
  intro z
  have h := Couret.FourierThree.surjective_hom_normalized_count
    f.rangeRestrict f.rangeRestrict_surjective (fun p : K => phaseSum p = z)
  have he (χ : AddChar G ℂ) : phaseSum (f χ) = χ (s 0) + χ (s 1) + χ (s 2) := by
    change Complex.I ^ (Couret.FourierThree.discreteCoordinate (f χ) 0).val +
      Complex.I ^ (Couret.FourierThree.discreteCoordinate (f χ) 1).val +
      Complex.I ^ (Couret.FourierThree.discreteCoordinate (f χ) 2).val = _
    simp only [f, Couret.FourierThree.ambient_coordinate_decode]
  change (Nat.card {χ : AddChar G ℂ // phaseSum (f χ) = z} : ℚ) /
    (Nat.card (AddChar G ℂ) : ℚ) = phaseFrequency K z at h
  simp_rw [he] at h
  have hc : Nat.card (AddChar G ℂ) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  simpa only [hc, complexFrequency] using h

/-- Every separating phase subgroup is realized by a distinct fourth-torsion triple
on its finite character dual. This does not claim realization in every fixed group. -/
theorem phase_profile_realization (K : AddSubgroup Phase) (hsep : separates K) :
    ∃ s : Fin 3 → AddChar K ℂ, Function.Injective s ∧
      (∀ i, (4 : ℕ) • s i = 0) ∧ ∀ z : ℂ,
        complexFrequency s z = phaseFrequency K z := by
  refine ⟨Couret.FourierThree.coordinateCharacter K,
    Couret.FourierThree.coordinateCharacter_injective K hsep,
    Couret.FourierThree.coordinateCharacter_four K, ?_⟩
  exact coordinate_frequency K

/-- Coordinatewise nontrivial phase models have realizations with no neutral entry. -/
theorem loop_free_phase_profile_realization (K : AddSubgroup Phase)
    (hsep : separates K) (hnz : noZero K) :
    ∃ s : Fin 3 → AddChar K ℂ, Function.Injective s ∧
      (∀ i, (4 : ℕ) • s i = 0) ∧ (∀ i, s i ≠ 0) ∧ ∀ z : ℂ,
        complexFrequency s z = phaseFrequency K z := by
  refine ⟨Couret.FourierThree.coordinateCharacter K,
    Couret.FourierThree.coordinateCharacter_injective K hsep,
    Couret.FourierThree.coordinateCharacter_four K,
    Couret.FourierThree.coordinateCharacter_nonzero K hnz, ?_⟩
  exact coordinate_frequency K

/-- An embedding preserves normalized frequencies at every complex value, without torsion assumptions. -/
theorem frequency_embedding_invariance {H : Type*} [AddCommGroup H] [Fintype H]
    (f : G →+ H) (hf : Function.Injective f) (s : Fin 3 → G) (z : ℂ) :
    complexFrequency (f ∘ s) z = complexFrequency s z := by
  exact Couret.FourierThree.complexCharacterFrequency_embedding f hf s z

/-- Fourth-torsion differences of a distinct triple generate a subgroup of order 4, 8 or 16. -/
theorem difference_order_cases (a b c : G) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b-a) = 0) (hc : (4 : ℕ) • (c-a) = 0) :
    Nat.card (differenceSubgroup a b c) = 4 ∨
      Nat.card (differenceSubgroup a b c) = 8 ∨ Nat.card (differenceSubgroup a b c) = 16 := by
  exact Couret.FourierThree.differenceSubgroup_card_cases a b c hab hac hbc hb hc

/-- The three squared-magnitude multiplicities depend only on ambient order and difference-subgroup order.
Here only the differences must be annihilated by four; divisions are real divisions. -/
theorem power_multiplicity_formulas (a b c : G) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hb : (4 : ℕ) • (b-a) = 0) (hc : (4 : ℕ) • (c-a) = 0) :
    let N : ℝ := Fintype.card G
    let d : ℝ := Nat.card (differenceSubgroup a b c)
    (powerMultiplicity a b c 1 : ℝ) = N/2 + N/d ∧
      (powerMultiplicity a b c 5 : ℝ) = N/2 - 2*(N/d) ∧
      (powerMultiplicity a b c 9 : ℝ) = N/d := by
  exact Couret.FourierThree.character_power_multiplicities a b c hab hac hbc hb hc

#print axioms phase_profile_count
#print axioms loop_free_phase_profile_count
#print axioms phase_grid_faithful
#print axioms ambient_phase_reduction
#print axioms phase_profile_realization
#print axioms loop_free_phase_profile_realization
#print axioms frequency_embedding_invariance
#print axioms difference_order_cases
#print axioms power_multiplicity_formulas
end Couret.PalomarFourier
