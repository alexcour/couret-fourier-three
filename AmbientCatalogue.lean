module

public import PhaseCoordinates
public import PhaseCatalogue

@[expose] public section

noncomputable section
namespace Couret.FourierThree
variable {G : Type*} [AddCommGroup G] [Fintype G]

def discreteCoordinate (p : DiscretePhase) (i : Fin 3) : ZMod 4 := ![p.1,p.2.1,p.2.2] i

def ambientPhaseHom (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    AddChar G ℂ →+ DiscretePhase := phaseTupleEquiv.toAddMonoidHom.comp (phaseC4Hom s hs)

theorem ambient_coordinate_decode (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (χ : AddChar G ℂ) (i : Fin 3) :
    Complex.I ^ (discreteCoordinate (ambientPhaseHom s hs χ) i).val = χ (s i) := by
  fin_cases i
  · exact phaseC4_decode s hs χ 0
  · exact phaseC4_decode s hs χ 1
  · exact phaseC4_decode s hs χ 2

theorem ambient_character_sum (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (χ : AddChar G ℂ) :
    χ (s 0) + χ (s 1) + χ (s 2) =
      ((phaseGaussianValue (ambientPhaseHom s hs χ)).1 : ℂ) +
      Complex.I * ((phaseGaussianValue (ambientPhaseHom s hs χ)).2 : ℂ) := by
  have h := discretePhase_complex_sum (ambientPhaseHom s hs χ)
  change Complex.I ^ (discreteCoordinate (ambientPhaseHom s hs χ) 0).val +
    Complex.I ^ (discreteCoordinate (ambientPhaseHom s hs χ) 1).val +
    Complex.I ^ (discreteCoordinate (ambientPhaseHom s hs χ) 2).val = _ at h
  simpa only [ambient_coordinate_decode, phaseGaussianValue] using h

def ambientCharacterHistogram (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    PhaseHistogram := fun b =>
  (Nat.card {χ : AddChar G ℂ // gaussianPhaseBin (ambientPhaseHom s hs χ) = b.val} : ℚ) /
    (Fintype.card G : ℚ)

/-- Uniform fibres identify the exact normalized ambient histogram with its phase image. -/
theorem ambient_histogram_eq_image (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0) :
    ambientCharacterHistogram s hs = phaseSubgroupHistogram (ambientPhaseHom s hs).range := by
  classical
  let f := ambientPhaseHom s hs
  have hsize := hom_range_card_mul_ker f
  have hc : Nat.card (AddChar G ℂ) = Fintype.card G := by
    simp [Nat.card_eq_fintype_card, AddChar.card_eq]
  rw [hc] at hsize
  letI : Fintype f.ker := Fintype.ofFinite _
  letI : Fintype f.range := Fintype.ofFinite _
  have hk : (Nat.card f.ker : ℚ) ≠ 0 := by
    have h : 0 < Nat.card f.ker := by
      simpa only [Nat.card_eq_fintype_card] using (Fintype.card_pos : 0 < Fintype.card f.ker)
    exact_mod_cast (Nat.ne_of_gt h)
  have hr : (Nat.card f.range : ℚ) ≠ 0 := by
    have h : 0 < Nat.card f.range := by
      simpa only [Nat.card_eq_fintype_card] using (Fintype.card_pos : 0 < Fintype.card f.range)
    exact_mod_cast (Nat.ne_of_gt h)
  funext b
  have hcount := hom_predicate_count f (fun p => gaussianPhaseBin p = b.val)
  change (Nat.card {χ : AddChar G ℂ // gaussianPhaseBin (f χ) = b.val} : ℚ) /
      (Fintype.card G : ℚ) =
    (Nat.card {p : f.range // gaussianPhaseBin (p : DiscretePhase) = b.val} : ℚ) /
      (Nat.card f.range : ℚ)
  rw [hcount, hsize]
  push_cast
  field_simp [hk, hr]

private theorem ambient_pair_separated (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (i j : Fin 3) (hij : s i ≠ s j) :
    ∃ p : DiscretePhase, p ∈ (ambientPhaseHom s hs).range ∧
      discreteCoordinate p i ≠ discreteCoordinate p j := by
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr (sub_ne_zero.mpr hij)
  refine ⟨ambientPhaseHom s hs χ, ⟨χ, rfl⟩, ?_⟩
  intro h
  have he : χ (s i) = χ (s j) := (ambient_coordinate_decode s hs χ i).symm.trans
    ((congrArg (fun u : ZMod 4 => Complex.I ^ u.val) h).trans (ambient_coordinate_decode s hs χ j))
  apply hχ
  rw [χ.map_sub_eq_div, he]
  exact div_self (χ.val_isUnit (s j)).ne_zero

theorem ambient_image_separates (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (hinj : Function.Injective s) : phaseSubgroupSeparates (ambientPhaseHom s hs).range := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [discreteCoordinate] using ambient_pair_separated s hs 0 1 (hinj.ne (by decide))
  · simpa [discreteCoordinate] using ambient_pair_separated s hs 0 2 (hinj.ne (by decide))
  · simpa [discreteCoordinate] using ambient_pair_separated s hs 1 2 (hinj.ne (by decide))

private theorem ambient_coordinate_nonzero (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (i : Fin 3) (hi : s i ≠ 0) :
    ∃ p : DiscretePhase, p ∈ (ambientPhaseHom s hs).range ∧ discreteCoordinate p i ≠ 0 := by
  obtain ⟨χ, hχ⟩ := AddChar.exists_apply_ne_zero.mpr hi
  refine ⟨ambientPhaseHom s hs χ, ⟨χ, rfl⟩, ?_⟩
  intro h
  have hd := ambient_coordinate_decode s hs χ i
  rw [h] at hd
  apply hχ
  simpa using hd.symm

theorem ambient_image_no_zero (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (hnz : ∀ i, s i ≠ 0) : phaseSubgroupNoZero (ambientPhaseHom s hs).range := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [discreteCoordinate] using ambient_coordinate_nonzero s hs 0 (hnz 0)
  · simpa [discreteCoordinate] using ambient_coordinate_nonzero s hs 1 (hnz 1)
  · simpa [discreteCoordinate] using ambient_coordinate_nonzero s hs 2 (hnz 2)

theorem ambient_histogram_in_catalogue (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (hinj : Function.Injective s) : ambientCharacterHistogram s hs ∈ allPhaseSubgroupHistogramSet := by
  exact ⟨(ambientPhaseHom s hs).range, ambient_image_separates s hs hinj,
    (ambient_histogram_eq_image s hs).symm⟩

theorem ambient_histogram_in_loopFree_catalogue (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) (hnz : ∀ i, s i ≠ 0) :
    ambientCharacterHistogram s hs ∈ allLoopFreePhaseSubgroupHistogramSet := by
  exact ⟨(ambientPhaseHom s hs).range, ambient_image_separates s hs hinj,
    ambient_image_no_zero s hs hnz, (ambient_histogram_eq_image s hs).symm⟩

theorem ambient_histogram_classification (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) :
    ∃ c : Fin 23, ambientCharacterHistogram s hs = canonicalPhaseHistogram c := by
  have h := ambient_histogram_in_catalogue s hs hinj
  rw [allPhaseSubgroupHistogramSet_eq] at h
  obtain ⟨i, hsep, he⟩ := h
  exact ⟨phaseHistogramIndex i, he.symm.trans (all_phase_histograms_agree i hsep)⟩

theorem ambient_loopFree_histogram_classification (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) (hnz : ∀ i, s i ≠ 0) :
    ∃ c : Fin 18, ambientCharacterHistogram s hs = loopFreeCanonicalHistogram c := by
  have h := ambient_histogram_in_loopFree_catalogue s hs hinj hnz
  rw [allLoopFreePhaseSubgroupHistogramSet_eq] at h
  obtain ⟨i, hsep, hzero, he⟩ := h
  exact ⟨loopFreeHistogramIndex i, he.symm.trans (all_loopFree_histograms_agree i hsep hzero)⟩

#print axioms ambient_coordinate_decode
theorem gaussian_complex_eq_iff (u v : ℤ × ℤ) :
    ((u.1 : ℂ) + Complex.I * (u.2 : ℂ) = (v.1 : ℂ) + Complex.I * (v.2 : ℂ)) ↔ u = v := by
  constructor
  · intro h
    apply Prod.ext
    · have hr : (u.1 : ℝ) = (v.1 : ℝ) := by
        simpa [Complex.mul_re] using congrArg Complex.re h
      exact_mod_cast hr
    · have hi : (u.2 : ℝ) = (v.2 : ℝ) := by
        simpa [Complex.mul_im] using congrArg Complex.im h
      exact_mod_cast hi
  · rintro rfl
    rfl

theorem ambient_sum_eq_iff_bin (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (χ ψ : AddChar G ℂ) :
    (χ (s 0) + χ (s 1) + χ (s 2) = ψ (s 0) + ψ (s 1) + ψ (s 2)) ↔
      gaussianPhaseBin (ambientPhaseHom s hs χ) = gaussianPhaseBin (ambientPhaseHom s hs ψ) := by
  rw [ambient_character_sum s hs χ, ambient_character_sum s hs ψ, gaussian_complex_eq_iff]
  exact (gaussianPhaseBin_eq_iff _ _).symm

theorem ambient_complex_frequency (s : Fin 3 → G) (hs : ∀ i, (4 : ℕ) • s i = 0)
    (ψ : AddChar G ℂ) :
    (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) =
      ψ (s 0) + ψ (s 1) + ψ (s 2)} : ℚ) / (Fintype.card G : ℚ) =
      ambientCharacterHistogram s hs
        ⟨gaussianPhaseBin (ambientPhaseHom s hs ψ), gaussianPhaseBin_lt _⟩ := by
  let e : {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) =
      ψ (s 0) + ψ (s 1) + ψ (s 2)} ≃
      {χ : AddChar G ℂ // gaussianPhaseBin (ambientPhaseHom s hs χ) =
        gaussianPhaseBin (ambientPhaseHom s hs ψ)} :=
    { toFun := fun χ => ⟨χ, (ambient_sum_eq_iff_bin s hs χ ψ).mp χ.property⟩
      invFun := fun χ => ⟨χ, (ambient_sum_eq_iff_bin s hs χ ψ).mpr χ.property⟩
      left_inv := by intro χ; rfl
      right_inv := by intro χ; rfl }
  rw [Nat.card_congr e]
  rfl

theorem ambient_complex_profile_classification (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) :
    ∃ c : Fin 23, ∀ ψ : AddChar G ℂ,
      (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) =
        ψ (s 0) + ψ (s 1) + ψ (s 2)} : ℚ) / (Fintype.card G : ℚ) =
      canonicalPhaseHistogram c ⟨gaussianPhaseBin (ambientPhaseHom s hs ψ), gaussianPhaseBin_lt _⟩ := by
  obtain ⟨c, hc⟩ := ambient_histogram_classification s hs hinj
  refine ⟨c, fun ψ => ?_⟩
  rw [ambient_complex_frequency s hs ψ, hc]

theorem ambient_loopFree_complex_profile_classification (s : Fin 3 → G)
    (hs : ∀ i, (4 : ℕ) • s i = 0) (hinj : Function.Injective s) (hnz : ∀ i, s i ≠ 0) :
    ∃ c : Fin 18, ∀ ψ : AddChar G ℂ,
      (Nat.card {χ : AddChar G ℂ // χ (s 0) + χ (s 1) + χ (s 2) =
        ψ (s 0) + ψ (s 1) + ψ (s 2)} : ℚ) / (Fintype.card G : ℚ) =
      loopFreeCanonicalHistogram c ⟨gaussianPhaseBin (ambientPhaseHom s hs ψ), gaussianPhaseBin_lt _⟩ := by
  obtain ⟨c, hc⟩ := ambient_loopFree_histogram_classification s hs hinj hnz
  refine ⟨c, fun ψ => ?_⟩
  rw [ambient_complex_frequency s hs ψ, hc]

#print axioms gaussian_complex_eq_iff
#print axioms ambient_sum_eq_iff_bin
#print axioms ambient_complex_frequency
#print axioms ambient_complex_profile_classification
#print axioms ambient_loopFree_complex_profile_classification
#print axioms ambient_character_sum
#print axioms ambient_histogram_eq_image
#print axioms ambient_image_separates
#print axioms ambient_image_no_zero
#print axioms ambient_histogram_in_catalogue
#print axioms ambient_histogram_in_loopFree_catalogue
#print axioms ambient_histogram_classification
#print axioms ambient_loopFree_histogram_classification
end Couret.FourierThree
