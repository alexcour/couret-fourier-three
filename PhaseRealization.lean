module

public import AmbientCatalogue

@[expose] public section

noncomputable section
namespace Couret.FourierThree

def phaseCoordinateHom (H : AddSubgroup DiscretePhase) (i : Fin 3) : H →+ ZMod 4 where
  toFun p := discreteCoordinate p i
  map_zero' := by fin_cases i <;> rfl
  map_add' p q := by fin_cases i <;> rfl

def coordinateCharacter (H : AddSubgroup DiscretePhase) (i : Fin 3) : AddChar H ℂ where
  toFun p := ((rootPhaseHom (phaseCoordinateHom H i p)).val.toMul : ℂ)
  map_zero_eq_one' := by rw [map_zero, map_zero]; rfl
  map_add_eq_mul' p q := by
    rw [map_add, map_add]
    rfl

theorem coordinateCharacter_decode (H : AddSubgroup DiscretePhase) (i : Fin 3) (p : H) :
    coordinateCharacter H i p = Complex.I ^ (discreteCoordinate p i).val := rfl

theorem phaseRoot_complex_injective : Function.Injective (fun z : ZMod 4 => Complex.I ^ z.val) := by
  intro u v h
  apply rootPhaseHom_injective
  apply Subtype.ext
  apply Units.ext
  exact h

theorem coordinateCharacter_four (H : AddSubgroup DiscretePhase) :
    ∀ i, (4 : ℕ) • coordinateCharacter H i = 0 := by
  intro i
  ext p
  change (coordinateCharacter H i p) ^ 4 = 1
  exact congrArg (fun u : Additive ℂˣ => (u.toMul : ℂ))
    (rootPhaseHom (phaseCoordinateHom H i p)).property

theorem coordinateCharacter_eq_iff (H : AddSubgroup DiscretePhase) (i j : Fin 3) :
    coordinateCharacter H i = coordinateCharacter H j ↔
      ∀ p : H, discreteCoordinate p i = discreteCoordinate p j := by
  constructor
  · intro h p
    exact phaseRoot_complex_injective (DFunLike.congr_fun h p)
  · intro h
    ext p
    simp only [coordinateCharacter_decode, h p]

theorem coordinateCharacter_injective (H : AddSubgroup DiscretePhase)
    (hsep : phaseSubgroupSeparates H) : Function.Injective (coordinateCharacter H) := by
  intro i j hij
  have h := (coordinateCharacter_eq_iff H i j).mp hij
  rcases hsep with ⟨⟨p, hp, h01⟩, ⟨q, hq, h02⟩, ⟨r, hr, h12⟩⟩
  fin_cases i <;> fin_cases j
  all_goals try rfl
  all_goals first
    | exact False.elim (h01 (h ⟨p,hp⟩))
    | exact False.elim (h01 (h ⟨p,hp⟩).symm)
    | exact False.elim (h02 (h ⟨q,hq⟩))
    | exact False.elim (h02 (h ⟨q,hq⟩).symm)
    | exact False.elim (h12 (h ⟨r,hr⟩))
    | exact False.elim (h12 (h ⟨r,hr⟩).symm)

theorem coordinateCharacter_nonzero (H : AddSubgroup DiscretePhase)
    (hnz : phaseSubgroupNoZero H) : ∀ i, coordinateCharacter H i ≠ 0 := by
  intro i hi
  have h (p : H) : discreteCoordinate p i = 0 := by
    apply phaseRoot_complex_injective
    have he := DFunLike.congr_fun hi p
    simpa only [coordinateCharacter_decode, AddChar.zero_apply, ZMod.val_zero, pow_zero] using he
  rcases hnz with ⟨⟨p, hp, h0⟩, ⟨q, hq, h1⟩, ⟨r, hr, h2⟩⟩
  fin_cases i
  · exact h0 (h ⟨p,hp⟩)
  · exact h1 (h ⟨q,hq⟩)
  · exact h2 (h ⟨r,hr⟩)

theorem coordinateCharacter_phase_evaluation (H : AddSubgroup DiscretePhase) (p : H) :
    ambientPhaseHom (coordinateCharacter H) (coordinateCharacter_four H)
      (AddChar.doubleDualEmb p) = p.val := by
  have h (i : Fin 3) : discreteCoordinate
      (ambientPhaseHom (coordinateCharacter H) (coordinateCharacter_four H)
        (AddChar.doubleDualEmb p)) i = discreteCoordinate p i := by
    apply phaseRoot_complex_injective
    exact ambient_coordinate_decode (coordinateCharacter H) (coordinateCharacter_four H)
      (AddChar.doubleDualEmb p) i
  exact Prod.ext (h 0) (Prod.ext (h 1) (h 2))

theorem coordinateCharacter_phase_range (H : AddSubgroup DiscretePhase) :
    (ambientPhaseHom (coordinateCharacter H) (coordinateCharacter_four H)).range = H := by
  classical
  ext p
  constructor
  · rintro ⟨χ, rfl⟩
    obtain ⟨q, rfl⟩ := AddChar.doubleDualEmb_bijective.surjective χ
    rw [coordinateCharacter_phase_evaluation]
    exact q.property
  · intro hp
    exact ⟨AddChar.doubleDualEmb (⟨p,hp⟩ : H), coordinateCharacter_phase_evaluation H ⟨p,hp⟩⟩

theorem coordinateCharacter_histogram (H : AddSubgroup DiscretePhase) :
    ambientCharacterHistogram (coordinateCharacter H) (coordinateCharacter_four H) =
      phaseSubgroupHistogram H := by
  rw [ambient_histogram_eq_image, coordinateCharacter_phase_range]

/-- Witness groups are explicitly the finite duals of subgroups of C4^3.
This does not assert realization in every fixed ambient group. -/
def realizedPhaseHistogramSet : Set PhaseHistogram :=
  {h | ∃ H : AddSubgroup DiscretePhase, Function.Injective (coordinateCharacter H) ∧
    ambientCharacterHistogram (coordinateCharacter H) (coordinateCharacter_four H) = h}

def realizedLoopFreePhaseHistogramSet : Set PhaseHistogram :=
  {h | ∃ H : AddSubgroup DiscretePhase, Function.Injective (coordinateCharacter H) ∧
    (∀ i, coordinateCharacter H i ≠ 0) ∧
    ambientCharacterHistogram (coordinateCharacter H) (coordinateCharacter_four H) = h}

theorem realizedPhaseHistogramSet_eq : realizedPhaseHistogramSet = allPhaseSubgroupHistogramSet := by
  ext h
  constructor
  · rintro ⟨H, hinj, rfl⟩
    exact ambient_histogram_in_catalogue _ _ hinj
  · rintro ⟨H, hsep, rfl⟩
    exact ⟨H, coordinateCharacter_injective H hsep, coordinateCharacter_histogram H⟩

theorem realizedLoopFreePhaseHistogramSet_eq :
    realizedLoopFreePhaseHistogramSet = allLoopFreePhaseSubgroupHistogramSet := by
  ext h
  constructor
  · rintro ⟨H, hinj, hnz, rfl⟩
    exact ambient_histogram_in_loopFree_catalogue _ _ hinj hnz
  · rintro ⟨H, hsep, hnz, rfl⟩
    exact ⟨H, coordinateCharacter_injective H hsep, coordinateCharacter_nonzero H hnz,
      coordinateCharacter_histogram H⟩

theorem realizedPhaseHistogramSet_count : Nat.card realizedPhaseHistogramSet = 23 := by
  rw [realizedPhaseHistogramSet_eq]
  exact allPhaseSubgroupHistogramSet_count

theorem realizedLoopFreePhaseHistogramSet_count : Nat.card realizedLoopFreePhaseHistogramSet = 18 := by
  rw [realizedLoopFreePhaseHistogramSet_eq]
  exact allLoopFreePhaseSubgroupHistogramSet_count

theorem canonical_realization_witness (c : Fin 23) :
    let H := phaseMaskSubgroup (phaseHistogramWitness c)
    Function.Injective (coordinateCharacter H) ∧
      ambientCharacterHistogram (coordinateCharacter H) (coordinateCharacter_four H) =
        canonicalPhaseHistogram c := by
  dsimp only
  have h := all_phase_histogram_witnesses c
  refine ⟨coordinateCharacter_injective _ h.1, ?_⟩
  rw [coordinateCharacter_histogram, phaseSubgroupHistogram_mask]
  exact h.2

theorem loopFree_realization_witness (c : Fin 18) :
    let H := phaseMaskSubgroup (loopFreeHistogramWitness c)
    Function.Injective (coordinateCharacter H) ∧ (∀ i, coordinateCharacter H i ≠ 0) ∧
      ambientCharacterHistogram (coordinateCharacter H) (coordinateCharacter_four H) =
        loopFreeCanonicalHistogram c := by
  dsimp only
  have h := all_loopFree_histogram_witnesses c
  refine ⟨coordinateCharacter_injective _ h.1, coordinateCharacter_nonzero _ h.2.1, ?_⟩
  rw [coordinateCharacter_histogram, phaseSubgroupHistogram_mask]
  exact h.2.2

#print axioms canonical_realization_witness
#print axioms loopFree_realization_witness
#print axioms coordinateCharacter_decode
#print axioms phaseRoot_complex_injective
#print axioms coordinateCharacter_four
#print axioms coordinateCharacter_eq_iff
#print axioms coordinateCharacter_injective
#print axioms coordinateCharacter_nonzero
#print axioms coordinateCharacter_phase_evaluation
#print axioms coordinateCharacter_phase_range
#print axioms coordinateCharacter_histogram
#print axioms realizedPhaseHistogramSet_eq
#print axioms realizedLoopFreePhaseHistogramSet_eq
#print axioms realizedPhaseHistogramSet_count
#print axioms realizedLoopFreePhaseHistogramSet_count
end Couret.FourierThree
