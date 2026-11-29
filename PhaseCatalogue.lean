module

public import PhaseMaskSaturation
public import PhaseHistogramCertificate

@[expose] public section

noncomputable section
namespace Couret.FourierThree

def phaseTupleEquiv : (Fin 3 → ZMod 4) ≃+ DiscretePhase where
  toFun p := (p 0, p 1, p 2)
  invFun p := ![p.1,p.2.1,p.2.2]
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' p q := rfl

theorem phaseTuple_sum_transport (p : Fin 3 → ZMod 4) :
    Complex.I ^ (p 0).val + Complex.I ^ (p 1).val + Complex.I ^ (p 2).val =
      Complex.I ^ (phaseTupleEquiv p).1.val + Complex.I ^ (phaseTupleEquiv p).2.1.val +
        Complex.I ^ (phaseTupleEquiv p).2.2.val := rfl

def phaseSubgroupSeparates (H : AddSubgroup DiscretePhase) : Prop :=
  (∃ p : DiscretePhase, p ∈ H ∧ p.1 ≠ p.2.1) ∧
  (∃ p : DiscretePhase, p ∈ H ∧ p.1 ≠ p.2.2) ∧
  (∃ p : DiscretePhase, p ∈ H ∧ p.2.1 ≠ p.2.2)

def phaseSubgroupNoZero (H : AddSubgroup DiscretePhase) : Prop :=
  (∃ p : DiscretePhase, p ∈ H ∧ p.1 ≠ 0) ∧
  (∃ p : DiscretePhase, p ∈ H ∧ p.2.1 ≠ 0) ∧
  (∃ p : DiscretePhase, p ∈ H ∧ p.2.2 ≠ 0)

def phaseSubgroupHistogram (H : AddSubgroup DiscretePhase) : PhaseHistogram := fun b =>
  (Nat.card {p : H // gaussianPhaseBin (p : DiscretePhase) = b.val} : ℚ) / (Nat.card H : ℚ)

theorem phaseSubgroupHistogram_mask (i : Fin 129) :
    phaseSubgroupHistogram (phaseMaskSubgroup i) = phaseMaskHistogram (phaseMask i) := by
  funext b
  let e : {p : phaseMaskSubgroup i // gaussianPhaseBin (p : DiscretePhase) = b.val} ≃
      {p : DiscretePhase // phaseMaskContains (phaseMask i) p ∧ gaussianPhaseBin p = b.val} :=
    { toFun := fun p => ⟨p.1, p.1.property, p.property⟩
      invFun := fun p => ⟨⟨p.1, p.2.1⟩, p.2.2⟩
      left_inv := by intro p; rfl
      right_inv := by intro p; rfl }
  have hn : Nat.card {p : phaseMaskSubgroup i // gaussianPhaseBin (p : DiscretePhase) = b.val} =
      (Finset.univ.filter fun p : DiscretePhase =>
        phaseMaskContains (phaseMask i) p ∧ gaussianPhaseBin p = b.val).card := by
    rw [Nat.card_congr e]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hd : Nat.card (phaseMaskSubgroup i) =
      (Finset.univ.filter fun p : DiscretePhase => phaseMaskContains (phaseMask i) p).card := by
    change Nat.card {p : DiscretePhase // phaseMaskContains (phaseMask i) p} = _
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]
  change (Nat.card {p : phaseMaskSubgroup i // gaussianPhaseBin (p : DiscretePhase) = b.val} : ℚ) /
    (Nat.card (phaseMaskSubgroup i) : ℚ) = _
  rw [hn, hd]
  rfl

def allPhaseSubgroupHistogramSet : Set PhaseHistogram :=
  {h | ∃ H : AddSubgroup DiscretePhase, phaseSubgroupSeparates H ∧ phaseSubgroupHistogram H = h}

theorem allPhaseSubgroupHistogramSet_eq : allPhaseSubgroupHistogramSet = phaseHistogramSet := by
  ext h
  constructor
  · rintro ⟨H, hsep, he⟩
    obtain ⟨i, hi⟩ := phaseMaskSubgroups_exhaustive H
    subst H
    refine ⟨i, hsep, ?_⟩
    exact (phaseSubgroupHistogram_mask i).symm.trans he
  · rintro ⟨i, hsep, he⟩
    exact ⟨phaseMaskSubgroup i, hsep, (phaseSubgroupHistogram_mask i).trans he⟩

theorem allPhaseSubgroupHistogramSet_count : Nat.card allPhaseSubgroupHistogramSet = 23 := by
  rw [allPhaseSubgroupHistogramSet_eq]
  exact phaseHistogramSet_count

def allLoopFreePhaseSubgroupHistogramSet : Set PhaseHistogram :=
  {h | ∃ H : AddSubgroup DiscretePhase, phaseSubgroupSeparates H ∧ phaseSubgroupNoZero H ∧
    phaseSubgroupHistogram H = h}

theorem allLoopFreePhaseSubgroupHistogramSet_eq :
    allLoopFreePhaseSubgroupHistogramSet = loopFreePhaseHistogramSet := by
  ext h
  constructor
  · rintro ⟨H, hsep, hnz, he⟩
    obtain ⟨i, hi⟩ := phaseMaskSubgroups_exhaustive H
    subst H
    refine ⟨i, hsep, hnz, ?_⟩
    exact (phaseSubgroupHistogram_mask i).symm.trans he
  · rintro ⟨i, hsep, hnz, he⟩
    exact ⟨phaseMaskSubgroup i, hsep, hnz, (phaseSubgroupHistogram_mask i).trans he⟩

theorem allLoopFreePhaseSubgroupHistogramSet_count :
    Nat.card allLoopFreePhaseSubgroupHistogramSet = 18 := by
  rw [allLoopFreePhaseSubgroupHistogramSet_eq]
  exact loopFreePhaseHistogramSet_count

#print axioms phaseSubgroupHistogram_mask
#print axioms phaseTuple_sum_transport
#print axioms allPhaseSubgroupHistogramSet_eq
#print axioms allPhaseSubgroupHistogramSet_count
#print axioms allLoopFreePhaseSubgroupHistogramSet_eq
#print axioms allLoopFreePhaseSubgroupHistogramSet_count
end Couret.FourierThree
