module

public import PhaseMaskSubgroups
public import Mathlib.Data.Complex.Basic

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

def phaseMaskSeparates (m : ℕ) : Prop :=
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.1 ≠ p.2.1) ∧
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.1 ≠ p.2.2) ∧
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.2.1 ≠ p.2.2)

def phaseMaskNoZero (m : ℕ) : Prop :=
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.1 ≠ 0) ∧
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.2.1 ≠ 0) ∧
  (∃ p : DiscretePhase, phaseMaskContains m p ∧ p.2.2 ≠ 0)

instance (m : ℕ) : Decidable (phaseMaskSeparates m) := by unfold phaseMaskSeparates; infer_instance
instance (m : ℕ) : Decidable (phaseMaskNoZero m) := by unfold phaseMaskNoZero; infer_instance

def fourthRootReal (x : ZMod 4) : ℤ := ![1,0,-1,0] x
def fourthRootImag (x : ZMod 4) : ℤ := ![0,1,0,-1] x

/-- Bin 7*(real+3)+(imag+3), matching the archived real-major 7 by 7 grid. -/
def gaussianPhaseBin (p : DiscretePhase) : ℕ :=
  7 * (fourthRootReal p.1 + fourthRootReal p.2.1 + fourthRootReal p.2.2 + 3).toNat +
    (fourthRootImag p.1 + fourthRootImag p.2.1 + fourthRootImag p.2.2 + 3).toNat

abbrev PhaseHistogram := Fin 49 → ℚ

def phaseMaskSize (m : ℕ) : ℕ :=
  (Finset.univ.filter fun p : DiscretePhase => phaseMaskContains m p).card

def phaseMaskBinCount (m : ℕ) (b : Fin 49) : ℕ :=
  (Finset.univ.filter fun p : DiscretePhase =>
    phaseMaskContains m p ∧ gaussianPhaseBin p = b.val).card

def phaseMaskHistogram (m : ℕ) : PhaseHistogram := fun b =>
  (phaseMaskBinCount m b : ℚ) / (phaseMaskSize m : ℚ)

def canonicalHistogramCounts : Array (Array ℕ) := #[
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 7, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 3, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 3, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 4, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 1, 0, 3, 0, 3, 0, 1, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 4, 0, 4, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 9, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 1, 0, 5, 0, 1, 0, 1, 0, 5, 0, 5, 0, 1, 0, 1, 0, 5, 0, 1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 4, 0, 4, 0, 0, 0, 1, 0, 5, 0, 1, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  #[0, 0, 0, 1, 0, 0, 0, 0, 0, 3, 0, 3, 0, 0, 0, 3, 0, 9, 0, 3, 0, 1, 0, 9, 0, 9, 0, 1, 0, 3, 0, 9, 0, 3, 0, 0, 0, 3, 0, 3, 0, 0, 0, 0, 0, 1, 0, 0, 0]
]
def canonicalHistogramDenominator : Fin 23 → ℕ := ![4, 4, 8, 8, 16, 4, 8, 8, 16, 16, 8, 16, 16, 8, 8, 16, 16, 16, 32, 16, 32, 32, 64]
def canonicalBinCount (c : Fin 23) (b : Fin 49) : ℕ :=
  (canonicalHistogramCounts.getD c.val #[]).getD b.val 0

def canonicalPhaseHistogram (c : Fin 23) : PhaseHistogram := fun b =>
  (canonicalBinCount c b : ℚ) / (canonicalHistogramDenominator c : ℚ)

def phaseHistogramIndex : Fin 129 → Fin 23 := ![0, 0, 0, 0, 0, 1, 0, 3, 0, 1, 0, 3, 0, 2, 4, 0, 0, 1, 0, 3, 0, 1, 5, 0, 0, 0, 0, 14, 13, 0, 10, 10, 0, 19, 0, 3, 13, 5, 6, 14, 0, 10, 0, 10, 19, 12, 0, 7, 0, 7, 17, 11, 11, 21, 0, 1, 0, 3, 0, 2, 4, 1, 0, 5, 14, 0, 13, 19, 0, 3, 13, 5, 14, 6, 0, 0, 10, 10, 19, 12, 0, 7, 0, 7, 11, 17, 11, 21, 0, 2, 6, 4, 8, 12, 8, 0, 13, 13, 16, 19, 19, 16, 0, 7, 7, 11, 8, 11, 9, 0, 17, 16, 21, 18, 0, 0, 0, 15, 15, 0, 0, 0, 15, 15, 20, 20, 0, 20, 22]

def phaseHistogramWitness : Fin 23 → Fin 129 := ![6, 5, 13, 7, 14, 22, 38, 47, 92, 108, 30, 51, 45, 28, 27, 117, 98, 50, 113, 33, 124, 53, 128]

def loopFreeHistogramIds : Fin 18 → Fin 23 := ![5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22]

def loopFreeHistogramIndex : Fin 129 → Fin 18 := ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 8, 0, 5, 5, 0, 14, 0, 0, 8, 0, 1, 9, 0, 5, 0, 5, 14, 7, 0, 2, 0, 2, 12, 6, 6, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 14, 0, 0, 8, 0, 9, 1, 0, 0, 5, 5, 14, 7, 0, 2, 0, 2, 6, 12, 6, 16, 0, 0, 1, 0, 3, 7, 3, 0, 8, 8, 11, 14, 14, 11, 0, 2, 2, 6, 3, 6, 4, 0, 12, 11, 16, 13, 0, 0, 0, 10, 10, 0, 0, 0, 10, 10, 15, 15, 0, 15, 17]

def loopFreeHistogramWitness : Fin 18 → Fin 129 := ![22, 38, 47, 92, 108, 30, 51, 45, 28, 27, 117, 98, 50, 113, 33, 124, 53, 128]

theorem separating_phaseMask_count :
    (Finset.univ.filter fun i : Fin 129 => phaseMaskSeparates (phaseMask i)).card = 90 := by decide

theorem all_phaseMask_sizes_pos : ∀ i : Fin 129, 0 < phaseMaskSize (phaseMask i) := by decide
theorem all_canonical_denominators_pos : ∀ c : Fin 23, 0 < canonicalHistogramDenominator c := by decide

theorem all_phase_histogram_crossproducts : ∀ i : Fin 129, phaseMaskSeparates (phaseMask i) →
    ∀ b : Fin 49, phaseMaskBinCount (phaseMask i) b * canonicalHistogramDenominator (phaseHistogramIndex i) =
      canonicalBinCount (phaseHistogramIndex i) b * phaseMaskSize (phaseMask i) := by decide

theorem all_phase_histogram_crossproduct_witnesses : ∀ c : Fin 23,
    phaseMaskSeparates (phaseMask (phaseHistogramWitness c)) ∧
    ∀ b : Fin 49, phaseMaskBinCount (phaseMask (phaseHistogramWitness c)) b * canonicalHistogramDenominator c =
      canonicalBinCount c b * phaseMaskSize (phaseMask (phaseHistogramWitness c)) := by decide

private theorem phaseHistogram_eq_of_crossproducts (i : Fin 129) (c : Fin 23)
    (h : ∀ b : Fin 49, phaseMaskBinCount (phaseMask i) b * canonicalHistogramDenominator c =
      canonicalBinCount c b * phaseMaskSize (phaseMask i)) :
    phaseMaskHistogram (phaseMask i) = canonicalPhaseHistogram c := by
  funext b
  have hd : (phaseMaskSize (phaseMask i) : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (all_phaseMask_sizes_pos i))
  have hc : (canonicalHistogramDenominator c : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (all_canonical_denominators_pos c))
  apply (div_eq_div_iff hd hc).mpr
  exact_mod_cast h b

theorem all_phase_histograms_agree (i : Fin 129) (hi : phaseMaskSeparates (phaseMask i)) :
    phaseMaskHistogram (phaseMask i) = canonicalPhaseHistogram (phaseHistogramIndex i) :=
  phaseHistogram_eq_of_crossproducts i _ (all_phase_histogram_crossproducts i hi)

theorem all_phase_histogram_witnesses (c : Fin 23) :
    phaseMaskSeparates (phaseMask (phaseHistogramWitness c)) ∧
    phaseMaskHistogram (phaseMask (phaseHistogramWitness c)) = canonicalPhaseHistogram c :=
  ⟨(all_phase_histogram_crossproduct_witnesses c).1,
    phaseHistogram_eq_of_crossproducts _ c (all_phase_histogram_crossproduct_witnesses c).2⟩

theorem canonicalPhaseHistogram_injective : Function.Injective canonicalPhaseHistogram := by
  have hd : ∀ i j : Fin 23, i ≠ j → ∃ b : Fin 49,
      canonicalBinCount i b * canonicalHistogramDenominator j ≠
        canonicalBinCount j b * canonicalHistogramDenominator i := by decide
  intro i j h
  by_contra hne
  obtain ⟨b, hb⟩ := hd i j hne
  have hi : (canonicalHistogramDenominator i : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (all_canonical_denominators_pos i))
  have hj : (canonicalHistogramDenominator j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (all_canonical_denominators_pos j))
  have he := (div_eq_div_iff hi hj).mp (congrFun h b)
  apply hb
  exact_mod_cast he

def phaseHistogramSet : Set PhaseHistogram :=
  {h | ∃ i : Fin 129, phaseMaskSeparates (phaseMask i) ∧ phaseMaskHistogram (phaseMask i) = h}

theorem phaseHistogramSet_count : Nat.card phaseHistogramSet = 23 := by
  let f : Fin 23 → phaseHistogramSet := fun c =>
    ⟨canonicalPhaseHistogram c, phaseHistogramWitness c,
      (all_phase_histogram_witnesses c).1, (all_phase_histogram_witnesses c).2⟩
  have hi : Function.Injective f := by
    intro i j h
    exact canonicalPhaseHistogram_injective (congrArg Subtype.val h)
  have hs : Function.Surjective f := by
    rintro ⟨h, i, hsep, he⟩
    refine ⟨phaseHistogramIndex i, ?_⟩
    apply Subtype.ext
    exact (all_phase_histograms_agree i hsep).symm.trans he
  simpa using (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

def loopFreeCanonicalHistogram (c : Fin 18) : PhaseHistogram :=
  canonicalPhaseHistogram (loopFreeHistogramIds c)

theorem all_loopFree_crossproducts : ∀ i : Fin 129,
    phaseMaskSeparates (phaseMask i) → phaseMaskNoZero (phaseMask i) → ∀ b : Fin 49,
    phaseMaskBinCount (phaseMask i) b * canonicalHistogramDenominator (loopFreeHistogramIds (loopFreeHistogramIndex i)) =
      canonicalBinCount (loopFreeHistogramIds (loopFreeHistogramIndex i)) b * phaseMaskSize (phaseMask i) := by decide

theorem all_loopFree_crossproduct_witnesses : ∀ c : Fin 18,
    phaseMaskSeparates (phaseMask (loopFreeHistogramWitness c)) ∧
    phaseMaskNoZero (phaseMask (loopFreeHistogramWitness c)) ∧ ∀ b : Fin 49,
    phaseMaskBinCount (phaseMask (loopFreeHistogramWitness c)) b * canonicalHistogramDenominator (loopFreeHistogramIds c) =
      canonicalBinCount (loopFreeHistogramIds c) b * phaseMaskSize (phaseMask (loopFreeHistogramWitness c)) := by decide

theorem all_loopFree_histograms_agree (i : Fin 129)
    (hi : phaseMaskSeparates (phaseMask i)) (hn : phaseMaskNoZero (phaseMask i)) :
    phaseMaskHistogram (phaseMask i) = loopFreeCanonicalHistogram (loopFreeHistogramIndex i) :=
  phaseHistogram_eq_of_crossproducts i _ (all_loopFree_crossproducts i hi hn)

theorem all_loopFree_histogram_witnesses (c : Fin 18) :
    phaseMaskSeparates (phaseMask (loopFreeHistogramWitness c)) ∧
    phaseMaskNoZero (phaseMask (loopFreeHistogramWitness c)) ∧
    phaseMaskHistogram (phaseMask (loopFreeHistogramWitness c)) = loopFreeCanonicalHistogram c :=
  ⟨(all_loopFree_crossproduct_witnesses c).1,
    (all_loopFree_crossproduct_witnesses c).2.1,
    phaseHistogram_eq_of_crossproducts _ _ (all_loopFree_crossproduct_witnesses c).2.2⟩

def loopFreePhaseHistogramSet : Set PhaseHistogram :=
  {h | ∃ i : Fin 129, phaseMaskSeparates (phaseMask i) ∧ phaseMaskNoZero (phaseMask i) ∧
    phaseMaskHistogram (phaseMask i) = h}

theorem loopFreePhaseHistogramSet_count : Nat.card loopFreePhaseHistogramSet = 18 := by
  let f : Fin 18 → loopFreePhaseHistogramSet := fun c =>
    ⟨loopFreeCanonicalHistogram c, loopFreeHistogramWitness c,
      (all_loopFree_histogram_witnesses c).1, (all_loopFree_histogram_witnesses c).2.1,
      (all_loopFree_histogram_witnesses c).2.2⟩
  have hid : Function.Injective loopFreeHistogramIds := by decide
  have hi : Function.Injective f := by
    intro i j h
    exact hid (canonicalPhaseHistogram_injective (congrArg Subtype.val h))
  have hs : Function.Surjective f := by
    rintro ⟨h, i, hsep, hnz, he⟩
    refine ⟨loopFreeHistogramIndex i, ?_⟩
    apply Subtype.ext
    exact (all_loopFree_histograms_agree i hsep hnz).symm.trans he
  simpa using (Nat.card_congr (Equiv.ofBijective f ⟨hi, hs⟩)).symm

#print axioms separating_phaseMask_count
theorem fourthRoot_complex_coordinates (u : ZMod 4) :
    Complex.I ^ u.val = (fourthRootReal u : ℂ) + Complex.I * (fourthRootImag u : ℂ) := by
  fin_cases u <;> norm_num [ZMod.val, fourthRootReal, fourthRootImag, pow_succ,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

theorem discretePhase_complex_sum (p : DiscretePhase) :
    Complex.I ^ p.1.val + Complex.I ^ p.2.1.val + Complex.I ^ p.2.2.val =
      ((fourthRootReal p.1 + fourthRootReal p.2.1 + fourthRootReal p.2.2 : ℤ) : ℂ) +
      Complex.I * ((fourthRootImag p.1 + fourthRootImag p.2.1 + fourthRootImag p.2.2 : ℤ) : ℂ) := by
  simp_rw [fourthRoot_complex_coordinates]
  push_cast
  ring

def phaseGaussianValue (p : DiscretePhase) : ℤ × ℤ :=
  (fourthRootReal p.1 + fourthRootReal p.2.1 + fourthRootReal p.2.2,
   fourthRootImag p.1 + fourthRootImag p.2.1 + fourthRootImag p.2.2)

theorem gaussianPhaseBin_lt (p : DiscretePhase) : gaussianPhaseBin p < 49 := by
  have h : ∀ q : DiscretePhase, gaussianPhaseBin q < 49 := by decide
  exact h p

theorem gaussianPhaseBin_eq_iff (p q : DiscretePhase) :
    gaussianPhaseBin p = gaussianPhaseBin q ↔ phaseGaussianValue p = phaseGaussianValue q := by
  have h : ∀ a b : DiscretePhase, gaussianPhaseBin a = gaussianPhaseBin b ↔
      phaseGaussianValue a = phaseGaussianValue b := by decide
  exact h p q

#print axioms fourthRoot_complex_coordinates
#print axioms discretePhase_complex_sum
#print axioms gaussianPhaseBin_lt
#print axioms gaussianPhaseBin_eq_iff
#print axioms all_phase_histograms_agree
#print axioms all_phase_histogram_witnesses
#print axioms canonicalPhaseHistogram_injective
#print axioms phaseHistogramSet_count
#print axioms all_loopFree_histograms_agree
#print axioms all_loopFree_histogram_witnesses
#print axioms loopFreePhaseHistogramSet_count
end Couret.FourierThree
