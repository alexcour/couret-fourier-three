module

public import PhaseMaskJoinData

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

theorem phaseJoinChecked_000 : ∀ x : DiscretePhase, phaseJoinCheck 0 x (phaseJoinIndex 0 x) := by decide
theorem phaseJoinChecked_001 : ∀ x : DiscretePhase, phaseJoinCheck 1 x (phaseJoinIndex 1 x) := by decide
theorem phaseJoinChecked_002 : ∀ x : DiscretePhase, phaseJoinCheck 2 x (phaseJoinIndex 2 x) := by decide
theorem phaseJoinChecked_003 : ∀ x : DiscretePhase, phaseJoinCheck 3 x (phaseJoinIndex 3 x) := by decide
theorem phaseJoinChecked_004 : ∀ x : DiscretePhase, phaseJoinCheck 4 x (phaseJoinIndex 4 x) := by decide
theorem phaseJoinChecked_005 : ∀ x : DiscretePhase, phaseJoinCheck 5 x (phaseJoinIndex 5 x) := by decide
theorem phaseJoinChecked_006 : ∀ x : DiscretePhase, phaseJoinCheck 6 x (phaseJoinIndex 6 x) := by decide
theorem phaseJoinChecked_007 : ∀ x : DiscretePhase, phaseJoinCheck 7 x (phaseJoinIndex 7 x) := by decide
theorem phaseJoinChecked_008 : ∀ x : DiscretePhase, phaseJoinCheck 8 x (phaseJoinIndex 8 x) := by decide
theorem phaseJoinChecked_009 : ∀ x : DiscretePhase, phaseJoinCheck 9 x (phaseJoinIndex 9 x) := by decide
theorem phaseJoinChecked_010 : ∀ x : DiscretePhase, phaseJoinCheck 10 x (phaseJoinIndex 10 x) := by decide
theorem phaseJoinChecked_011 : ∀ x : DiscretePhase, phaseJoinCheck 11 x (phaseJoinIndex 11 x) := by decide
theorem phaseJoinChecked_012 : ∀ x : DiscretePhase, phaseJoinCheck 12 x (phaseJoinIndex 12 x) := by decide
theorem phaseJoinChecked_013 : ∀ x : DiscretePhase, phaseJoinCheck 13 x (phaseJoinIndex 13 x) := by decide
theorem phaseJoinChecked_014 : ∀ x : DiscretePhase, phaseJoinCheck 14 x (phaseJoinIndex 14 x) := by decide
theorem phaseJoinChecked_015 : ∀ x : DiscretePhase, phaseJoinCheck 15 x (phaseJoinIndex 15 x) := by decide

end Couret.FourierThree
