module

public import PhaseMaskJoinData

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

theorem phaseJoinChecked_128 : ∀ x : DiscretePhase, phaseJoinCheck 128 x (phaseJoinIndex 128 x) := by decide

end Couret.FourierThree
