module

public import Mathlib.GroupTheory.Index
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

/-- Coordinates have the same order as the preserved 16*u+4*v+w encoding. -/
abbrev DiscretePhase := ZMod 4 × ZMod 4 × ZMod 4

def discretePhaseEncode (p : DiscretePhase) : ℕ :=
  16 * p.1.val + 4 * p.2.1.val + p.2.2.val

def phaseMaskContains (m : ℕ) (p : DiscretePhase) : Prop :=
  m.testBit (discretePhaseEncode p) = true

def phaseMaskValid (m : ℕ) : Prop :=
  phaseMaskContains m 0 ∧
  (∀ x y : DiscretePhase, phaseMaskContains m x → phaseMaskContains m y →
    phaseMaskContains m (x + y)) ∧
  (∀ x : DiscretePhase, phaseMaskContains m x → phaseMaskContains m (-x))

instance (m : ℕ) (p : DiscretePhase) : Decidable (phaseMaskContains m p) := by
  unfold phaseMaskContains
  infer_instance

instance (m : ℕ) : Decidable (phaseMaskValid m) := by
  unfold phaseMaskValid phaseMaskContains
  infer_instance

def phaseMask (i : Fin 129) : ℕ :=
  ![1, 5, 15, 257, 1025, 1285, 2565, 3855, 4369, 9345, 16705, 21845, 33825, 42405, 65535, 4294967297, 17179869185, 21474836485, 42949672965, 64424509455, 1099511627777, 1103806595329, 1116691497985, 4398046511105, 4402341479425, 4415226380545, 5497558138885, 5519032976645, 5540507814405, 10995116277765, 11016591116805, 11038065952005, 16492674416655, 16557098929935, 17660905521409, 18764712120593, 22076131918145, 35734127903745, 36850819433505, 40136469390465, 70643622084865, 71747428696385, 75058848469265, 88304527607045, 93823560602965, 99342593598885, 140874927309825, 141991618815105, 145277268821025, 176609055212805, 182128088229285, 187647121184085, 264913582821135, 281470681808895, 281479271743489, 562967133814785, 1125904202072065, 1407396358717445, 2251816993685505, 2814771242598405, 4222189076152335, 4504699407433729, 9011599448735745, 18015499094851585, 22523497037168645, 36033195602345985, 45041496516198405, 67570491111505935, 72057598349672449, 72340172838076673, 73187896303289345, 144115205389942785, 144682553390399745, 146368104715387905, 288230380513787905, 288516253537076225, 289357379932520705, 360287991748362245, 361700864190383365, 363113736632404485, 576460769516847105, 577024818982421505, 578716967377174785, 720575962021888005, 721994332022049285, 723396209347790085, 1080863975245086735, 1085102592571150095, 1152922604119523329, 1157426208310296833, 1170937020882617345, 1229782938247303441, 1317444883833824385, 1446853128058323265, 1747996457301476385, 2305847407268593665, 2314854625850687745, 2341876209119396865, 2415200578008548385, 2459603407636795665, 2630423794442904705, 2893584838907019585, 4611687117943209985, 4616190735018886145, 4629701521821401345, 4702111234474983745, 4762593457170711585, 4919075458852851985, 5193355312237126785, 5764613020597616645, 5787131041551484165, 5809649062505351685, 6148914691236517205, 6510698340921550245, 9223376434903384065, 9232383640600577025, 9259405249639088385, 9305602868690297985, 9404101048708645185, 9521036366723515425, 9838188445411971345, 11529220543637094405, 11551738586065799685, 11574256564069991685, 11936128518282651045, 12297735558912431445, 17293839061792849935, 17361393124654452495, 18446744073709551615] i

theorem phaseMaskValid_000 : phaseMaskValid 1 := by decide
theorem phaseMaskValid_001 : phaseMaskValid 5 := by decide
theorem phaseMaskValid_002 : phaseMaskValid 15 := by decide
theorem phaseMaskValid_003 : phaseMaskValid 257 := by decide
theorem phaseMaskValid_004 : phaseMaskValid 1025 := by decide
theorem phaseMaskValid_005 : phaseMaskValid 1285 := by decide
theorem phaseMaskValid_006 : phaseMaskValid 2565 := by decide
theorem phaseMaskValid_007 : phaseMaskValid 3855 := by decide
theorem phaseMaskValid_008 : phaseMaskValid 4369 := by decide
theorem phaseMaskValid_009 : phaseMaskValid 9345 := by decide
theorem phaseMaskValid_010 : phaseMaskValid 16705 := by decide
theorem phaseMaskValid_011 : phaseMaskValid 21845 := by decide
theorem phaseMaskValid_012 : phaseMaskValid 33825 := by decide
theorem phaseMaskValid_013 : phaseMaskValid 42405 := by decide
theorem phaseMaskValid_014 : phaseMaskValid 65535 := by decide
theorem phaseMaskValid_015 : phaseMaskValid 4294967297 := by decide
theorem phaseMaskValid_016 : phaseMaskValid 17179869185 := by decide
theorem phaseMaskValid_017 : phaseMaskValid 21474836485 := by decide
theorem phaseMaskValid_018 : phaseMaskValid 42949672965 := by decide
theorem phaseMaskValid_019 : phaseMaskValid 64424509455 := by decide
theorem phaseMaskValid_020 : phaseMaskValid 1099511627777 := by decide
theorem phaseMaskValid_021 : phaseMaskValid 1103806595329 := by decide
theorem phaseMaskValid_022 : phaseMaskValid 1116691497985 := by decide
theorem phaseMaskValid_023 : phaseMaskValid 4398046511105 := by decide
theorem phaseMaskValid_024 : phaseMaskValid 4402341479425 := by decide
theorem phaseMaskValid_025 : phaseMaskValid 4415226380545 := by decide
theorem phaseMaskValid_026 : phaseMaskValid 5497558138885 := by decide
theorem phaseMaskValid_027 : phaseMaskValid 5519032976645 := by decide
theorem phaseMaskValid_028 : phaseMaskValid 5540507814405 := by decide
theorem phaseMaskValid_029 : phaseMaskValid 10995116277765 := by decide
theorem phaseMaskValid_030 : phaseMaskValid 11016591116805 := by decide
theorem phaseMaskValid_031 : phaseMaskValid 11038065952005 := by decide
theorem phaseMaskValid_032 : phaseMaskValid 16492674416655 := by decide
theorem phaseMaskValid_033 : phaseMaskValid 16557098929935 := by decide
theorem phaseMaskValid_034 : phaseMaskValid 17660905521409 := by decide
theorem phaseMaskValid_035 : phaseMaskValid 18764712120593 := by decide
theorem phaseMaskValid_036 : phaseMaskValid 22076131918145 := by decide
theorem phaseMaskValid_037 : phaseMaskValid 35734127903745 := by decide
theorem phaseMaskValid_038 : phaseMaskValid 36850819433505 := by decide
theorem phaseMaskValid_039 : phaseMaskValid 40136469390465 := by decide
theorem phaseMaskValid_040 : phaseMaskValid 70643622084865 := by decide
theorem phaseMaskValid_041 : phaseMaskValid 71747428696385 := by decide
theorem phaseMaskValid_042 : phaseMaskValid 75058848469265 := by decide
theorem phaseMaskValid_043 : phaseMaskValid 88304527607045 := by decide
theorem phaseMaskValid_044 : phaseMaskValid 93823560602965 := by decide
theorem phaseMaskValid_045 : phaseMaskValid 99342593598885 := by decide
theorem phaseMaskValid_046 : phaseMaskValid 140874927309825 := by decide
theorem phaseMaskValid_047 : phaseMaskValid 141991618815105 := by decide
theorem phaseMaskValid_048 : phaseMaskValid 145277268821025 := by decide
theorem phaseMaskValid_049 : phaseMaskValid 176609055212805 := by decide
theorem phaseMaskValid_050 : phaseMaskValid 182128088229285 := by decide
theorem phaseMaskValid_051 : phaseMaskValid 187647121184085 := by decide
theorem phaseMaskValid_052 : phaseMaskValid 264913582821135 := by decide
theorem phaseMaskValid_053 : phaseMaskValid 281470681808895 := by decide
theorem phaseMaskValid_054 : phaseMaskValid 281479271743489 := by decide
theorem phaseMaskValid_055 : phaseMaskValid 562967133814785 := by decide
theorem phaseMaskValid_056 : phaseMaskValid 1125904202072065 := by decide
theorem phaseMaskValid_057 : phaseMaskValid 1407396358717445 := by decide
theorem phaseMaskValid_058 : phaseMaskValid 2251816993685505 := by decide
theorem phaseMaskValid_059 : phaseMaskValid 2814771242598405 := by decide
theorem phaseMaskValid_060 : phaseMaskValid 4222189076152335 := by decide
theorem phaseMaskValid_061 : phaseMaskValid 4504699407433729 := by decide
theorem phaseMaskValid_062 : phaseMaskValid 9011599448735745 := by decide
theorem phaseMaskValid_063 : phaseMaskValid 18015499094851585 := by decide
theorem phaseMaskValid_064 : phaseMaskValid 22523497037168645 := by decide
theorem phaseMaskValid_065 : phaseMaskValid 36033195602345985 := by decide
theorem phaseMaskValid_066 : phaseMaskValid 45041496516198405 := by decide
theorem phaseMaskValid_067 : phaseMaskValid 67570491111505935 := by decide
theorem phaseMaskValid_068 : phaseMaskValid 72057598349672449 := by decide
theorem phaseMaskValid_069 : phaseMaskValid 72340172838076673 := by decide
theorem phaseMaskValid_070 : phaseMaskValid 73187896303289345 := by decide
theorem phaseMaskValid_071 : phaseMaskValid 144115205389942785 := by decide
theorem phaseMaskValid_072 : phaseMaskValid 144682553390399745 := by decide
theorem phaseMaskValid_073 : phaseMaskValid 146368104715387905 := by decide
theorem phaseMaskValid_074 : phaseMaskValid 288230380513787905 := by decide
theorem phaseMaskValid_075 : phaseMaskValid 288516253537076225 := by decide
theorem phaseMaskValid_076 : phaseMaskValid 289357379932520705 := by decide
theorem phaseMaskValid_077 : phaseMaskValid 360287991748362245 := by decide
theorem phaseMaskValid_078 : phaseMaskValid 361700864190383365 := by decide
theorem phaseMaskValid_079 : phaseMaskValid 363113736632404485 := by decide
theorem phaseMaskValid_080 : phaseMaskValid 576460769516847105 := by decide
theorem phaseMaskValid_081 : phaseMaskValid 577024818982421505 := by decide
theorem phaseMaskValid_082 : phaseMaskValid 578716967377174785 := by decide
theorem phaseMaskValid_083 : phaseMaskValid 720575962021888005 := by decide
theorem phaseMaskValid_084 : phaseMaskValid 721994332022049285 := by decide
theorem phaseMaskValid_085 : phaseMaskValid 723396209347790085 := by decide
theorem phaseMaskValid_086 : phaseMaskValid 1080863975245086735 := by decide
theorem phaseMaskValid_087 : phaseMaskValid 1085102592571150095 := by decide
theorem phaseMaskValid_088 : phaseMaskValid 1152922604119523329 := by decide
theorem phaseMaskValid_089 : phaseMaskValid 1157426208310296833 := by decide
theorem phaseMaskValid_090 : phaseMaskValid 1170937020882617345 := by decide
theorem phaseMaskValid_091 : phaseMaskValid 1229782938247303441 := by decide
theorem phaseMaskValid_092 : phaseMaskValid 1317444883833824385 := by decide
theorem phaseMaskValid_093 : phaseMaskValid 1446853128058323265 := by decide
theorem phaseMaskValid_094 : phaseMaskValid 1747996457301476385 := by decide
theorem phaseMaskValid_095 : phaseMaskValid 2305847407268593665 := by decide
theorem phaseMaskValid_096 : phaseMaskValid 2314854625850687745 := by decide
theorem phaseMaskValid_097 : phaseMaskValid 2341876209119396865 := by decide
theorem phaseMaskValid_098 : phaseMaskValid 2415200578008548385 := by decide
theorem phaseMaskValid_099 : phaseMaskValid 2459603407636795665 := by decide
theorem phaseMaskValid_100 : phaseMaskValid 2630423794442904705 := by decide
theorem phaseMaskValid_101 : phaseMaskValid 2893584838907019585 := by decide
theorem phaseMaskValid_102 : phaseMaskValid 4611687117943209985 := by decide
theorem phaseMaskValid_103 : phaseMaskValid 4616190735018886145 := by decide
theorem phaseMaskValid_104 : phaseMaskValid 4629701521821401345 := by decide
theorem phaseMaskValid_105 : phaseMaskValid 4702111234474983745 := by decide
theorem phaseMaskValid_106 : phaseMaskValid 4762593457170711585 := by decide
theorem phaseMaskValid_107 : phaseMaskValid 4919075458852851985 := by decide
theorem phaseMaskValid_108 : phaseMaskValid 5193355312237126785 := by decide
theorem phaseMaskValid_109 : phaseMaskValid 5764613020597616645 := by decide
theorem phaseMaskValid_110 : phaseMaskValid 5787131041551484165 := by decide
theorem phaseMaskValid_111 : phaseMaskValid 5809649062505351685 := by decide
theorem phaseMaskValid_112 : phaseMaskValid 6148914691236517205 := by decide
theorem phaseMaskValid_113 : phaseMaskValid 6510698340921550245 := by decide
theorem phaseMaskValid_114 : phaseMaskValid 9223376434903384065 := by decide
theorem phaseMaskValid_115 : phaseMaskValid 9232383640600577025 := by decide
theorem phaseMaskValid_116 : phaseMaskValid 9259405249639088385 := by decide
theorem phaseMaskValid_117 : phaseMaskValid 9305602868690297985 := by decide
theorem phaseMaskValid_118 : phaseMaskValid 9404101048708645185 := by decide
theorem phaseMaskValid_119 : phaseMaskValid 9521036366723515425 := by decide
theorem phaseMaskValid_120 : phaseMaskValid 9838188445411971345 := by decide
theorem phaseMaskValid_121 : phaseMaskValid 11529220543637094405 := by decide
theorem phaseMaskValid_122 : phaseMaskValid 11551738586065799685 := by decide
theorem phaseMaskValid_123 : phaseMaskValid 11574256564069991685 := by decide
theorem phaseMaskValid_124 : phaseMaskValid 11936128518282651045 := by decide
theorem phaseMaskValid_125 : phaseMaskValid 12297735558912431445 := by decide
theorem phaseMaskValid_126 : phaseMaskValid 17293839061792849935 := by decide
theorem phaseMaskValid_127 : phaseMaskValid 17361393124654452495 := by decide
theorem phaseMaskValid_128 : phaseMaskValid 18446744073709551615 := by decide

theorem all_phaseMasks_valid (i : Fin 129) : phaseMaskValid (phaseMask i) := by
  fin_cases i
  · exact phaseMaskValid_000
  · exact phaseMaskValid_001
  · exact phaseMaskValid_002
  · exact phaseMaskValid_003
  · exact phaseMaskValid_004
  · exact phaseMaskValid_005
  · exact phaseMaskValid_006
  · exact phaseMaskValid_007
  · exact phaseMaskValid_008
  · exact phaseMaskValid_009
  · exact phaseMaskValid_010
  · exact phaseMaskValid_011
  · exact phaseMaskValid_012
  · exact phaseMaskValid_013
  · exact phaseMaskValid_014
  · exact phaseMaskValid_015
  · exact phaseMaskValid_016
  · exact phaseMaskValid_017
  · exact phaseMaskValid_018
  · exact phaseMaskValid_019
  · exact phaseMaskValid_020
  · exact phaseMaskValid_021
  · exact phaseMaskValid_022
  · exact phaseMaskValid_023
  · exact phaseMaskValid_024
  · exact phaseMaskValid_025
  · exact phaseMaskValid_026
  · exact phaseMaskValid_027
  · exact phaseMaskValid_028
  · exact phaseMaskValid_029
  · exact phaseMaskValid_030
  · exact phaseMaskValid_031
  · exact phaseMaskValid_032
  · exact phaseMaskValid_033
  · exact phaseMaskValid_034
  · exact phaseMaskValid_035
  · exact phaseMaskValid_036
  · exact phaseMaskValid_037
  · exact phaseMaskValid_038
  · exact phaseMaskValid_039
  · exact phaseMaskValid_040
  · exact phaseMaskValid_041
  · exact phaseMaskValid_042
  · exact phaseMaskValid_043
  · exact phaseMaskValid_044
  · exact phaseMaskValid_045
  · exact phaseMaskValid_046
  · exact phaseMaskValid_047
  · exact phaseMaskValid_048
  · exact phaseMaskValid_049
  · exact phaseMaskValid_050
  · exact phaseMaskValid_051
  · exact phaseMaskValid_052
  · exact phaseMaskValid_053
  · exact phaseMaskValid_054
  · exact phaseMaskValid_055
  · exact phaseMaskValid_056
  · exact phaseMaskValid_057
  · exact phaseMaskValid_058
  · exact phaseMaskValid_059
  · exact phaseMaskValid_060
  · exact phaseMaskValid_061
  · exact phaseMaskValid_062
  · exact phaseMaskValid_063
  · exact phaseMaskValid_064
  · exact phaseMaskValid_065
  · exact phaseMaskValid_066
  · exact phaseMaskValid_067
  · exact phaseMaskValid_068
  · exact phaseMaskValid_069
  · exact phaseMaskValid_070
  · exact phaseMaskValid_071
  · exact phaseMaskValid_072
  · exact phaseMaskValid_073
  · exact phaseMaskValid_074
  · exact phaseMaskValid_075
  · exact phaseMaskValid_076
  · exact phaseMaskValid_077
  · exact phaseMaskValid_078
  · exact phaseMaskValid_079
  · exact phaseMaskValid_080
  · exact phaseMaskValid_081
  · exact phaseMaskValid_082
  · exact phaseMaskValid_083
  · exact phaseMaskValid_084
  · exact phaseMaskValid_085
  · exact phaseMaskValid_086
  · exact phaseMaskValid_087
  · exact phaseMaskValid_088
  · exact phaseMaskValid_089
  · exact phaseMaskValid_090
  · exact phaseMaskValid_091
  · exact phaseMaskValid_092
  · exact phaseMaskValid_093
  · exact phaseMaskValid_094
  · exact phaseMaskValid_095
  · exact phaseMaskValid_096
  · exact phaseMaskValid_097
  · exact phaseMaskValid_098
  · exact phaseMaskValid_099
  · exact phaseMaskValid_100
  · exact phaseMaskValid_101
  · exact phaseMaskValid_102
  · exact phaseMaskValid_103
  · exact phaseMaskValid_104
  · exact phaseMaskValid_105
  · exact phaseMaskValid_106
  · exact phaseMaskValid_107
  · exact phaseMaskValid_108
  · exact phaseMaskValid_109
  · exact phaseMaskValid_110
  · exact phaseMaskValid_111
  · exact phaseMaskValid_112
  · exact phaseMaskValid_113
  · exact phaseMaskValid_114
  · exact phaseMaskValid_115
  · exact phaseMaskValid_116
  · exact phaseMaskValid_117
  · exact phaseMaskValid_118
  · exact phaseMaskValid_119
  · exact phaseMaskValid_120
  · exact phaseMaskValid_121
  · exact phaseMaskValid_122
  · exact phaseMaskValid_123
  · exact phaseMaskValid_124
  · exact phaseMaskValid_125
  · exact phaseMaskValid_126
  · exact phaseMaskValid_127
  · exact phaseMaskValid_128

def phaseMaskSubgroup (i : Fin 129) : AddSubgroup DiscretePhase where
  carrier := {p | phaseMaskContains (phaseMask i) p}
  zero_mem' := (all_phaseMasks_valid i).1
  add_mem' := by intro x y hx hy; exact (all_phaseMasks_valid i).2.1 x y hx hy
  neg_mem' := by intro x hx; exact (all_phaseMasks_valid i).2.2 x hx

theorem phaseMaskSubgroup_membership (i : Fin 129) (p : DiscretePhase) :
    p ∈ phaseMaskSubgroup i ↔ phaseMaskContains (phaseMask i) p := Iff.rfl

theorem phaseMaskSubgroup_zero : phaseMaskSubgroup 0 = ⊥ := by
  ext p
  change phaseMaskContains (phaseMask 0) p ↔ p = 0
  have h : ∀ q : DiscretePhase, phaseMaskContains (phaseMask 0) q ↔ q = 0 := by decide
  exact h p

#print axioms all_phaseMasks_valid
#print axioms phaseMaskSubgroup_membership
#print axioms phaseMaskSubgroup_zero

end Couret.FourierThree
