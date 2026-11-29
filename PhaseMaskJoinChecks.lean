module

public import PhaseMaskJoinBlock00
public import PhaseMaskJoinBlock01
public import PhaseMaskJoinBlock02
public import PhaseMaskJoinBlock03
public import PhaseMaskJoinBlock04
public import PhaseMaskJoinBlock05
public import PhaseMaskJoinBlock06
public import PhaseMaskJoinBlock07
public import PhaseMaskJoinBlock08

@[expose] public section

set_option maxRecDepth 200000
set_option maxHeartbeats 0

namespace Couret.FourierThree

theorem all_phaseJoins_checked (i : Fin 129) (x : DiscretePhase) :
    phaseJoinCheck i x (phaseJoinIndex i x) := by
  fin_cases i
  · exact phaseJoinChecked_000 x
  · exact phaseJoinChecked_001 x
  · exact phaseJoinChecked_002 x
  · exact phaseJoinChecked_003 x
  · exact phaseJoinChecked_004 x
  · exact phaseJoinChecked_005 x
  · exact phaseJoinChecked_006 x
  · exact phaseJoinChecked_007 x
  · exact phaseJoinChecked_008 x
  · exact phaseJoinChecked_009 x
  · exact phaseJoinChecked_010 x
  · exact phaseJoinChecked_011 x
  · exact phaseJoinChecked_012 x
  · exact phaseJoinChecked_013 x
  · exact phaseJoinChecked_014 x
  · exact phaseJoinChecked_015 x
  · exact phaseJoinChecked_016 x
  · exact phaseJoinChecked_017 x
  · exact phaseJoinChecked_018 x
  · exact phaseJoinChecked_019 x
  · exact phaseJoinChecked_020 x
  · exact phaseJoinChecked_021 x
  · exact phaseJoinChecked_022 x
  · exact phaseJoinChecked_023 x
  · exact phaseJoinChecked_024 x
  · exact phaseJoinChecked_025 x
  · exact phaseJoinChecked_026 x
  · exact phaseJoinChecked_027 x
  · exact phaseJoinChecked_028 x
  · exact phaseJoinChecked_029 x
  · exact phaseJoinChecked_030 x
  · exact phaseJoinChecked_031 x
  · exact phaseJoinChecked_032 x
  · exact phaseJoinChecked_033 x
  · exact phaseJoinChecked_034 x
  · exact phaseJoinChecked_035 x
  · exact phaseJoinChecked_036 x
  · exact phaseJoinChecked_037 x
  · exact phaseJoinChecked_038 x
  · exact phaseJoinChecked_039 x
  · exact phaseJoinChecked_040 x
  · exact phaseJoinChecked_041 x
  · exact phaseJoinChecked_042 x
  · exact phaseJoinChecked_043 x
  · exact phaseJoinChecked_044 x
  · exact phaseJoinChecked_045 x
  · exact phaseJoinChecked_046 x
  · exact phaseJoinChecked_047 x
  · exact phaseJoinChecked_048 x
  · exact phaseJoinChecked_049 x
  · exact phaseJoinChecked_050 x
  · exact phaseJoinChecked_051 x
  · exact phaseJoinChecked_052 x
  · exact phaseJoinChecked_053 x
  · exact phaseJoinChecked_054 x
  · exact phaseJoinChecked_055 x
  · exact phaseJoinChecked_056 x
  · exact phaseJoinChecked_057 x
  · exact phaseJoinChecked_058 x
  · exact phaseJoinChecked_059 x
  · exact phaseJoinChecked_060 x
  · exact phaseJoinChecked_061 x
  · exact phaseJoinChecked_062 x
  · exact phaseJoinChecked_063 x
  · exact phaseJoinChecked_064 x
  · exact phaseJoinChecked_065 x
  · exact phaseJoinChecked_066 x
  · exact phaseJoinChecked_067 x
  · exact phaseJoinChecked_068 x
  · exact phaseJoinChecked_069 x
  · exact phaseJoinChecked_070 x
  · exact phaseJoinChecked_071 x
  · exact phaseJoinChecked_072 x
  · exact phaseJoinChecked_073 x
  · exact phaseJoinChecked_074 x
  · exact phaseJoinChecked_075 x
  · exact phaseJoinChecked_076 x
  · exact phaseJoinChecked_077 x
  · exact phaseJoinChecked_078 x
  · exact phaseJoinChecked_079 x
  · exact phaseJoinChecked_080 x
  · exact phaseJoinChecked_081 x
  · exact phaseJoinChecked_082 x
  · exact phaseJoinChecked_083 x
  · exact phaseJoinChecked_084 x
  · exact phaseJoinChecked_085 x
  · exact phaseJoinChecked_086 x
  · exact phaseJoinChecked_087 x
  · exact phaseJoinChecked_088 x
  · exact phaseJoinChecked_089 x
  · exact phaseJoinChecked_090 x
  · exact phaseJoinChecked_091 x
  · exact phaseJoinChecked_092 x
  · exact phaseJoinChecked_093 x
  · exact phaseJoinChecked_094 x
  · exact phaseJoinChecked_095 x
  · exact phaseJoinChecked_096 x
  · exact phaseJoinChecked_097 x
  · exact phaseJoinChecked_098 x
  · exact phaseJoinChecked_099 x
  · exact phaseJoinChecked_100 x
  · exact phaseJoinChecked_101 x
  · exact phaseJoinChecked_102 x
  · exact phaseJoinChecked_103 x
  · exact phaseJoinChecked_104 x
  · exact phaseJoinChecked_105 x
  · exact phaseJoinChecked_106 x
  · exact phaseJoinChecked_107 x
  · exact phaseJoinChecked_108 x
  · exact phaseJoinChecked_109 x
  · exact phaseJoinChecked_110 x
  · exact phaseJoinChecked_111 x
  · exact phaseJoinChecked_112 x
  · exact phaseJoinChecked_113 x
  · exact phaseJoinChecked_114 x
  · exact phaseJoinChecked_115 x
  · exact phaseJoinChecked_116 x
  · exact phaseJoinChecked_117 x
  · exact phaseJoinChecked_118 x
  · exact phaseJoinChecked_119 x
  · exact phaseJoinChecked_120 x
  · exact phaseJoinChecked_121 x
  · exact phaseJoinChecked_122 x
  · exact phaseJoinChecked_123 x
  · exact phaseJoinChecked_124 x
  · exact phaseJoinChecked_125 x
  · exact phaseJoinChecked_126 x
  · exact phaseJoinChecked_127 x
  · exact phaseJoinChecked_128 x


#print axioms all_phaseJoins_checked
end Couret.FourierThree
