import Statements.SerreUniformityQuestion
import P.SerreUniformityOfExponentShift_M10056

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityQuestionProofWD.definitions_eq_2 : @SerreUniformityQuestion.SerreUniformityRatAbove = @_root_.SerreUniformityRatAbove_1 := rfl

theorem SerreUniformityQuestionProofWD.sta_101 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) = (type_of% @serre_uniformity_explicit_bound) :=
  congrFun SerreUniformityQuestionProofWD.definitions_eq_2 (2 ^ 2 ^ 161)

theorem SerreUniformityQuestionProofWD.statement_proved_2 : SerreUniformityQuestion.SerreUniformityRatAbove (2 ^ 2 ^ 161) := SerreUniformityQuestionProofWD.sta_101.mpr @serre_uniformity_explicit_bound
