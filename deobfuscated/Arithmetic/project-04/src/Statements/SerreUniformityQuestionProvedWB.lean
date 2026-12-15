import Statements.SerreUniformityQuestion
import P.EllipticHeightBoundOfLe_M83833

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityQuestionProofWB.definitions_eq_2 : @SerreUniformityQuestion.StrongUniformity = @_root_.StrongUniformity_2 := rfl

theorem SerreUniformityQuestionProofWB.sta_101 : SerreUniformityQuestion.StrongUniformity = (type_of% @StrongUniformity_1) :=
  SerreUniformityQuestionProofWB.definitions_eq_2

theorem SerreUniformityQuestionProofWB.statement_proved_2 : SerreUniformityQuestion.StrongUniformity := SerreUniformityQuestionProofWB.sta_101.mpr @StrongUniformity_1
