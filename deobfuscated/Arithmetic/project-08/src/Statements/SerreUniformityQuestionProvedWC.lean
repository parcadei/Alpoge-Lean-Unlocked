import Statements.SerreUniformityQuestion
import P.SerreUniformity_M78024

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

theorem SerreUniformityQuestionProofWC.definitions_eq_2 : @SerreUniformityQuestion.SerreUniformity = @_root_.SerreUniformity_1 := rfl

theorem SerreUniformityQuestionProofWC.sta_101 : SerreUniformityQuestion.SerreUniformity = (type_of% @SerreUniformity_2) :=
  SerreUniformityQuestionProofWC.definitions_eq_2

theorem SerreUniformityQuestionProofWC.statement_proved_2 : SerreUniformityQuestion.SerreUniformity := SerreUniformityQuestionProofWC.sta_101.mpr @SerreUniformity_2
