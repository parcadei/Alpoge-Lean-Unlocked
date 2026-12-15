import Statements.VojtaConjectureDefinitions
import P.PolynomialBoundedMono_M11458

theorem VojtaConjectureProof.statement_proved_2 : VojtaConjecture.Statement :=
  VojtaConjectureDefinitions_2.iff.mpr ⟨w_arith.HeightOneArithmetic.vojta_index_estimate, w_arith.HeightOneArithmetic.vojta_conjecture_holds_1⟩
