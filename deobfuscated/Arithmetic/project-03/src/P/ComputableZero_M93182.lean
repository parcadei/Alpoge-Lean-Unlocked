import P.ConstantZero_M70548
import P.FueterPolyaConjectureHolds_M93867
import P.ComputableConstNat_M26400

namespace w_arith.Roth_1

theorem computable_zero : Computable E.constantZero_1 :=
  E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.2 E.ConstantFamily_1.comparisonConstantDiagonal_1 E.auxiliaryConstant_1 E.ConstantFamily_1.component_count_le E.MultiplicativeMajorantFamily.fueter_polya_conjecture_holds_2.1

end w_arith.Roth_1
