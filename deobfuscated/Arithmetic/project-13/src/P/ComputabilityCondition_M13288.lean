import P.PrimitiveRecursionCondition_M08933
import P.PrimitiveElementConstant_M71569
import P.ConstantSizeC_M35199
import P.Bounded_M85888

namespace w_arith.E.MultiplicativeMajorantFamily
open w_arith.translated_modular_norm

def computability_condition_2 : Prop := primitive_recursion_condition_2 → primitive_recursion_condition_1 → Computable blockSize_1

end w_arith.E.MultiplicativeMajorantFamily
