import P.Core_M92971
import P.AdActionEqCommutator_M48310
import P.DiscriminantErrorBound_M95767
import P.Full_M69904
set_option autoImplicit false
open Filter IntermediateField E291425 PolynomialExtensions_1
open scoped ENNReal Classical
noncomputable section
namespace WeierstrassCoordinates_1
abbrev F : Type := RatFunc Alg_100
instance : IsCurveFunctionField Alg_100 F := curve_function_field_of_generator RatFunc.transcendental_X RatFunc.adjoin_X
section
end
end WeierstrassCoordinates_1
