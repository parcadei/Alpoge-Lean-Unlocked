import P.NumberFieldCoordinateConditions_M19956

noncomputable section
namespace w_arith.ValueGroupArithmetic.EquivariantDomainFamily
open Classical w_arith.PolyValuations w_arith.BaseValGeom w_arith.ValueGroupArithmetic

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

section defs
variable (D : Derivation K F F) (δ : F → F) (a : Fin 4 → F)
def f670928 (i : Fin 4) : F := δ (a i) / a i
def det_linear_evaluations_eq_det_mul_det (i : Fin 4) : F := D (a i) / a i
def exists_uniform_witnesses (i j k l : Fin 4) : F :=
  (f670928 δ a i - f670928 δ a j) * (det_linear_evaluations_eq_det_mul_det D a k - det_linear_evaluations_eq_det_mul_det D a l) - (f670928 δ a k - f670928 δ a l) * (det_linear_evaluations_eq_det_mul_det D a i - det_linear_evaluations_eq_det_mul_det D a j)
def m768693 (i : Fin 4) : F := a 0 * a 1 * a 2 * a 3 *
  (4 * ![exists_uniform_witnesses D δ a 2 3 1 3, exists_uniform_witnesses D δ a 2 3 0 3, exists_uniform_witnesses D δ a 0 1 1 3, exists_uniform_witnesses D δ a 0 2 1 2] i)
def transfer_derivation_bounds : F := 4 * (a 0 ^ 8 * f670928 δ a 0 + a 3 ^ 8 * f670928 δ a 3 - a 1 ^ 8 * f670928 δ a 1 - a 2 ^ 8 * f670928 δ a 2)
end defs

end w_arith.ValueGroupArithmetic.EquivariantDomainFamily
