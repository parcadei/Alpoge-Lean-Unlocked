import P.ScaleDominates_M61470
import P.AlgebraicIndependentOfAdjoinEqTop_M79677
set_option autoImplicit false
namespace UniformPoints_1.FiniteBound.C
theorem mono {v : Prop} {n B B' : ℕ} (h : UniformPoints_1.C.bounded_complex_family v n B) (l : B ≤ B') : UniformPoints_1.C.bounded_complex_family v n B' := by
  repeat intro _
  refine Exists.imp (fun m a => ⟨a.1.trans l, a.2⟩) (?_ : ∃ m ≤ B, _)
  apply h <;> assumption
theorem all (finite_bound_of_dehomogenization : UniformPoints_1.C.valuation_bound_principle) (uniform_points_of_coefficient_bounds : UniformPoints_1.C.bounded_complex_family_false_of_true) : UniformPoints_1.C.square_corner_polynomial_condition := fun n => mono (algebraic_independent_of_adjoin_eq_top (fun n b m z h => uniform_points_of_coefficient_bounds _ _ (finite_bound_of_dehomogenization n b m z h)) n) (ex_le_exp_mul n)
end UniformPoints_1.FiniteBound.C
