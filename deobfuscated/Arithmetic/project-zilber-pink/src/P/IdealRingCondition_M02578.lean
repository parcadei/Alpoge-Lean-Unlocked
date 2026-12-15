import P.PrimeIdealCompatibilityHolds_M02284
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.LocalProductBound_M37438
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MatrixPolynomial_1
open Matrix
theorem ideal_ring_condition_2 : ideal_matrix_condition_3 := fun _ _ _ σ => by
  obtain ⟨c, c0, c1⟩ := σ.standard_determinant_equations
  refine ⟨c, c0, fun Λ A _ _ ok g a h => ?_⟩
  obtain ⟨γ, δ⟩ := c1 c le_rfl _ ok.unit'
  refine γ.lift δ (IsLocalRing.residue A) IsLocalRing.residue_surjective a.1.2 (mul_nonsing_inv _ (BoundedLieFiltration.analytic_at_det_of_entries a))
    (fun i j b => by_contra fun z => b (a.2 i j z)) (fun i j b => by_contra fun z => b ((BoundedLieFiltration.eval_fixed_of_mem a).2 i j z)) ?_
  have : (IsLocalRing.residue A).mapMatrix (g - 1) = 0 := Matrix.ext fun i j => (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
  rw [map_sub, map_one, sub_eq_zero] at this
  rw [this]
  exact one_mem _
end finite_scale_index.RankedValueSpace.MatrixPolynomial_1
