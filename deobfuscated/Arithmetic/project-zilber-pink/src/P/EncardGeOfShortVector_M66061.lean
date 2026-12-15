import P.HeightGrowthBoundsMono_M77963
import P.SumInvSqLe_M94718
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.multivariate_polynomial_condition_29.filtered_power_submodule
open finite_scale_index K lie_matrix_subgroup.Int_100
theorem encard_ge_of_short_vector (cn : analytic_on_complex_ball.smooth_continuity_condition_2) {F : ℕ → ℕ} (g : GradedFractionGenerators F) (co : smooth_continuity_condition_2 F) (sz : normal_level_definability_and_projection F) : summable_orbit_majorant_condition (mem_succ_of_bounded_iteration F) := fun D R b s l => by
  obtain ⟨c, -⟩ := valuation_derivation_principle.at co g s 0 1
  obtain ⟨z, -⟩ := valuation_derivation_principle.at sz g s 0 1
  obtain ⟨_, _, p, -⟩ := (cn D).2.2.2.2
  have s1 := height_growth_bounds_iterate g s 1
  replace l := (iterate_mono_3 g R (i := 1) (j := 9) (k := 2)).trans (iterate_le_of_le_ninety_nine g l)
  generalize F^[1] R = r at c z s1 l
  have : ScaleDominates (coordinate_row_pairing s1.1) D.n 0 := ⟨s1.2.1.1⟩
  have k := IntegerMatrix.sum_inverse_square_prod_le (f := fun (γ : D.norm_kronecker_eq_mul 3) (q : Fin D.n × Fin D.n) => γ.1.1 q.1 q.2) fun γ δ e =>
    Subtype.ext (Units.ext (Matrix.ext fun i j => congrFun e (i, j)))
  have n : ∀ γ : D.norm_kronecker_eq_mul 3, 0 ≤ ∏ q : Fin D.n × Fin D.n, ((1 + |(γ.1.1 q.1 q.2 : ℝ)|) ^ 2)⁻¹ := fun _ => by positivity
  refine ⟨2 * Fintype.card (Fin D.n × Fin D.n), (o097893 (coordinate_row_pairing s1.1) _ 9).trans l, _, (summable_of_sum_le n k).mul_left
    ((1 + r * (1 + r) : ℝ) ^ (2 * Fintype.card (Fin D.n × Fin D.n))), ?_, fun y m γ => ?_⟩
  · rw [tsum_mul_left]
    exact (mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le n k) (by positivity)).trans (by exact_mod_cast (o097893 (coordinate_row_pairing s1.1)
      ((1 + r * (1 + r)) ^ (2 * Fintype.card (Fin D.n × Fin D.n)) * 4 ^ Fintype.card (Fin D.n × Fin D.n)) 9).trans l)
  obtain ⟨p0, p1, -⟩ := p _ (matrix_action_mem_of_maps_le γ m)
  rw [← mul_assoc, ← mul_pow]
  refine IntegerMatrix.even_power_le_inverse_product p0.le fun q => ?_
  have a : |(γ.1.1 q.1 q.2 : ℝ)| ≤ r * ((1 + ‖arithmeticAction_1 γ.1 y‖) * (1 + ‖y‖)) := (z y m).2.2 _ (finite_family_of_level γ.2).1 q.1 q.2
  nlinarith [mul_le_mul_of_nonneg_right a p0.le, norm_nonneg y, mul_le_mul_of_nonneg_left (add_le_add p1 (c _ (matrix_action_mem_of_maps_le γ m)).1)
    (by positivity : 0 ≤ r * (1 + ‖y‖))]
end PolynomialMethods.multivariate_polynomial_condition_29.filtered_power_submodule
