import P.PrimeTransformCondition_M19091
import P.NormBoundOperatorAction_M33366
import P.HeightGrowthBoundsMono_M77963

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.ArithmeticLinearRelations
open finite_scale_index NumberFieldPolynomials_5 K Matrix
variable {D : IsHypersurfacePresentation} {R b : ℕ}

theorem extension_test_set (c : holds_after_finite_extension.HomogeneousConePresentation D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem base_point_norm_le (s : HeightGrowthBounds D R) : ‖block_mem_lie_algebra_iff D.y₀‖ ≤ R + 1 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
  obtain ⟨P, a, b, c, d⟩ := s.2.2 (i, ())
  exact (box_parametrization_principle.arithmetic_valuation_condition_holds R _ ⟨P, a, b, c, (Polynomial.aeval_algebraMap_apply ℂ (D.y₀ i) P).trans ((congrArg _ d).trans (map_zero _))⟩).1

set_option synthInstance.maxSize 9999 in
theorem exists_analytic_local_left_inverse (s : HeightGrowthBounds D R) (c : holds_after_finite_extension.HomogeneousConePresentation D) (h : dependent_automorphy_entries ℂ R c.B) :
    ∃ G : Matrix (Fin c.N) (Fin D.n) ℂ, G * c.B = 1 ∧ ∀ i j, ‖G i j‖ ≤ A 35 R + 1 := by
  obtain ⟨F, constraint_indicator_product, -⟩ := holds_after_finite_extension.AnalyticMap_3.left c
  have : ScaleDominates (coordinate_row_pairing s.1) D.n 0 := ⟨s.2.1.1⟩
  have : ScaleDominates (coordinate_row_pairing s.1) c.N 0 := ⟨(extension_test_set c).trans s.2.1.1⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing s.1) c.B 0 := ⟨h⟩
  obtain ⟨G, extend_with_witnesses, G2⟩ := (multivariate_polynomial_condition_29.exists_parameter_and_card_bound (exi_138 (j := 30) s.1) (S := fun G : Matrix (Fin c.N) (Fin D.n) ℂ => G * c.B = 1) (o097893 (coordinate_row_pairing s.1) _ 30)
    (quotient_mem_of_not_exceptional (coordinate_row_pairing s.1) 30) (x := LinearMap.toMatrix' F) (ext_of_mulVec_single fun i => by
      rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, constraint_indicator_product, one_mulVec])).1
  rw [iterate_bound_add] at G2
  exact ⟨G, extend_with_witnesses, fun i j => (box_parametrization_principle.arithmetic_valuation_condition_holds _ _ (G2 (i, j, ()))).1⟩

theorem prime_matrix_bound_of_height (s : HeightGrowthBounds D R) (c : holds_after_finite_extension.HomogeneousConePresentation D) (h : dependent_automorphy_entries ℂ R c.B) (l : A 50 R ≤ b) : cone_reduction_condition D b c := by
  have definable_vector_combination := s.1
  have n := s.2.1.1
  obtain ⟨G, extend_with_witnesses, G2⟩ := exists_analytic_local_left_inverse s c h
  have : R ≤ R := le_rfl
  have : A 35 R ≤ A 35 R := le_rfl
  exact bounded_left_inverse_estimate c R.cast_nonneg (by positivity) (fun i j k => by exact_mod_cast s.2.1.2 i j k) (base_point_norm_le s) extend_with_witnesses G2 rfl (by
    exact_mod_cast le_trans (show 200 * (D.n * (D.n * R * (D.n * (R + 1))) + D.n * (A 35 R + 1) + (R + 1)) ^ 4 ≤ A 50 R from by repeat' first | exact polynomial_sum_range_bound ‹_› | exact up ‹_› | exact algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply NumberFieldPolynomials_5.ad definable_vector_combination | apply exists_bounded_conjugate_cocharacter definable_vector_combination | apply exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply trace_mul_nilpotent_eq_zero definable_vector_combination) l)

variable {F : ℕ → ℕ} (g : GradedFractionGenerators F)
include g
theorem submodule_bound_of_polynomial (h : multivariate_polynomial_condition_29.normal_level_definability_and_projection F) : bounded_commuting_projection F := fun D R b s l =>
  have := (J.id_le_prime_power_window g R).trans l
  dimension_bound_of_pointwise (le_trans (by decide) (s.1.trans this)) (s.2.1.1.trans this) fun y m => ((h D R b s l).1 y m).imp_right (·.1)
theorem prime_matrix_of_bounded_iteration : prime_matrix_condition_38 (mem_succ_of_bounded_iteration F) := fun _ R _ s l c h => prime_matrix_bound_of_height s c h.1 ((multivariate_polynomial_condition_29.iterate_mono_3 g R (i := 0) (k := 9)).trans (multivariate_polynomial_condition_29.iterate_le_of_le_ninety_nine g l))
end PolynomialMethods.ArithmeticLinearRelations
