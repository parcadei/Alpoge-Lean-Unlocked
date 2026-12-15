import P.ValuativeRankOneBounds_M26280

noncomputable section
namespace w_arith.FixedDegree_1
open NumberField Module w_arith.V w_arith.V.CoprimeSumHypotheses w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error w_arith.RelativeForm_1
open AbcStatement_1 (ht logarithmicRadical_1)

def uniform_log_height_bound (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (logarithmicRadical_1 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      number_field_bound B k

def explicit_uniform_log_height_bound : Prop := ∀ r n : ℕ,
  uniform_log_height_bound r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def number_field_log_bound_5 : Prop := number_field_extension_condition_5 → siegel_generator_iteration_bounds → effective_faltings_coset_bound_candidate → (∀ d, uniform_estimate d (hom_congruence_of_trace_nondegenerate d
  3)) →
  generator_and_evaluation_height_bounds → number_field_absolute_value_bound_2 → explicit_uniform_log_height_bound

theorem sharp_fixed_degree_of_log_bound (h : explicit_uniform_log_height_bound) : SharpInequalityFixedDegree_1 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [number_field_bound, log_discriminant, discr_rat] using this

end w_arith.FixedDegree_1
