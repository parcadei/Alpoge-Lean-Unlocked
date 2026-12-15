import P.ReductionAndAtlasHypotheses_M18148
import P.ValuationReductionOfLocalConditions_M44265

noncomputable section

open MvPolynomial Metric Filter Topology w_arith w_arith.V.SchemeSetting_1 w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1

def local_growth_le_directional_bound : Prop := ∀ (p : ℕ) (w ψ : Space_1 p → ℝ) (y v : Space_1 p) (κ : ℝ), ContDiffAt ℝ 2 ψ y → IsLocalMax (w - ψ) y →
  SmoothHypersurfaces_1.local_growth_condition (fun t => Real.exp (w (y + t • v))) 0 κ → κ ≤ mem_weight_subgroup_of_block_diagonal ψ y v

def coordinate_pow_mem_of_homogeneous_system {n : ℕ} (l : ℝ) (y : Space_1 n) (q : Space_1 n × ℂ) : ℝ := l * Real.log (1 + exists_bounded_radical_certificate (q.1 - y))

open Classical in
def continuous_polynomial_condition : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n), ∃ a : ℕ, ∀ (U : Set (Space_1 n)) (t : Space_1 n → ℂ) (y : Space_1 n) (r : ℝ),
  Z.evaluation_chart_condition U t → closedBall y r ⊆ U → ∃ C : NNReal, ∀ (w : Space_1 n × ℂ → ℝ) (l : ℝ) (g : Space_1 n → ℂ),
    Z.differential_weight_condition w → 1 ≤ l → analytic_on_domain_1 (ball y r) g → ∃ h, Z.complex_kernel_condition h ∧ ∀ U' t', Z.evaluation_chart_condition U' t' →
      paired_integrals_eq_diagonal U' (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖(if t' ξ = t ξ then g ξ else 0) - h (ξ, t' ξ)‖ ^ 2)
          (fun ξ => w (ξ, t' ξ) + coordinate_pow_mem_of_homogeneous_system l y (ξ, t' ξ)) ≤
        C * paired_integrals_eq_diagonal (ball y r) (fun ξ => exists_bounded_radical_certificate fun j => directional_derivative g ξ (drop_nonpos_of_zero_direction j)) fun ξ => w (ξ, t ξ) + coordinate_pow_mem_of_homogeneous_system l y (ξ, t ξ)

def SmallRangeSequence {n : ℕ} (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) : Prop := (∀ q ∈ Z.homogeneous_system_of_integral_extension, 0 ≤ W q) ∧ (∃ q ∈ Z.homogeneous_system_of_integral_extension, 0 < W q) ∧
  (∀ U t, Z.evaluation_chart_condition U t → ContinuousOn (fun ξ => W (ξ, t ξ)) U) ∧ ∀ ε > 0, Z.differential_weight_condition fun q => Real.log (max (W q) ε)

def mv_polynomial_continuity_condition_1 : Prop := ∀ (n : ℕ) (Z : SeparatingFormFamily n) (h : ℕ → Space_1 n × ℂ → ℂ), (∀ i, Z.complex_kernel_condition (h i)) →
  (∀ U t, Z.evaluation_chart_condition U t → ∀ y ∈ U, ∃ r > 0, ∃ B : NNReal, ∀ i, paired_integrals_eq_diagonal (ball y r) (fun ξ => ‖h i (ξ, t ξ)‖ ^ 2) 0 ≤ B) →
    ∃ (f : Space_1 n × ℂ → ℂ) (σ : ℕ → ℕ), StrictMono σ ∧ Z.complex_kernel_condition f ∧
      ∀ q ∈ Z.homogeneous_system_of_integral_extension, Tendsto (fun i => h (σ i) q) atTop (𝓝 (f q))

def small_range_integral_bound : Prop := ∀ (n m : ℕ) (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ), SmallRangeSequence Z W → ∃ (a l : ℕ) (h : Space_1 n × ℂ → ℂ)
  (B : NNReal), Z.complex_kernel_condition h ∧ (∃ q ∈ Z.homogeneous_system_of_integral_extension, h q ≠ 0) ∧ ∀ ε > 0, ∀ U t, Z.evaluation_chart_condition U t →
    paired_integrals_eq_diagonal U (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖h (ξ, t ξ)‖ ^ 2)
      (fun ξ => m * Real.log (max (W (ξ, t ξ)) ε) + l * Real.log (1 + exists_bounded_radical_certificate ξ)) ≤ B

def polynomial_continuity_condition_1 : Prop := ∀ (n c : ℕ) (Z : SeparatingFormFamily n) (W : Space_1 n × ℂ → ℝ) (π : Space_1 n × ℂ → ℂ) (B : ℝ), SmallRangeSequence Z W →
  (∀ U t, Z.evaluation_chart_condition U t → ∀ y ∈ U, W (y, t y) = 0 → ∃ C : ℝ, ∀ᶠ ξ in 𝓝 y, W (ξ, t ξ) ≤ C * ‖ξ - y‖) →
  (∀ q ∈ Z.homogeneous_system_of_integral_extension, (1 + ‖π q‖ ^ 2) * W q * ‖eval q.1 Z.scaled_ball_mean_le_integral‖ ^ c ≤ B * (1 + exists_bounded_radical_certificate q.1) ^ c) →
    ∃ S, (∃ q ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S q ≠ 0) ∧ (∀ q ∈ Z.homogeneous_system_of_integral_extension, W q = 0 → eval_nested_mv_polynomial S q = 0) ∧
      (Z.complex_kernel_condition π → (∀ q ∈ Z.homogeneous_system_of_integral_extension, 0 < W q) → ∃ S', ∀ q ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S' q = eval_nested_mv_polynomial S q * π q)

def continuous_model_condition : Prop := subalgebra_derivation_family_condition fun _ _ _ p _ A τ _ _ y => ∀ g₀ : A, g₀ ≠ 0 → ∃ (Z : SeparatingFormFamily p)
  (ev : Space_1 p × ℂ → A →ₐ[ℂ] ℂ) (g₁ : A) (B : ℝ) (c : ℕ), g₁ ≠ 0 ∧
    (∀ q ∈ Z.homogeneous_system_of_integral_extension, ev q g₀ ≠ 0 ∧ ∀ i, ‖ev q (y i)‖ * ‖eval q.1 Z.scaled_ball_mean_le_integral‖ ≤ B * (1 + exists_bounded_radical_certificate q.1) ^ c) ∧
    (∀ U t, Z.evaluation_chart_condition U t → evaluation_chart_condition τ U fun w => ev (w, t w)) ∧ (∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ Z.homogeneous_system_of_integral_extension, ev q = φ) ∧
    ∀ S, ∃ f g : A, g ≠ 0 ∧ (∀ q ∈ Z.homogeneous_system_of_integral_extension, ev q f = ev q g * eval_nested_mv_polynomial S q) ∧ (f = 0 → ∀ q ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S q = 0)

structure SmoothHypersurfaceEstimates : Prop extends SmoothHypersurfaces_1.ExplicitBounds_1 where
  structural_condition_22 : analytic_derivative_condition_16
  polynomial_measure_data : analytic_map_regularity
  auxiliary_condition_11 : analytic_rank_condition_2
  exists_real_pair_transform_of_imaginary_part : differential_measure_condition_7
  pointwise : analytic_measure_condition
  polynomial_differential_data : differential_measure_predicate
  matrix_submodule_structure : SmoothHypersurfaces_1.explicit_finite_place_condition

structure SmoothResolutionPrinciples : Prop where
  resolve : SmoothHypersurfaceEstimates → valuation_compatibility_9
  projective_valuation_data : SmoothHypersurfaceEstimates → SmoothHypersurfaces_1.valuation_comparison_condition_8 → log_derivative_unit_det_criterion
  exp_bound_of_dedekind : SmoothHypersurfaceEstimates → local_growth_le_directional_bound
  continuity_of_operator_compatibility : SmoothHypersurfaceEstimates → operator_compatibility → local_growth_le_directional_bound → intermediate_valuation_condition_5
  real_bound_of_dedekind : SmoothHypersurfaceEstimates → continuous_polynomial_condition
  nonnegative_bound_of_dedekind : SmoothHypersurfaceEstimates → mv_polynomial_continuity_condition_1
  relative_characters : SmoothHypersurfaceEstimates → continuous_polynomial_condition → mv_polynomial_continuity_condition_1 → small_range_integral_bound
  continuity_of_log_bound : SmoothHypersurfaceEstimates → small_range_integral_bound → polynomial_continuity_condition_1
  continuity_of_dedekind : SmoothHypersurfaceEstimates → continuous_model_condition
  analytic_of_continuity : chart_number_field_extension_condition → evaluation_chart_frequent_nonvanishing → local_growth_le_directional_bound → polynomial_continuity_condition_1 → continuous_model_condition → valuation_extension_hypothesis_25

theorem valuation_conditions_of_continuity (o : ReductionAndAtlasHypotheses) (u : UniformDehomogenizationBounds) (q : LevelDisplacementHypotheses) (wed_100 : arithmetic_valuation_hypothesis_3) (z : SmoothHypersurfaceEstimates) (y : SmoothResolutionPrinciples) : local_expansion_over_valuation_subrings ∧ intermediate_field_valuation_condition_64 :=
  valuation_conditions_of_reduction_atlas o u q wed_100 (y.resolve z) (y.continuity_of_operator_compatibility z (q.null o) (y.exp_bound_of_dedekind z)) (y.analytic_of_continuity (q.finset_of_reduction o) (q.valuation_of_reduction_atlas o)
    (y.exp_bound_of_dedekind z) (y.continuity_of_log_bound z (y.relative_characters z (y.real_bound_of_dedekind z) (y.nonnegative_bound_of_dedekind z))) (y.continuity_of_dedekind z))
    (y.projective_valuation_data z o.smooth_hypersurface_condition_1)

end ProjectiveVarieties_1
