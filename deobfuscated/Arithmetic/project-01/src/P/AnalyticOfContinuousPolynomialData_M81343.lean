import P.SmallRangeSequence_M91970
import P.WeightedNormMulLe_M68319
import P.AnalyticAtLinearApplyOfLocalSum_M21477

open MvPolynomial Metric Filter Topology w_arith w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1
open LogNormIdentity

theorem analytic_of_continuous_polynomial_data : chart_number_field_extension_condition → evaluation_chart_frequent_nonvanishing → local_growth_le_directional_bound → polynomial_continuity_condition_1 → continuous_model_condition → valuation_extension_hypothesis_25 := by
  intro matrix_transform_bound_mono_1 dp residue_approximation_of_discrete_norm prime_dvd_of_deriv_eq_zero_of_residue_eq_zero cp E _ _ p m A τ δ₀ δ y evr_100 blm_100 def_100 W π B c ⟨φ₀, p0⟩ transfer_invariant_valuation_predicate sh
  have exi_138 : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have eventually_zero_of_wronskian_eq_zero : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := exi_138 φ; (transfer_invariant_valuation_predicate φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g symmetric_shear_conjugation => by
    obtain ⟨B₀, c₀, vector_submodule_of_matrix, matrix_transform_bound_mono_1⟩ := matrix_transform_bound_mono_1 ℂ E p m A τ δ₀ δ y evr_100 blm_100 def_100
    obtain ⟨R, maximal_valuation_difference, hR⟩ := exi_138 φ₀
    obtain ⟨Φ, s, e, -⟩ := matrix_transform_bound_mono_1 φ₀ R maximal_valuation_difference hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y evr_100 blm_100 def_100 g symmetric_shear_conjugation).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y evr_100 blm_100 def_100 g₀ h0
    obtain ⟨B'', d, -, hd⟩ := AnalyticEstimates.finrank_span_aeval_le Z.scaled_ball_mean_le_integral
    have u0 : ∀ q ∈ Z.homogeneous_system_of_integral_extension, (eval q.1 Z.scaled_ball_mean_le_integral ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have matrix_reduction_of_auxiliary_bounds : ∀ U t, Z.evaluation_chart_condition U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.scaled_ball_mean_le_integral ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (ana_103 Z.scaled_ball_mean_le_integral _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, paired_coordinate_locus_1⟩ := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.scaled_ball_mean_le_integral ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (eventually_zero_of_wronskian_eq_zero _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, matrix_reduction_of_auxiliary_bounds, fun ε ε0 U t s =>
        ⟨⟨(((matrix_reduction_of_auxiliary_bounds U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => residue_approximation_of_discrete_norm p _ ψ ξ v 0 (exists_rescaled_parameter_bounds a ξ) b
          (local_growth_line_exp_log_max (W := fun ξ => W (ev (ξ, t ξ))) (ana_103 Z.scaled_ball_mean_le_integral _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact eventually_mul_norm_le_of_continuous (W := fun ξ => W (ev (ξ, t ξ))) (ana_103 Z.scaled_ball_mean_le_integral _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => scaled_span_pow_mul_mem hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (transfer_invariant_valuation_predicate (ev q) R a b).2
    obtain ⟨f, g, -, e, pair_eq_code_of_equality⟩ := h4 S
    have pair_eq_code_of_equality : f ≠ 0 := fun h => S0 (pair_eq_code_of_equality h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero pair_eq_code_of_equality g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (eventually_zero_of_wronskian_eq_zero _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := paired_coordinate_locus_1 (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', symmetric_shear_conjugation, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero symmetric_shear_conjugation pair_eq_code_of_equality) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, pair_eq_code_of_equality, h⟩ := (step 1 one_ne_zero).1
  exact (step f pair_eq_code_of_equality).2 h

end ProjectiveVarieties_1
