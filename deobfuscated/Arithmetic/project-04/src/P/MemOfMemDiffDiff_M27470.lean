import P.ExistsAbsoluteValueExtension_M78941

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {Y Z : BoundaryClosedFlags X n} {J f : X → ℂ} {φ : X → ℝ}

omit [TopologicalSpace X] in
private theorem mem_of_mem_diff_diff {A B : Set X} {x : X} (hx : x ∈ A \ (A \ B)) : x ∈ B := by
  by_contra hB
  exact hx.2 ⟨hx.1, hB⟩

private theorem continuous_on_exp_neg_weight {A : Set X} (hφ : ContinuousOn φ A) :
    ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) A :=
  ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hφ.neg)

private theorem DenseFlagRestriction.weighted_integral_eq_diagonal (sh : extend_family_off_zero_locus) (h : DenseFlagRestriction Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : Z.DifferentiablePointGerm f) : Z.paired_integrals_eq_diagonal (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      Y.paired_integrals_eq_diagonal fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x)) := by
  have hc : ContinuousOn f Z.Ω := (sh n X Z h.right).2.2.2.2.2.1 f hf
  have hg : ContinuousOn (fun x => ‖f x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) Z.Ω :=
    ((ENNReal.continuous_pow 2).comp_continuousOn hc.enorm).ennreal_mul (continuous_on_exp_neg_weight (hφ.mono h.prime_power_window_of_initial_subset))
      (fun _ _ => Or.inr ENNReal.ofReal_ne_top) fun _ _ => Or.inr (ENNReal.pow_ne_top enorm_ne_top)
  rw [h.weight_integral_eq_double_sum _ hg]
  refine paired_integrals_congr fun x _ => ?_
  simp only [enorm_mul, mul_pow]
  ring

theorem DenseFlagRestriction.exists_extension_mul_of_dense_restriction (sh : extend_family_off_zero_locus) (rem : meromorphic_extension_condition_2) (h : DenseFlagRestriction Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Z.exists_spanning_families_of_power_bound φ) : ∃ g ∈ Y.exists_spanning_families_of_power_bound φ, ∀ x ∈ Z.Ω, g x = f x * J x := by
  have hm : Y.paired_integrals_eq_diagonal (fun x => ‖f x * J x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) < ⊤ := by
    rw [← h.weighted_integral_eq_diagonal sh hφ hf.1]
    exact hf.2.2
  obtain ⟨g, hg, hg₀, he⟩ := h.exists_differentiable_germ_of_integrable sh rem (differentiable_point_germ_mul_1 hf.1 h.differentiable_germ) hφ hm
  refine ⟨g, ⟨hg, hg₀, lt_of_eq_of_lt (integral_eq_of_eq_off_exceptional_set h.null fun x hx => ?_) hm⟩, he⟩
  rw [he (mem_of_mem_diff_diff hx)]

theorem DenseFlagRestriction.mul_indicator_inv_mem_weighted_space (sh : extend_family_off_zero_locus) (h : DenseFlagRestriction Y Z J) (hφ : ContinuousOn φ Y.Ω)
    (hf : f ∈ Y.exists_spanning_families_of_power_bound φ) : f * Z.Ω.indicator J⁻¹ ∈ Z.exists_spanning_families_of_power_bound φ := by
  have integral_of_derivation_valuation_bounds : Z.DifferentiablePointGerm (f * Z.Ω.indicator J⁻¹) :=
    differentiable_point_germ_congr_2 (differentiable_point_germ_mul_1 (h.integral_of_derivation_valuation_bounds hf.1) (differentiable_germ_inv h.differentiable_germ h.valuation_estimate_of_polynomial_relations)) fun x hx => by
      simp [indicator_of_mem hx]
  refine ⟨integral_of_derivation_valuation_bounds, fun x hx => by simp [indicator_of_notMem hx], ?_⟩
  rw [h.weighted_integral_eq_diagonal sh hφ integral_of_derivation_valuation_bounds]
  refine lt_of_eq_of_lt (integral_eq_of_eq_off_exceptional_set h.null fun x hx => ?_) hf.2.2
  have h_loc_21712 := mem_of_mem_diff_diff hx
  simp [indicator_of_mem h_loc_21712, h.valuation_estimate_of_polynomial_relations x h_loc_21712]

theorem DenseFlagRestriction.spanning_space_dimension_eq (sh : extend_family_off_zero_locus) (map_tensor_action_1 : meromorphic_differential_condition_1) (rem : meromorphic_extension_condition_2) (h : DenseFlagRestriction Y Z J)
    (hφ : ContinuousOn φ Y.Ω) : dim (Z.exists_spanning_families_of_power_bound φ) = dim (Y.exists_spanning_families_of_power_bound φ) := by
  refine span_closed_function_comparison (Z.Ω.indicator J⁻¹) ((map_tensor_action_1 n X Y h.left).2.1 _ (continuous_on_exp_neg_weight hφ)) ?_ ?_
  · refine Subset.antisymm ?_ fun f hf => ?_
    · rintro _ ⟨g, hg, rfl⟩
      exact h.mul_indicator_inv_mem_weighted_space sh hφ hg
    · obtain ⟨g, hg, he⟩ := h.exists_extension_mul_of_dense_restriction sh rem hφ hf
      refine ⟨g, hg, funext fun x => ?_⟩
      by_cases hx : x ∈ Z.Ω
      · simp [indicator_of_mem hx, he x hx, h.valuation_estimate_of_polynomial_relations x hx]
      · simp [indicator_of_notMem hx, hf.2.1 x hx]
  · refine fun g hg h₀ => h.integral_frame_root_estimate sh hg.1 hg.2.1 fun x hx => ?_
    simpa [indicator_of_mem hx, h.valuation_estimate_of_polynomial_relations x hx] using congrFun h₀ x

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace.ContinuousMeasureMaps_2
