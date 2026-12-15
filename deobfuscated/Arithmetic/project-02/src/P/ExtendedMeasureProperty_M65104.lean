import P.ExistsNearbyNonroot_M68002
import P.MeasureSubmoduleZero_M38690
import P.WeightedLocalMeanBound_M87951

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

theorem extended_measure_property : auxiliary_existence_condition := by
  intro norm_lt_one_of_trace_bounds sh field_tower_derivation_property_of_uniformity h_loc_1047 n X _ U ι _ B hU hB
  obtain ⟨a, ha, h_loc_15796⟩ := SubmoduleMeasure_1.exists_uniform_cusp_exponent h_loc_1047 hU hB
  refine ⟨a * n, (U.Δ.totalDegree + 1) * (a * n * 2), fun φ hφ f hf => ?_⟩
  obtain ⟨c, hc, M, hM⟩ := h_loc_15796 φ hφ
  obtain ⟨c₀, hc₀, _, -, weight_difference_bound⟩ := exists_nearby_nonroot field_tower_derivation_property_of_uniformity U.Δ
  obtain ⟨K, hK, ten_101⟩ := exists_minor_pow_bound U.Δ ha
  obtain ⟨C, -, hC⟩ := SubmoduleMeasure_1.weighted_local_mean_bound norm_lt_one_of_trace_bounds hf M
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hb : 0 < min c (c₀ / K) := lt_min hc (div_pos hc₀ hK₀)
  refine ⟨differentiable_point_germ_mul_1 (differentiable_germ_pow_1 (differentiable_germ_eval _) _) hf.1, fun x hx => by simp [hf.2.1 x hx],
    C / min c (c₀ / K) ^ (2 * n), fun x hx => ?_⟩
  have hρ := (minor_pos_iff_eval_ne_zero U.Δ (U.p x)).2 (hU.2.1 x hx)
  have hr : 0 < min c (c₀ / K) * tangent_minor_cross_identity U.Δ (U.p x) ^ a := mul_pos hb (pow_pos hρ a)
  have hle : min c (c₀ / K) * tangent_minor_cross_identity U.Δ (U.p x) ^ a ≤ c₀ * tangent_minor_cross_identity U.Δ (U.p x) :=
    calc _ ≤ c₀ / K * (K * tangent_minor_cross_identity U.Δ (U.p x) ^ 1) :=
          mul_le_mul (min_le_right _ _) (ten_101 _) (pow_pos hρ a).le (div_pos hc₀ hK₀).le
      _ = _ := by field_simp
  obtain ⟨σ, hσ, e⟩ := exists_evaluation_chart_through_1 sh hU isOpen_ball (convex_ball _ _)
    (fun ζ hζ => (weight_difference_bound _ ζ (ball_subset_ball hle hζ)).1) hx (mem_ball_self hr)
  have h := hC _ _ σ hr hσ fun ζ hζ => by
    have := hM _ _ σ hσ (mul_le_mul_of_nonneg_right (min_le_left _ _) (pow_pos hρ a).le) ζ hζ
    linarith [(abs_le.1 this).2]
  rw [e] at h
  have hw := pow_pos (one_add_radical_bound_pos (U.p x)) ((U.Δ.totalDegree + 1) * (a * n * 2))
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.exp_add, exp_mul_boundary_weight, norm_mul, norm_pow,
    norm_eval_eq_normalized_mul, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb _), ← mul_assoc]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h hw.le)
  generalize 1 + exists_bounded_radical_certificate (U.p x) = w
  ring

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
