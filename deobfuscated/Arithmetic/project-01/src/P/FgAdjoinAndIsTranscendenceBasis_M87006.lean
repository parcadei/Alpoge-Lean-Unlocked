import P.SmallRangeSequence_M91970
import P.WeightedNormMulLe_M68319

noncomputable section

open MeasureTheory MvPolynomial Metric Filter Topology w_arith w_arith.Hyperbolic_1

namespace ProjectiveVarieties_1
namespace AnalyticEstimates
variable {n : ℕ}

theorem one_le_log_norm_discr_sum (ξ : Space_1 n) : 1 ≤ 1 + exists_bounded_radical_certificate ξ := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
theorem torsion_criterion_pos (Z : SeparatingFormFamily n) (a : ℕ) {q : Space_1 n × ℂ} (h : q ∈ Z.homogeneous_system_of_integral_extension) : 0 < Z.field_tower_derivation_property_of_uniformity a q.1 :=
  pow_pos (div_pos (norm_pos_iff.2 h.2) (pow_pos (by linarith [one_le_log_norm_discr_sum q.1]) _)) _
theorem fg_adjoin_and_is_transcendence_basis {Z : SeparatingFormFamily n} {U U' : Set (Space_1 n)} {t : Space_1 n → ℂ} (h : Z.evaluation_chart_condition U t) (o : IsOpen U') (s : U' ⊆ U) : Z.evaluation_chart_condition U' t :=
  ⟨o, h.2.1.mono s, fun ξ m => h.2.2 ξ (s m)⟩
theorem abs_val_form_le (P : MvPolynomial (Fin n) ℂ) : Differentiable ℂ fun ξ : Space_1 n => eval ξ P :=
  fun ξ => (AnalyticOnNhd.eval_mvPolynomial P ξ (Set.mem_univ _)).differentiableAt
theorem integral_of_derivation_valuation_bounds {Z : SeparatingFormFamily n} {h : Space_1 n × ℂ → ℂ} (a : Z.complex_kernel_condition h) (k : ℕ) : Z.complex_kernel_condition fun p => eval p.1 Z.scaled_ball_mean_le_integral ^ k * h p :=
  fun U t s => ((abs_val_form_le Z.scaled_ball_mean_le_integral).differentiableOn.fun_pow k).fun_mul (a U t s)

theorem map_pow_and_aeval_of_map_mul_right (z : SmoothHypersurfaceEstimates) (Z : SeparatingFormFamily n) (a : ℕ) : ∃ e : ℕ, ∀ (h : Space_1 n × ℂ → ℂ) (A : ℝ) (j : ℕ), Z.complex_kernel_condition h →
    Z.weighted_function_condition a (fun p => A + j * Real.log (1 + exists_bounded_radical_certificate p.1)) h → ∃ S, ∀ p ∈ Z.homogeneous_system_of_integral_extension, eval_nested_mv_polynomial S p = eval p.1 Z.scaled_ball_mean_le_integral ^ e * h p := by
  obtain ⟨E, E', p⟩ := z.pointwise n 0 0 a Z (fun _ => Polynomial.C (Z.scaled_ball_mean_le_integral ^ 0)) rfl
  obtain ⟨e, g⟩ := z.polynomial_differential_data n Z
  refine ⟨e + E, fun h A j b c => ?_⟩
  obtain ⟨B, hB⟩ := p h _ 0 j A b c fun p _ => by simp
  obtain ⟨S, -, hS⟩ := g _ (integral_of_derivation_valuation_bounds b E) ⟨1 + B, j + E', fun p m => by
    have x := hB p m
    have y := one_le_pow₀ (n := j + E') (one_le_log_norm_discr_sum p.1)
    rw [pow_zero, mul_one] at x
    nlinarith [sq_nonneg (‖eval p.1 Z.scaled_ball_mean_le_integral ^ E * h p‖ - 1), norm_nonneg (eval p.1 Z.scaled_ball_mean_le_integral ^ E * h p)]⟩
  exact ⟨S, fun p m => (hS p m).trans (by ring)⟩
end AnalyticEstimates
open AnalyticEstimates

theorem continuous_bound_of_hypersurface_estimates : SmoothHypersurfaceEstimates → small_range_integral_bound → polynomial_continuity_condition_1 := fun z sg n c Z W π B ad lp transfer_invariant_valuation_predicate => by
  obtain ⟨a, l, h, B₁, hh, ⟨q₀, m₀, ne⟩, ms⟩ := sg n (2 * n + 1) Z W ad
  obtain ⟨e, chart_linear_comp_eq_transition⟩ := map_pow_and_aeval_of_map_mul_right z Z a
  obtain ⟨B', d, vector_submodule_of_matrix, hd⟩ := finrank_span_aeval_le Z.scaled_ball_mean_le_integral
  have norm_sq_mul_pow_le_sum_of_squares := fun q (m : q ∈ Z.homogeneous_system_of_integral_extension) => bound' (Nat.succ_ne_zero (2 * n)) (ad.1 q m)
    (bound (2 * n + 1) (one_le_log_norm_discr_sum q.1) vector_submodule_of_matrix (hd q.1) (transfer_invariant_valuation_predicate q m))
  have K0 : 0 < ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) := by positivity
  generalize ((|B| + B' ^ c) * B' ^ c) ^ (2 * n + 1) = K at norm_sq_mul_pow_le_sum_of_squares K0
  generalize (c + d * c + d * c) * (2 * n + 1) = k at norm_sq_mul_pow_le_sum_of_squares
  generalize c * (2 * n + 1) = b at norm_sq_mul_pow_le_sum_of_squares
  obtain ⟨S, hS⟩ := chart_linear_comp_eq_transition _ (Real.log K) (k + l) (integral_of_derivation_valuation_bounds hh b) ⟨B₁, fun U t s => le_trans (setLIntegral_mono' s.1.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal
    (weighted_norm_mul_le (torsion_criterion_pos Z a (s.2.2 ξ m)).le (lt_max_of_lt_right one_pos) (one_pos.trans_le (one_le_log_norm_discr_sum ξ)) K0 (norm_sq_mul_pow_le_sum_of_squares _ (s.2.2 ξ m)).1)) (ms 1 one_pos U t s)⟩
  refine ⟨S, ⟨q₀, m₀, (hS _ m₀).trans_ne (mul_ne_zero (pow_ne_zero _ m₀.2) (mul_ne_zero (pow_ne_zero _ m₀.2) ne))⟩, fun q m w => ?_, fun hπ pos => ?_⟩
  · obtain ⟨a', ha⟩ := (z.local_trivialization_of_constant_fibers n 0 0 Z Fin.elim0).2.2.exists
    obtain ⟨-, -, t, s, e', -⟩ := ha q m
    obtain ⟨y, _⟩ := q
    obtain rfl : t y = _ := e'
    have family_projection_1 := torsion_criterion_pos Z a' m
    obtain ⟨C, hC⟩ := lp _ t s y (mem_ball_self family_projection_1) w
    have cn : Continuous fun ξ : Space_1 n => exists_bounded_radical_certificate ξ := by unfold exists_bounded_radical_certificate; fun_prop
    have c1 : ContinuousAt (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ) y :=
      ((abs_val_form_le Z.scaled_ball_mean_le_integral).continuous.norm.continuousAt.div₀ ((cn.const_add 2).pow a).continuousAt (pow_pos (by linarith [one_le_log_norm_discr_sum y]) _).ne').pow a
    have c2 : ContinuousAt (fun ξ => h (ξ, t ξ)) y := (hh _ t s).continuousOn.continuousAt (ball_mem_nhds y family_projection_1)
    have curve_point_vanishing_of_fiber_hypotheses : ContinuousAt (fun ξ : Space_1 n => (l : ℝ) * Real.log (1 + exists_bounded_radical_certificate ξ)) y :=
      ((cn.const_add 1).continuousAt.log (one_pos.trans_le (one_le_log_norm_discr_sum y)).ne').const_mul _
    have integer_ring_criterion_of_saturation : ContinuousAt (fun ξ => Z.field_tower_derivation_property_of_uniformity a ξ * ‖h (ξ, t ξ)‖ ^ 2) y := c1.mul (c2.norm.pow 2)
    have symmetric_shear_conjugation : 0 < Z.field_tower_derivation_property_of_uniformity a y := torsion_criterion_pos (q := (y, t y)) Z a m
    have : h (y, t y) = 0 := by
      by_contra ne
      have pair_eq_code_of_equality : 0 < Z.field_tower_derivation_property_of_uniformity a y * ‖h (y, t y)‖ ^ 2 := mul_pos symmetric_shear_conjugation (pow_pos (norm_pos_iff.2 ne) 2)
      refine local_estimate_of_continuous (B := B₁) (W := fun ξ => W (ξ, t ξ)) family_projection_1 integer_ring_criterion_of_saturation curve_point_vanishing_of_fiber_hypotheses pair_eq_code_of_equality hC fun r hr ε ε0 => ?_
      exact ms ε ε0 (ball y r) t (fg_adjoin_and_is_transcendence_basis s isOpen_ball (ball_subset_ball hr))
    rw [hS _ m, this, mul_zero, mul_zero]
  · obtain ⟨S', hS'⟩ := chart_linear_comp_eq_transition (fun p => eval p.1 Z.scaled_ball_mean_le_integral ^ b * π p * h p) (Real.log K) (k + l) (fun U t s => (integral_of_derivation_valuation_bounds hπ b U t s).fun_mul (hh U t s))
      ⟨B₁, fun U t s => lintegral_le_of_superlevel_le (W := fun ξ => W (ξ, t ξ)) (fun ξ m => pos _ (s.2.2 ξ m)) _ fun ε ε0 => by
        have o := (ad.2.2.1 U t s).isOpen_inter_preimage s.1 (isOpen_Ioi (a := ε))
        refine le_trans (setLIntegral_mono' o.measurableSet fun ξ m => ENNReal.ofReal_le_ofReal ?_) (ms ε ε0 _ t (fg_adjoin_and_is_transcendence_basis s o Set.inter_subset_left))
        refine weighted_norm_mul_le (torsion_criterion_pos Z a (s.2.2 ξ m.1)).le (lt_max_of_lt_right ε0) (one_pos.trans_le (one_le_log_norm_discr_sum ξ)) K0 ?_
        rw [max_eq_left (le_of_lt m.2)]
        exact (norm_sq_mul_pow_le_sum_of_squares _ (s.2.2 ξ m.1)).2⟩
    exact ⟨S', fun q m => by rw [hS' q m, hS q m]; ring⟩

end ProjectiveVarieties_1
