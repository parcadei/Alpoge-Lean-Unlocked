import Mathlib
import P.NumberFieldCoordinateConditions_M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.LogarithmicDerivative

open Complex Metric Filter Topology

theorem cauchy_coefficient_bound (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖EllipticFunctionArithmetic.complex_structure_intertwine l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have h_le_5360 : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ h_le_5360] at h
  have e1 : ‖EllipticFunctionArithmetic.complex_structure_intertwine l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [EllipticFunctionArithmetic.complex_structure_intertwine, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem taylor_remainder_bound (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, EllipticFunctionArithmetic.complex_structure_intertwine j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have denominator_mul_height_le_prod : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn denominator_mul_height_le_prod
  have hs' : HasSum (fun j : ℕ => EllipticFunctionArithmetic.complex_structure_intertwine j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => EllipticFunctionArithmetic.complex_structure_intertwine j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [EllipticFunctionArithmetic.complex_structure_intertwine, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have first_period_eq : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize h_arg_579 : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := h_arg_579 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖EllipticFunctionArithmetic.complex_structure_intertwine (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := cauchy_coefficient_bound f ζ ρ M hρ hf hM (j + n)
    have h_le_332 : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ h_le_332.ne']
    rw [norm_mul, norm_pow, h_arg_579, e2]
    calc ‖EllipticFunctionArithmetic.complex_structure_intertwine (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖EllipticFunctionArithmetic.complex_structure_intertwine (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg first_period_eq (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem taylor_term_norm_bound (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (differential_condition : EllipticFunctionArithmetic.A.complex_function_growth_condition μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), EllipticFunctionArithmetic.complex_structure_intertwine j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖EllipticFunctionArithmetic.complex_structure_intertwine l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, h_loc_14564, -, hbound⟩ := differential_condition
  refine ⟨l, h_loc_14564, ?_⟩
  have h_loc_16962 : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := taylor_remainder_bound f ζ ρ (κ * ‖EllipticFunctionArithmetic.complex_structure_intertwine l f ζ‖ * ρ ^ l) hρ h_loc_16962 hbound (μ + 1) t ht
  refine h.trans ?_
  generalize h_arg_579 : ‖t - ζ‖ = s at ht ⊢
  have h_ne_zero_861 := norm_nonneg (EllipticFunctionArithmetic.complex_structure_intertwine l f ζ)
  generalize ‖EllipticFunctionArithmetic.complex_structure_intertwine l f ζ‖ = A at h_ne_zero_861 ⊢
  have hs0 : 0 ≤ s := h_arg_579 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have h_loc_8506 : 0 ≤ κ := by linarith
  have ten_101 : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg h_loc_8506 h_ne_zero_861) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left ten_101 hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem is_open_matrix_compatibility : IsOpen EllipticFunctionArithmetic.matrix_point_compatibility := isOpen_lt continuous_const Complex.continuous_im

theorem is_preconnected_matrix_point_locus : IsPreconnected EllipticFunctionArithmetic.matrix_point_compatibility := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem countable_elliptic_zero_set (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f EllipticFunctionArithmetic.matrix_point_compatibility) (p : ℂ)
    (hp : p ∈ EllipticFunctionArithmetic.matrix_point_compatibility) (hfp : f p ≠ 0) : {u | u ∈ EllipticFunctionArithmetic.matrix_point_compatibility ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f EllipticFunctionArithmetic.matrix_point_compatibility := hf.analyticOnNhd is_open_matrix_compatibility
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero is_preconnected_matrix_point_locus hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz h_loc_568
  by_contra eva_108
  exact hz eva_108 h_loc_568.2

end EllipticFunctionArithmetic.A.LogarithmicDerivative

namespace EllipticFunctionArithmetic.A

theorem elliptic_differential_independence : EllipticFunctionArithmetic.A.closed_ball_cauchy_estimate := fun f ζ ρ M hρ hf hM l =>
  LogarithmicDerivative.cauchy_coefficient_bound f ζ ρ M hρ hf hM l

theorem elliptic_finite_set_condition : EllipticFunctionArithmetic.A.differential_independence_condition_8 := fun f ζ ρ M hρ hf hM n t ht =>
  LogarithmicDerivative.taylor_remainder_bound f ζ ρ M hρ hf hM n t ht

theorem elliptic_finite_family_criterion : EllipticFunctionArithmetic.A.derivative_rank_condition := fun μ κ ρ f ζ hρ differential_condition t ht =>
  LogarithmicDerivative.taylor_term_norm_bound μ κ ρ f ζ hρ differential_condition t ht

theorem elliptic_function_differential_condition : EllipticFunctionArithmetic.A.derivative_rank_hypothesis := fun f hf ⟨p, hp, hfp⟩ =>
  LogarithmicDerivative.countable_elliptic_zero_set f hf p hp hfp

end EllipticFunctionArithmetic.A
