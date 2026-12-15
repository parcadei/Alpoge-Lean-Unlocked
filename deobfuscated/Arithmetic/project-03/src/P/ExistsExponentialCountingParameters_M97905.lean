module

public import P.TransferNeZero_M40823
public import P.ExistsCmFieldStructure_M97037
public import P.NormScaleLtOne_M82639

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixBounds

section exp_bound_of_based_comparison
variable (F : Flat) {A : Type} [Fintype A] [DecidableEq A] [Nonempty A] {c : Moc_101 A} (n : ℕ) {h : ℝ}

theorem refined_transfer_negative_shift (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (local_variable_family (1 + h) c n).is_analytic_over_of_involution_preserving F - (1 + h + 7 * c.inv_product_pos_and_le_inv_mul_pow) * Real.log (n + 1) -
      n * (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F ≤
    (exi_114 1 ((refine_local_transfer c n 1 h).up (-(refine_local_transfer c n 1 h).local_exponent_sum_sub_correction F)) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F := by
  have h2 := transfer_linear_forms_bound F c n zero_le_one hh hc
  have h3 := weighted_coordinate_product_estimate F c n zero_le_one hh hc le_rfl
  rw [trace_bound_translate, local_variable_family]
  linarith

theorem refined_transfer_weight_sum (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (exi_114 1 ((refine_local_transfer c n 1 h).up (-(refine_local_transfer c n 1 h).local_exponent_sum_sub_correction F)) (c.eval_weighted_homogeneous_scale (h / (1 + h)))).is_analytic_over_of_involution_preserving F ≤
      (n + h / (1 + h)) * (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F +
      (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F / (1 + h) - (local_variable_family (1 + h) c n).is_analytic_over_of_involution_preserving F +
      (1 + 7 * (1 + h / (1 + h)) * c.inv_product_pos_and_le_inv_mul_pow) * Real.log (n + 1) := by
  have h1 := trace_bound_degree_add F 1 (transfer_ne_zero c n hc exists_nonzero_transfer_value 1 (δ := 1) (h := h)) exists_nonzero_transfer_value
    (transfer_ne_zero c n hc exists_nonzero_transfer_value 0)
  have h3 := weighted_coordinate_product_estimate F c n zero_le_one hh hc le_rfl
  have h4 := refined_trace_entropy_bound F c n one_pos hh hc le_rfl
  rw [linear_form_value_zero F zero_le_one] at h1
  rw [trace_bound_translate, local_variable_family]
  have hl : 1 + h ≠ 0 := by positivity
  set P := (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F
  set P₀ := (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F
  set Λ := Real.log (Fintype.card A)
  set ν := Real.log (n + 1)
  have collect : h / (1 + h) * ((n + 1) * (P + (1 + h) * Λ) + 7 * c.inv_product_pos_and_le_inv_mul_pow * ν) +
      1 / (1 + h) * (n * (P + (1 + h) * Λ) + (P₀ + (1 + h) * Λ)) =
      (n + h / (1 + h)) * P + P₀ / (1 + h) + (1 + h) * (n + 1) * Λ + 7 * (h / (1 + h)) * c.inv_product_pos_and_le_inv_mul_pow * ν := by
    field_simp
    ring
  linarith
end exp_bound_of_based_comparison

def exponential_counting_bound (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def exists_exponential_counting_parameters (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (exponential_counting_bound σ b Ξ) / Ξ⌋₊

theorem counting_scale_tends_to_infinity {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (exponential_counting_bound σ b) atTop atTop := by
  have h1 : Tendsto (fun Ξ : ℕ => (Ξ : ℝ) * (σ ^ 2 / 2) + -b) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ h1).congr fun Ξ => ?_
  rw [exponential_counting_bound]
  ring

theorem counting_ratio_tends_to_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((exists_exponential_counting_parameters σ b Ξ : ℝ) + 1) / Real.exp (exponential_counting_bound σ b Ξ)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_exp_atTop.comp (counting_scale_tends_to_infinity hσ b)).inv_tendsto_atTop
  have h2 := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add h1
  rw [add_zero] at h2
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h2
  have h3 : (exists_exponential_counting_parameters σ b Ξ : ℝ) ≤ Real.exp (exponential_counting_bound σ b Ξ) / Ξ := Nat.floor_le (by positivity)
  rw [div_le_iff₀ (Real.exp_pos _)]
  simp only [Pi.inv_apply, Function.comp]
  rw [add_mul, inv_mul_cancel₀ (Real.exp_pos _).ne', inv_mul_eq_div]
  linarith

theorem counting_log_lower_bound (σ b : ℝ) {Ξ : ℕ} (h_loc_23822 : 0 < Ξ) : exponential_counting_bound σ b Ξ - Real.log Ξ ≤ Real.log (exists_exponential_counting_parameters σ b Ξ + 1) := by
  have h := Real.log_le_log (by positivity) (Nat.lt_floor_add_one (Real.exp (exponential_counting_bound σ b Ξ) / Ξ)).le
  rwa [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at h

variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {b ε : ℝ}

abbrev local_valuation_transfer_2 (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) (ε : ℝ) (Ξ j : ℕ) : Moc_101 (CMFieldProperties_1 I j) :=
  (configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale ((1 + ε) * Ξ)

theorem flat_local_transfer_eq_refinement (Ξ j : ℕ) : flat_local_transfer_1 F I x b ε Ξ j = (refine_local_transfer (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) 1 ε).up
    (-(refine_local_transfer (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) 1 ε).local_exponent_sum_sub_correction F) := by
  rw [local_valuation_transfer_2, mul_comm]
  rfl

theorem cover_radius_tendsto_zero (hε : 0 ≤ ε) (Ξ : ℕ) : Tendsto (fun j => (local_valuation_transfer_2 I x ε Ξ j).inv_product_pos_and_le_inv_mul_pow) bounded_polynomial_field_transfer (𝓝 0) :=
  (scaled_configuration_tendsto_zero I x (by positivity)).mono_left Nat.hyperfilter_le_atTop

variable (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x) (hε : 0 < ε)
include hF hx hσ wed_100 hε

theorem configuration_counting_bound {ϑ : ℝ} (h0 : 0 < ϑ) (theta_pos_1 : ϑ < 1 - norm_scale (configuration_weight_3 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (1 + ε) * (Real.log (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ + 1) + exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) + Real.log ϑ) ≤
        (local_variable_family (1 + ε) (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ)).is_analytic_over_of_involution_preserving F := by
  have hl : 0 < 1 + ε := by positivity
  have height_ratio_le := counting_ratio_tends_to_zero hσ b
  have hlim := (tendsto_gaussian_remainder (configuration_weight_3 I x) b).sub height_ratio_le
  rw [sub_zero] at hlim
  filter_upwards [hlim.eventually_const_lt theta_pos_1, height_ratio_le.eventually_le_const one_pos] with Ξ h1 h2
  have hT := gaussian_moment_limit_transfer hF hx wed_100 hl Ξ.cast_nonneg (-(Ξ * b))
  obtain ⟨N, hN, parabolic_lie_automorphism_exp_of_nilpotent_ad⟩ := tendsto_matrix_family_estimate F bounded_polynomial_field_transfer (exists_cm_field_structure I) hl (cover_radius_tendsto_zero hε.le Ξ)
    (scaled_expectation_tendsto_gaussian hF hx wed_100 hl Ξ.cast_nonneg) hT (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ)
  have hQ : Real.exp (-(Ξ * b)) * Real.exp (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) = Real.exp (exponential_counting_bound (configuration_weight_3 I x) b Ξ) := by
    rw [← Real.exp_add, exponential_counting_bound, neg_add_eq_sub]
  have hei_109 := polynomial_growth_inequality (ge_of_tendsto' hT fun _ => FiniteVariableFamily.ex_nonneg F _ _) (Real.exp_pos _) (Real.exp_pos _)
    (by rwa [hQ, ← div_le_one (Real.exp_pos _)]) parabolic_lie_automorphism_exp_of_nilpotent_ad
  rw [hQ] at hei_109
  have hlt := (mul_lt_mul_of_pos_left h1 (by positivity)).trans_le hei_109
  filter_upwards [hN.eventually_const_lt hlt] with j hj
  have eva_108 : (local_variable_family (1 + ε) (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ)).T ≠ 0 := fun h => by
    simp only [FiniteVariableFamily.ex, h, ite_true] at hj
    exact hj.not_ge (by positivity)
  rw [exp_ad_and_neg_eq F eva_108] at hj
  have exh_100 := (Real.log_le_iff_le_exp (by positivity)).2 hj.le
  rwa [Real.log_mul (by positivity) h0.ne', Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_exp, le_div_iff₀' hl] at exh_100

theorem local_transfer_linear_form_bound {ϑ m : ℝ} (h0 : 0 < ϑ) (theta_pos_1 : ϑ < 1 - norm_scale (configuration_weight_3 I x) b) (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), m ≤ (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F := by
  filter_upwards [configuration_counting_bound hF hx hσ wed_100 hε h0 theta_pos_1] with Ξ h_loc_23822
  set n := exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ
  have hP := tendsto_of_gaussian_moments hF hx wed_100 (s := 1 + ε) (by positivity) Ξ.cast_nonneg
  set K := Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2
  have hlim := (((((cover_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul 7).const_add (1 + ε)).mul_const
    (Real.log (n + 1))).const_sub ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).sub (hP.const_mul (n : ℝ))
  filter_upwards [h_loc_23822, exists_cm_field_structure I, hlim.eventually_const_lt (u := m) (by linarith)] with j h1 h2 h3
  have h4 := refined_transfer_negative_shift F n hε.le (c := local_valuation_transfer_2 I x ε Ξ j) (exists_nonzero_transfer x)
  rw [flat_local_transfer_eq_refinement]
  linarith

theorem scaled_linear_form_upper_bound : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
    (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (ε * Ξ))).is_analytic_over_of_involution_preserving F ≤ ε * Ξ * b + ε * Real.log Ξ + C := by
  have hl : 0 < 1 + ε := by positivity
  obtain ⟨ϑ, h0, theta_pos_1⟩ := exists_between (sub_pos.2 (norm_scale_lt_one hσ b))
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [configuration_counting_bound hF hx hσ wed_100 hε h0 theta_pos_1, eventually_gt_atTop 0] with Ξ h_loc_23822 hpos
  have hν := mul_le_mul_of_nonneg_left (counting_log_lower_bound (configuration_weight_3 I x) b hpos) hε.le
  rw [exponential_counting_bound] at hν
  set n := exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ
  have hP := tendsto_of_gaussian_moments hF hx wed_100 hl Ξ.cast_nonneg
  set K := Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2
  have hP₀ := tendsto_of_gaussian_moments hF hx wed_100 hl le_rfl
  have hlim := (((hP.const_mul (n + ε / (1 + ε))).add (hP₀.div_const (1 + ε))).sub_const
    ((1 + ε) * (Real.log (n + 1) + n * K + Real.log ϑ))).add
    ((((cover_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).const_add 1).mul_const
      (Real.log (n + 1)))
  have hK : (n + ε / (1 + ε)) * ((1 + ε) * K) = (1 + ε) * (n * K) + ε * K := by field_simp
  filter_upwards [h_loc_23822, exists_cm_field_structure I, hlim.eventually_lt_const
    (u := ε * Ξ * b + ε * Real.log Ξ + (1 - (1 + ε) * Real.log ϑ)) (by rw [hK]; simp; linarith)] with j h1 h2 h3
  have h4 := refined_transfer_weight_sum F n hε.le (c := local_valuation_transfer_2 I x ε Ξ j) (exists_nonzero_transfer x)
  have h_loc_12586 : ε / (1 + ε) * ((1 + ε) * Ξ) = ε * Ξ := by field_simp
  rw [weighted_scale_mul_1, weighted_scale_mul_1, h_loc_12586, zero_mul] at h4
  rw [mul_zero] at h3
  rw [flat_local_transfer_eq_refinement]
  linarith

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
