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
  have h1 := weighted_coordinate_product_estimate F c n zero_le_one hh hc le_rfl
  have h2 := transfer_linear_forms_bound F c n zero_le_one hh hc
  rw [trace_bound_translate, local_variable_family]
  linarith

theorem refined_transfer_weight_sum (hh : 0 ≤ h) (hc : ∃ ω, c.T ω ≠ 0) :
    (exi_114 1 ((refine_local_transfer c n 1 h).up (-(refine_local_transfer c n 1 h).local_exponent_sum_sub_correction F)) (c.eval_weighted_homogeneous_scale (h / (1 + h)))).is_analytic_over_of_involution_preserving F ≤
      (n + h / (1 + h)) * (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) c).is_analytic_over_of_involution_preserving F +
      (exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F / (1 + h) - (local_variable_family (1 + h) c n).is_analytic_over_of_involution_preserving F +
      (1 + 7 * (1 + h / (1 + h)) * c.inv_product_pos_and_le_inv_mul_pow) * Real.log (n + 1) := by
  have hp : ∃ ω, (Moc_101.finite_family_of_curried_bounds A).T ω ≠ 0 :=
    ⟨Classical.arbitrary A, fun e => by
      have := congrFun e fun _ => Classical.arbitrary A
      simp [Moc_101.finite_family_of_curried_bounds] at this
      exact one_ne_zero this⟩
  have h1 := weighted_coordinate_product_estimate F c n zero_le_one hh hc le_rfl
  have h2 := trace_bound_degree_add F 1 (transfer_ne_zero c n (δ := 1) (h := h) hc hp 1) hp
    (transfer_ne_zero c n hc hp 0)
  have h3 := refined_trace_entropy_bound F c n one_pos hh hc le_rfl
  have e : 1 / (1 + h) = 1 - h / (1 + h) := by
    rw [eq_sub_iff_add_eq, ← add_div, div_self (by positivity)]
  have e2 := div_eq_mul_one_div ((exi_114 (1 + h) (Moc_101.finite_family_of_curried_bounds A) (c.eval_weighted_homogeneous_scale 0)).is_analytic_over_of_involution_preserving F) (1 + h)
  rw [e] at h3 e2
  rw [linear_form_value_zero F zero_le_one] at h2
  rw [trace_bound_translate, local_variable_family]
  linarith
end exp_bound_of_based_comparison

def exponential_counting_bound (σ b : ℝ) (Ξ : ℕ) : ℝ := Ξ ^ 2 * σ ^ 2 / 2 - Ξ * b

def exists_exponential_counting_parameters (σ b : ℝ) (Ξ : ℕ) : ℕ := ⌊Real.exp (exponential_counting_bound σ b Ξ) / Ξ⌋₊

theorem counting_scale_tends_to_infinity {σ : ℝ} (hσ : 0 < σ) (b : ℝ) : Tendsto (exponential_counting_bound σ b) atTop atTop := by
  have h := tendsto_natCast_atTop_atTop (R := ℝ)
  refine (h.atTop_mul_atTop₀ (tendsto_atTop_add_const_right _ (-b)
    (h.atTop_mul_const (by positivity : 0 < σ ^ 2 / 2)))).congr fun Ξ => ?_
  simp only [exponential_counting_bound]; ring

theorem counting_ratio_tends_to_zero {σ : ℝ} (hσ : 0 < σ) (b : ℝ) :
    Tendsto (fun Ξ => ((exists_exponential_counting_parameters σ b Ξ : ℝ) + 1) / Real.exp (exponential_counting_bound σ b Ξ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Ξ : ℕ => 1 / (Ξ : ℝ) + 1 / Real.exp (exponential_counting_bound σ b Ξ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_atTop_nhds_zero_nat.add
      (tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp (counting_scale_tends_to_infinity hσ b)))
  refine squeeze_zero (fun _ => by positivity) (fun Ξ => ?_) h0
  have hq := Real.exp_pos (exponential_counting_bound σ b Ξ)
  rw [add_div]
  refine add_le_add ((div_le_div_of_nonneg_right
    (Nat.floor_le (by positivity : 0 ≤ Real.exp (exponential_counting_bound σ b Ξ) / Ξ)) hq.le).trans_eq ?_) le_rfl
  rw [div_right_comm, div_self hq.ne']

theorem counting_log_lower_bound (σ b : ℝ) {Ξ : ℕ} (h_loc_23822 : 0 < Ξ) :
    exponential_counting_bound σ b Ξ - Real.log Ξ ≤ Real.log (exists_exponential_counting_parameters σ b Ξ + 1) := by
  have h_loc_5954 : (0 : ℝ) < Ξ := Nat.cast_pos.2 h_loc_23822
  rw [← Real.log_exp (exponential_counting_bound σ b Ξ), ← Real.log_div (Real.exp_pos _).ne' h_loc_5954.ne']
  exact Real.log_le_log (div_pos (Real.exp_pos _) h_loc_5954) (Nat.lt_floor_add_one _).le

variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {b ε : ℝ}

abbrev local_valuation_transfer_2 (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) (ε : ℝ) (Ξ j : ℕ) : Moc_101 (CMFieldProperties_1 I j) :=
  (configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale ((1 + ε) * Ξ)

theorem flat_local_transfer_eq_refinement (Ξ j : ℕ) :
    flat_local_transfer_1 F I x b ε Ξ j = (refine_local_transfer (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) 1 ε).up
      (-(refine_local_transfer (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) 1 ε).local_exponent_sum_sub_correction F) := by
  rw [flat_local_transfer_1, local_valuation_transfer_2, mul_comm (1 + ε)]; rfl

theorem cover_radius_tendsto_zero (hε : 0 ≤ ε) (Ξ : ℕ) :
    Tendsto (fun j => (local_valuation_transfer_2 I x ε Ξ j).inv_product_pos_and_le_inv_mul_pow) bounded_polynomial_field_transfer (𝓝 0) :=
  (scaled_configuration_tendsto_zero I x (mul_nonneg (by linarith) (Nat.cast_nonneg Ξ))).mono_left
    Nat.hyperfilter_le_atTop

variable (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x) (hε : 0 < ε)
include hF hx hσ wed_100 hε

theorem configuration_counting_bound {ϑ : ℝ} (h0 : 0 < ϑ) (theta_pos_1 : ϑ < 1 - norm_scale (configuration_weight_3 I x) b) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (1 + ε) * (Real.log (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ + 1) +
        exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) + Real.log ϑ) ≤
        (local_variable_family (1 + ε) (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ)).is_analytic_over_of_involution_preserving F := by
  have hl : 0 < 1 + ε := by linarith
  have hd := counting_ratio_tends_to_zero hσ b
  filter_upwards [((tendsto_gaussian_remainder _ b).sub hd).eventually_const_lt (by rwa [sub_zero]),
    hd.eventually_le_const one_pos] with Ξ h1 h2
  simp only [exponential_counting_bound] at h1 h2
  set ν := exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ
  set P := Real.exp (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2)
  have hQ : Real.exp (-(Ξ * b)) * P = Real.exp (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2 - Ξ * b) := by
    rw [← Real.exp_add]; ring_nf
  have h_ne_zero_368 := Real.exp_pos (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2 - Ξ * b)
  have h_loc_5653 : (0 : ℝ) ≤ (ν + 1) / Real.exp (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2 - Ξ * b) := by positivity
  obtain ⟨N, hN, hex⟩ := tendsto_matrix_family_estimate F bounded_polynomial_field_transfer (exists_cm_field_structure I) hl (cover_radius_tendsto_zero hε.le Ξ)
    (scaled_expectation_tendsto_gaussian hF hx wed_100 hl (Nat.cast_nonneg Ξ))
    (gaussian_moment_limit_transfer hF hx wed_100 hl (Nat.cast_nonneg Ξ) (-(Ξ * b))) ν
  have hle := polynomial_growth_inequality (by linarith) (Real.exp_pos _) (Real.exp_pos _)
    (by rw [hQ]; rwa [div_le_one h_ne_zero_368] at h2) hex
  rw [hQ] at hle
  have hpos : 0 < ((ν : ℝ) + 1) * P ^ ν := by positivity
  filter_upwards [hN.eventually_const_lt ((mul_lt_mul_of_pos_left h1 hpos).trans_le hle)] with j hj
  have h_le_6615 := (mul_pos hpos h0).trans hj
  have hT : (local_variable_family (1 + ε) (local_valuation_transfer_2 I x ε Ξ j) ν).T ≠ 0 := by
    intro e
    simp [FiniteVariableFamily.ex, e] at h_le_6615
  rw [exp_ad_and_neg_eq F hT] at hj
  have := (Real.log_lt_iff_lt_exp (mul_pos hpos h0)).2 hj
  rw [Real.log_mul hpos.ne' h0.ne', Real.log_mul (Nat.cast_add_one_ne_zero ν)
    (pow_ne_zero _ (Real.exp_pos _).ne'), Real.log_pow, Real.log_exp] at this
  exact ((lt_div_iff₀' hl).1 this).le

theorem local_transfer_linear_form_bound {ϑ m : ℝ} (h0 : 0 < ϑ) (theta_pos_1 : ϑ < 1 - norm_scale (configuration_weight_3 I x) b)
    (hm : m < (1 + ε) * Real.log ϑ) :
    ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      m ≤ (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F := by
  filter_upwards [configuration_counting_bound hF hx hσ wed_100 hε h0 theta_pos_1] with Ξ h_loc_23822
  set ν := exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ
  have hr := tendsto_of_gaussian_moments hF hx wed_100 (by linarith : 0 < 1 + ε) (Nat.cast_nonneg Ξ)
  have hg := ((tendsto_const_nhds (x := (1 + ε) * Real.log ϑ)).sub
    (((cover_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul 7).mul_const (Real.log (ν + 1)))).add
    (((tendsto_const_nhds (x := (1 + ε) * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2))).sub hr).const_mul (ν : ℝ))
  simp only [mul_zero, zero_mul, sub_zero, sub_self, add_zero] at hg
  filter_upwards [hg.eventually_const_lt hm, h_loc_23822, exists_cm_field_structure I] with j h1 h2 h3
  have := refined_transfer_negative_shift F ν (c := local_valuation_transfer_2 I x ε Ξ j) hε.le (exists_nonzero_transfer x)
  rw [← flat_local_transfer_eq_refinement Ξ j] at this
  linarith

theorem scaled_linear_form_upper_bound : ∃ C : ℝ, ∀ᶠ Ξ : ℕ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
    (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (ε * Ξ))).is_analytic_over_of_involution_preserving F ≤
      ε * Ξ * b + ε * Real.log Ξ + C := by
  have ht := norm_scale_lt_one hσ b
  obtain ⟨ϑ, h0, theta_pos_1⟩ : ∃ ϑ, 0 < ϑ ∧ ϑ < 1 - norm_scale (configuration_weight_3 I x) b :=
    ⟨(1 - norm_scale (configuration_weight_3 I x) b) / 2, by linarith, by linarith⟩
  refine ⟨1 - (1 + ε) * Real.log ϑ, ?_⟩
  filter_upwards [configuration_counting_bound hF hx hσ wed_100 hε h0 theta_pos_1, eventually_gt_atTop 0] with Ξ h_loc_23822 h_loc_25082
  have exh_100 := counting_log_lower_bound (configuration_weight_3 I x) b h_loc_25082
  rw [exponential_counting_bound] at exh_100
  have hε' := mul_le_mul_of_nonneg_left exh_100 hε.le
  set ν := exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ
  have hl : 0 < 1 + ε := by linarith
  have h := (((tendsto_of_gaussian_moments hF hx wed_100 hl (Nat.cast_nonneg Ξ)).const_mul (ν + ε / (1 + ε))).add
    ((tendsto_of_gaussian_moments hF hx wed_100 hl le_rfl).div_const (1 + ε))).add
    (((cover_radius_tendsto_zero (I := I) (x := x) hε.le Ξ).const_mul (7 * (1 + ε / (1 + ε)))).mul_const
      (Real.log (ν + 1)))
  simp at h
  have hK : ε / (1 + ε) * (1 + ε) * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) =
      ε * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) := by
    rw [div_mul_cancel₀ ε hl.ne']
  filter_upwards [h.eventually_lt_const (u := ε * Ξ * b + ε * Real.log Ξ +
    (1 - (1 + ε) * Real.log ϑ) + (1 + ε) * (Real.log (ν + 1) + ν * (Ξ ^ 2 * configuration_weight_3 I x ^ 2 / 2) +
    Real.log ϑ) - Real.log (ν + 1)) (by linarith), h_loc_23822, exists_cm_field_structure I] with j h1 h2 h3
  have hk := refined_transfer_weight_sum F ν (c := local_valuation_transfer_2 I x ε Ξ j) hε.le (exists_nonzero_transfer x)
  have e : (local_valuation_transfer_2 I x ε Ξ j).eval_weighted_homogeneous_scale (ε / (1 + ε)) = (configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (ε * Ξ) := by
    rw [weighted_scale_mul_1]; congr 1; field_simp
  rw [← flat_local_transfer_eq_refinement Ξ j, e, weighted_scale_mul_1, zero_mul] at hk
  linarith

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
