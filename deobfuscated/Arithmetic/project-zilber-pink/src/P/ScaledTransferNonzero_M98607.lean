module

public import P.TransferNeZero_M40823
public import P.FlatConditionTranspose_M42797
import P.ExistsExponentialCountingParameters_M97905

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Ari_102.FiniteConfigurations
open FiniteMatrixBounds

variable {F : Flat} {I : Finset indexed_three_by_three_matrix} {x : configuration_space indexed_three_by_three_matrix} {b ε δ : ℝ}

private theorem refined_transfer_value_zero (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) (Ξ j : ℕ) :
    ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ).local_exponent_sum_sub_correction F = 0 := by
  rw [lower_bound_scale F hF hδ, flat_local_transfer_eq_refinement, lower_bound_shift]; ring

private theorem scaled_transfer_nonzero (F : Flat) (I : Finset indexed_three_by_three_matrix) (x : configuration_space indexed_three_by_three_matrix) (b ε δ : ℝ)
    (Ξ j : ℕ) [Nonempty (CMFieldProperties_1 I j)] {u : Moc_101 (CMFieldProperties_1 I j)} (hu : ∃ ω, u.T ω ≠ 0)
    (s : ℝ) :
    (exi_114 s ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) u).T ≠ 0 :=
  transfer_ne_zero ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (Ξ * (1 + ε))) _ (δ := 1) (h := ε) (exists_nonzero_transfer x) hu s

private theorem configuration_transfer_scaled_bound (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) (b ε : ℝ) (Ξ : ℕ) {j : ℕ}
    [Nonempty (CMFieldProperties_1 I j)] (s a : ℝ) :
    (exi_114 s ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)).is_analytic_over_of_involution_preserving F ≤
      (exi_114 s (Moc_101.finite_family_of_curried_bounds _) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)).is_analytic_over_of_involution_preserving F := by
  have hu : ∃ ω, ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a).T ω ≠ 0 := exists_nonzero_transfer x
  have h := trace_bound_degree_add F s (scaled_transfer_nonzero F I x b ε δ Ξ j hu s) hu
    (scaled_transfer_nonzero F I x b ε δ Ξ j exists_nonzero_transfer_value 0)
  rwa [refined_transfer_value_zero hF hδ, add_zero] at h

theorem scaled_weight_bound_eq_zero (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ).local_exponent_sum_sub_correction F = 0 := refined_transfer_value_zero hF hδ Ξ j

theorem eventually_transfer_bound (hε : 0 ≤ ε) (Ξ : ℕ) :
    ∀ᶠ j in atTop, (flat_local_transfer_1 F I x b ε Ξ j).inv_product_pos_and_le_inv_mul_pow ≤ 2 + ε := by
  filter_upwards [(scaled_configuration_tendsto_zero I x (a := Ξ * (1 + ε)) (by positivity)).eventually_lt_const
    one_pos, eventually_ge_atTop #I] with j hj hI
  have := CMFieldProperties_1.nonempty_blowup_comparison hI
  exact (transfer_cover_bound _ _ zero_le_one hε).trans (by linarith)

private theorem scaled_transfer_weight_bound (hF : F.finsupp_integer_weight_compatibility) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ}
    [Nonempty (CMFieldProperties_1 I j)] :
    (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F ≤
      (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F := by
  have hc := trace_bound_convex F (scaled_transfer_nonzero F I x b ε δ Ξ j exists_nonzero_transfer_value 0) 0 1 1 1
    ⟨hδ.1.le, hδ.2⟩
  have hs := trace_bound_smul F hF 1 hδ.1.le (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)
  have h0 := refined_transfer_value_zero (F := F) (I := I) (x := x) (b := b) (ε := ε) hF hδ.1.le Ξ j
  simp only [Moc_101.local_exponent_sum_sub_correction, constant_family_scale, mul_one, mul_zero, zero_add, sub_mul, one_mul,
    sub_add_cancel] at hc hs h0
  nlinarith [hδ.1]

theorem eventually_transfer_of_gaussian_moment_limit (hF : F.finsupp_integer_weight_compatibility) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ}
    (hp : p < (1 - norm_scale (configuration_weight_3 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      p ≤ (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (Moc_101.finite_family_of_curried_bounds _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun Ξ => .of_forall fun j => hp0.trans (FiniteVariableFamily.ex_nonneg _ _ _)
  have hq : 0 < 1 - norm_scale (configuration_weight_3 I x) b := sub_pos.2 (norm_scale_lt_one hσ b)
  have hl : Real.log p / (1 + ε) < Real.log (1 - norm_scale (configuration_weight_3 I x) b) := by
    rw [div_lt_iff₀ (by linarith), mul_comm, ← Real.log_rpow hq]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, mem_base_of_mem_dvr_localizations, height_pair_one⟩ := exists_between hl
  rw [div_lt_iff₀ (by linarith)] at mem_base_of_mem_dvr_localizations
  filter_upwards [local_transfer_linear_form_bound hF hx.1.1 hσ wed_100 hε (Real.exp_pos t)
    ((Real.lt_log_iff_exp_lt hq).1 height_pair_one) (m := Real.log p) (by rw [Real.log_exp]; linarith)]
    with Ξ h_loc_23822
  filter_upwards [h_loc_23822, exists_cm_field_structure I] with j hj eva_108
  rw [exp_ad_and_neg_eq F (scaled_transfer_nonzero F I x b ε δ Ξ j exists_nonzero_transfer_value 1), div_one, ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hj.trans (scaled_transfer_weight_bound hF hδ))

private theorem eventual_flat_transfer_estimate (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x)
    (hε : 0 < ε) (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (exi_114 δ ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y)).is_analytic_over_of_involution_preserving F ≤ m := by
  obtain ⟨C, hC⟩ := scaled_linear_form_upper_bound (b := b) hF hx hσ wed_100 hε
  set η := (m - y * b) / 2 with hη
  have hlt_103 : 0 < η := by linarith
  have hg :
      Tendsto (fun Ξ : ℕ => y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) atTop (𝓝 0) :=
    by
    have h1 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h1.add (tendsto_inv_atTop_nhds_zero_nat.const_mul (C / ε))).const_mul y
  have hei_109 := (tendsto_of_gaussian_moments (I := I) hF hx wed_100 hδ le_rfl).eventually
    (gt_mem_nhds (show δ * ((0 : ℝ) ^ 2 * configuration_weight_3 I x ^ 2 / 2) < η by simpa using hlt_103))
  filter_upwards [hC, hg.eventually_lt_const hlt_103, eventually_ge_atTop ⌈y / (δ * ε)⌉₊,
    eventually_gt_atTop 0] with Ξ h_loc_23822 h_arg_12426 h_arg_2733 h_loc_25082
  filter_upwards [h_loc_23822, hei_109, exists_cm_field_structure I] with j hj hl eva_108
  have hD : 0 < δ * (ε * Ξ) := by positivity
  set θ := y / (δ * (ε * Ξ))
  have h_le_5931 : θ ≤ 1 := by
    rw [div_le_one hD, ← mul_assoc]
    exact (div_le_iff₀' (by positivity)).1 (Nat.ceil_le.1 h_arg_2733)
  have h_ne_zero_1249 : 0 ≤ θ := by positivity
  have hc := trace_bound_convex F (scaled_transfer_nonzero F I x b ε δ Ξ j (exists_nonzero_transfer x) 0) δ δ 0
    (δ * (ε * Ξ)) ⟨h_ne_zero_1249, h_le_5931⟩
  rw [show (1 - θ) * δ + θ * δ = δ by ring, show (1 - θ) * 0 + θ * (δ * (ε * Ξ)) = y by
    rw [mul_zero, zero_add]; exact div_mul_cancel₀ y hD.ne'] at hc
  have hs := trace_bound_smul F hF 1 hδ.le (flat_local_transfer_1 F I x b ε Ξ j) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (ε * Ξ))
  rw [mul_one, weighted_scale_mul_1] at hs
  have h0 : _ ≤ η := (configuration_transfer_scaled_bound hF hδ.le b ε Ξ δ 0).trans (by simpa using hl.le)
  have hk : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) =
      y * b + y * (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹) := by
    simp only [θ]; field_simp; ring
  rw [hs] at hc
  have h2 := mul_nonneg h_ne_zero_1249 hlt_103.le
  calc _ ≤ _ := hc
    _ ≤ (1 - θ) * η + θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 h_le_5931))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj hδ.le) h_ne_zero_1249)
    _ ≤ m := by rw [hk]; linarith

theorem eventually_lt_of_exp_lt (hF : F.finsupp_integer_weight_compatibility) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x)
    (hε : 0 < ε) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ}
    (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (configuration_valuation_transfer I j (configuration_condition_transform x y))).ex F 1 ≤ p := by
  have hp0 : 0 < p := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, par_101⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * configuration_weight_3 I x ^ 2 / (2 * δ) + 1
  have h0 : (1 - (0 : ℝ)) * m + 0 * K < Real.log p := by simpa using par_101
  have hf : Continuous fun θ : ℝ => (1 - θ) * m + θ * K := by fun_prop
  obtain ⟨θ, h_loc_3681, hθ⟩ := (hf.tendsto 0 |>.eventually (gt_mem_nhds h0) |>.filter_mono
    nhdsWithin_le_nhds |>.and (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ
  have hS : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 : 0 < S := hδ.1.trans_le hS
  have hSK : S * ((y / S) ^ 2 * configuration_weight_3 I x ^ 2 / 2) < K := by
    rw [show S * ((y / S) ^ 2 * configuration_weight_3 I x ^ 2 / 2) = y ^ 2 * configuration_weight_3 I x ^ 2 / (2 * S) by
      field_simp]
    exact (div_le_div_of_nonneg_left (by positivity) (by linarith [hδ.1]) (by linarith)).trans_lt
      (lt_add_one _)
  filter_upwards [eventual_flat_transfer_estimate hF hx.1.1 hσ wed_100 hε hδ.1 hy0 hm1] with Ξ h_loc_23822
  filter_upwards [h_loc_23822, (tendsto_of_gaussian_moments hF hx.1.1 wed_100 hS0 (div_nonneg hy0 hS0.le)).eventually
    (gt_mem_nhds hSK), exists_cm_field_structure I] with j hj hK eva_108
  rw [show S * (y / S) = y by field_simp] at hK
  have hc := trace_bound_convex F (scaled_transfer_nonzero F I x b ε δ Ξ j (exists_nonzero_transfer x) 0) δ S y y
    ⟨hθ.1.le, hθ.2⟩
  have h_mem_1539 : θ * ((1 - δ) / θ) = 1 - δ := mul_div_cancel₀ _ hθ.1.ne'
  rw [show (1 - θ) * δ + θ * S = 1 by simp only [S]; linear_combination h_mem_1539,
    show (1 - θ) * y + θ * y = y by ring] at hc
  have hr : _ ≤ K := (configuration_transfer_scaled_bound hF hδ.1.le b ε Ξ S y).trans hK.le
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) (valuation_transfer_scale_equiv hx.1.1 hy0).1) one_pos).trans ?_
  rw [exp_ad_and_neg_eq F (scaled_transfer_nonzero F I x b ε δ Ξ j (u := (configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y) (exists_nonzero_transfer x) 1), div_one,
    ← Real.exp_log hp0]
  exact Real.exp_le_exp.2 (hc.trans ((add_le_add
    (mul_le_mul_of_nonneg_left hj (sub_nonneg.2 hθ.2))
    (mul_le_mul_of_nonneg_left hr hθ.1.le)).trans h_loc_3681.le))

end Ari_102.FiniteConfigurations
