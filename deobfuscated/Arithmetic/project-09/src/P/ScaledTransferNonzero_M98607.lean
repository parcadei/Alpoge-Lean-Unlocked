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

private theorem refined_transfer_value_zero (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) (Ξ j : ℕ) : ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ).local_exponent_sum_sub_correction F = 0 := by
  rw [lower_bound_scale F hF hδ, flat_local_transfer_eq_refinement, lower_bound_shift, add_neg_cancel, mul_zero]

private theorem scaled_transfer_nonzero {Ξ j : ℕ} [Nonempty (CMFieldProperties_1 I j)] {u : Moc_101 (CMFieldProperties_1 I j)} (hu : ∃ ω, u.T ω ≠ 0) (s : ℝ) :
    (exi_114 s ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) u).T ≠ 0 := by
  have h := transfer_ne_zero (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) (δ := 1) (h := ε) (exists_nonzero_transfer x) hu s
  rw [flat_local_transfer_eq_refinement]
  exact h

private theorem configuration_transfer_scaled_bound (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) {Ξ j : ℕ} [Nonempty (CMFieldProperties_1 I j)] (s a : ℝ) :
    (exi_114 s ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)).is_analytic_over_of_involution_preserving F ≤
      (exi_114 s (Moc_101.finite_family_of_curried_bounds _) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)).is_analytic_over_of_involution_preserving F := by
  have h := trace_bound_degree_add F s (τ := (flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (u := (configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale a)
    (scaled_transfer_nonzero (exists_nonzero_transfer x) s) (exists_nonzero_transfer x) (scaled_transfer_nonzero exists_nonzero_transfer_value 0)
  rwa [refined_transfer_value_zero hF hδ, add_zero] at h

theorem scaled_weight_bound_eq_zero (hF : F.finsupp_integer_weight_compatibility) (hδ : 0 ≤ δ) (Ξ : ℕ) {j : ℕ} (hj : #I ≤ j) :
    ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ).local_exponent_sum_sub_correction F = 0 := refined_transfer_value_zero hF hδ Ξ j

theorem eventually_transfer_bound (hε : 0 ≤ ε) (Ξ : ℕ) : ∀ᶠ j in atTop, (flat_local_transfer_1 F I x b ε Ξ j).inv_product_pos_and_le_inv_mul_pow ≤ 2 + ε := by
  filter_upwards [(scaled_configuration_tendsto_zero I x (a := (1 + ε) * Ξ) (by positivity)).eventually_le_const one_pos,
    eventually_ge_atTop #I] with j h1 h2
  have := CMFieldProperties_1.nonempty_blowup_comparison h2
  have h3 := transfer_cover_bound (local_valuation_transfer_2 I x ε Ξ j) (exists_exponential_counting_parameters (configuration_weight_3 I x) b Ξ) zero_le_one hε
  rw [flat_local_transfer_eq_refinement]
  exact h3.trans (by linarith)

private theorem scaled_transfer_weight_bound (hF : F.finsupp_integer_weight_compatibility) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {Ξ j : ℕ} [Nonempty (CMFieldProperties_1 I j)] :
    (exi_114 1 (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F ≤
      (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F := by
  have conv := trace_bound_convex F (scaled_transfer_nonzero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_nonzero_transfer_value (A := CMFieldProperties_1 I j)) 0) 0 1 δ δ ⟨hδ.1.le, hδ.2⟩
  have sc := trace_bound_smul F hF 1 hδ.1.le (flat_local_transfer_1 F I x b ε Ξ j) (Moc_101.finite_family_of_curried_bounds _)
  have h0 : (exi_114 0 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (Moc_101.finite_family_of_curried_bounds _)).is_analytic_over_of_involution_preserving F = 0 := refined_transfer_value_zero hF hδ.1.le Ξ j
  simp only [constant_family_scale, mul_zero, zero_add] at conv sc
  rw [sc, h0, mul_zero, zero_add] at conv
  exact le_of_mul_le_mul_left conv hδ.1

theorem eventually_transfer_of_gaussian_moment_limit (hF : F.finsupp_integer_weight_compatibility) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {p : ℝ} (hp : p < (1 - norm_scale (configuration_weight_3 I x) b) ^ (1 + ε)) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ), p ≤ (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (Moc_101.finite_family_of_curried_bounds _)).ex F 1 := by
  rcases le_or_gt p 0 with hp0 | hp0
  · exact .of_forall fun _ => .of_forall fun _ => hp0.trans (FiniteVariableFamily.ex_nonneg F _ _)
  have hl : 0 < 1 + ε := by positivity
  have hΦ := sub_pos.2 (norm_scale_lt_one hσ b)
  have exh_100 : Real.log p / (1 + ε) < Real.log (1 - norm_scale (configuration_weight_3 I x) b) := by
    rw [div_lt_iff₀' hl, ← Real.log_rpow hΦ]
    exact Real.log_lt_log hp0 hp
  obtain ⟨t, mem_base_of_mem_dvr_localizations, height_pair_one⟩ := exists_between exh_100
  have hm : Real.log p < (1 + ε) * Real.log (Real.exp t) := by rwa [Real.log_exp, ← div_lt_iff₀' hl]
  filter_upwards [local_transfer_linear_form_bound hF hx.1.1 hσ wed_100 hε (Real.exp_pos t) ((Real.lt_log_iff_exp_lt hΦ).1 height_pair_one) hm] with Ξ h_loc_23822
  filter_upwards [h_loc_23822, exists_cm_field_structure I] with j h1 h2
  rw [exp_ad_and_neg_eq F (scaled_transfer_nonzero exists_nonzero_transfer_value 1), div_one, ← Real.log_le_iff_le_exp hp0]
  exact h1.trans (scaled_transfer_weight_bound hF hδ)

private theorem eventual_flat_transfer_estimate (hF : F.finsupp_integer_weight_compatibility) (hx : x.EventualResidueModel) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x) (hε : 0 < ε)
    (hδ : 0 < δ) {y m : ℝ} (hy0 : 0 ≤ y) (hm : y * b < m) : ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (exi_114 δ ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale y)).is_analytic_over_of_involution_preserving F ≤ m := by
  obtain ⟨C, hC⟩ := scaled_linear_form_upper_bound (b := b) hF hx hσ wed_100 hε
  have hinv := tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)
  have exh_100 := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have h_le_7000 := (((exh_100.add (hinv.const_mul (C / ε))).const_add b).const_mul y).eventually_lt_const
    (u := m) (by simpa using hm)
  have h_loc_15676 := (tendsto_natCast_atTop_atTop.const_mul_atTop (mul_pos hδ hε)).eventually_ge_atTop y
  filter_upwards [hC, h_le_7000, h_loc_15676, eventually_gt_atTop 0] with Ξ h1 h2 h3 h4
  have hpos : 0 < δ * ε * Ξ := by positivity
  set θ := y / (δ * ε * Ξ) with hθ
  have h_le_5931 : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one hpos).2 h3⟩
  have hlim := ((tendsto_of_gaussian_moments hF hx wed_100 hδ le_rfl).const_mul (1 - θ)).add_const
    (θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)))
  have com_102 : θ * (δ * (ε * Ξ * b + ε * Real.log Ξ + C)) = y * (b + (Real.log Ξ / Ξ + C / ε * (Ξ : ℝ)⁻¹)) := by
    rw [hθ]
    field_simp
    ring
  filter_upwards [h1, exists_cm_field_structure I, hlim.eventually_lt_const (u := m) (by simpa [com_102] using h2)]
    with j h5 abv_100 h7
  have conv := trace_bound_convex F (scaled_transfer_nonzero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_nonzero_transfer (I := I) (j := j) x) 0) δ δ (δ * 0) (δ * (ε * Ξ)) h_le_5931
  have hs : (1 - θ) * δ + θ * δ = δ := by ring
  have ha : (1 - θ) * (δ * 0) + θ * (δ * (ε * Ξ)) = y := by
    rw [hθ]
    field_simp
    ring
  have sc := trace_bound_smul F hF 1 hδ.le (flat_local_transfer_1 F I x b ε Ξ j) ((configuration_valuation_transfer I j x).eval_weighted_homogeneous_scale (ε * Ξ))
  rw [mul_one, weighted_scale_mul_1] at sc
  rw [hs, ha, sc] at conv
  have low := mul_le_mul_of_nonneg_left
    (configuration_transfer_scaled_bound (I := I) (x := x) (b := b) (ε := ε) (Ξ := Ξ) (j := j) hF hδ.le δ (δ * 0)) (sub_nonneg.2 h_le_5931.2)
  have high := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5 hδ.le) h_le_5931.1
  linarith

theorem eventually_lt_of_exp_lt (hF : F.finsupp_integer_weight_compatibility) (hx : configuration_constraint I x) (hσ : 0 < configuration_weight_3 I x) (wed_100 : GaussianMomentLimit F I x) (hε : 0 < ε)
    (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {y : ℝ} (hy0 : 0 ≤ y) {p : ℝ} (hp : Real.exp (y * b) < p) :
    ∀ᶠ Ξ in atTop, ∀ᶠ j in (bounded_polynomial_field_transfer : Filter ℕ),
      (exi_114 1 ((flat_local_transfer_1 F I x b ε Ξ j).eval_weighted_homogeneous_scale δ) (configuration_valuation_transfer I j (configuration_condition_transform x y))).ex F 1 ≤ p := by
  have hp0 := (Real.exp_pos _).trans hp
  obtain ⟨m, hm1, par_101⟩ := exists_between ((Real.lt_log_iff_exp_lt hp0).2 hp)
  set K := y ^ 2 * configuration_weight_3 I x ^ 2 / 2 / δ + 1 with hK
  have hcont : Tendsto (fun θ : ℝ => (1 - θ) * m + θ * K) (𝓝[>] 0) (𝓝 ((1 - 0) * m + 0 * K)) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨θ, h_loc_1755, hθ⟩ := ((hcont.eventually_lt_const (u := Real.log p) (by simpa using par_101)).and
    (Ioc_mem_nhdsGT one_pos)).exists
  set S := δ + (1 - δ) / θ with hS
  have h_le_3439 : δ ≤ S := le_add_of_nonneg_right (div_nonneg (sub_nonneg.2 hδ.2) hθ.1.le)
  have hS0 := hδ.1.trans_le h_le_3439
  have h_le_8549 := tendsto_of_gaussian_moments hF hx.1.1 wed_100 hS0 (div_nonneg hy0 hS0.le)
  rw [mul_div_cancel₀ _ hS0.ne'] at h_le_8549
  have hlt : S * ((y / S) ^ 2 * configuration_weight_3 I x ^ 2 / 2) < K := by
    have h1 : S * ((y / S) ^ 2 * configuration_weight_3 I x ^ 2 / 2) = y ^ 2 * configuration_weight_3 I x ^ 2 / 2 / S := by field_simp
    have h2 := div_le_div_of_nonneg_left (a := y ^ 2 * configuration_weight_3 I x ^ 2 / 2) (by positivity) hδ.1 h_le_3439
    linarith
  filter_upwards [eventual_flat_transfer_estimate hF hx.1.1 hσ wed_100 hε hδ.1 hy0 hm1] with Ξ h_loc_23822
  filter_upwards [h_loc_23822, exists_cm_field_structure I, h_le_8549.eventually_lt_const hlt] with j h1 h2 h3
  have conv := trace_bound_convex F (scaled_transfer_nonzero (F := F) (x := x) (b := b) (ε := ε) (δ := δ) (Ξ := Ξ)
    (exists_nonzero_transfer (I := I) (j := j) x) 0) δ S y y ⟨hθ.1.le, hθ.2⟩
  have hs : (1 - θ) * δ + θ * S = 1 := by
    rw [hS, mul_add, mul_div_cancel₀ _ hθ.1.ne']
    ring
  have ha : (1 - θ) * y + θ * y = y := by ring
  rw [hs, ha] at conv
  have mab_100 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hθ.2)
  have nonproportional_of_distinct_unit_residues := mul_le_mul_of_nonneg_left ((configuration_transfer_scaled_bound (b := b) (ε := ε) (Ξ := Ξ) hF hδ.1.le S y).trans h3.le) hθ.1.le
  refine (FiniteVariableFamily.labelled_configuration_relation.ex_le_exp_mul F (interpolate_congr (Moc_101.labelled_configuration_relation.exists_root_reflection_matrix _) (valuation_transfer_scale_equiv hx.1.1 hy0).1) one_pos).trans ?_
  rw [exp_ad_and_neg_eq F (scaled_transfer_nonzero (by exact exists_nonzero_transfer x) 1), div_one, ← Real.le_log_iff_exp_le hp0]
  linarith

end Ari_102.FiniteConfigurations
