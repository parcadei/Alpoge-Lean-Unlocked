module

public import P.IntegralZeroSetBounds_M47483
import P.MeasureStructureOfDensity_M78503

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone

namespace RankPreservingEvaluation
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {hM : M.paired_integrals_eq_diagonal = 1} (L : RankPreservingEvaluation M hM)
variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {ϑ π R : ℝ}

private theorem eval_bind_step (s : K) (ξ : Mri_100 L.S) (a : ℝ) : (L.eval_bind_1 s ξ).step a = L.ev s (ξ.step a) := rfl

theorem eval_bind_constant (s : K) (x : M.F) : L.eval_bind_1 s (L.eq_constant_of_derivations_eq_zero x) = x :=
  Mri_100.ext (funext fun a => L.map_apply_1 s (x.step a))

theorem filtration_mass_trivial_eq_zero (x : M.F) : L.filtration_mass (L.eq_constant_of_derivations_eq_zero x) = 0 :=
  (lintegral_congr fun a => L.coefficient_bound_eq_zero (x.step a)).trans lintegral_zero

private theorem eval_bind_zero (s : K) : L.eval_bind_1 s 0 = 0 := by
  ext a
  rw [eval_bind_step, Mri_100.zero_step, Mri_100.zero_step, apply_ite (L.ev s), L.eval_spec_map_1, L.eval_bot]

private theorem zero_filtration_mass : L.filtration_mass 0 = 0 := by
  refine (lintegral_congr fun a => ?_).trans lintegral_zero
  rw [Mri_100.zero_step, apply_ite L.dg, L.measure_structure_of_density.top, L.measure_structure_of_density.bot, ite_self]

theorem eval_bind_smul (s : K) (c : ℝ≥0) (ξ : Mri_100 L.S) : L.eval_bind_1 s (c • ξ) = c • L.eval_bind_1 s ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_smul', eval_bind_zero]
  · ext a
    rw [eval_bind_step, Mri_100.smul_step_bounds hc, Mri_100.smul_step_bounds hc, eval_bind_step]

theorem eval_bind_scalar_action (s : K) (c : ℝ) (ξ : Mri_100 L.S) : L.eval_bind_1 s (ξ.represents_ultralimit_scalar_action c) = (L.eval_bind_1 s ξ).represents_ultralimit_scalar_action c := rfl

theorem integral_test_eval_bind (s : K) (ξ : Mri_100 L.S) : isi_100 (L.eval_bind_1 s ξ) = isi_100 ξ := (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2

private theorem bilinear_form_le_eval_bind (s : K) (ξ ζ : Mri_100 L.S) : matrix_family_bilinear_form ξ ζ ≤ matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) :=
  (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ζ).1

theorem eval_bind_dist_le (s : K) (ξ ζ : Mri_100 L.S) : dist (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) ≤ dist ξ ζ := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_sq_eq_symm_integral, dist_sq_eq_symm_integral, integral_test_eval_bind, integral_test_eval_bind]
  linarith [L.bilinear_form_le_eval_bind s ξ ζ]

theorem filtration_level_eval_bind_iff (s : K) {ξ : Mri_100 L.S} : filtration_level_condition (L.eval_bind_1 s ξ) R ↔ filtration_level_condition ξ R := by
  refine ⟨fun h => ⟨CompleteValuedLattice.eq_top_of_maximal_value ?_, fun a ha => CompleteValuedLattice.eq_bot_of_val_nonpos ?_⟩, fun h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [paired_integrals_eq_diagonal, ← L.eval_aeval_eq s, ← L.eval_aeval_eq s, ← eval_bind_step, h.1, L.eval_spec_map_1]
  · rw [← L.eval_aeval_eq s, ← eval_bind_step, h.2 a ha, CompleteValuedLattice.val_bot]
  · rw [eval_bind_step, h.1, L.eval_spec_map_1]
  · rw [eval_bind_step, h.2 a ha, L.eval_bot]

theorem filtration_mass_smul (c : ℝ≥0) (ξ : Mri_100 L.S) : L.filtration_mass (c • ξ) = c * L.filtration_mass ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul', zero_filtration_mass, ENNReal.coe_zero, zero_mul]
  · have hc' : (c : ℝ)⁻¹ ≠ 0 := inv_ne_zero (NNReal.coe_ne_zero.2 hc)
    have h := lintegral_map (μ := volume) (L.measure_structure_of_density.measurable_step_comp ξ) (measurable_mul_const (c : ℝ)⁻¹)
    rw [Real.map_volume_mul_right hc', lintegral_smul_measure, inv_inv, NNReal.abs_eq, ENNReal.ofReal_coe_nnreal,
      smul_eq_mul] at h
    simp only [filtration_mass, Mri_100.smul_step_bounds hc, div_eq_mul_inv, h]

theorem mass_scalar_action (c : ℝ) (ξ : Mri_100 L.S) : L.filtration_mass (ξ.represents_ultralimit_scalar_action c) = L.filtration_mass ξ :=
  lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c

theorem filtration_mass_add_le {ξ ζ : Mri_100 L.S} (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R) : L.filtration_mass (ξ ⊞₂ ζ) ≤ L.filtration_mass ξ + L.filtration_mass ζ :=
  L.measure_structure_of_density.lintegral_step_subadditive L.iterate_growth_le hξ hζ

private theorem residual_pairing_bound {ξ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (h₁ : L.filtration_mass ξ ≠ ∞) {y : L.S}
    (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s y)) (L.eval_bind_1 s ξ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top y) ξ) ≤
      (L.filtration_mass ξ).toReal + 2 * R * (L.dg y).toReal := by
  have int : ∀ s, IntervalIntegrable (fun a => L.local_log_height s (ξ.step a) y) volume (-R) R := fun s =>
    (interval_integrable_step_inf_value (L.eval_bind_1 s ξ) (L.ev s y) _ _).sub (interval_integrable_step_inf_value ξ y _ _)
  have linear_functional_bound_of_thresholds : ∀ s, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s y)) (L.eval_bind_1 s ξ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top y) ξ = ∫ a in -R..R, L.local_log_height s (ξ.step a) y := by
    intro s
    rw [matrix_family_pairing_comm, matrix_family_pairing_comm _ ξ, ((L.filtration_level_eval_bind_iff s).2 hξ).bilinear_form_add_eq_sum hR, hξ.bilinear_form_add_eq_sum hR, L.eval_aeval_eq, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (interval_integrable_step_inf_value _ _ _ _)
        (interval_integrable_step_inf_value _ _ _ _)]
    rfl
  have hD := (integrable_step_degree h₁).intervalIntegrable (a := -R) (b := R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) (hD.add (intervalIntegrable_const (c := (L.dg y).toReal)))
    (ae_restrict_of_ae ((degree_finite_ae_of_finite_mass h₁).mono fun a ha => by
      have := degree_submodularity_gap_bound ha hy T
      rw [Finset.sum_apply]
      linarith [(L.dg (ξ.step a ⊔ y)).toReal_nonneg, (L.dg (ξ.step a ⊓ y)).toReal_nonneg]))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add hD intervalIntegrable_const,
    integral_degree_eq_filtration_mass hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [linear_functional_bound_of_thresholds]
  linarith

theorem eval_bind_pairing_error {ξ ζ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R) (h₁ : L.filtration_mass ξ ≠ ∞)
    (h₂ : L.filtration_mass ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ) ≤ 2 * R * ((L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal) := by
  have int : ∀ s, IntervalIntegrable (fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s (ξ.step a))) (L.eval_bind_1 s ζ) -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) ζ) volume (-R) R := fun s =>
    (Mri_100.interval_integrable_step_pairing (L.eval_bind_1 s ξ) _ _ _).sub (Mri_100.interval_integrable_step_pairing ξ _ _ _)
  have linear_functional_bound_of_thresholds : ∀ s, matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ =
      ∫ a in -R..R, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s (ξ.step a))) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) ζ) := by
    intro s
    have hs := (L.filtration_level_eval_bind_iff s).2 hξ
    rw [Mri_100.pairing_eq_integral_add_boundary hR hs.1 hs.2, Mri_100.pairing_eq_integral_add_boundary hR hξ.1 hξ.2, eval_bind_1, eval_bind_1, Mri_100.map_filtration_value, add_sub_add_left_eq_sub,
      ← intervalIntegral.integral_sub (Mri_100.interval_integrable_step_pairing _ _ _ _)
        (Mri_100.interval_integrable_step_pairing _ _ _ _)]
    rfl
  have hD := ((integrable_step_degree h₁).intervalIntegrable (a := -R) (b := R)).const_mul (2 * R)
  have mono := intervalIntegral.integral_mono_ae_restrict (by linarith : -R ≤ R)
    (IntervalIntegrable.sum T fun s _ => int s) ((intervalIntegrable_const (c := (L.filtration_mass ζ).toReal)).add hD)
    (ae_restrict_of_ae ((degree_finite_ae_of_finite_mass h₁).mono fun a ha => by
      rw [Finset.sum_apply]
      exact L.residual_pairing_bound hR hζ h₂ ha T))
  simp only [Finset.sum_apply] at mono
  rw [intervalIntegral.integral_finsetSum fun s _ => int s, intervalIntegral.integral_add intervalIntegrable_const hD,
    intervalIntegral.integral_const_mul, integral_degree_eq_filtration_mass hξ h₁, intervalIntegral.integral_const, smul_eq_mul] at mono
  simp only [linear_functional_bound_of_thresholds]
  linarith

theorem mean_pairing_error_bound {ξ ζ : Mri_100 L.S} (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R)
    (h₁ : L.filtration_mass ξ ≠ ∞) (h₂ : L.filtration_mass ζ ≠ ∞) :
    (𝔼 i, (matrix_family_bilinear_form (L.eval_bind_1 (ν i) ξ) (L.eval_bind_1 (ν i) ζ) - matrix_family_bilinear_form ξ ζ)) ≤
      π * (2 * R * ((L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal)) :=
  hν.mean_le_frequency_mul_sum_bound (f := fun s => matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ) (fun s => sub_nonneg.2 (L.bilinear_form_le_eval_bind s ξ ζ))
    (L.eval_bind_pairing_error hR hξ hζ h₁ h₂)

theorem pairing_error_sum (s : K) (ξ ζ : Mri_100 L.S) : dist (L.eval_bind_1 s (ξ ⊞₂ ζ)) (L.eval_bind_1 s ξ ⊞₂ L.eval_bind_1 s ζ) ^ 2 ≤
    2 * (matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ) := by
  have mat_110 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := Had_100.dist_sq_geodesic_le ξ ζ ξ mat_110
  have h₂ := Had_100.dist_sq_geodesic_le ξ ζ ζ mat_110
  have cn := Had_100.dist_sq_geodesic_le (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) (L.eval_bind_1 s (Had_100.mid ξ ζ)) mat_110
  have l₁ := pow_le_pow_left₀ dist_nonneg (L.eval_bind_dist_le s (Had_100.mid ξ ζ) ξ) 2
  have l₂ := pow_le_pow_left₀ dist_nonneg (L.eval_bind_dist_le s (Had_100.mid ξ ζ) ζ) 2
  have e₁ := dist_sq_eq_symm_integral ξ ζ
  have e₂ := dist_sq_eq_symm_integral (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ)
  rw [integral_test_eval_bind, integral_test_eval_bind] at e₂
  rw [dist_self, dist_comm ξ (Had_100.exists_iterate_stable_prime_subset _ _ _), ← Had_100.mid] at h₁
  rw [dist_self, dist_comm ζ (Had_100.exists_iterate_stable_prime_subset _ _ _), dist_comm ζ ξ, ← Had_100.mid] at h₂
  rw [← Had_100.mid] at cn
  rw [box, box, eval_bind_smul, dist_smul_smul_1, mul_pow, NNReal.coe_ofNat]
  linarith

private theorem kernel_quadratic_upper_bound (z : ι → M.F) (ξ : Mri_100 L.S) :
    L.period_endomorphism_algebra ν ϑ z ξ = (𝔼 i, isi_100 (z i) ^ 2) / 2 - L.weighted_filtration_value ν ϑ z ξ + isi_100 ξ ^ 2 / 2 := by
  simp only [period_endomorphism_algebra, weighted_filtration_value, dist_sq_eq_symm_integral, integral_test_eval_bind, Finset.expect_sub_distrib, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect]
  ring

private theorem filtration_pairing_le_weighted_value_sub_sq {z : ι → M.F} {ξ : Mri_100 L.S} : L.weighted_filtration_condition ν ϑ z ξ ↔ L.filtration_mass ξ ≠ ∞ ∧
    ∀ ζ, L.filtration_mass ζ ≠ ∞ → L.weighted_filtration_value ν ϑ z ζ - matrix_family_bilinear_form ζ ξ ≤ L.weighted_filtration_value ν ϑ z ξ - isi_100 ξ ^ 2 := by
  refine and_congr_right fun _ => forall₂_congr fun ζ _ => ?_
  rw [kernel_quadratic_upper_bound, kernel_quadratic_upper_bound, dist_sq_eq_symm_integral]
  constructor <;> intro h <;> linarith

private theorem pairing_top_eq {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) x = x.mul_volume_ball_le_lintegral_of_circle_average := by
  have e : (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤ : Mri_100 L) = Mri_100.const 1 := by
    ext a
    rw [Mri_100.single_step_apply, Mri_100.const_step]
    split_ifs with h₀ h₁
    exacts [rfl, absurd (h₀.trans zero_le_one) h₁, rfl, rfl]
  rw [e, Mri_100.bilinear_form_const_left, one_mul]

private theorem integrable_step_pairing (s : K) (ξ : Mri_100 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s (ξ.step c))) y) volume a b :=
  Mri_100.interval_integrable_step_pairing (L.eval_bind_1 s ξ) y a b

omit [Nonempty ι] in
private theorem interval_integrable_scaled_pair_sum (z : ι → M.F) (ξ : Mri_100 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.scaled_pair_sum ν z (ξ.step c)) volume a b := by
  simp only [scaled_pair_sum, Fintype.expect_eq_sum_div_card, matrix_family_pairing_comm (z _)]
  refine IntervalIntegrable.div_const ?_ _
  rw [← Finset.sum_fn]
  exact IntervalIntegrable.sum _ fun i _ => L.integrable_step_pairing (ν i) ξ (z i) a b

omit [Nonempty ι] in
private theorem scaled_pair_sum_integral_formula (z : ι → M.F) {ξ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (h : L.filtration_mass ξ ≠ ∞) :
    L.weighted_filtration_value ν ϑ z ξ = -R * L.scaled_pair_sum ν z ⊤ + ∫ a in -R..R, (L.scaled_pair_sum ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have linear_functional_bound_of_thresholds : ∀ i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ) =
      -R * matrix_family_bilinear_form (z i) (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) + ∫ a in -R..R, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev (ν i) (ξ.step a))) (z i) := fun i => by
    have hs := (L.filtration_level_eval_bind_iff (ν i)).2 hξ
    rw [matrix_family_pairing_comm, Mri_100.pairing_eq_integral_add_boundary hR hs.1 hs.2, matrix_family_pairing_comm (z i), pairing_top_eq]
    rfl
  rw [intervalIntegral.integral_sub (L.interval_integrable_scaled_pair_sum z ξ _ _)
    ((integrable_step_degree h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_degree_eq_filtration_mass hξ h, weighted_filtration_value, ← add_sub_assoc]
  simp only [linear_functional_bound_of_thresholds, scaled_pair_sum, L.eval_spec_map_1, Finset.expect_add_distrib, ← Finset.mul_expect, matrix_family_pairing_comm (z _) (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev _ _))]
  simp only [Fintype.expect_eq_sum_div_card, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_finsetSum fun i _ => L.integrable_step_pairing (ν i) ξ (z i) _ _]

omit [Nonempty ι] in
private theorem weighted_filtration_value_le (theta_pos_1 : 0 ≤ ϑ) {z : ι → M.F} {h : Mri_100 L.S}
    (H : ∀ (ζ : Mri_100 L.S) (A : ℝ≥0), filtration_level_condition ζ A → L.filtration_mass ζ ≠ ∞ → L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form h ζ) {ζ : Mri_100 L.S}
    (hζ : L.filtration_mass ζ ≠ ∞) : L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form h ζ := by
  have ev : ∀ s, Continuous (L.eval_bind_1 s) := fun s =>
    (LipschitzWith.mk_one (L.eval_bind_dist_le s)).continuous
  have cont : Continuous fun ξ => (𝔼 i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ)) - ϑ * (L.filtration_mass ζ).toReal := by
    simp only [Fintype.expect_eq_sum_div_card]
    exact ((continuous_finsetSum _ fun i _ => (continuous_cone_pairing _).comp (ev _)).div_const _).sub continuous_const
  refine le_of_tendsto_of_tendsto' ((cont.tendsto ζ).comp (tendsto_filtration_approx ζ))
    (((continuous_cone_pairing h).tendsto ζ).comp (tendsto_filtration_approx ζ)) fun n => ?_
  refine le_trans ?_ (H _ n (filtration_level_condition.prime_weight_bound_of_uniform_estimate n ζ) (ne_top_of_le_ne_top hζ (filtration_mass_restriction_le n ζ)))
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (filtration_mass_restriction_le n ζ)) theta_pos_1) _

theorem exists_integral_derivation_witness (hν : IntegralZeroSetBounds ν π) (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, filtration_level_condition (z i) R) : ∃ ξ, L.weighted_filtration_condition ν ϑ z ξ ∧ filtration_level_condition ξ R := by
  obtain ⟨h, hh, hle, heq⟩ := L.exists_supporting_pairing hν theta_pos_1 hR hπ hz
  have top : L.scaled_pair_sum ν z ⊤ = h.mul_volume_ball_le_lintegral_of_circle_average := by
    have e := (heq (-R)).2
    rwa [hh.1, L.measure_structure_of_density.top, ENNReal.toReal_zero, mul_zero, sub_zero, pairing_top_eq] at e
  have fin : L.filtration_mass h ≠ ∞ := by
    refine filtration_mass_ne_top hh (fun a => (heq a).1) ?_
    have int := ((L.interval_integrable_scaled_pair_sum (ν := ν) z h (-R) R).sub
      (Mri_100.interval_integrable_step_pairing h h (-R) R)).div_const ϑ
    simpa only [← (heq _).2, sub_sub_cancel, mul_div_cancel_left₀ _ theta_pos_1.ne'] using int
  have self : L.weighted_filtration_value ν ϑ z h = isi_100 h ^ 2 := by
    simp only [L.scaled_pair_sum_integral_formula z hR hh fin, ← pairing_self_eq_norm_sq, Mri_100.pairing_eq_integral_add_boundary hR hh.1 hh.2, top, (heq _).2]
  refine ⟨h, L.filtration_pairing_le_weighted_value_sub_sq.2 ⟨fin, fun ζ hζ => ?_⟩, hh⟩
  rw [self, sub_self, sub_nonpos, matrix_family_pairing_comm]
  refine L.weighted_filtration_value_le theta_pos_1.le (fun ζ A hA hζ => ?_) hζ
  rw [L.scaled_pair_sum_integral_formula z A.coe_nonneg hA hζ, matrix_family_pairing_comm, Mri_100.pairing_eq_integral_add_boundary A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae_restrict (by linarith [A.coe_nonneg])
    ((L.interval_integrable_scaled_pair_sum z ζ _ _).sub ((integrable_step_degree hζ).intervalIntegrable.const_mul ϑ))
    (Mri_100.interval_integrable_step_pairing ζ h _ _) ?_)
  exact ae_restrict_of_ae ((degree_finite_ae_of_finite_mass hζ).mono fun a ha => hle _ ha)

variable {L} {z z' : ι → M.F} {ξ coordinate_values : Mri_100 L.S}

theorem weighted_filtration_condition.filtration_value_eq_square (h : L.weighted_filtration_condition ν ϑ z ξ) : L.weighted_filtration_value ν ϑ z ξ = isi_100 ξ ^ 2 := by
  obtain ⟨fin, h⟩ := L.filtration_pairing_le_weighted_value_sub_sq.1 h
  have h₀ := h 0 (by rw [zero_filtration_mass]; exact ENNReal.zero_ne_top)
  have h₂ := h ((2 : ℝ≥0) • ξ) (by rw [filtration_mass_smul]; exact ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
  have e₀ : L.weighted_filtration_value ν ϑ z 0 = 0 := by simp [weighted_filtration_value, eval_bind_zero, zero_filtration_mass, bilinear_form_zero_right]
  have e₂ : L.weighted_filtration_value ν ϑ z ((2 : ℝ≥0) • ξ) = 2 * L.weighted_filtration_value ν ϑ z ξ := by
    simp only [weighted_filtration_value, eval_bind_smul, filtration_mass_smul, matrix_family_bilinear_form_smul_right, ← Finset.mul_expect, ENNReal.toReal_mul, ENNReal.coe_toReal,
      NNReal.coe_ofNat]
    ring
  rw [e₀, bilinear_form_zero_left] at h₀
  rw [e₂, bilinear_form_smul_left, pairing_self_eq_norm_sq, NNReal.coe_ofNat] at h₂
  linarith

theorem weighted_filtration_condition.weighted_height_le_finrank_mul (h : L.weighted_filtration_condition ν ϑ z ξ) {ζ : Mri_100 L.S} (hζ : L.filtration_mass ζ ≠ ∞) : L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form ζ ξ := by
  linarith [(L.filtration_pairing_le_weighted_value_sub_sq.1 h).2 ζ hζ, h.filtration_value_eq_square]

theorem weighted_filtration_condition.period_algebra_le_integral_closure (h : L.weighted_filtration_condition ν ϑ z ξ) : L.period_endomorphism_algebra ν ϑ z ξ ≤ (𝔼 i, isi_100 (z i) ^ 2) / 2 := by
  rw [kernel_quadratic_upper_bound, h.filtration_value_eq_square]
  linarith [sq_nonneg (isi_100 ξ)]

theorem weighted_filtration_condition.exists_eval_growth_lipschitz (h : L.weighted_filtration_condition ν ϑ z ξ) (h' : L.weighted_filtration_condition ν ϑ z' coordinate_values) : dist ξ coordinate_values ≤ 𝔼 i, dist (z i) (z' i) := by
  have exists_hermitian_quadratic_potential : (𝔼 i, (matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ) - matrix_family_bilinear_form (z' i) (L.eval_bind_1 (ν i) ξ) - matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) coordinate_values) +
      matrix_family_bilinear_form (z' i) (L.eval_bind_1 (ν i) coordinate_values))) ≤ 𝔼 i, dist (z i) (z' i) * dist ξ coordinate_values :=
    Finset.expect_le_expect fun i _ =>
      (pairing_mixed_sub_le _ _ _ _).trans (mul_le_mul_of_nonneg_left (L.eval_bind_dist_le _ _ _) dist_nonneg)
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, ← Finset.expect_mul] at exists_hermitian_quadratic_potential
  have h₁ := h.weighted_height_le_finrank_mul h'.1
  have h₂ := h'.weighted_height_le_finrank_mul h.1
  have h₃ := h.filtration_value_eq_square
  have h₄ := h'.filtration_value_eq_square
  have sq : dist ξ coordinate_values * dist ξ coordinate_values ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ coordinate_values := by
    rw [← sq, dist_sq_eq_symm_integral]
    rw [matrix_family_pairing_comm] at h₁
    simp only [weighted_filtration_value] at h₁ h₂ h₃ h₄
    linarith
  rcases (dist_nonneg (x := ξ) (y := coordinate_values)).eq_or_lt with e | pos
  · exact e.ge.trans (Finset.expect_nonneg fun i _ => dist_nonneg)
  · exact le_of_mul_le_mul_right sq pos

omit [Infinite K] in
private theorem filtration_map_isometry (φ : M.toint_102.Hom M.toint_102) (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit A) = Fin_101.eta_100 A)
    (x y : M.F) : dist (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) = dist x y :=
  Mri_100.dist_ultraproduct_transfer _ _ _ (map_inf (φ.app Unit)) x y

private theorem rank_preserving_evaluation_transfer (L : RankPreservingEvaluation M hM) (φ : M.toint_102.Hom M.toint_102)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι A) = Fin_101.eta_100 A) :
    ∃ Ψ : Mri_100 L.S → Mri_100 L.S, Isometry Ψ ∧ (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (L.eval_bind_1 s ζ)) ∧
      (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧ ∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R := by
  obtain ⟨ψ, wed_100, exi_115, con_105⟩ := L.push φ hφ
  refine ⟨Mri_100.ultraproduct_order_hom_transfer (⟨ψ, OrderHomClass.mono ψ⟩ : L.S →o L.S) wed_100 ψ.map_top',
    Isometry.of_dist_eq (Mri_100.dist_ultraproduct_transfer _ _ _ (map_inf ψ)), fun ζ s => Mri_100.ext (funext fun a => exi_115 s _),
    fun ζ => lintegral_mono fun a => con_105 _, fun ζ R h => ⟨?_, fun a ha => ?_⟩⟩
  · rw [Mri_100.map_filtration_step, h.1]; exact ψ.map_top'
  · rw [Mri_100.map_filtration_step, h.2 a ha]; exact ψ.map_bot'

theorem measure_bound_all_submodules (L : RankPreservingEvaluation M hM) (φ φ' : M.toint_102.Hom M.toint_102)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι A) = Fin_101.eta_100 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ'.app ι A) = Fin_101.eta_100 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : Mri_100 L.S → Mri_100 L.S, Isometry Ψ ∧ (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (L.eval_bind_1 s ζ)) ∧
      (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧ (∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : Mri_100 L.S), 0 ≤ ϑ →
        L.weighted_filtration_condition ν ϑ z ζ → L.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, range⟩ := L.rank_preserving_evaluation_transfer φ hφ
  obtain ⟨h_loc_7724, -, eval_sum_eq_zero_map, graded_family_intertwining, -⟩ := L.rank_preserving_evaluation_transfer φ' hφ'
  refine ⟨Ψ, iso, ev, dg, range, fun ν ϑ z ζ ζ' theta_pos_1 h h' => ?_⟩
  have back : ∀ x, Fin_101.map_mem_cone_of_maps_generators φ' (hφ' Unit) (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) x) = x := fun x =>
    Mri_100.ext (funext fun a => inv _)
  have h₁ : L.period_endomorphism_algebra ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.period_endomorphism_algebra ν ϑ z ζ := by
    simp only [period_endomorphism_algebra, ev, filtration_map_isometry]
    gcongr
    exacts [h.1, dg ζ]
  have h₂ : L.period_endomorphism_algebra ν ϑ z (h_loc_7724 ζ') ≤ L.period_endomorphism_algebra ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) ζ' := by
    simp only [period_endomorphism_algebra, eval_sum_eq_zero_map, ← filtration_map_isometry φ' (hφ' Unit) (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) _), back]
    gcongr
    exacts [h'.1, graded_family_intertwining ζ']
  have h₃ := h.2 (h_loc_7724 ζ') (ne_top_of_le_ne_top h'.1 (graded_family_intertwining ζ'))
  have h₄ := h'.2 (Ψ ζ) (ne_top_of_le_ne_top h.1 (dg ζ))
  have h₅ : dist (Ψ ζ) ζ' ^ 2 ≤ 0 := by linarith [sq_nonneg (dist (h_loc_7724 ζ') ζ)]
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h₅.antisymm (sq_nonneg _)))).symm

end RankPreservingEvaluation

end Ari_102.PrimeLocalAnalysis
