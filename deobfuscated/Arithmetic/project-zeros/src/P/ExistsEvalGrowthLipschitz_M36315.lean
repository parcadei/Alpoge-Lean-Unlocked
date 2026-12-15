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

private theorem eval_bind_step (s : K) (ξ : Mri_100 L.S) (a : ℝ) :
    (L.eval_bind_1 s ξ).step a = L.ev s (ξ.step a) := rfl
theorem eval_bind_constant (s : K) (x : M.F) : L.eval_bind_1 s (L.eq_constant_of_derivations_eq_zero x) = x := by
  exact Mri_100.ext (funext fun a => L.map_apply_1 s _)
theorem filtration_mass_trivial_eq_zero (x : M.F) : L.filtration_mass (L.eq_constant_of_derivations_eq_zero x) = 0 := by
  simp [filtration_mass, eq_constant_of_derivations_eq_zero, L.coefficient_bound_eq_zero]
private theorem eval_bind_zero (s : K) : L.eval_bind_1 s 0 = 0 := by
  exact Mri_100.order_transfer_zero _ _ _
private theorem zero_filtration_mass : L.filtration_mass 0 = 0 := by
  simp [filtration_mass, Mri_100.zero_step, apply_ite L.dg, L.measure_structure_of_density.top, L.measure_structure_of_density.bot]
theorem eval_bind_smul (s : K) (c : ℝ≥0) (ξ : Mri_100 L.S) : L.eval_bind_1 s (c • ξ) = c • L.eval_bind_1 s ξ := by
  exact Mri_100.filtration_map_smul_1 _ _ _ c ξ
theorem eval_bind_scalar_action (s : K) (c : ℝ) (ξ : Mri_100 L.S) :
    L.eval_bind_1 s (ξ.represents_ultralimit_scalar_action c) = (L.eval_bind_1 s ξ).represents_ultralimit_scalar_action c := rfl
theorem integral_test_eval_bind (s : K) (ξ : Mri_100 L.S) : isi_100 (L.eval_bind_1 s ξ) = isi_100 ξ := by
  exact (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ξ).2
private theorem bilinear_form_le_eval_bind (s : K) (ξ ζ : Mri_100 L.S) : matrix_family_bilinear_form ξ ζ ≤ matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) := by
  exact (Mri_100.pairing_le_and_norm_eq _ _ _ ξ ζ).1
theorem eval_bind_dist_le (s : K) (ξ ζ : Mri_100 L.S) : dist (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) ≤ dist ξ ζ := by
  have h := (Mri_100.lipschitz_with_one_pullback (L.ev s) (L.eval_aeval_eq s) (L.eval_spec_map_1 s)).dist_le_mul ξ ζ
  rw [NNReal.coe_one, one_mul] at h
  exact h
theorem filtration_level_eval_bind_iff (s : K) {ξ : Mri_100 L.S} : filtration_level_condition (L.eval_bind_1 s ξ) R ↔ filtration_level_condition ξ R := by
  have top : ∀ x, L.ev s x = ⊤ ↔ x = ⊤ := fun x =>
    ⟨fun h => CompleteValuedLattice.eq_top_of_le_val (by
      rw [← L.eval_aeval_eq s x, h, L.iterate_growth_le, ← hM]; exact le_rfl),
      fun h => h ▸ L.eval_spec_map_1 s⟩
  have bot : ∀ x, L.ev s x = ⊥ ↔ x = ⊥ := fun x =>
    ⟨fun h => CompleteValuedLattice.eq_bot_of_val_nonpos_1 (le_of_eq (by rw [← L.eval_aeval_eq s x, h, CompleteValuedLattice.val_bot])),
      fun h => h ▸ L.eval_bot s⟩
  simp only [filtration_level_condition, eval_bind_1, Mri_100.map_filtration_step, top, bot]
theorem filtration_mass_smul (c : ℝ≥0) (ξ : Mri_100 L.S) : L.filtration_mass (c • ξ) = c * L.filtration_mass ξ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [MetricCone.zero_smul', zero_filtration_mass, ENNReal.coe_zero, zero_mul]
  · simp only [filtration_mass, Mri_100.smul_step_bounds hc, div_eq_inv_mul]
    rw [← lintegral_map (L.measure_structure_of_density.measurable_step_comp ξ) (measurable_const_mul ((c : ℝ)⁻¹)),
      Real.map_volume_mul_left (inv_ne_zero (NNReal.coe_ne_zero.2 hc)), lintegral_smul_measure,
      inv_inv, abs_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal, smul_eq_mul]
theorem mass_scalar_action (c : ℝ) (ξ : Mri_100 L.S) : L.filtration_mass (ξ.represents_ultralimit_scalar_action c) = L.filtration_mass ξ := by
  simp only [filtration_mass, Mri_100.shift_step]
  exact lintegral_sub_right_eq_self (fun a => L.dg (ξ.step a)) c
theorem filtration_mass_add_le {ξ ζ : Mri_100 L.S} (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R) :
    L.filtration_mass (ξ ⊞₂ ζ) ≤ L.filtration_mass ξ + L.filtration_mass ζ := by
  exact L.measure_structure_of_density.lintegral_step_subadditive L.iterate_growth_le hξ hζ
private theorem residual_pairing_bound {ξ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (h₁ : L.filtration_mass ξ ≠ ∞)
    {y : L.S} (hy : L.dg y ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s y)) (L.eval_bind_1 s ξ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top y) ξ) ≤
      (L.filtration_mass ξ).toReal + 2 * R * (L.dg y).toReal := by
  have e : ∀ s ∈ T, matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s y)) (L.eval_bind_1 s ξ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top y) ξ =
      ∫ a in -R..R, L.local_log_height s (ξ.step a) y := by
    intro s _
    rw [MetricCone.matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s y)), MetricCone.matrix_family_pairing_comm (Mri_100.algebraic_independent_of_adjoin_eq_top y),
      ((L.filtration_level_eval_bind_iff s).2 hξ).bilinear_form_add_eq_sum hR, hξ.bilinear_form_add_eq_sum hR, L.eval_aeval_eq, sub_sub_sub_cancel_right,
      ← intervalIntegral.integral_sub (interval_integrable_step_inf_value (L.eval_bind_1 s ξ) (L.ev s y) _ _)
        (interval_integrable_step_inf_value ξ y _ _)]
    rfl
  have hl : ∀ s ∈ T, IntervalIntegrable (fun a => L.local_log_height s (ξ.step a) y) volume (-R) R :=
    fun s _ => (interval_integrable_step_inf_value (L.eval_bind_1 s ξ) (L.ev s y) _ _).sub
      (interval_integrable_step_inf_value ξ y _ _)
  rw [Finset.sum_congr rfl e,
    ← intervalIntegral.integral_finset_sum (f := fun s a => L.local_log_height s (ξ.step a) y) hl]
  calc _ ≤ ∫ a in -R..R, ((L.dg (ξ.step a)).toReal + (L.dg y).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hl s hs).1,
            integrable_finset_sum T fun s hs => (hl s hs).2⟩
          ((integrable_step_degree h₁).intervalIntegrable.add intervalIntegrable_const) ?_
        filter_upwards [degree_finite_ae_of_finite_mass h₁] with a ha
        have := degree_submodularity_gap_bound ha hy T
        linarith [ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊔ y)),
          ENNReal.toReal_nonneg (a := L.dg (ξ.step a ⊓ y))]
    _ = _ := by
      rw [intervalIntegral.integral_add (integrable_step_degree h₁).intervalIntegrable
        intervalIntegrable_const, integral_degree_eq_filtration_mass hξ h₁, intervalIntegral.integral_const,
        smul_eq_mul]
      ring
theorem eval_bind_pairing_error {ξ ζ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R) (hζ : filtration_level_condition ζ R)
    (h₁ : L.filtration_mass ξ ≠ ∞)
    (h₂ : L.filtration_mass ζ ≠ ∞) (T : Finset K) :
    ∑ s ∈ T, (matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ) ≤
      2 * R * ((L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal) := by
  have e : ∀ s ∈ T, matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ = ∫ a in -R..R,
      (matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 s ξ).step a)) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) ζ) := by
    intro s _
    have hs := (L.filtration_level_eval_bind_iff s).2 hξ
    rw [Mri_100.pairing_eq_integral_add_boundary hR hs.1 hs.2, Mri_100.pairing_eq_integral_add_boundary hR hξ.1 hξ.2,
      intervalIntegral.integral_sub (Mri_100.interval_integrable_step_pairing _ _ _ _)
        (Mri_100.interval_integrable_step_pairing ξ ζ _ _),
      show (L.eval_bind_1 s ζ).mul_volume_ball_le_lintegral_of_circle_average = ζ.mul_volume_ball_le_lintegral_of_circle_average from Mri_100.map_filtration_value _ _ _ ζ]
    ring
  have hi : ∀ s ∈ T, IntervalIntegrable (fun a => matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 s ξ).step a)) (L.eval_bind_1 s ζ) -
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) ζ) volume (-R) R := fun s _ =>
    (Mri_100.interval_integrable_step_pairing _ _ _ _).sub (Mri_100.interval_integrable_step_pairing _ _ _ _)
  rw [Finset.sum_congr rfl e, ← intervalIntegral.integral_finset_sum (f := fun s a =>
    matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((L.eval_bind_1 s ξ).step a)) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top (ξ.step a)) ζ) hi]
  calc _ ≤ ∫ a in -R..R, ((L.filtration_mass ζ).toReal + 2 * R * (L.dg (ξ.step a)).toReal) := by
        refine intervalIntegral.integral_mono_ae (by linarith)
          ⟨integrable_finset_sum T fun s hs => (hi s hs).1,
            integrable_finset_sum T fun s hs => (hi s hs).2⟩
          (intervalIntegrable_const.add ((integrable_step_degree h₁).intervalIntegrable.const_mul _)) ?_
        filter_upwards [degree_finite_ae_of_finite_mass h₁] with a ha using L.residual_pairing_bound hR hζ h₂ ha T
    _ = _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((integrable_step_degree h₁).intervalIntegrable.const_mul _), intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_degree_eq_filtration_mass hξ h₁, smul_eq_mul]
      ring
theorem mean_pairing_error_bound {ξ ζ : Mri_100 L.S} (hν : IntegralZeroSetBounds ν π) (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R)
    (hζ : filtration_level_condition ζ R)
    (h₁ : L.filtration_mass ξ ≠ ∞) (h₂ : L.filtration_mass ζ ≠ ∞) :
    (𝔼 i, (matrix_family_bilinear_form (L.eval_bind_1 (ν i) ξ) (L.eval_bind_1 (ν i) ζ) - matrix_family_bilinear_form ξ ζ)) ≤
      π * (2 * R * ((L.filtration_mass ξ).toReal + (L.filtration_mass ζ).toReal)) := by
  exact hν.mean_le_frequency_mul_sum_bound (f := fun s => matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ)
    (fun s => sub_nonneg.2 (L.bilinear_form_le_eval_bind s ξ ζ)) fun T => L.eval_bind_pairing_error hR hξ hζ h₁ h₂ T
theorem pairing_error_sum (s : K) (ξ ζ : Mri_100 L.S) : dist (L.eval_bind_1 s (ξ ⊞₂ ζ)) (L.eval_bind_1 s ξ ⊞₂ L.eval_bind_1 s ζ) ^ 2 ≤
    2 * (matrix_family_bilinear_form (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ) - matrix_family_bilinear_form ξ ζ) := by
  have h1 := MetricCone.pairing_box_add_of_opposite (L.eval_bind_1 s (ξ ⊞₂ ζ)) (L.eval_bind_1 s ξ) (L.eval_bind_1 s ζ)
  have h2 := L.bilinear_form_le_eval_bind s (ξ ⊞₂ ζ) ξ
  have h3 := L.bilinear_form_le_eval_bind s (ξ ⊞₂ ζ) ζ
  have h4 := MetricCone.pairing_box_add_of_opposite ξ ξ ζ
  have h5 := MetricCone.pairing_box_add_of_opposite ζ ξ ζ
  rw [MetricCone.matrix_family_pairing_comm (ξ ⊞₂ ζ)] at h2 h3
  rw [MetricCone.pairing_self_eq_norm_sq] at h4 h5
  rw [MetricCone.matrix_family_pairing_comm ζ ξ] at h5
  rw [MetricCone.dist_sq_eq_symm_integral, L.integral_test_eval_bind, MetricCone.norm_add_sq_1, MetricCone.norm_add_sq_1, L.integral_test_eval_bind, L.integral_test_eval_bind]
  linarith

private theorem kernel_quadratic_upper_bound (z : ι → M.F) (ξ : Mri_100 L.S) :
    L.period_endomorphism_algebra ν ϑ z ξ = (𝔼 i, isi_100 (z i) ^ 2) / 2 - L.weighted_filtration_value ν ϑ z ξ + isi_100 ξ ^ 2 / 2 := by
  simp only [period_endomorphism_algebra, weighted_filtration_value, MetricCone.dist_sq_eq_symm_integral, integral_test_eval_bind, Finset.expect_sub_distrib,
    Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty, ← Finset.mul_expect]
  ring
private theorem filtration_pairing_le_weighted_value_sub_sq {z : ι → M.F} {ξ : Mri_100 L.S} : L.weighted_filtration_condition ν ϑ z ξ ↔ L.filtration_mass ξ ≠ ∞ ∧
    ∀ ζ, L.filtration_mass ζ ≠ ∞ → L.weighted_filtration_value ν ϑ z ζ - matrix_family_bilinear_form ζ ξ ≤ L.weighted_filtration_value ν ϑ z ξ - isi_100 ξ ^ 2 := by
  simp only [weighted_filtration_condition, kernel_quadratic_upper_bound, MetricCone.dist_sq_eq_symm_integral]
  refine and_congr_right fun _ => forall_congr' fun ζ => imp_congr_right fun _ => ?_
  constructor <;> intro h <;> linarith
private theorem pairing_top_eq {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) : matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) x = x.mul_volume_ball_le_lintegral_of_circle_average := by
  rw [Mri_100.residual_top, Mri_100.bilinear_form_const_left, one_mul]
private theorem integrable_step_pairing (s : K) (ξ : Mri_100 L.S) (y : M.F) (a b : ℝ) :
    IntervalIntegrable (fun c => matrix_family_bilinear_form y (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev s (ξ.step c)))) volume a b := by
  simp only [MetricCone.matrix_family_pairing_comm y]
  exact Mri_100.interval_integrable_step_pairing (L.eval_bind_1 s ξ) y a b
omit [Nonempty ι] in
private theorem interval_integrable_scaled_pair_sum (z : ι → M.F) (ξ : Mri_100 L.S) (a b : ℝ) :
    IntervalIntegrable (fun c => L.scaled_pair_sum ν z (ξ.step c)) volume a b := by
  simp only [scaled_pair_sum, Finset.expect_eq_sum_div_card]
  exact IntervalIntegrable.div_const
    ⟨integrable_finset_sum _ fun i _ => (L.integrable_step_pairing (ν i) ξ (z i) a b).1,
      integrable_finset_sum _ fun i _ => (L.integrable_step_pairing (ν i) ξ (z i) a b).2⟩ _
omit [Nonempty ι] in
private theorem scaled_pair_sum_integral_formula (z : ι → M.F) {ξ : Mri_100 L.S} (hR : 0 ≤ R) (hξ : filtration_level_condition ξ R)
    (h : L.filtration_mass ξ ≠ ∞) : L.weighted_filtration_value ν ϑ z ξ = -R * L.scaled_pair_sum ν z ⊤ +
      ∫ a in -R..R, (L.scaled_pair_sum ν z (ξ.step a) - ϑ * (L.dg (ξ.step a)).toReal) := by
  have e1 : ∀ i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) ξ) = -R * matrix_family_bilinear_form (z i) (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev (ν i) ⊤)) +
      ∫ a in -R..R, matrix_family_bilinear_form (z i) (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev (ν i) (ξ.step a))) := fun i => by
    have hi := (L.filtration_level_eval_bind_iff (ν i)).2 hξ
    rw [MetricCone.matrix_family_pairing_comm (z i) (L.eval_bind_1 (ν i) ξ), Mri_100.pairing_eq_integral_add_boundary hR hi.1 hi.2, L.eval_spec_map_1,
      MetricCone.matrix_family_pairing_comm (z i) (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤), pairing_top_eq]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => MetricCone.matrix_family_pairing_comm _ _
  have outside_exceptional_primes : ∫ a in -R..R, L.scaled_pair_sum ν z (ξ.step a) =
      𝔼 i, ∫ a in -R..R, matrix_family_bilinear_form (z i) (Mri_100.algebraic_independent_of_adjoin_eq_top (L.ev (ν i) (ξ.step a))) := by
    simp only [scaled_pair_sum, Finset.expect_eq_sum_div_card, intervalIntegral.integral_div]
    rw [intervalIntegral.integral_finset_sum fun i _ =>
      L.integrable_step_pairing (ν i) ξ (z i) _ _]
  rw [intervalIntegral.integral_sub (L.interval_integrable_scaled_pair_sum z ξ _ _)
      ((integrable_step_degree h).intervalIntegrable.const_mul ϑ), intervalIntegral.integral_const_mul,
    integral_degree_eq_filtration_mass hξ h, outside_exceptional_primes]
  simp only [weighted_filtration_value, scaled_pair_sum, e1, Finset.expect_add_distrib, ← Finset.mul_expect]
  ring
omit [Nonempty ι] in
private theorem weighted_filtration_value_le (theta_pos_1 : 0 ≤ ϑ) {z : ι → M.F} {h : Mri_100 L.S}
    (H : ∀ (ζ : Mri_100 L.S) (A : ℝ≥0), filtration_level_condition ζ A → L.filtration_mass ζ ≠ ∞ → L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form h ζ)
    {ζ : Mri_100 L.S}
    (hζ : L.filtration_mass ζ ≠ ∞) : L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form h ζ := by
  have hc : Continuous fun x => (𝔼 i, matrix_family_bilinear_form (z i) (L.eval_bind_1 (ν i) x)) - matrix_family_bilinear_form h x := by
    simp only [Finset.expect_eq_sum_div_card]
    exact ((continuous_finset_sum _ fun i _ => (continuous_cone_pairing (z i)).comp
      (Mri_100.lipschitz_with_one_pullback _ _ _).continuous).div_const _).sub (continuous_cone_pairing h)
  have := le_of_tendsto' ((hc.tendsto ζ).comp (Mri_100.tendsto_filtration_approx ζ)) fun A =>
    show _ ≤ ϑ * (L.filtration_mass ζ).toReal by
      have hA := H (ζ.prime_weight_bound_of_uniform_estimate A) A (filtration_level_condition.prime_weight_bound_of_uniform_estimate A ζ) (ne_top_of_le_ne_top hζ (filtration_mass_restriction_le A ζ))
      simp only [weighted_filtration_value] at hA
      dsimp only [Function.comp_apply]
      nlinarith [mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ (filtration_mass_restriction_le A ζ)) theta_pos_1]
  simp only [weighted_filtration_value]
  linarith
theorem exists_integral_derivation_witness (hν : IntegralZeroSetBounds ν π) (theta_pos_1 : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (z : ι → M.F)
    (hz : ∀ i, filtration_level_condition (z i) R) : ∃ ξ, L.weighted_filtration_condition ν ϑ z ξ ∧ filtration_level_condition ξ R := by
  obtain ⟨h, hR', hle, heq⟩ := L.exists_supporting_pairing hν theta_pos_1 hR hπ hz
  have hint : IntervalIntegrable (fun a => (L.dg (h.step a)).toReal) volume (-R) R :=
    (((L.interval_integrable_scaled_pair_sum z h _ _).sub (Mri_100.interval_integrable_step_pairing h h _ _)).div_const
      ϑ).congr fun a _ => by
        rw [← (heq a).2, sub_sub_cancel, mul_div_cancel_left₀ _ theta_pos_1.ne']
  have hfin : L.filtration_mass h ≠ ∞ := filtration_mass_ne_top hR' (fun a => (heq a).1) hint
  have top : L.scaled_pair_sum ν z ⊤ = h.mul_volume_ball_le_lintegral_of_circle_average := by
    have := (heq (-R)).2
    rwa [hR'.1, L.measure_structure_of_density.top, ENNReal.toReal_zero, mul_zero, sub_zero, pairing_top_eq] at this
  have self : L.weighted_filtration_value ν ϑ z h = isi_100 h ^ 2 := by
    rw [L.scaled_pair_sum_integral_formula z hR hR' hfin, ← MetricCone.pairing_self_eq_norm_sq, Mri_100.pairing_eq_integral_add_boundary hR hR'.1 hR'.2, top]
    congr 1
    exact intervalIntegral.integral_congr fun a _ => (heq a).2
  refine ⟨h, L.filtration_pairing_le_weighted_value_sub_sq.2 ⟨hfin, fun ζ hζ => ?_⟩, hR'⟩
  rw [self, sub_self, sub_nonpos, MetricCone.matrix_family_pairing_comm]
  refine L.weighted_filtration_value_le theta_pos_1.le (fun ζ A hA hfA => ?_) hζ
  rw [L.scaled_pair_sum_integral_formula z A.coe_nonneg hA hfA, MetricCone.matrix_family_pairing_comm,
    Mri_100.pairing_eq_integral_add_boundary A.coe_nonneg hA.1 hA.2, top]
  refine add_le_add le_rfl (intervalIntegral.integral_mono_ae (neg_le_self A.coe_nonneg)
    ((L.interval_integrable_scaled_pair_sum z ζ _ _).sub
      ((integrable_step_degree hfA).intervalIntegrable.const_mul ϑ))
    (Mri_100.interval_integrable_step_pairing ζ h _ _) ?_)
  filter_upwards [degree_finite_ae_of_finite_mass hfA] with a ha using hle _ ha
variable {L} {z z' : ι → M.F} {ξ coordinate_values : Mri_100 L.S}

theorem weighted_filtration_condition.filtration_value_eq_square (h : L.weighted_filtration_condition ν ϑ z ξ) : L.weighted_filtration_value ν ϑ z ξ = isi_100 ξ ^ 2 := by
  obtain ⟨hf, H⟩ := L.filtration_pairing_le_weighted_value_sub_sq.1 h
  have h0 := H 0 (by simp [zero_filtration_mass])
  have h2 := H ((2 : ℝ≥0) • ξ) (by simp [filtration_mass_smul, ENNReal.mul_eq_top, hf])
  simp only [weighted_filtration_value, eval_bind_zero, eval_bind_smul, zero_filtration_mass, filtration_mass_smul, MetricCone.bilinear_form_zero_right, MetricCone.bilinear_form_zero_left,
    MetricCone.matrix_family_bilinear_form_smul_right, MetricCone.bilinear_form_smul_left, MetricCone.pairing_self_eq_norm_sq, ENNReal.toReal_mul, ENNReal.coe_toReal,
    ENNReal.toReal_zero, ← Finset.mul_expect, Finset.expect_const_zero, NNReal.coe_ofNat] at h0 h2 ⊢
  linarith
theorem weighted_filtration_condition.weighted_height_le_finrank_mul (h : L.weighted_filtration_condition ν ϑ z ξ) {ζ : Mri_100 L.S} (hζ : L.filtration_mass ζ ≠ ∞) :
    L.weighted_filtration_value ν ϑ z ζ ≤ matrix_family_bilinear_form ζ ξ := by
  have H := (L.filtration_pairing_le_weighted_value_sub_sq.1 h).2 ζ hζ
  rw [h.filtration_value_eq_square] at H
  linarith
theorem weighted_filtration_condition.period_algebra_le_integral_closure (h : L.weighted_filtration_condition ν ϑ z ξ) : L.period_endomorphism_algebra ν ϑ z ξ ≤ (𝔼 i, isi_100 (z i) ^ 2) / 2 := by
  rw [L.kernel_quadratic_upper_bound z ξ, h.filtration_value_eq_square]
  linarith [sq_nonneg (isi_100 ξ)]
theorem weighted_filtration_condition.exists_eval_growth_lipschitz (h : L.weighted_filtration_condition ν ϑ z ξ) (h' : L.weighted_filtration_condition ν ϑ z' coordinate_values) :
    dist ξ coordinate_values ≤ 𝔼 i, dist (z i) (z' i) := by
  have e1 := h.weighted_height_le_finrank_mul h'.1
  have e2 := h.filtration_value_eq_square
  have spe_100 := h'.weighted_height_le_finrank_mul h.1
  have finite_prime_condition_of_max_valuation_diff := h'.filtration_value_eq_square
  simp only [weighted_filtration_value] at e1 e2 spe_100 finite_prime_condition_of_max_valuation_diff
  have q := Finset.expect_le_expect (s := Finset.univ) fun i _ =>
    (MetricCone.pairing_mixed_sub_le (z i) (z' i) (L.eval_bind_1 (ν i) ξ) (L.eval_bind_1 (ν i) coordinate_values)).trans
      (mul_le_mul_of_nonneg_left (L.eval_bind_dist_le (ν i) ξ coordinate_values) dist_nonneg)
  rw [← Finset.expect_mul] at q
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib] at q
  have d := MetricCone.dist_sq_eq_symm_integral ξ coordinate_values
  rw [MetricCone.matrix_family_pairing_comm coordinate_values ξ] at e1
  have key : dist ξ coordinate_values ^ 2 ≤ (𝔼 i, dist (z i) (z' i)) * dist ξ coordinate_values := by linarith
  rcases (dist_nonneg : 0 ≤ dist ξ coordinate_values).eq_or_lt with h0 | h0
  · rw [← h0]
    exact Finset.expect_nonneg fun i _ => dist_nonneg
  · nlinarith

omit [Infinite K] in
private theorem filtration_map_isometry (φ : M.toint_102.Hom M.toint_102)
    (hφ : ∀ A : M.Sub Unit, Fin_101.eta_100 (M := M) (φ.app Unit A) = Fin_101.eta_100 A)
    (x y : M.F) : dist (Fin_101.map_mem_cone_of_maps_generators φ hφ x) (Fin_101.map_mem_cone_of_maps_generators φ hφ y) = dist x y := by
  exact (Fin_101.isometry_cone_map φ hφ).dist_eq x y
private theorem rank_preserving_evaluation_transfer (L : RankPreservingEvaluation M hM) (φ : M.toint_102.Hom M.toint_102)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι A) = Fin_101.eta_100 A) :
    ∃ Ψ : Mri_100 L.S → Mri_100 L.S, Isometry Ψ ∧
      (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (L.eval_bind_1 s ζ)) ∧
      (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧ ∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R := by
  obtain ⟨ψ, wed_100, exi_115, con_105⟩ := L.push φ hφ
  refine ⟨Mri_100.ultraproduct_order_hom_transfer ⟨ψ, OrderHomClass.mono ψ⟩ wed_100 (map_top ψ),
    Mri_100.isometry_ultraproduct_transfer _ _ _ (fun a b => map_inf ψ a b), fun ζ s => ?_,
    fun ζ => lintegral_mono fun a => con_105 (ζ.step a), fun ζ R hζ => ⟨?_, fun a ha => ?_⟩⟩
  · exact Mri_100.ext (funext fun a => exi_115 s _)
  · show ψ (ζ.step (-R)) = ⊤
    simp [hζ.1]
  · show ψ (ζ.step a) = ⊥
    simp [hζ.2 a ha]
theorem measure_bound_all_submodules (L : RankPreservingEvaluation M hM) (φ φ' : M.toint_102.Hom M.toint_102)
    (hφ : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ.app ι A) = Fin_101.eta_100 A)
    (hφ' : ∀ (ι : Type) [Fintype ι] (A : M.Sub ι), Fin_101.eta_100 (M := M) (φ'.app ι A) = Fin_101.eta_100 A)
    (inv : ∀ A : M.Sub Unit, φ'.app Unit (φ.app Unit A) = A) :
    ∃ Ψ : Mri_100 L.S → Mri_100 L.S, Isometry Ψ ∧
      (∀ ζ s, L.eval_bind_1 s (Ψ ζ) = Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (L.eval_bind_1 s ζ)) ∧
      (∀ ζ, L.filtration_mass (Ψ ζ) ≤ L.filtration_mass ζ) ∧ (∀ ζ R, filtration_level_condition ζ R → filtration_level_condition (Ψ ζ) R) ∧
      ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) (ζ ζ' : Mri_100 L.S),
        0 ≤ ϑ →
        L.weighted_filtration_condition ν ϑ z ζ → L.weighted_filtration_condition ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, iso, ev, dg, weierstrass_invariants_and_torsion_mem⟩ := L.rank_preserving_evaluation_transfer φ hφ
  obtain ⟨h_loc_7724, -, eval_sum_eq_zero_map, graded_family_intertwining, -⟩ := L.rank_preserving_evaluation_transfer φ' hφ'
  refine ⟨Ψ, iso, ev, dg, weierstrass_invariants_and_torsion_mem, fun {ι} _ _ ν ϑ z ζ ζ' theta_pos_1 hζ hζ' => ?_⟩
  have d' : ∀ x y, dist x (Fin_101.map_mem_cone_of_maps_generators φ' (hφ' Unit) y) = dist (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) x) y :=
    fun x y => by
      rw [← filtration_map_isometry φ' (hφ' Unit) (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) x), show Fin_101.map_mem_cone_of_maps_generators φ' (hφ' Unit)
        (Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) x) = x from Mri_100.ext (funext fun a => inv _)]
  have h1 := hζ.2 _ (ne_top_of_le_ne_top hζ'.1 (graded_family_intertwining ζ'))
  have h2 := hζ'.2 _ (ne_top_of_le_ne_top hζ.1 (dg ζ))
  have h3 : L.period_endomorphism_algebra ν ϑ z (h_loc_7724 ζ') ≤ L.period_endomorphism_algebra ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) ζ' := by
    simp only [period_endomorphism_algebra, eval_sum_eq_zero_map, d']
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ'.1 (graded_family_intertwining ζ')) theta_pos_1)
  have h4 : L.period_endomorphism_algebra ν ϑ (fun i => Fin_101.map_mem_cone_of_maps_generators φ (hφ Unit) (z i)) (Ψ ζ) ≤ L.period_endomorphism_algebra ν ϑ z ζ := by
    simp only [period_endomorphism_algebra, ev, filtration_map_isometry]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hζ.1 (dg ζ)) theta_pos_1)
  exact (dist_le_zero.1 (by
    nlinarith [sq_nonneg (dist (h_loc_7724 ζ') ζ), dist_nonneg (x := Ψ ζ) (y := ζ')])).symm
end RankPreservingEvaluation

end Ari_102.PrimeLocalAnalysis
