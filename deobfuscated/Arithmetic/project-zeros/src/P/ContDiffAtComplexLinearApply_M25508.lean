module
public import P.TendstoBilinearForm_M41737
public import P.PrimePowPos_M23016
import P.RepresentsUltralimitScalarAction_M58294

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
namespace PolynomialMeasures_2
variable {K : Type} [Field K] {M : Fin_101.{0} K} (Λ : ThresholdIndexedPath K)

def scaled_pair_sum (f : ℕ) (x : BoundedLieFiltration M) : BoundedLieFiltration M := (Λ.Q f)⁻¹ • filtration_eq_self_of_bounded (f * Λ.q ^ f) (Λ.Q f • x)

theorem scaled_pair_sum_reindex_1 (f : ℕ) (x : BoundedLieFiltration M) : Λ.Q f • scaled_pair_sum Λ f x = filtration_eq_self_of_bounded (f * Λ.q ^ f) (Λ.Q f • x) := by
  rw [scaled_pair_sum, smul_smul, mul_inv_cancel₀ (Λ.re_quadratic_form_pos f).ne', one_smul]

theorem trace_height_sqrt_bound (f : ℕ) (x : BoundedLieFiltration M) : dist (scaled_pair_sum Λ f x) x ≤
    √M.paired_integrals_eq_diagonal / Λ.Q f + dist (x.prime_weight_bound_of_uniform_estimate f) x := by
  have hQ : Λ.Q f ≠ 0 := (Λ.re_quadratic_form_pos f).ne'
  have hR : ((f * Λ.q ^ f : ℕ) : ℝ≥0) = Λ.Q f * f := by simp [ThresholdIndexedPath.Q, mul_comm]
  have h1 : dist (scaled_pair_sum Λ f x) (x.prime_weight_bound_of_uniform_estimate f) ≤ √M.paired_integrals_eq_diagonal / Λ.Q f := by
    calc dist (scaled_pair_sum Λ f x) (x.prime_weight_bound_of_uniform_estimate f)
        = dist ((Λ.Q f)⁻¹ • (Λ.Q f • x.prime_weight_bound_of_uniform_estimate f).modular_transition 1 0 one_pos)
            ((Λ.Q f)⁻¹ • Λ.Q f • x.prime_weight_bound_of_uniform_estimate f) := by
          rw [scaled_pair_sum, filtration_eq_self_of_bounded, hR, Mri_100.prime_weight_mul_1 hQ, inv_smul_smul₀ hQ]
      _ = (Λ.Q f : ℝ)⁻¹ * dist (Λ.Q f • x.prime_weight_bound_of_uniform_estimate f) ((Λ.Q f • x.prime_weight_bound_of_uniform_estimate f).modular_transition 1 0 one_pos) := by
          rw [MetricCone.dist_smul_smul, dist_comm, NNReal.coe_inv]
      _ ≤ (Λ.Q f : ℝ)⁻¹ * (1 * √M.paired_integrals_eq_diagonal) := by
          gcongr
          exact Mri_100.dist_discretization_le one_pos _
      _ = √M.paired_integrals_eq_diagonal / Λ.Q f := by rw [one_mul, div_eq_inv_mul]
  linarith [dist_triangle (scaled_pair_sum Λ f x) (x.prime_weight_bound_of_uniform_estimate f) x]

theorem scaled_pair_sum_tendsto (hq : 1 < Λ.q) (x : BoundedLieFiltration M) : Tendsto (scaled_pair_sum Λ · x) atTop (𝓝 x) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hQ : Tendsto (fun f : ℕ => ((Λ.Q f : ℝ≥0) : ℝ)) atTop atTop := by
    simp only [ThresholdIndexedPath.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast]
    exact tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast hq)
  have h_le_3629 : Tendsto (fun f : ℕ => dist (x.prime_weight_bound_of_uniform_estimate f) x) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 ((Mri_100.tendsto_filtration_approx x).comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero (fun _ => dist_nonneg) (fun f => trace_height_sqrt_bound Λ f x)
    (by simpa using ((tendsto_const_nhds (x := √M.paired_integrals_eq_diagonal)).div_atTop hQ).add h_le_3629)

private theorem tendsto_const_smul {a : ℝ≥0} {u : ℕ → BoundedLieFiltration M} {y : BoundedLieFiltration M} (hu : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun n => a • u n) atTop (𝓝 (a • y)) := by
  rw [tendsto_iff_dist_tendsto_zero] at hu ⊢
  simpa [MetricCone.dist_smul_smul] using hu.const_mul (a : ℝ)

private theorem projective_row_annihilates_point (u : OnePoint K) : projective_point_matrix u 0 0 * (field_range_le_of_ratios_generate u).1 + projective_point_matrix u 0
    1 * (field_range_le_of_ratios_generate u).2 = 0 := by
  induction u using OnePoint.rec <;> simp [projective_point_matrix, field_range_le_of_ratios_generate]

private theorem projective_coordinate_pair_ne_zero (t : OnePoint K) : matrix_coordinate_pair (projective_point_matrix t) ≠ 0 := by
  induction t using OnePoint.rec <;> simp [matrix_coordinate_pair, projective_point_matrix, Prod.ext_iff]

private theorem projective_row_eval_ne_zero {u t : OnePoint K} (h : u ≠ t) :
    projective_point_matrix u 0 0 * (matrix_coordinate_pair (projective_point_matrix t)).1 + projective_point_matrix u 0 1 * (matrix_coordinate_pair (projective_point_matrix t)).2 ≠ 0 := by
  induction u using OnePoint.rec <;> induction t using OnePoint.rec
  · exact absurd rfl h
  all_goals simp_all [matrix_coordinate_pair, projective_point_matrix, add_neg_eq_zero, eq_comm]

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M)

def cont_diff_at_complex_linear_apply (f : ℕ) : TranscendentalParameter Λ M := (Λ.Q f)⁻¹ • (backward_orbit_data Λ N z f).exi_107.backward_orbit_parameter Λ f

theorem fiber_weight_eq_backward_orbit (f : ℕ) (s : OnePoint K) : (cont_diff_at_complex_linear_apply Λ N z f).exi_113 s = backward_orbit_weight Λ N z s f := by
  rw [cont_diff_at_complex_linear_apply, TranscendentalParameter.polynomial_criterion_smul, FixedPairDecomposition.specialization_field_range, backward_orbit_weight]

theorem extremal_growth_scaled_pair_sum (f : ℕ) : TranscendentalParameter.ExtremalGrowthParameter N (fun v => scaled_pair_sum Λ f (z v)) (cont_diff_at_complex_linear_apply Λ N z f) := by
  classical
  have h_loc_15541 : Λ.Q f • TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] (cont_diff_at_complex_linear_apply Λ N z f) = (backward_orbit_data Λ N z f).exi_107.backward_orbit_parameter Λ 0 := by
    refine TranscendentalParameter.ext_of_fiber_eq _ _ fun s => ?_
    rw [TranscendentalParameter.polynomial_criterion_smul, weighted_atlas_transform.PolynomialMeasures_2.finite_fiber_lift, fiber_weight_eq_backward_orbit, backward_orbit_weight, smul_smul,
      mul_inv_cancel₀ (Λ.re_quadratic_form_pos f).ne', one_smul, ThresholdIndexedPath.specialization_up, FixedPairDecomposition.specialization_field_range]
    simp
  have H := Data_1.constant_coordinate_relation (backward_orbit_data Λ N z f) Λ (N.image (Λ.coordinate_derivative_of_simple_root f))
      (fun v => Λ.Q f • scaled_pair_sum Λ f (z (Λ.up f v)))
    (fun v => ((N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin.symm v : OnePoint K))
    (fun v => ⟨fun wed_100 => ⟨(N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin ⟨v, wed_100⟩, by simp⟩,
      by rintro ⟨w, rfl⟩; exact ((N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin.symm w).2⟩)
    (fun v => projective_row_annihilates_point _) (fun v => (scaled_pair_sum_reindex_1 Λ f _).symm)
  rw [← h_loc_15541] at H
  exact weighted_atlas_transform.PolynomialMeasures_2.extremal_growth_of_frobenius f H

omit [Infinite K] in
theorem finite_projective_fiber (c : FixedPairDecomposition M) (s : OnePoint K) : c.exi_113 (matrix_coordinate_pair (projective_point_matrix s)) = c.exi_113 (field_range_le_of_ratios_generate s) := by
  induction s using OnePoint.rec with
  | infty =>
    have h : matrix_coordinate_pair (projective_point_matrix (OnePoint.infty : OnePoint K)) = (-1 : K) • field_range_le_of_ratios_generate OnePoint.infty := by
      simp [matrix_coordinate_pair, projective_point_matrix, field_range_le_of_ratios_generate]
    refine Mri_100.ext (funext fun a => ?_)
    simp only [FixedPairDecomposition.exi_113, IsCompleteFiltration.step_eq_1, h]
    exact SaturatedSiegelFamilyData.polynomial_criterion_smul _ _ (by norm_num)
  | coe a => simp [matrix_coordinate_pair, projective_point_matrix, field_range_le_of_ratios_generate]

omit [Infinite K] in
theorem projective_specialization_pair {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (backward_orbit_data Λ N z f).uniform_polynomial_criterion (matrix_coordinate_pair (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s))) := by
  classical
  refine ⟨projective_coordinate_pair_ne_zero _, fun v => ?_⟩
  obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 ((N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin.symm v).2
  show projective_point_matrix _ 0 0 * _ + projective_point_matrix _ 0 1 * _ ≠ 0
  refine projective_row_eval_ne_zero ?_
  rw [← hwv]
  exact fun e => hs (weighted_atlas_transform.PolynomialMeasures_2.specialization_injective_1 f e ▸ hw)

theorem scaled_orbit_weight_estimate (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0)
    (f : ℕ) (c : FixedPairDecomposition M) :
    matrix_family_bilinear_form (cont_diff_at_complex_linear_apply Λ N z f) (c.backward_orbit_parameter Λ f) / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • backward_orbit_weight Λ N z s f) (c.backward_orbit_parameter Λ f) := by
  classical
  have hQ : (0 : ℝ) < Λ.Q f := by exact_mod_cast Λ.re_quadratic_form_pos f
  have hcard : (N.image (Λ.coordinate_derivative_of_simple_root f)).card = N.card :=
    Finset.card_image_of_injective _ (weighted_atlas_transform.PolynomialMeasures_2.specialization_injective_1 f)
  have key := estimate_single_depth_ge (backward_orbit_data Λ N z f) (by rw [hcard]; exact h2)
      (by rw [det_projective_point_matrix]; exact one_ne_zero)
    (projective_specialization_pair Λ N z hs f) ξ (by rw [hcard]; exact hξ) h0 c
  rw [finite_projective_fiber] at key
  have hs' : Λ.Q f * ξ⁻¹ * (Λ.Q f)⁻¹ = ξ⁻¹ := by field_simp [(Λ.re_quadratic_form_pos f).ne']
  rw [cont_diff_at_complex_linear_apply, MetricCone.bilinear_form_smul_left, FixedPairDecomposition.orbit_parameter_distance, FixedPairDecomposition.depth_weight_eq_scaled_quotient, backward_orbit_weight, smul_smul, smul_smul, hs',
    NNReal.coe_inv, div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, inv_mul_eq_div]
  gcongr

theorem exists_tendsto_orbit_parameter (η : TranscendentalParameter Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → FixedPairDecomposition M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).backward_orbit_parameter Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ hc _ using fun n : ℕ => TranscendentalParameter.exists_eventual_residue_bound η η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  exact (dist_comm _ _).trans_le (hc n)

theorem orbit_weight_limit_bound {h : TranscendentalParameter Λ M} (hh : Tendsto (cont_diff_at_complex_linear_apply Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card)
    {s : OnePoint K}
    (hs : s ∉ N) {x : BoundedLieFiltration M} (hx : Tendsto (backward_orbit_weight Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0}
        (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : TranscendentalParameter Λ M) : matrix_family_bilinear_form h η / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_tendsto_orbit_parameter Λ η
  have hl : Tendsto (fun n => matrix_family_bilinear_form (cont_diff_at_complex_linear_apply Λ N z (f n)) ((c n).backward_orbit_parameter Λ (f n)) / ξ) atTop
      (𝓝 (matrix_family_bilinear_form h η / ξ)) :=
    (weighted_atlas_transform.PolynomialMeasures_2.tendsto_bilinear_form_1 (hh.comp hf) hc).div_const _
  have hr := weighted_atlas_transform.PolynomialMeasures_2.tendsto_single_depth_weight s (tendsto_const_smul (a := ξ⁻¹) (hx.comp hf)) hc
  exact le_of_tendsto_of_tendsto' hl hr fun n => scaled_orbit_weight_estimate Λ N z h2 hs hξ h0 (f n) (c n)

end PolynomialMeasures_2
end Ari_102.PrimeLocalAnalysis
