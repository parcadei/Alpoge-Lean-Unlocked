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
  rw [scaled_pair_sum, ← mul_smul, mul_inv_cancel₀ (Λ.re_quadratic_form_pos f).ne', one_smul]

theorem trace_height_sqrt_bound (f : ℕ) (x : BoundedLieFiltration M) : dist (scaled_pair_sum Λ f x) x ≤ √M.paired_integrals_eq_diagonal / Λ.Q f + dist (x.prime_weight_bound_of_uniform_estimate f) x := by
  have Q := (Λ.re_quadratic_form_pos f).ne'
  have clip : (Λ.Q f • x).prime_weight_bound_of_uniform_estimate (f * Λ.q ^ f : ℕ) = Λ.Q f • x.prime_weight_bound_of_uniform_estimate f := by
    rw [← Mri_100.prime_weight_mul_1 Q, ThresholdIndexedPath.Q, Nat.cast_mul, mul_comm]
  have round := Mri_100.dist_discretization_le (θ := 0) one_pos (Λ.Q f • x.prime_weight_bound_of_uniform_estimate f)
  refine (dist_triangle _ (x.prime_weight_bound_of_uniform_estimate f) _).trans (add_le_add_left ?_ _)
  rw [le_div_iff₀' (NNReal.coe_pos.2 (Λ.re_quadratic_form_pos f)), ← MetricCone.dist_smul_smul, scaled_pair_sum_reindex_1, filtration_eq_self_of_bounded, clip, dist_comm]
  exact round.trans_eq (one_mul _)

theorem scaled_pair_sum_tendsto (hq : 1 < Λ.q) (x : BoundedLieFiltration M) : Tendsto (scaled_pair_sum Λ · x) atTop (𝓝 x) := by
  have Q : Tendsto (fun f => (Λ.Q f : ℝ)) atTop atTop := by
    simpa only [ThresholdIndexedPath.Q, Nat.cast_pow, NNReal.coe_pow, NNReal.coe_natCast] using
      tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast (α := ℝ).2 hq)
  have clip := tendsto_iff_dist_tendsto_zero.1 ((Mri_100.tendsto_filtration_approx x).comp tendsto_natCast_atTop_atTop)
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (trace_height_sqrt_bound Λ · x) ?_)
  simpa using (Q.const_div_atTop √M.paired_integrals_eq_diagonal).add clip

variable [Infinite K] (N : Finset (OnePoint K)) (z : OnePoint K → BoundedLieFiltration M)

def cont_diff_at_complex_linear_apply (f : ℕ) : TranscendentalParameter Λ M := (Λ.Q f)⁻¹ • (backward_orbit_data Λ N z f).exi_107.backward_orbit_parameter Λ f

theorem fiber_weight_eq_backward_orbit (f : ℕ) (s : OnePoint K) : (cont_diff_at_complex_linear_apply Λ N z f).exi_113 s = backward_orbit_weight Λ N z s f := by
  rw [cont_diff_at_complex_linear_apply, TranscendentalParameter.polynomial_criterion_smul, FixedPairDecomposition.specialization_field_range, backward_orbit_weight]

theorem extremal_growth_scaled_pair_sum (f : ℕ) : TranscendentalParameter.ExtremalGrowthParameter N (fun v => scaled_pair_sum Λ f (z v)) (cont_diff_at_complex_linear_apply Λ N z f) := by
  classical
  refine weighted_atlas_transform.PolynomialMeasures_2.extremal_growth_of_frobenius f ?_
  have e : Λ.Q f • TranscendentalParameter.frobenius_scaling_of_pow_mem_subring^[f] (cont_diff_at_complex_linear_apply Λ N z f) = (backward_orbit_data Λ N z f).exi_107.backward_orbit_parameter Λ 0 := TranscendentalParameter.ext_of_fiber_eq _ _ fun s => by
    rw [TranscendentalParameter.polynomial_criterion_smul, weighted_atlas_transform.PolynomialMeasures_2.finite_fiber_lift, fiber_weight_eq_backward_orbit, backward_orbit_weight, ← mul_smul, mul_inv_cancel₀ (Λ.re_quadratic_form_pos f).ne', one_smul,
      Λ.specialization_up, FixedPairDecomposition.specialization_field_range, Λ.specialization_zero_identity]
  rw [e]
  refine Data_1.constant_coordinate_relation _ Λ _ _ (fun v => ((N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin.symm v).1) (fun v => ⟨fun wed_100 => ?_, ?_⟩)
    (fun v => (projective_row_vanishes_iff _ _).2 rfl) fun v => (scaled_pair_sum_reindex_1 ..).symm
  · exact ⟨(N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin ⟨v, wed_100⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact Subtype.prop _

omit [Infinite K] in
theorem finite_projective_fiber (c : FixedPairDecomposition M) (s : OnePoint K) : c.exi_113 (matrix_coordinate_pair (projective_point_matrix s)) = c.exi_113 (field_range_le_of_ratios_generate s) := by
  rcases projective_matrix_coordinates s with e | e
  · rw [e]
  · refine Mri_100.ext (funext fun a => ?_)
    rw [e, ← neg_one_smul K]
    exact (c.step a).polynomial_criterion_smul _ (neg_ne_zero.2 one_ne_zero)

omit [Infinite K] in
theorem projective_specialization_pair {s : OnePoint K} (hs : s ∉ N) (f : ℕ) :
    (backward_orbit_data Λ N z f).uniform_polynomial_criterion (matrix_coordinate_pair (projective_point_matrix (Λ.coordinate_derivative_of_simple_root f s))) := by
  classical
  have off : (backward_orbit_data Λ N z f).uniform_polynomial_criterion (field_range_le_of_ratios_generate (Λ.coordinate_derivative_of_simple_root f s)) := ⟨one_point_factor_ne_zero _, fun v h => hs <| by
    obtain ⟨w, hw, e⟩ := Finset.mem_image.1 ((N.image (Λ.coordinate_derivative_of_simple_root f)).equivFin.symm v).2
    exact weighted_atlas_transform.PolynomialMeasures_2.specialization_injective_1 f (e.trans ((projective_row_vanishes_iff _ _).1 h)) ▸ hw⟩
  rcases projective_matrix_coordinates (Λ.coordinate_derivative_of_simple_root f s) with e | e <;> rw [e]
  · exact off
  · refine ⟨neg_ne_zero.2 off.1, fun v h => off.2 v ?_⟩
    simp only [Data_1.polynomial_expression_bound_map_of_monomials, Prod.fst_neg, Prod.snd_neg] at h ⊢
    linear_combination -h

theorem scaled_orbit_weight_estimate (h2 : 2 ≤ N.card) {s : OnePoint K} (hs : s ∉ N) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ) (h0 : ξ ≠ 0)
    (f : ℕ) (c : FixedPairDecomposition M) :
    matrix_family_bilinear_form (cont_diff_at_complex_linear_apply Λ N z f) (c.backward_orbit_parameter Λ f) / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • backward_orbit_weight Λ N z s f) (c.backward_orbit_parameter Λ f) := by
  classical
  have card : (N.image (Λ.coordinate_derivative_of_simple_root f)).card = N.card := Finset.card_image_of_injective N (weighted_atlas_transform.PolynomialMeasures_2.specialization_injective_1 f)
  have matrix_reduction_of_auxiliary_bounds := estimate_single_depth_ge (backward_orbit_data Λ N z f) (by convert card ▸ h2) (by rw [det_projective_point_matrix]; exact one_ne_zero)
    (projective_specialization_pair Λ N z hs f) ξ (by convert card ▸ hξ) h0 c
  rw [finite_projective_fiber] at matrix_reduction_of_auxiliary_bounds
  rw [cont_diff_at_complex_linear_apply, bilinear_form_smul_left, FixedPairDecomposition.orbit_parameter_distance, FixedPairDecomposition.depth_weight_eq_scaled_quotient, backward_orbit_weight, smul_comm, ← mul_smul (Λ.Q f),
    mul_inv_cancel₀ (Λ.re_quadratic_form_pos f).ne', one_smul, mul_div_assoc, NNReal.coe_inv, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right matrix_reduction_of_auxiliary_bounds (Λ.Q f).coe_nonneg

theorem exists_tendsto_orbit_parameter (η : TranscendentalParameter Λ M) : ∃ (f : ℕ → ℕ) (c : ℕ → FixedPairDecomposition M), Tendsto f atTop atTop ∧
    Tendsto (fun n => (c n).backward_orbit_parameter Λ (f n)) atTop (𝓝 η) := by
  choose f hf c _ mab_100 _ using fun n : ℕ => η.exists_eventual_residue_bound η (Nat.one_div_pos_of_nat (n := n)) n
  refine ⟨f, c, tendsto_atTop_mono hf tendsto_id, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm _ _).trans_le (mab_100 n))
    tendsto_one_div_add_atTop_nhds_zero_nat

theorem orbit_weight_limit_bound {h : TranscendentalParameter Λ M} (hh : Tendsto (cont_diff_at_complex_linear_apply Λ N z) atTop (𝓝 h)) (h2 : 2 ≤ N.card) {s : OnePoint K}
    (hs : s ∉ N) {x : BoundedLieFiltration M} (hx : Tendsto (backward_orbit_weight Λ N z s) atTop (𝓝 x)) {ξ : ℝ≥0} (hξ : (N.card : ℝ) - 2 ≤ ξ)
    (h0 : ξ ≠ 0) (η : TranscendentalParameter Λ M) : matrix_family_bilinear_form h η / ξ ≤ TranscendentalParameter.estimate_of_single_depth_weight s (ξ⁻¹ • x) η := by
  obtain ⟨f, c, hf, hc⟩ := exists_tendsto_orbit_parameter Λ η
  have scaled_pair_sum : Tendsto (fun n => ξ⁻¹ • backward_orbit_weight Λ N z s (f n)) atTop (𝓝 (ξ⁻¹ • x)) :=
    Tendsto.comp (g := fun p : ℝ≥0 × BoundedLieFiltration M => p.1 • p.2) (MetricCone.continuous_smul_apply.tendsto (ξ⁻¹, x))
      (tendsto_const_nhds.prodMk_nhds (hx.comp hf))
  exact le_of_tendsto_of_tendsto' ((weighted_atlas_transform.PolynomialMeasures_2.tendsto_bilinear_form_1 (hh.comp hf) hc).div_const _) (weighted_atlas_transform.PolynomialMeasures_2.tendsto_single_depth_weight s scaled_pair_sum hc)
    fun n => scaled_orbit_weight_estimate Λ N z h2 hs hξ h0 (f n) (c n)

end PolynomialMeasures_2
end Ari_102.PrimeLocalAnalysis
