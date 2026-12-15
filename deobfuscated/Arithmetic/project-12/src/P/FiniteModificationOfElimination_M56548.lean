module
public import P.TendstoCenteredValueLog_M32373

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.Pri_101.PrimeResidueMeasure_1
open MetricCone PrimeLocalAnalysis
variable {p m : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {D : CommonMeasureFamily W} {X Y : characteristic_locus → ZMod (p ^ (m + 1))}
  (hE : siegel_uniformization_1 (exi_114 X Y))
include hE

theorem exists_equivalent_residue_data {x x' y y' : ReductionCompatible W (m + 1)} (hx : ∀ E, siegel_uniformization_1 E → x E = x' E) (hy : ∀ E, siegel_uniformization_1 E → y E = y' E) :
    reduction_pair_map x y X Y = reduction_pair_map x' y' X Y ∧ residue_endpoint_data x y X Y = residue_endpoint_data x' y' X Y ∧ ∀ s, paired_residue_value_1 x y X Y s = paired_residue_value_1 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  have hS := (uniform_pair_iff.1 (uniformization_add_left hE)).1
  refine ⟨?_, ?_, fun s => ?_⟩
  · rw [reduction_pair_map, reduction_pair_map, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [residue_endpoint_data, residue_endpoint_data, hx X hX, hx Y hY, hy Y hY, hx _ hS]
  · rw [paired_residue_value_1, paired_residue_value_1, hx X hX, hx Y hY, hy Y hY, hx _ (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 hE _)).1]

variable [W.IsDense] (S : DerivationEmbeddingInvariance D) {η l : ℝ}

theorem finite_modification_of_elimination (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) :
    linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y) = linear_relation_space p (projective_residue_finset p) (projective_reduction_family S (tendsto_centered_value_log η l) X Y) ∧
      ∀ s : ZMod p, dist (finite_point_modification p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y) (exists_intermediate_field_with_indep_generators p s)) (weighted_residue_average S (tendsto_centered_value_log η l) X Y s) ^ 2 ≤
        2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  obtain ⟨L⟩ := exists_additive_lp_isometry (D := D) h
  have top : ∀ E, siegel_uniformization_1 E → S.G (tendsto_centered_value_log η l) (m + 1) (m + 1) E = ReductionCompatible.mul (lo η l).toNNReal (L.G (m + 1)) E :=
    fun E hE => by rw [S.eisenstein_series_scale (residue_comparison_of_window_subset hI) _ le_rfl hE, S.diagonal_eq_partition, S.link η l h hI L _ E hE]
  have low : ∀ E, siegel_uniformization_1 E → S.G (tendsto_centered_value_log η l) (m + 1) m E = ReductionCompatible.mul (lo η l).toNNReal ((L.G m).up (m + 1)) E :=
    fun E hE => (S.eisenstein_series_scale (residue_comparison_of_window_subset hI) _ m.le_succ hE).trans
      (congrArg _ (S.link η l h hI L m _ (hE.comp (residue_map_of_le m.le_succ))))
  obtain ⟨eA, eB, polynomial_eval_at_point⟩ := exists_equivalent_residue_data hE top low
  simp only [projective_filtration_family, projective_reduction_family, weighted_residue_average, eA, eB, polynomial_eval_at_point]
  exact prime_local_elimination h L m hE

variable {ξ : scalar_extension_condition_1 p W.M} (s : ZMod p)

theorem relation_space_cauchy_schwarz (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) {t : ℝ} (ht : 0 < t) (mem_base_of_mem_dvr_localizations : t ≤ 1) (hη : η ≤ t ^ 2)
    (test : isi_100 (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ξ) :
    (8 * m + 5 - (12 * isi_100 ξ + 8) * t) * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) ≤
      matrix_family_bilinear_form (ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (weighted_residue_average S (tendsto_centered_value_log η l) X Y s) := by
  have fib := test.trans (weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization _ _ (exists_intermediate_field_with_indep_generators p s))
  rw [finite_modification_invariant p _ _ (exists_intermediate_field_with_indep_generators p s), finite_fiber_map_eq_modification] at fib
  have mab_100 := (finite_modification_of_elimination hE S h hI).2 s
  obtain ⟨e₁, e₂⟩ := linear_coefficient_le_profile_pairing h ht mem_base_of_mem_dvr_localizations hη
  have key := bilinear_form_lower_bound fib le_rfl (y := weighted_residue_average S (tendsto_centered_value_log η l) X Y s)
  rw [norm_sq_eq_prime_pairing_mul S hE ((residue_comparison_of_window_subset hI).smul _), weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1] at key
  have lin := mul_le_mul_of_nonneg_left ((Real.le_sqrt_of_sq_le mab_100).trans e₁) (matrix_norm_nonneg ξ)
  linarith

theorem projective_filtration_relation_bound {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ ima_100 p)
    (test : ∀ η l, PrimeLocalAnalysis.HomogeneousEliminationData p η l → exists_group_factorization η l ⊆ U →
      isi_100 (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ξ) :
    (8 * m + 5) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤ matrix_family_bilinear_form (ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (weighted_residue_average S (recursive_weight_bound U) X Y s) := by
  have pf := residue_comparison_of_measurable_subset hU.measurableSet hI
  have one : (1 : ℝ) ≤ 8 * m + 5 := by linarith [m.cast_nonneg (α := ℝ)]
  have h_loc_24935 := matrix_norm_nonneg ξ
  rw [← norm_sq_eq_prime_pairing_mul S hE pf s]
  refine bilinear_bound_transfer (8 * m + 5 + (12 * isi_100 ξ + 8)) fun t ht mem_base_of_mem_dvr_localizations => ?_
  obtain ⟨η, Λ, hη, product_differential_height, sub, mab_100⟩ := exists_window_approximation_on_cone S.meromorphic_data hU hI (pow_pos ht 2)
  have valuation_power_comparison : ∀ l ∈ Λ, InseparableResidueComparison p (tendsto_centered_value_log η l) := fun l hl => (residue_comparison_of_window_subset ((sub l hl).trans hI)).smul _
  refine ⟨weighted_residue_average S (∑ l ∈ Λ, tendsto_centered_value_log η l) X Y s, ?_, ?_⟩
  · refine le_trans (b := (8 * m + 5) * t) (abs_le_of_sq_le_sq' ?_ (by positivity)).2
      (mul_le_mul_of_nonneg_right (by linarith) ht.le)
    rw [dist_comm, weighted_residue_average_sq_identity S hE pf (InseparableResidueComparison.pol_100 valuation_power_comparison), mul_pow]
    exact mul_le_mul (le_self_pow₀ one two_ne_zero) mab_100.le
      (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _)
  · have sum := (Finset.sum_le_sum fun l hl => relation_space_cauchy_schwarz hE S s (product_differential_height.par l hl) ((sub l hl).trans hI) ht mem_base_of_mem_dvr_localizations hη.le
      (test η l (product_differential_height.par l hl) (sub l hl))).trans (sum_bilinear_form_le_of_residue_average S hE valuation_power_comparison s _)
    rw [← Finset.mul_sum, ← pairing_sum_eq_sum_self_pairings product_differential_height fun l hl => (sub l hl).trans hI] at sum
    rw [norm_sq_eq_prime_pairing_mul S hE (InseparableResidueComparison.pol_100 valuation_power_comparison), ← mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (MeasureTheory.integral_nonneg fun _ => by positivity)) sum
    have : 0 ≤ (12 * isi_100 ξ + 8) * t := by positivity
    nlinarith [mul_le_mul_of_nonneg_left one this, mul_nonneg (sq_nonneg (8 * m + 5 : ℝ)) ht.le]

end Ari_102.Pri_101.PrimeResidueMeasure_1
