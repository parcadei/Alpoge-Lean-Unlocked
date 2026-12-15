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

theorem exists_equivalent_residue_data {x x' y y' : ReductionCompatible W (m + 1)} (hx : ∀ E, siegel_uniformization_1 E → x E = x' E)
    (hy : ∀ E, siegel_uniformization_1 E → y E = y' E) : reduction_pair_map x y X Y = reduction_pair_map x' y' X Y ∧
      residue_endpoint_data x y X Y = residue_endpoint_data x' y' X Y ∧ ∀ s, paired_residue_value_1 x y X Y s = paired_residue_value_1 x' y' X Y s := by
  obtain ⟨hX, hY, -⟩ := uniform_pair_iff.1 hE
  simp [reduction_pair_map, residue_endpoint_data, paired_residue_value_1, hx X hX, hx Y hY, hx _ (uniform_pair_iff.1 (uniformization_add_left hE)).1, hy Y hY,
    fun c => hx _ (uniform_pair_iff.1 (PrimeResidueMeasures.uniformization_shear_1 hE c)).1]

variable [W.IsDense] (S : DerivationEmbeddingInvariance D) {η l : ℝ}

theorem finite_modification_of_elimination (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) :
    linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y) = linear_relation_space p (projective_residue_finset p) (projective_reduction_family S (tendsto_centered_value_log η l) X Y) ∧
      ∀ s : ZMod p, dist (finite_point_modification p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y) (exists_intermediate_field_with_indep_generators p s))
        (weighted_residue_average S (tendsto_centered_value_log η l) X Y s) ^ 2 ≤ 2 * (η * l) ^ 2 * det_scaled_evaluations_eq_smul η := by
  obtain ⟨L⟩ := exists_additive_lp_isometry (D := D) h
  have G := fun j (hj : j ≤ m + 1) E (hle_121 : siegel_uniformization_1 E) =>
    (S.eisenstein_series_scale (residue_comparison_of_window_subset hI) (lo η l).toNNReal hj hle_121).trans
    (congrArg _ (S.link η l h hI L j _ (hle_121.comp (residue_map_of_le hj))))
  obtain ⟨a, b, c⟩ := exists_equivalent_residue_data hE (fun E hle_121 => (G _ le_rfl E hle_121).trans (by
    rw [show dist_le_of_rare_residue_error p (m + 1) ∘ E = E from funext fun _ => residue_comp_self _])) (G m m.le_succ)
  simpa only [projective_filtration_family, projective_reduction_family, weighted_residue_average, a, b, c] using prime_local_elimination h L m hE

variable {ξ : scalar_extension_condition_1 p W.M} (s : ZMod p)

theorem relation_space_cauchy_schwarz (h : PrimeLocalAnalysis.HomogeneousEliminationData p η l) (hI : exists_group_factorization η l ⊆ ima_100 p) {t : ℝ} (ht : 0 < t)
    (mem_base_of_mem_dvr_localizations : t ≤ 1) (hη : η ≤ t ^ 2) (test : isi_100 (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ^ 2 ≤
      matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ξ) :
    (8 * m + 5 - (12 * isi_100 ξ + 8) * t) * pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) ≤
      matrix_family_bilinear_form (ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (weighted_residue_average S (tendsto_centered_value_log η l) X Y s) := by
  have n := (finite_modification_of_elimination hE S h hI).2 s
  have e := linear_coefficient_le_profile_pairing h ht mem_base_of_mem_dvr_localizations hη
  have k := bilinear_form_lower_bound (u := ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (by
    rw [← finite_fiber_map_eq_modification, weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1]; exact test.trans (weighted_atlas_transform.TranscendentalParameter.bilinear_form_le_specialization _ _ _))
    ((le_abs_self _).trans (Real.abs_le_sqrt n))
  rw [weighted_atlas_transform.TranscendentalParameter.integrality_invariant_under_modification_1, norm_sq_eq_prime_pairing_mul S hE ((residue_comparison_of_window_subset hI).smul _), Real.sq_sqrt ((sq_nonneg _).trans n)] at k
  nlinarith [mul_le_mul_of_nonneg_left e.1 (matrix_norm_nonneg ξ), e.2]

theorem projective_filtration_relation_bound {U : Set ℝ} (hU : IsOpen U) (hI : U ⊆ ima_100 p)
    (test : ∀ η l, PrimeLocalAnalysis.HomogeneousEliminationData p η l → exists_group_factorization η l ⊆ U → isi_100 (linear_relation_space p (projective_residue_finset p)
      (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ^ 2 ≤ matrix_family_bilinear_form (linear_relation_space p (projective_residue_finset p) (projective_filtration_family S (tendsto_centered_value_log η l) X Y)) ξ) :
    (8 * m + 5) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤ matrix_family_bilinear_form (ξ.exi_113 (exists_intermediate_field_with_indep_generators p s)) (weighted_residue_average S (recursive_weight_bound U) X Y s) := by
  have function_subring_on := residue_comparison_of_measurable_subset hU.measurableSet hI
  have hm : (1 : ℝ) ≤ 8 * m + 5 := by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have c1 : 1 ≤ 12 * isi_100 ξ + 8 := by linarith [matrix_norm_nonneg ξ]
  rw [← norm_sq_eq_prime_pairing_mul S hE function_subring_on s]
  refine bilinear_bound_transfer (12 * isi_100 ξ + 8) fun t ht mem_base_of_mem_dvr_localizations => ?_
  obtain ⟨η, Λ, e, hΛ, hW, hd⟩ := exists_window_approximation_on_cone S.meromorphic_data hU hI (ε := t ^ 2 / (8 * m + 5)) (by positivity)
  have hI' := fun l hl => (hW l hl).trans hI
  have pf : ∀ l ∈ Λ, InseparableResidueComparison p (tendsto_centered_value_log η l) := fun l hl => (residue_comparison_of_window_subset (hI' l hl)).smul _
  refine ⟨weighted_residue_average S (∑ l ∈ Λ, tendsto_centered_value_log η l) X Y s,
    (lt_of_pow_lt_pow_left₀ 2 ht.le ?_).le.trans (le_mul_of_one_le_left ht.le c1), ?_⟩
  · rw [dist_comm, weighted_residue_average_sq_identity S hE function_subring_on (InseparableResidueComparison.pol_100 pf) s]
    exact (mul_lt_mul_of_pos_left hd (by positivity)).trans_eq (by field_simp)
  · rw [norm_sq_eq_prime_pairing_mul S hE (InseparableResidueComparison.pol_100 pf), pairing_sum_eq_sum_self_pairings hΛ hI']
    have sum := (Finset.sum_le_sum fun l hl => relation_space_cauchy_schwarz hE S s (hΛ.par l hl) (hI' l hl) ht mem_base_of_mem_dvr_localizations
      (e.le.trans (div_le_self (sq_nonneg t) hm)) (test η l (hΛ.par l hl) (hW l hl))).trans
      (sum_bilinear_form_le_of_residue_average S hE pf s _)
    rw [← Finset.mul_sum] at sum
    have P0 : 0 ≤ ∑ l ∈ Λ, pri_101 p (tendsto_centered_value_log η l) (tendsto_centered_value_log η l) :=
      Finset.sum_nonneg fun l _ => MeasureTheory.integral_nonneg fun _ => by positivity
    nlinarith [mul_nonneg (mul_nonneg (zero_le_one.trans c1) ht.le) P0]

end Ari_102.Pri_101.PrimeResidueMeasure_1
