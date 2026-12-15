module
public import P.InnerProductBoundComm_M37865
public import P.InterlacedProfileEstimate_M26377
public import P.BoundedParameterSetFamily_M14013
public import P.AggregateProfileBound_M90746
public import P.BoundedProjectiveResidueWeight_M44331
public import P.ExistsRescaledParameterBounds_M77223
public import P.ExistsExponentialCountingParameters_M52070
public import P.DenMulMatrixEqOne_M29024
public import P.EventFunctionalMono_M01722
public import P.DistProjectiveResidueWeightLe_M43613

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

private theorem family_bound_smul {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

omit [W.IsDense] in
private theorem filtration_increments_congr {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ ima_100 p, a m μ = b m μ) (E : characteristic_locus → ZMod (p ^ n)) :
    sum_filtration_increments S n a E = sum_filtration_increments S n b E := by
  unfold sum_filtration_increments
  congr 1
  funext m
  congr 1
  funext μ
  simp only [com_125.mat_100, Set.indicator]
  split_ifs with hμ
  · simp [h m μ hμ, h (m + 1) μ hμ]
  · rfl

omit [W.IsDense] in
private theorem projective_residue_weight_congr_2 {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ ima_100 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ ima_100 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n a c E₁ E₂ v = projective_residue_weight S n b e E₁ E₂ v := by
  have h1 : sum_filtration_increments S n a = sum_filtration_increments S n b := funext (filtration_increments_congr S hab)
  have h2 : sum_filtration_increments S n c = sum_filtration_increments S n e := funext (filtration_increments_congr S hce)
  simp only [projective_residue_weight, h1, h2]

private theorem projective_residue_weight_smul {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (t : ℝ≥0) (v : OnePoint (ZMod p)) : projective_residue_weight S n (t • a) (t • c) E₁ E₂ v = t • projective_residue_weight S n a c E₁ E₂ v := by
  have hl := (uniformization_projective_transform (p := p) hE v).1
  simp only [projective_residue_weight, scaled_pair_sum]
  rw [sum_filtration_increments_smul S ha t hl.exists_level_three_translate, sum_filtration_increments_smul S hc t hl.snd, MetricCone.smul_metric_cone_box]

theorem weight_comparison_of_disjunction (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Indep (exi_114 E₁ E₂) Z) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, bou_100 Z (y v)) (s : OnePoint (ZMod p)) :
    real_place_factor p N (fun v => projective_residue_weight S n a c E₁ E₂ v ⊞₂ y v) s =
      (N.card : ℝ≥0) • projective_residue_weight S n (a - combined_scale_bound N.card a c) (c + combined_scale_bound N.card a c) E₁ E₂ s ⊞₂ real_place_factor p N y s := by
  have hw := projective_interlacing_distance_bound S hW (a := fun _ => a) (c := fun _ => c) (fun _ => ha) (fun _ => hc) (fun _ => hac)
    hk hE int_109 hy s
  obtain ⟨h0, hAC⟩ := prime_measure_profile_comparison (N := N) hW ha hc hac hk hd
  rw [h0] at hw
  have h2 := le_antisymm hw (sq_nonneg _)
  rw [pow_eq_zero_iff two_ne_zero, dist_eq_zero] at h2
  rw [h2]
  congr 1
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_arg_1200
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rw [h_arg_1200]
    exact_mod_cast (by omega : N.card ≠ 0)
  have hA := nonnegative_bound_combine (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := aggregate_profile_bound (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have eA : combine_point_weights N (fun _ => a) (fun _ => c) = k • (k⁻¹ • combine_point_weights N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ matrix_comparison_of_local_data, one_smul]
  have assemble_modular_levels : aggregate_projective_profiles N (fun _ => a) (fun _ => c) = k • (k⁻¹ • aggregate_projective_profiles N (fun _ => a) (fun _ => c)) := by
    rw [smul_smul, mul_inv_cancel₀ matrix_comparison_of_local_data, one_smul]
  rw [eA, assemble_modular_levels, projective_residue_weight_smul S (family_bound_smul hA _) (family_bound_smul hC _) hE]
  congr 1
  refine projective_residue_weight_congr_2 S (fun m μ hμ => ?_) (fun m μ hμ => ?_) s
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply]
    rw [(hAC m μ hμ).1, ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]
  · simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply]
    rw [(hAC m μ hμ).2, ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]

omit [W.IsDense] in
private theorem inner_product_of_square_identity {a b c e t : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c)
    (he : nonnegative_function_family_bound n e)
    (h : ∀ i, ∀ μ ∈ ima_100 p, ((b i μ : ℝ) - a i μ) ^ 2 + ((e i μ : ℝ) - c i μ) ^ 2 = 2 * (t i μ : ℝ) ^ 2) :
    sum_100 p n b b + sum_100 p n e e + (sum_100 p n a a + sum_100 p n c c) - 2 * (sum_100 p n b a + sum_100 p n e c) =
      2 * sum_100 p n t t := by
  simp only [sum_100, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_loc_22219 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) hb i).1 (residue_comparison_of_bound (p := p) hb i).1
  have h_loc_21523 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) he i).1 (residue_comparison_of_bound (p := p) he i).1
  have h_loc_14468 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) ha i).1 (residue_comparison_of_bound (p := p) ha i).1
  have h_loc_14602 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) hc i).1 (residue_comparison_of_bound (p := p) hc i).1
  have h_loc_5389 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) hb i).1 (residue_comparison_of_bound (p := p) ha i).1
  have h_loc_3356 := den_mul_matrix_eq_one (residue_comparison_of_bound (p := p) he i).1 (residue_comparison_of_bound (p := p) hc i).1
  simp only [pri_101]
  have sublattice_degree_inequalities : Integrable (fun μ => (mat_100 p (b i) μ : ℝ) * mat_100 p (b i) μ + (mat_100 p (e i) μ : ℝ) * mat_100 p (e i) μ)
      (rea_101 p) := h_loc_22219.add h_loc_21523
  have two_mul_I_ne_zero : Integrable (fun μ => (mat_100 p (a i) μ : ℝ) * mat_100 p (a i) μ + (mat_100 p (c i) μ : ℝ) * mat_100 p (c i) μ)
      (rea_101 p) := h_loc_14468.add h_loc_14602
  have modular_matrix_family : Integrable (fun μ => (mat_100 p (b i) μ : ℝ) * mat_100 p (a i) μ + (mat_100 p (e i) μ : ℝ) * mat_100 p (c i) μ)
      (rea_101 p) := h_loc_5389.add h_loc_3356
  have h_integrable_88 : Integrable (fun μ => ((mat_100 p (b i) μ : ℝ) * mat_100 p (b i) μ + (mat_100 p (e i) μ : ℝ) * mat_100 p (e i) μ) +
      ((mat_100 p (a i) μ : ℝ) * mat_100 p (a i) μ + (mat_100 p (c i) μ : ℝ) * mat_100 p (c i) μ)) (rea_101 p) := sublattice_degree_inequalities.add two_mul_I_ne_zero
  have h_integrable_40 : Integrable (fun μ => 2 * ((mat_100 p (b i) μ : ℝ) * mat_100 p (a i) μ + (mat_100 p (e i) μ : ℝ) * mat_100 p (c i) μ))
      (rea_101 p) := modular_matrix_family.const_mul 2
  rw [← integral_add h_loc_22219 h_loc_21523, ← integral_add h_loc_14468 h_loc_14602, ← integral_add sublattice_degree_inequalities two_mul_I_ne_zero, ← integral_add h_loc_5389 h_loc_3356,
    ← integral_const_mul, ← integral_sub h_integrable_88 h_integrable_40, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    linear_combination h i μ hμ
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

theorem aggregate_profiles_comparison (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    dist (real_place_factor p N (fun v => projective_residue_weight S n a c E₁ E₂ v) s) ((N.card : ℝ≥0) • projective_residue_weight S n a c E₁ E₂ s) ^ 2 ≤
      2 * N.card ^ 2 * sum_100 p n (combined_scale_bound N.card a c) (combined_scale_bound N.card a c) := by
  have int_109 : Indep (exi_114 E₁ E₂) (fun _ : characteristic_locus => ()) := ResidueSums.indep_const_of_loc hE.1
  have hy : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [MetricCone.nnreal_zero_smul] using h
  have hs := weight_comparison_of_disjunction S hW ha hc hac hk hd hE int_109 hy s
  simp only [MetricCone.box_zero_eq_top, ContinuousMeasureTheory_1.finite_point_modification_zero_1] at hs
  rw [hs, MetricCone.dist_smul_smul, mul_pow]
  set k : ℝ≥0 := (N.card : ℝ≥0) with h_arg_1200
  set t := combined_scale_bound N.card a c with h_arg_10601
  have matrix_comparison_of_local_data : k ≠ 0 := by
    rw [h_arg_1200]
    exact_mod_cast (by omega : N.card ≠ 0)
  obtain ⟨-, hAC⟩ := prime_measure_profile_comparison (N := N) hW ha hc hac hk hd
  have hA := nonnegative_bound_combine (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  have hC := aggregate_profile_bound (N := N) (a := fun _ => a) (c := fun _ => c) hW (fun _ => ha) (fun _ => hc) (fun _ => hac)
  set b₁ := k⁻¹ • combine_point_weights N (fun _ => a) (fun _ => c) with hb₁
  set b₂ := k⁻¹ • aggregate_projective_profiles N (fun _ => a) (fun _ => c) with hb₂
  have hB₁ : nonnegative_function_family_bound n b₁ := family_bound_smul hA _
  have hB₂ : nonnegative_function_family_bound n b₂ := family_bound_smul hC _
  have e₁ : ∀ i, ∀ μ ∈ ima_100 p, b₁ i μ = a i μ - t i μ := fun i μ hμ => by
    simp only [hb₁, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).1, ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]
  have e₂ : ∀ i, ∀ μ ∈ ima_100 p, b₂ i μ = c i μ + t i μ := fun i μ hμ => by
    simp only [hb₂, Pi.smul_apply, smul_eq_mul]
    rw [(hAC i μ hμ).2, ← mul_assoc, inv_mul_cancel₀ matrix_comparison_of_local_data, one_mul]
  have hcard : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have weight_difference_bound : ∀ i, ∀ μ ∈ ima_100 p, (c i μ : ℝ) + t i μ + t i μ ≤ a i μ := fun i μ hμ => by
    have hμ0 : 0 < μ := lt_trans one_pos (PrimeSampling.one_lt_parameter hW hμ)
    simp only [h_arg_10601, combined_scale_bound]
    split_ifs with heq
    · simp only [NNReal.coe_zero, add_zero]
      exact_mod_cast (hac i μ hμ).1
    · rcases hd i μ hμ with h | ⟨h1, -⟩
      · exact absurd h heq
      · have ht : ((μ.toNNReal / (N.card : ℝ≥0) : ℝ≥0) : ℝ) = μ / N.card := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        rw [ht]
        have : 2 * μ / N.card = μ / N.card + μ / N.card := by ring
        linarith
  have e₁' : ∀ i, ∀ μ ∈ ima_100 p, (b₁ i μ : ℝ) = a i μ - t i μ := fun i μ hμ => by
    rw [e₁ i μ hμ, NNReal.coe_sub]
    have := weight_difference_bound i μ hμ
    have h0 : (0 : ℝ) ≤ c i μ := NNReal.coe_nonneg _
    exact_mod_cast (by linarith : (t i μ : ℝ) ≤ a i μ)
  have e₂' : ∀ i, ∀ μ ∈ ima_100 p, (b₂ i μ : ℝ) = c i μ + t i μ := fun i μ hμ => by
    rw [e₂ i μ hμ, NNReal.coe_add]
  have h21 : ∀ i, ∀ μ ∈ ima_100 p, b₂ i μ ≤ b₁ i μ := fun i μ hμ => by
    rw [← NNReal.coe_le_coe, e₁' i μ hμ, e₂' i μ hμ]
    linarith [weight_difference_bound i μ hμ]
  have hca : ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ := fun i μ hμ => (hac i μ hμ).1
  have hX : projective_residue_weight S n (a - t) (c + t) E₁ E₂ s = projective_residue_weight S n b₁ b₂ E₁ E₂ s :=
    projective_residue_weight_congr_2 S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, modular_estimate_of_domination S hB₁ hB₁ hB₂ hB₂ h21 h21 hE,
    modular_estimate_of_domination S ha ha hc hc hca hca hE, modular_estimate_of_domination S hB₁ ha hB₂ hc h21 hca hE]
  have key := inner_product_of_square_identity (t := t) ha hB₁ hc hB₂ fun i μ hμ => by
    rw [e₁' i μ hμ, e₂' i μ hμ]
    ring
  rw [key]
  have valuation_condition_of_analytic_hypotheses : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_arg_1200]
  rw [valuation_condition_of_analytic_hypotheses]
  ring_nf
  exact le_rfl

end com_125.Cone
