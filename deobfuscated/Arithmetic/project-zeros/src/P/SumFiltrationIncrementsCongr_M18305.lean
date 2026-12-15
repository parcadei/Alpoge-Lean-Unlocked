module
public import P.PrimeWeightBoundOfInterlacing_M35826
public import P.NonnegativeFamilyBoundAdd_M59085

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.BlockNormalForm.ModularIntegrability
open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

omit [W.IsDense] in
theorem sum_filtration_increments_congr {a b : ℕ → ℝ → ℝ≥0} (h : ∀ m, ∀ μ ∈ ima_100 p, a m μ = b m μ) (E : characteristic_locus → ZMod (p ^ n)) :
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
theorem projective_residue_weight_congr {a b c e : ℕ → ℝ → ℝ≥0} (hab : ∀ m, ∀ μ ∈ ima_100 p, a m μ = b m μ)
    (hce : ∀ m, ∀ μ ∈ ima_100 p, c m μ = e m μ) (v : OnePoint (ZMod p)) :
    projective_residue_weight S n a c E₁ E₂ v = projective_residue_weight S n b e E₁ E₂ v := by
  have h1 : sum_filtration_increments S n a = sum_filtration_increments S n b := funext (sum_filtration_increments_congr S hab)
  have h2 : sum_filtration_increments S n c = sum_filtration_increments S n e := funext (sum_filtration_increments_congr S hce)
  simp only [projective_residue_weight, h1, h2]

theorem integral_product_estimate {m : Measure ℝ} {A C B₁ B₂ T F : ℝ → ℝ} (κ : ℝ)
    (h_loc_18478 : Integrable (fun μ => A μ * A μ) m) (h_loc_12429 : Integrable (fun μ => C μ * C μ) m)
    (hB₁ : Integrable (fun μ => B₁ μ * B₁ μ) m) (hB₂ : Integrable (fun μ => B₂ μ * B₂ μ) m)
    (h_loc_10516 : Integrable (fun μ => T μ * T μ) m) (hF : Integrable F m)
    (h : ∀ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) =
      κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) :
    κ ^ 2 * ((∫ μ, B₁ μ * B₁ μ ∂m) + ∫ μ, B₂ μ * B₂ μ ∂m) =
      κ ^ 2 * ((∫ μ, A μ * A μ ∂m) + ∫ μ, C μ * C μ ∂m) - 2 * κ * (∫ μ, F μ ∂m) +
        2 * κ ^ 2 * ∫ μ, T μ * T μ ∂m := by
  have e : ∫ μ, κ ^ 2 * (B₁ μ * B₁ μ + B₂ μ * B₂ μ) ∂m =
      ∫ μ, (κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ + 2 * κ ^ 2 * (T μ * T μ)) ∂m :=
    integral_congr_ae (Filter.Eventually.of_forall h)
  have ist_101 : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ)) m := (h_loc_18478.add h_loc_12429).const_mul _
  have ite_101 : Integrable (fun μ => 2 * κ * F μ) m := hF.const_mul _
  have one_le_secondary_scale : Integrable (fun μ => κ ^ 2 * (A μ * A μ + C μ * C μ) - 2 * κ * F μ) m := ist_101.sub ite_101
  have ite_102 : Integrable (fun μ => 2 * κ ^ 2 * (T μ * T μ)) m := h_loc_10516.const_mul _
  rw [integral_add one_le_secondary_scale ite_102, integral_sub ist_101 ite_101] at e
  simp only [integral_const_mul] at e
  rw [integral_add hB₁ hB₂, integral_add h_loc_18478 h_loc_12429] at e
  linear_combination e

omit [W.IsDense] in
theorem nonnegative_smul {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) t.2
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) t.2
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem projective_prime_weight_estimate (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (N : Finset (OnePoint (ZMod p)))
    (hk : 3 ≤ N.card)
    (hd : ∀ m, ∀ μ ∈ ima_100 p, a m μ = c m μ ∨ (2 * μ / N.card ≤ (a m μ : ℝ) - c m μ ∧ (a m μ : ℝ) - c m μ ≤ μ))
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 (real_place_factor p N (fun v => projective_residue_weight S n a c E₁ E₂ v) s) ^ 2 =
      (N.card : ℝ) ^ 2 * prime_power_comparison p n a c - 2 * N.card * prime_power_weight_bound_1 p n a c +
        2 * (N.card : ℝ) ^ 2 * sum_100 p n (combined_scale_bound N.card a c) (combined_scale_bound N.card a c) := by
  have int_109 : Indep (exi_114 E₁ E₂) (fun _ : characteristic_locus => ()) := ResidueSums.indep_const_of_loc hE.1
  have hy : ∀ v ∈ N, bou_100 (fun _ : characteristic_locus => ()) ((fun _ => (0 : W.M.F)) v) := fun _ _ => by
    intro g _
    have h := smul_comm g (0 : ℝ≥0) (0 : W.M.F)
    simpa only [MetricCone.nnreal_zero_smul] using h
  have hs := weight_comparison_of_disjunction S hW ha hc hac hk hd hE int_109 hy s
  simp only [MetricCone.box_zero_eq_top, ContinuousMeasureTheory_1.finite_point_modification_zero_1] at hs
  rw [hs, MetricCone.gauss_valuation_smul, mul_pow]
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
  have hB₁ : nonnegative_function_family_bound n b₁ := nonnegative_smul hA _
  have hB₂ : nonnegative_function_family_bound n b₂ := nonnegative_smul hC _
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
  have hX : projective_residue_weight S n (a - t) (c + t) E₁ E₂ s = projective_residue_weight S n b₁ b₂ E₁ E₂ s :=
    projective_residue_weight_congr S (fun i μ hμ => (e₁ i μ hμ).symm) (fun i μ hμ => (e₂ i μ hμ).symm) s
  rw [hX, FixedPairDecomposition.quadratic_form_add_of_orthogonal S hB₁ hB₂ hE s]
  have valuation_condition_of_analytic_hypotheses : ((k : ℝ)) ^ 2 = (N.card : ℝ) ^ 2 := by simp [h_arg_1200]
  rw [valuation_condition_of_analytic_hypotheses]
  simp only [prime_power_comparison, prime_power_weight_bound_1, sum_100, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hT : ∀ μ, (com_125.mat_100 p (b₁ i) μ : ℝ) = com_125.mat_100 p (a i) μ - com_125.mat_100 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      exact e₁' i μ hμ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have hT₂ : ∀ μ, (com_125.mat_100 p (b₂ i) μ : ℝ) = com_125.mat_100 p (c i) μ + com_125.mat_100 p (t i) μ := fun μ => by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
      exact e₂' i μ hμ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have hF : ∀ μ, (ima_100 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ =
      (N.card : ℝ) * com_125.mat_100 p (t i) μ * (com_125.mat_100 p (a i) μ - com_125.mat_100 p (c i) μ) := fun μ => by
    by_cases hμ : μ ∈ ima_100 p
    · have hμ0 : 0 < μ := lt_trans one_pos (PrimeSampling.one_lt_parameter hW hμ)
      simp only [com_125.mat_100, Set.indicator_of_mem hμ, h_arg_10601, combined_scale_bound]
      split_ifs with heq
      · simp [heq]
      · rw [NNReal.coe_div, Real.coe_toNNReal _ hμ0.le, NNReal.coe_natCast]
        have hc0 : (N.card : ℝ) ≠ 0 := hcard.ne'
        rw [show (N.card : ℝ) * (μ / N.card) = μ by field_simp]
        ring
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have pa := (residue_comparison_of_bound (p := p) ha i).1
  have pc := (residue_comparison_of_bound (p := p) hc i).1
  have pb₁ := (residue_comparison_of_bound (p := p) hB₁ i).1
  have pb₂ := (residue_comparison_of_bound (p := p) hB₂ i).1
  have h_loc_14468 := den_mul_matrix_eq_one pa pa
  have h_loc_14602 := den_mul_matrix_eq_one pc pc
  have h_loc_22112 := den_mul_matrix_eq_one pb₁ pb₁
  have h_loc_19393 := den_mul_matrix_eq_one pb₂ pb₂
  have h_loc_19567 := den_mul_matrix_eq_one pa pb₁
  have h_loc_22761 := den_mul_matrix_eq_one pa pc
  have h_loc_5389 := den_mul_matrix_eq_one pb₁ pa
  have h_loc_10159 := den_mul_matrix_eq_one pb₁ pc
  have h_integrable_73 : Integrable (fun μ => (com_125.mat_100 p (t i) μ : ℝ) * com_125.mat_100 p (t i) μ) (rea_101 p) := by
    refine ((h_loc_14468.sub (h_loc_19567.const_mul 2)).add h_loc_22112).congr (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hT μ]
    ring
  have h_loc_19442 : Integrable (fun μ => (ima_100 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ) (rea_101 p) := by
    refine ((((h_loc_14468.sub h_loc_22761).sub h_loc_5389).add h_loc_10159).const_mul (N.card : ℝ)).congr
      (Filter.Eventually.of_forall fun μ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hF μ, hT μ]
    ring
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, (N.card : ℝ) ^ 2 * ((com_125.mat_100 p (b₁ i) μ : ℝ) * com_125.mat_100 p (b₁ i) μ +
      (com_125.mat_100 p (b₂ i) μ : ℝ) * com_125.mat_100 p (b₂ i) μ) =
      (N.card : ℝ) ^ 2 * ((com_125.mat_100 p (a i) μ : ℝ) * com_125.mat_100 p (a i) μ + (com_125.mat_100 p (c i) μ : ℝ) * com_125.mat_100 p (c i) μ) -
        2 * N.card * (ima_100 p).indicator (fun μ => ((a i μ : ℝ) - c i μ) * μ) μ +
        2 * (N.card : ℝ) ^ 2 * ((com_125.mat_100 p (t i) μ : ℝ) * com_125.mat_100 p (t i) μ) := fun μ => by
    rw [hT μ, hT₂ μ, hF μ]
    ring
  have key := integral_product_estimate (m := rea_101 p) (N.card : ℝ) h_loc_14468 h_loc_14602 h_loc_22112 h_loc_19393 h_integrable_73 h_loc_19442 exists_ad_nilpotent_eigenvector_of_row_pairings
  rw [← integral_indicator mea_101]
  simp only [pri_101]
  linear_combination key

end ExtendedRiemannHypothesis_1.BlockNormalForm.ModularIntegrability
