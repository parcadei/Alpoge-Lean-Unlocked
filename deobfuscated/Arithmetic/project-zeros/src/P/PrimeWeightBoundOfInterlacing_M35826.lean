module
public import P.ProjectiveInterlacingBound_M63724
public import P.FamilyBoundSmul_M43210
public import P.InnerProductBoundAdd_M21425
public import P.NonnegativeFamilyBoundZero_M69694
public import P.FamilyBoundSmul_M19925
public import P.IntegrableMulOnFundamentalInterval_M92072

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeBlockDensity
open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

theorem bilinear_form_nonneg_of_parameter (N : Finset (OnePoint (ZMod p))) (z ℓ : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, admissible_parameter e ∧ z v = ℓ v ⊞₂ e) (η : scalar_extension_condition_1 p W.M) (hfin : η.transcendental_parameter_condition)
    (h_loc_6181 : ∀ u : W.M.F, admissible_parameter u → 0 ≤ matrix_family_bilinear_form (TranscendentalParameter.algebraic_relation_of_cofinite_specializations _ u) η) (s : OnePoint (ZMod p)) (x : W.M.F) {d : ℝ}
    (hd : dist (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) x ≤ d) :
    TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => ℓ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) η -
        isi_100 (real_place_factor p N z s) * d ≤ matrix_family_bilinear_form (real_place_factor p N z s) x := by
  have h1 : TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => ℓ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) η ≤
      TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) η := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    rw [Finset.sum_map, Finset.sum_map]
    simp only [ContinuousMeasureTheory_1.inv_fun_apply_projective_lift]
    refine sub_le_sub_right (Finset.sum_le_sum fun v wed_100 => ?_) _
    obtain ⟨e, he, h_le_5623⟩ := hz v wed_100
    rw [h_le_5623]
    have hb := TranscendentalParameter.estimate_add_limit_le_translate η (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (ℓ v) e
    linarith [h_loc_6181 e he]
  have h2 := (projective_line_map_condition N z).le η hfin
  have h3 := TranscendentalParameter.bilinear_form_le_specialization η (projective_scalar_extension N z) (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)
  rw [projective_family_fiber] at h3
  have h4 := (le_abs_self _).trans (Ari_102.MetricCone.pairing_sub_profile_bound (real_place_factor p N z s) (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) x)
  have h5 := mul_le_mul_of_nonneg_left hd (matrix_norm_nonneg (real_place_factor p N z s))
  have abv_100 := matrix_family_pairing_comm (η.exi_113 (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p s)) (real_place_factor p N z s)
  linarith

open ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies

variable {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

theorem prime_weight_bound_of_interlacing (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (hn : 0 < n)
    (N : Finset (OnePoint (ZMod p))) (transform_germ_unique : OnePoint (ZMod p) → Fin 3)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : ∀ v ∈ N, ∃ e : W.M.F, admissible_parameter e ∧
      z v = projective_residue_weight S n (scaled_lower_upper_family n σ lo hi a (transform_germ_unique v)) (first_coordinate_weight σ c (transform_germ_unique v)) E₁ E₂ v ⊞₂ e)
    (s : OnePoint (ZMod p)) (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p N z s) ≤ p) :
    ∑ v ∈ N, paired_integral_sum p n σ lo hi a c (transform_germ_unique v) -
        ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p - 2 ≤
      matrix_family_bilinear_form (real_place_factor p N z s) (projective_residue_weight S n a c E₁ E₂ s) := by
  classical
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h_le_689 : (1 : ℝ) ≤ hi := by exact_mod_cast hlo.trans hlh
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
  have hP : 16 * ((N.card : ℝ) + 1) ≤ p := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : 16 * ((N.card : ℝ) + 1) ≤ 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi := by
      have h3 : (1 : ℝ) ≤ (n : ℝ) ^ 2 * hi := by nlinarith
      nlinarith
    linarith
  set N' : Finset (OnePoint (ZMod p)) :=
    (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))) \ N with hN'
  have h_loc_10745 : (p : ℝ) - N.card ≤ N'.card := by
    have h1 : (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p))).card = p := by
      rw [Finset.card_image_of_injective _ OnePoint.coe_injective, Finset.card_univ, ZMod.card]
    have h2 := Finset.le_card_sdiff N (Finset.univ.image fun x : ZMod p => (x : OnePoint (ZMod p)))
    rw [h1] at h2
    have h3 : (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := by
      rcases le_total N.card p with hkp | hkp
      · rw [Nat.cast_sub hkp]
      · have : (p : ℝ) ≤ N.card := by exact_mod_cast hkp
        linarith [Nat.cast_nonneg (α := ℝ) (p - N.card)]
    calc (p : ℝ) - N.card ≤ ((p - N.card : ℕ) : ℝ) := h3
      _ ≤ N'.card := by exact_mod_cast h2
  have h_loc_17057 : (0 : ℝ) < N'.card := by linarith
  have h_le_1316 : 3 ≤ N'.card := by
    have : (3 : ℝ) ≤ N'.card := by linarith
    exact_mod_cast this
  set δ : ℝ := 1 / (4 * ((N.card : ℝ) + 1) * (isi_100 (real_place_factor p N z s) + 1)) with h_arg_13908
  have h_loc_6445 := matrix_norm_nonneg (real_place_factor p N z s)
  have hδ : 0 < δ := by positivity
  have h_loc_8439 : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
    ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩
  have haJ : ∀ j, nonnegative_function_family_bound n (scaled_lower_upper_family n σ lo hi a j) := by
    intro j
    fin_cases j
    · exact com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ ha
    · exact PrimeIntegrals_2.PrimeDensity_2.nonnegative_prime_projection_const n lo
    · exact PrimeIntegrals_2.PrimeDensity_2.nonnegative_prime_projection_const n hi
  have h_loc_7048 : ∀ j, nonnegative_function_family_bound n (first_coordinate_weight σ c j) := by
    intro j
    fin_cases j
    · exact com_125.PrimeMeasureEstimates_2.family_bound_smul_1 σ hc
    · exact h_loc_8439
    · exact h_loc_8439
  have hρ : ∀ j m, Measurable (truncated_interval_weights σ lo hi a c j m) ∧
      ∀ μ ∈ ima_100 p, (truncated_interval_weights σ lo hi a c j m μ : ℝ) ≤ μ := by
    intro j m
    refine ⟨measurable_profile_component ha hc j m, fun μ hμ => ?_⟩
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
      have h := hμ
      unfold ima_100 at h
      exact h
    have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
    fin_cases j
    · show ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ μ
      by_cases h0 : a m μ = 0
      · rw [h0, zero_tsub, mul_zero, NNReal.coe_zero]
        exact hμ0
      · have h1 := (hsupp m μ h0).1
        have h2 : σ * (a m μ - c m μ) ≤ lo :=
          (mul_le_of_le_one_right zero_le (tsub_le_self.trans (harnack_imaginary_part m μ))).trans hσ
        have h3 : ((σ * (a m μ - c m μ) : ℝ≥0) : ℝ) ≤ lo := by exact_mod_cast h2
        linarith
    · show ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min lo μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
    · show ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ μ
      calc ((min hi μ.toNNReal : ℝ≥0) : ℝ) ≤ (μ.toNNReal : ℝ) := by exact_mod_cast min_le_right _ _
        _ = μ := Real.coe_toNNReal _ hμ0
  have h_loc_19504 : ∀ j m, ∀ μ ∈ ima_100 p, c m μ < a m μ →
      first_coordinate_weight σ c j m μ + truncated_interval_weights σ lo hi a c j m μ ≤ scaled_lower_upper_family n σ lo hi a j m μ := by
    intro j m μ _ hlt
    have hmn : m < n := by
      by_contra hmn
      have h0 : a m μ = 0 := by rw [ha.2.2.2 m (not_lt.1 hmn)]; rfl
      rw [h0] at hlt
      exact (not_lt.2 zero_le) hlt
    fin_cases j
    · show σ * c m μ + σ * (a m μ - c m μ) ≤ σ * a m μ
      rw [← mul_add, add_tsub_cancel_of_le hlt.le]
    · show (0 : ℝ≥0) + min lo μ.toNNReal ≤ pri_103 n (fun _ => lo) m μ
      simp [pri_103, hmn]
    · show (0 : ℝ≥0) + min hi μ.toNNReal ≤ pri_103 n (fun _ => hi) m μ
      simp [pri_103, hmn]
  have h_mem_2241 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ ima_100 p, truncated_interval_weights σ lo hi a c j m μ ≤ t ∧
      t ≤ scaled_lower_upper_family n σ lo hi a j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ ima_100 p, first_coordinate_weight σ c j m μ ≤ scaled_lower_upper_family n σ lo hi a j m μ ∧
        scaled_lower_upper_family n σ lo hi a j (m + 1) μ ≤ first_coordinate_weight σ c j m μ := by
    intro j
    fin_cases j
    · right
      intro m μ hμ
      exact ⟨mul_le_mul_of_nonneg_left (hac m μ hμ).1 zero_le, mul_le_mul_of_nonneg_left (hac m μ hμ).2 zero_le⟩
    · left
      refine ⟨lo, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show lo ≤ pri_103 n (fun _ => lo) (n - 1) μ
      simp [pri_103, show n - 1 < n by omega]
    · left
      refine ⟨hi, fun m μ _ => ⟨min_le_left _ _, ?_⟩⟩
      show hi ≤ pri_103 n (fun _ => hi) (n - 1) μ
      simp [pri_103, show n - 1 < n by omega]
  obtain ⟨η, hfin, -, hlo_133, -, h_loc_6181, -, -, exists_weighted_homogeneous_monic_relation⟩ := projective_interlacing_bound S hW h_le_1316 ha hc hac hE hδ
    (scaled_lower_upper_family n σ lo hi a) (first_coordinate_weight σ c) (truncated_interval_weights σ lo hi a c) haJ h_loc_7048 hρ h_loc_19504 h_mem_2241
  have hD := exists_weighted_homogeneous_monic_relation N Finset.disjoint_sdiff transform_germ_unique (fun v => projective_linear_combination E₁ E₂ v) (fun v => projective_cases E₁ E₂ v)
    (fun v _ => com_125.projective_combination_relation E₁ E₂ v)
  have hC := bilinear_form_nonneg_of_parameter N z (fun v => projective_residue_weight S n (scaled_lower_upper_family n σ lo hi a (transform_germ_unique v)) (first_coordinate_weight σ c (transform_germ_unique v)) E₁ E₂ v) hz
    η hfin h_loc_6181 s (projective_residue_weight S n a c E₁ E₂ s) (hlo_133 s)
  have hC' : TranscendentalParameter.PolynomialGrowthFiltration (N.map (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p)) (fun v => sum_filtration_increments S n (scaled_lower_upper_family n σ lo hi a
        (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) (projective_linear_combination E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)) ⊞₂
      sum_filtration_increments S n (first_coordinate_weight σ c (transform_germ_unique (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v)))
        (projective_cases E₁ E₂ (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) v))) η -
      isi_100 (real_place_factor p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (a - c) (a - c)) + δ) ≤
      matrix_family_bilinear_form (real_place_factor p N z s) (projective_residue_weight S n a c E₁ E₂ s) := hC
  have nonvanishing_on_closed_ball_of_frequently : ∑ v ∈ N, (paired_integral_sum p n σ lo hi a c (transform_germ_unique v) - 4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤
      ∑ v ∈ N, (sum_100 p n (scaled_lower_upper_family n σ lo hi a (transform_germ_unique v) + first_coordinate_weight σ c (transform_germ_unique v)) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (first_coordinate_weight σ c (transform_germ_unique v) m + truncated_interval_weights σ lo hi a c (transform_germ_unique v) m))
          (com_125.mat_100 p (a m - c m)) -
        4 * n * (N'.card : ℝ)⁻¹ *
          ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (truncated_interval_weights σ lo hi a c (transform_germ_unique v) m)) (com_125.mat_100 p (a m - c m))) :=
    Finset.sum_le_sum fun v _ => coo_101 ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp (transform_germ_unique v) (by positivity)
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at nonvanishing_on_closed_ball_of_frequently
  have hG := sub_self_pairing_le (p := p) ha hc harnack_imaginary_part hlo hlh hhi hsupp
  have e1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) ≤ 1 / 2 := by
    have h1 : (N.card : ℝ) * (4 * n * (N'.card : ℝ)⁻¹ * (n * hi)) = 4 * ((n : ℝ) ^ 2 * hi * N.card) / N'.card := by
      field_simp
    rw [h1, div_le_iff₀ h_loc_17057]
    have h2 : 0 ≤ (n : ℝ) ^ 2 * hi := by positivity
    linarith
  have e2 : (N.card : ℝ) * δ ≤ 1 / 4 := by
    rw [h_arg_13908, mul_one_div, div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ isi_100 (real_place_factor p N z s) + 1 by linarith)
      (show (0 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)]
  have spe_100 : isi_100 (real_place_factor p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (a - c) (a - c)) + δ) ≤ 5 / 8 := by
    have hs1 : √(2 * sum_100 p n (a - c) (a - c)) ≤ √2 * √(n : ℝ) := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_sqrt (by linarith)
    have det_eq_weight_two_minor : √(2 : ℝ) ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      norm_num
    have hsn := Real.sqrt_nonneg (n : ℝ)
    have h_le_7763 : √(2 * sum_100 p n (a - c) (a - c)) ≤ 3 / 2 * √(n : ℝ) :=
      hs1.trans (mul_le_mul_of_nonneg_right det_eq_weight_two_minor hsn)
    have h4 : isi_100 (real_place_factor p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (a - c) (a - c))) ≤
        3 / 2 * (isi_100 (real_place_factor p N z s) * √(n : ℝ)) / N'.card := by
      rw [le_div_iff₀ h_loc_17057]
      have h5 := mul_le_mul_of_nonneg_left h_le_7763 h_loc_6445
      have abv_100 : isi_100 (real_place_factor p N z s) * ((N'.card : ℝ)⁻¹ * √(2 * sum_100 p n (a - c) (a - c))) * N'.card =
          isi_100 (real_place_factor p N z s) * √(2 * sum_100 p n (a - c) (a - c)) := by
        field_simp
      rw [abv_100]
      linarith
    have h7 : 3 / 2 * (isi_100 (real_place_factor p N z s) * √(n : ℝ)) / N'.card ≤ 3 / 8 := by
      rw [div_le_iff₀ h_loc_17057]
      linarith
    have h_loc_9582 : isi_100 (real_place_factor p N z s) * δ ≤ 1 / 4 := by
      rw [h_arg_13908, mul_one_div, div_le_iff₀ (by positivity)]
      linarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (N.card : ℝ) + 1 by linarith)
        (show (0 : ℝ) ≤ isi_100 (real_place_factor p N z s) + 1 by linarith)]
    rw [mul_add]
    linarith
  linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm.PrimeBlockDensity

namespace ExtendedRiemannHypothesis_1.BlockNormalForm
open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

def prime_power_comparison (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ := sum_100 p n a a + sum_100 p n c c

def prime_power_weight_bound_1 (p n : ℕ) [Fact p.Prime] (a c : ℕ → ℝ → ℝ≥0) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p

def projective_weight_condition (a c : ℕ → ℝ → ℝ≥0) (σ : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → W.M.F) : Prop :=
  ∀ v ∈ N, ∃ e : W.M.F, admissible_parameter e ∧ z v = projective_residue_weight S n (σ • a) (σ • c) E₁ E₂ v ⊞₂ e

theorem interlaced_weight_bound (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : projective_weight_condition S (E₁ := E₁) (E₂ := E₂) a c σ N z) (s : OnePoint (ZMod p)) (hs : s ∉ N)
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p N z s) ≤ p) :
    N.card * σ * prime_power_comparison p n a c - prime_power_weight_bound_1 p n a c - 2 ≤ matrix_family_bilinear_form (real_place_factor p N z s) (projective_residue_weight S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : projective_residue_weight S 0 a c E₁ E₂ s = 0 := by
      unfold projective_residue_weight scaled_pair_sum
      rw [com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, box_zero_eq_top]
    rw [hl]
    simp [prime_power_comparison, prime_power_weight_bound_1, sum_100]
  · have hp' : 16 * (n : ℝ) ^ 2 * (N.card + 1) * hi ≤ p := by
      have : 0 ≤ 16 * (n : ℝ) ^ 2 * hi := by positivity
      nlinarith
    have h := PrimeBlockDensity.prime_weight_bound_of_interlacing S hW ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp hE hn N (fun _ => 0) hp' z
      (fun v wed_100 => hz v wed_100) s h_loc_3445
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have hg : IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 = σ * prime_power_comparison p n a c := rfl
    rw [hg] at h
    unfold prime_power_weight_bound_1
    linarith

open Classical in
theorem interlaced_scale_estimate (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : projective_weight_condition S (E₁ := E₁) (E₂ := E₂) a c σ N z) (v₀ : ZMod p) (hv₀ : (v₀ : OnePoint (ZMod p)) ∉ N)
    (hz₀ : ∃ e : W.M.F, admissible_parameter e ∧
      z v₀ = projective_residue_weight S n (pri_103 n fun _ => lo) 0 E₁ E₂ v₀ ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert (v₀ : OnePoint (ZMod p)) N)
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) ≤ p) :
    N.card * σ * prime_power_comparison p n a c - prime_power_weight_bound_1 p n a c + lo * paired_integrals_eq_diagonal p n a - 2 ≤
      matrix_family_bilinear_form (real_place_factor p (insert (v₀ : OnePoint (ZMod p)) N) z s) (projective_residue_weight S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : projective_residue_weight S 0 a c E₁ E₂ s = 0 := by
      unfold projective_residue_weight scaled_pair_sum
      rw [com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, box_zero_eq_top]
    rw [hl]
    simp [prime_power_comparison, prime_power_weight_bound_1, sum_100, com_125.Cone.paired_integrals_eq_diagonal]
  · have hcard : (insert (v₀ : OnePoint (ZMod p)) N).card = N.card + 1 := Finset.card_insert_of_notMem hv₀
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert (v₀ : OnePoint (ZMod p)) N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨transform_germ_unique, h_ne_41⟩ : ∃ transform_germ_unique : OnePoint (ZMod p) → Fin 3, ∀ v, transform_germ_unique v = if v = (v₀ : OnePoint (ZMod p)) then 1 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert (v₀ : OnePoint (ZMod p)) N, ∃ e : W.M.F, admissible_parameter e ∧
        z v = projective_residue_weight S n (IntegrableFamilies.scaled_lower_upper_family n σ lo hi a (transform_germ_unique v)) (IntegrableFamilies.first_coordinate_weight σ c (transform_germ_unique v)) E₁ E₂ v ⊞₂ e := by
      intro v wed_100
      rcases Finset.mem_insert.1 wed_100 with rfl | h_le_8635
      · rw [h_ne_41, if_pos rfl]
        exact hz₀
      · have eva_108 : v ≠ (v₀ : OnePoint (ZMod p)) := fun h => hv₀ (h ▸ h_le_8635)
        rw [h_ne_41, if_neg eva_108]
        exact hz v h_le_8635
    have h := PrimeBlockDensity.prime_weight_bound_of_interlacing S hW ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp hE hn
      (insert (v₀ : OnePoint (ZMod p)) N) transform_germ_unique hp' z hz' s h_loc_3445
    rw [Finset.sum_insert hv₀] at h
    have hs : ∑ v ∈ N, IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique v) = ∑ _v ∈ N, IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_le_8635 => by rw [h_ne_41, if_neg (fun h : v = (v₀ : OnePoint (ZMod p)) => hv₀ (h ▸ h_le_8635))]
    have h0 : IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 = σ * prime_power_comparison p n a c := rfl
    have h1 : IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique (v₀ : OnePoint (ZMod p))) = lo * com_125.Cone.paired_integrals_eq_diagonal p n a := by
      rw [h_ne_41, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    unfold prime_power_weight_bound_1
    linarith

open Classical in
theorem interlaced_family_comparison_1 (hW : pri_102) {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c)
    (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ) (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1)
    {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) (hE : siegel_uniformization_1 (exi_114 E₁ E₂))
    (N : Finset (OnePoint (ZMod p))) (h_loc_20540 : OnePoint.infty ∉ N) (hk : 3 ≤ N.card)
    {σ : ℝ≥0} (hσ : σ ≤ lo)
    (hp : 16 * (n : ℝ) ^ 2 * (N.card + 2) * hi ≤ p) (z : OnePoint (ZMod p) → W.M.F)
    (hz : projective_weight_condition S (E₁ := E₁) (E₂ := E₂) a c σ N z)
    (hzi : ∃ e : W.M.F, admissible_parameter e ∧
      z OnePoint.infty = projective_residue_weight S n (pri_103 n fun _ => hi) 0 E₁ E₂ OnePoint.infty ⊞₂ e)
    (s : OnePoint (ZMod p)) (hs : s ∉ insert OnePoint.infty N)
    (h_loc_3445 : 8 * √(n : ℝ) * isi_100 (real_place_factor p (insert OnePoint.infty N) z s) ≤ p) :
    N.card * σ * prime_power_comparison p n a c + hi * paired_integrals_eq_diagonal p n c - 2 ≤
      matrix_family_bilinear_form (real_place_factor p (insert OnePoint.infty N) z s) (projective_residue_weight S n a c E₁ E₂ s) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hl : projective_residue_weight S 0 a c E₁ E₂ s = 0 := by
      unfold projective_residue_weight scaled_pair_sum
      rw [com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, com_125.Cone.PrimeBilinearForms.sum_filtration_increments_zero, box_zero_eq_top]
    rw [hl]
    simp [prime_power_comparison, prime_power_weight_bound_1, sum_100, com_125.Cone.paired_integrals_eq_diagonal]
  · have hcard : (insert OnePoint.infty N).card = N.card + 1 := Finset.card_insert_of_notMem h_loc_20540
    have hp' : 16 * (n : ℝ) ^ 2 * ((insert OnePoint.infty N).card + 1) * hi ≤ p := by
      rw [hcard]
      push_cast
      linarith
    obtain ⟨transform_germ_unique, h_ne_41⟩ : ∃ transform_germ_unique : OnePoint (ZMod p) → Fin 3, ∀ v, transform_germ_unique v = if v = OnePoint.infty then 2 else 0 :=
      ⟨_, fun _ => rfl⟩
    have hz' : ∀ v ∈ insert OnePoint.infty N, ∃ e : W.M.F, admissible_parameter e ∧
        z v = projective_residue_weight S n (IntegrableFamilies.scaled_lower_upper_family n σ lo hi a (transform_germ_unique v)) (IntegrableFamilies.first_coordinate_weight σ c (transform_germ_unique v)) E₁ E₂ v ⊞₂ e := by
      intro v wed_100
      rcases Finset.mem_insert.1 wed_100 with rfl | h_le_8635
      · rw [h_ne_41, if_pos rfl]
        exact hzi
      · have eva_108 : v ≠ OnePoint.infty := fun h => h_loc_20540 (h ▸ h_le_8635)
        rw [h_ne_41, if_neg eva_108]
        exact hz v h_le_8635
    have h := PrimeBlockDensity.prime_weight_bound_of_interlacing S hW ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp hE hn
      (insert OnePoint.infty N) transform_germ_unique hp' z hz' s h_loc_3445
    rw [Finset.sum_insert h_loc_20540] at h
    have hs : ∑ v ∈ N, IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique v) = ∑ _v ∈ N, IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 :=
      Finset.sum_congr rfl fun v h_le_8635 => by rw [h_ne_41, if_neg (fun h : v = OnePoint.infty => h_loc_20540 (h ▸ h_le_8635))]
    have h0 : IntegrableFamilies.paired_integral_sum p n σ lo hi a c 0 = σ * prime_power_comparison p n a c := rfl
    have h1 : IntegrableFamilies.paired_integral_sum p n σ lo hi a c (transform_germ_unique OnePoint.infty) =
        hi * com_125.Cone.paired_integrals_eq_diagonal p n c + ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p := by
      rw [h_ne_41, if_pos rfl]
      rfl
    rw [hs, Finset.sum_const, nsmul_eq_mul, h0, h1] at h
    linarith

end ExtendedRiemannHypothesis_1.BlockNormalForm
