module
public import P.UniformProjectiveFiberEstimate_M76381

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone.PrimeIntegrals_2
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}

omit [Fact p.Prime] in
theorem coe_iinf_le_of_forall_le {U : Set ℝ} {f : ℝ → ℝ≥0} {t : ℝ} (ht : 0 ≤ t) (h : ∀ μ ∈ U, (f μ : ℝ) ≤ t) :
    ((⨅ μ : U, f μ : ℝ≥0) : ℝ) ≤ t := by
  rcases isEmpty_or_nonempty U with hU | ⟨⟨μ, hμ⟩⟩
  · rw [NNReal.iInf_empty]
    simpa using ht
  · exact (NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U))).trans (h μ hμ)

omit [Fact p.Prime] in
theorem iinf_subtype_le_of_mem {U : Set ℝ} {f : ℝ → ℝ≥0} {μ : ℝ} (hμ : μ ∈ U) : (⨅ μ : U, f μ : ℝ≥0) ≤ f μ :=
  ciInf_le (OrderBot.bddBelow _) (⟨μ, hμ⟩ : U)

theorem finite_real_line_measure : IsFiniteMeasure (rea_101 p) := by
  constructor
  unfold rea_101
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  calc ∫⁻ a in Set.Ico 1 (p : ℝ), ENNReal.ofReal a⁻¹ ≤ ∫⁻ _ in Set.Ico 1 (p : ℝ), 1 :=
        setLIntegral_mono' measurableSet_Ico fun a ha =>
          ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ ha.1)
    _ = volume (Set.Ico 1 (p : ℝ)) := setLIntegral_one _
    _ < ⊤ := by simp [Real.volume_Ico]

theorem integrable_coe_of_bounded {f : ℝ → ℝ} (hf : Measurable f) (B : ℝ) (hB : ∀ μ, |f μ| ≤ B) :
    Integrable f (rea_101 p) :=
  haveI := finite_real_line_measure (p := p)
  (integrable_const B).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => by rw [Real.norm_eq_abs]; exact hB μ)

theorem profile_pairing_lower_bound {U : Set ℝ} (hU : MeasurableSet U) {lo δ' : ℝ} (hlo : 0 < lo) (prime_measure_eq_3 : 0 ≤ δ')
    (h_arg_13891 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {r : ℝ} (hr : 0 ≤ r) :
    r * prime_profile_value p (recursive_weight_bound U) * (1 - δ') ≤ r / ((1 + δ') * lo) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ∧
      r / ((1 + δ') * lo) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) ≤ r * prime_profile_value p (recursive_weight_bound U) := by
  have hhi : 0 < (1 + δ') * lo := by positivity
  have hg : Measurable fun μ => (recursive_weight_bound U μ : ℝ) := (measurable_real_toNNReal.indicator hU).coe_nnreal_real
  have hb : ∀ μ, (recursive_weight_bound U μ : ℝ) ≤ (1 + δ') * lo := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      rw [Real.coe_toNNReal _ (by linarith [(h_arg_13891 hμ).1])]
      exact (h_arg_13891 hμ).2
    · simp only [recursive_weight_bound, Set.indicator_of_notMem hμ, NNReal.coe_zero]
      exact hhi.le
  have hI1 : Integrable (fun μ => (recursive_weight_bound U μ : ℝ)) (rea_101 p) :=
    integrable_coe_of_bounded hg _ fun μ => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact hb μ
  have hI2 : Integrable (fun μ => (recursive_weight_bound U μ : ℝ) * recursive_weight_bound U μ) (rea_101 p) :=
    integrable_coe_of_bounded (hg.mul hg) (((1 + δ') * lo) * ((1 + δ') * lo)) fun μ => by
      rw [abs_of_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))]
      exact mul_le_mul (hb μ) (hb μ) (NNReal.coe_nonneg _) hhi.le
  have e1 : r * prime_profile_value p (recursive_weight_bound U) * (1 - δ') = ∫ μ, r * (recursive_weight_bound U μ : ℝ) * (1 - δ') ∂rea_101 p := by
    rw [integral_mul_const, integral_const_mul]
    rfl
  have e2 : r / ((1 + δ') * lo) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) =
      ∫ μ, r / ((1 + δ') * lo) * ((recursive_weight_bound U μ : ℝ) * recursive_weight_bound U μ) ∂rea_101 p := by
    rw [integral_const_mul]
    rfl
  have spe_100 : r * prime_profile_value p (recursive_weight_bound U) = ∫ μ, r * (recursive_weight_bound U μ : ℝ) ∂rea_101 p := by
    rw [integral_const_mul]
    rfl
  rw [e1, e2, spe_100]
  constructor
  · refine integral_mono ((hI1.const_mul r).mul_const _) (hI2.const_mul _) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      have h_le_291 := (h_arg_13891 hμ).1
      rw [Real.coe_toNNReal _ (by linarith)]
      have h1 : (1 - δ') * ((1 + δ') * lo) ≤ μ := by nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
      rw [div_mul_eq_mul_div, le_div_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  · refine integral_mono (hI2.const_mul _) (hI1.const_mul r) fun μ => ?_
    by_cases hμ : μ ∈ U
    · simp only [recursive_weight_bound, Set.indicator_of_mem hμ]
      have h_le_291 := (h_arg_13891 hμ).1
      have h_le_3652 := (h_arg_13891 hμ).2
      rw [Real.coe_toNNReal _ (by linarith)]
      rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
      nlinarith [mul_le_mul_of_nonneg_left h_le_3652 (mul_nonneg hr (by linarith : (0 : ℝ) ≤ μ))]
    · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]

theorem exists_subset_of_card_ge_three (hW : pri_102) {N' : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N'.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {lo δ' : ℝ} (hlo : 0 < lo)
    (prime_measure_eq_3 : 0 ≤ δ') (h_arg_13891 : U ⊆ Set.Icc lo ((1 + δ') * lo)) {m : ℕ} (hm : m < n) {v : OnePoint (ZMod p)}
    (wed_100 : v ∉ N') {L L' : characteristic_locus → ZMod (p ^ n)} (hF : projective_direction_relation E₁ E₂ v L L') {a c : ℕ → ℝ → ℝ≥0}
    (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) {h_arg_8200 : ℝ → ℝ≥0} (h_lt_976 : ∀ μ ∈ U, (h_arg_8200 μ : ℝ) ≤ μ)
    (h_le_4880 : ∀ μ ∈ U, c m μ + h_arg_8200 μ ≤ a m μ)
    (h_mem_2241 : (∃ t : ℝ≥0, ∀ μ ∈ ima_100 p, h_arg_8200 μ ≤ t ∧ t ≤ a (n - 1) μ) ∨
      ∀ i, ∀ μ ∈ ima_100 p, c i μ ≤ a i μ ∧ a (i + 1) μ ≤ c i μ) :
    sum_100 p n (a + c) (pri_103 m (recursive_weight_bound U)) + pri_101 p (com_125.mat_100 p (c m)) (recursive_weight_bound U) +
        ((⨅ μ : U, h_arg_8200 μ : ℝ≥0) : ℝ) * prime_profile_value p (recursive_weight_bound U) *
          (1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ') ≤
      TranscendentalParameter.estimate_of_single_depth_weight (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p v) (sum_filtration_increments S n a L ⊞₂ sum_filtration_increments S n c L') (theta_scalar_extension S n N' U m E₁ E₂) := by
  set r : ℝ≥0 := ⨅ μ : U, h_arg_8200 μ with h_arg_1849
  set hi : ℝ := (1 + δ') * lo with h_arg_11497
  have hhi : 0 < hi := by positivity
  have h_loc_12016 : lo ≤ hi := by nlinarith
  have h_loc_23663 : (r : ℝ) ≤ hi := coe_iinf_le_of_forall_le hhi.le fun μ hμ => (h_lt_976 μ hμ).trans (h_arg_13891 hμ).2
  have hℓ : 0 ≤ prime_profile_value p (recursive_weight_bound U) := integral_nonneg fun μ => NNReal.coe_nonneg _
  have h_le_5088 : 0 ≤ (r : ℝ) * prime_profile_value p (recursive_weight_bound U) := mul_nonneg r.coe_nonneg hℓ
  have hn : (m : ℝ) + 1 ≤ n := by exact_mod_cast hm
  have hε : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  rcases h_mem_2241 with ⟨t, ht⟩ | hint
  · have hra : ∀ μ ∈ ima_100 p, r ≤ a (n - 1) μ := by
      intro μ hμ
      refine le_trans ?_ (ht μ hμ).2
      have h := coe_iinf_le_of_forall_le (U := U) (f := h_arg_8200) t.coe_nonneg fun μ' hμ' =>
        NNReal.coe_le_coe.2 (ht μ' (hUI hμ')).1
      exact_mod_cast h
    have h_loc_16502 : ∀ μ ∈ U, c m μ + r ≤ a m μ := fun μ hμ =>
      (add_le_add le_rfl (iinf_subtype_le_of_mem (f := h_arg_8200) hμ)).trans (h_le_4880 μ hμ)
    refine le_trans ?_ (uniform_projective_fiber_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF ha hc h_loc_23663 hra h_loc_16502)
    have h1 : 0 ≤ 1 - lo / hi := by
      rw [sub_nonneg, div_le_one hhi]
      exact h_loc_12016
    have h2 : 1 - lo / hi ≤ δ' := by
      rw [sub_le_comm, le_div_iff₀ hhi]
      nlinarith [mul_nonneg (mul_self_nonneg δ') hlo.le]
    have key : 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' ≤
        1 - 3 * (N'.card : ℝ)⁻¹ - (2 * m + 1) * (1 - lo / hi) := by
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * m + 1),
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 3 - (2 * m + 1)) prime_measure_eq_3,
        mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * n + 2 - 3) hε]
    nlinarith [mul_le_mul_of_nonneg_left key h_le_5088]
  · set θ : ℝ≥0 := r / hi.toNNReal with h_arg_5842
    have h_cont_15 : (θ : ℝ) = r / hi := by
      rw [h_arg_5842, NNReal.coe_div, Real.coe_toNNReal _ hhi.le]
    have hθ : θ ≤ 1 := by
      rw [← NNReal.coe_le_coe, h_cont_15, NNReal.coe_one, div_le_one hhi]
      exact h_loc_23663
    have h_le_2048 : ∀ μ ∈ U, θ * μ.toNNReal ≤ a m μ - c m μ := by
      intro μ hμ
      have h_le_291 := (h_arg_13891 hμ).1
      have h_le_3652 := (h_arg_13891 hμ).2
      have h1 : θ * μ.toNNReal ≤ r := by
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, h_cont_15, Real.coe_toNNReal _ (by linarith)]
        rw [div_mul_eq_mul_div, div_le_iff₀ hhi]
        exact mul_le_mul_of_nonneg_left h_le_3652 r.coe_nonneg
      exact h1.trans ((iinf_subtype_le_of_mem hμ).trans (le_tsub_of_add_le_left (h_le_4880 μ hμ)))
    refine le_trans ?_ (uniform_projective_weight_estimate S hW hU hUI hlo h_arg_13891 hm hk hE wed_100 hF ha hc hint hθ h_le_2048)
    obtain ⟨hX1, hX2⟩ := profile_pairing_lower_bound (p := p) hU hlo prime_measure_eq_3 h_arg_13891 r.coe_nonneg
    rw [← h_arg_11497, ← h_cont_15] at hX1 hX2
    set F : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ with h_arg_6082
    have dimension_eq : F ≤ 1 := by nlinarith
    have hd : 0 ≤ (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * ((2 * n + 3) * δ') := mul_nonneg h_le_5088 (by positivity)
    have e : (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * (F - (2 * n + 3) * δ') =
        (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * F - (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * ((2 * n + 3) * δ') := by ring
    rw [e]
    by_cases hF0 : 0 ≤ F
    · have h3 := mul_le_mul_of_nonneg_right hX1 hF0
      have h4 : (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * δ' * F ≤ (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * δ' :=
        mul_le_of_le_one_right (mul_nonneg h_le_5088 prime_measure_eq_3) dimension_eq
      have h5 : (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * δ' ≤ (r : ℝ) * prime_profile_value p (recursive_weight_bound U) * ((2 * n + 3) * δ') :=
        mul_le_mul_of_nonneg_left (by nlinarith) h_le_5088
      nlinarith
    · have h3 := mul_le_mul_of_nonpos_right hX2 (le_of_lt (not_le.1 hF0))
      nlinarith

end com_125.Cone.PrimeIntegrals_2
