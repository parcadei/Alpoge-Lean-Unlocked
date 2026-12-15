module
public import P.ProjectiveInterlacingBound_M63724
public import P.PrimeConeSummability_M96020

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies
open com_125 com_125.Cone Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {a c : ℕ → ℝ → ℝ≥0}

def scaled_lower_upper_family (n : ℕ) (σ lo hi : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • a
  | 1 => pri_103 n fun _ => lo
  | 2 => pri_103 n fun _ => hi

def first_coordinate_weight (σ : ℝ≥0) (c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • c
  | 1 => 0
  | 2 => 0

def truncated_interval_weights (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℕ → ℝ → ℝ≥0
  | 0 => σ • (a - c)
  | 1 => fun _ μ => min lo μ.toNNReal
  | 2 => fun _ μ => min hi μ.toNNReal

def paired_integral_sum (p n : ℕ) [Fact p.Prime] (σ lo hi : ℝ≥0) (a c : ℕ → ℝ → ℝ≥0) : Fin 3 → ℝ
  | 0 => σ * (sum_100 p n a a + sum_100 p n c c)
  | 1 => lo * com_125.Cone.paired_integrals_eq_diagonal p n a
  | 2 => hi * com_125.Cone.paired_integrals_eq_diagonal p n c + ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p

theorem mea_101 : MeasurableSet (ima_100 p) := by
  unfold ima_100
  exact measurableSet_Ioo

theorem int_101 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_inj_66 : ∀ μ, f μ ≤ F) (h_le_7478 : ∀ μ, g μ ≤ G) : Integrable (fun μ => (f μ : ℝ) * g μ) (rea_101 p) := by
  haveI := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  refine Integrable.of_bound (hf.coe_nnreal_real.mul hg.coe_nnreal_real).aestronglyMeasurable ((F : ℝ) * G)
    (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul (by exact_mod_cast h_inj_66 μ) (by exact_mod_cast h_le_7478 μ) (by positivity) (by positivity)

theorem int_107 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0}
    (h_inj_66 : ∀ μ, f μ ≤ F) (h_le_7478 : ∀ μ, g μ ≤ G) :
    Integrable (fun μ => (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ) (rea_101 p) :=
  int_101 (hf.indicator mea_101) (hg.indicator mea_101)
    (fun μ => (Set.indicator_le_self _ _ μ).trans (h_inj_66 μ)) (fun μ => (Set.indicator_le_self _ _ μ).trans (h_le_7478 μ))

theorem int_110 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {F G : ℝ≥0} (h_inj_66 : ∀ μ, f μ ≤ F)
    (h_le_7478 : ∀ μ, g μ ≤ G) {K lo hi : ℝ} (hK : 0 ≤ K) (hlo : 0 < lo) (hlh : lo ≤ hi)
    (h : ∀ μ, (f μ : ℝ) * g μ ≤ (Set.Icc lo hi).indicator (fun _ => K) μ) :
    pri_101 p f g ≤ K * Real.log (hi / lo) := by
  haveI := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  unfold pri_101
  have hint : Integrable (fun μ => (Set.Icc lo hi).indicator (fun _ => K) μ) (rea_101 p) :=
    (integrable_const K).indicator measurableSet_Icc
  calc ∫ μ, (f μ : ℝ) * g μ ∂rea_101 p ≤ ∫ μ, (Set.Icc lo hi).indicator (fun _ => K) μ ∂rea_101 p :=
        integral_mono (int_101 hf hg h_inj_66 h_le_7478) hint fun μ => h μ
    _ = (rea_101 p).real (Set.Icc lo hi) * K := by
        rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul]
    _ ≤ Real.log (hi / lo) * K := by
        refine mul_le_mul_of_nonneg_right ?_ hK
        rw [measureReal_def]
        exact ENNReal.toReal_le_of_le_ofReal (Real.log_nonneg ((one_le_div hlo).2 hlh))
          (com_125.ArithmeticAverages_1.real_line_measure_icc_le_log p hlo hlh)
    _ = K * Real.log (hi / lo) := mul_comm _ _

theorem log_127 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hhi : hi ≤ 19 / 10 * lo) :
    Real.log (hi / lo) ≤ 1 := by
  have hpos : 0 < hi / lo := div_pos (hlo.trans_le hlh) hlo
  have h2 : hi / lo ≤ 2 := by
    rw [div_le_iff₀ hlo]
    linarith
  linarith [Real.log_le_sub_one_of_pos hpos]

theorem int_103 {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (h : ∀ μ, |f μ| ≤ C) : Integrable f (rea_101 p) := by
  haveI := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  exact Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun μ => by
    rw [Real.norm_eq_abs]; exact h μ)

theorem int_112 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K)
    (hg1 : ∀ μ, g μ ≤ 1) {lo hi : ℝ≥0} (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : (hi : ℝ) ≤ 19 / 10 * lo)
    (hgs : ∀ μ, g μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) ≤ K := by
  have hle_130 : (0 : ℝ) < lo := by have : (1 : ℝ) ≤ lo := by exact_mod_cast hlo
                                    linarith
  have hlo_137 : (lo : ℝ) ≤ hi := by exact_mod_cast hlh
  have hcf : ∀ μ, com_125.mat_100 p f μ ≤ K := fun μ => (Set.indicator_le_self _ _ μ).trans (hfK μ)
  have hcg : ∀ μ, com_125.mat_100 p g μ ≤ 1 := fun μ => (Set.indicator_le_self _ _ μ).trans (hg1 μ)
  have h := int_110 (p := p) (hf.indicator mea_101) (hg.indicator mea_101) hcf hcg
    (K := K) K.2 hle_130 hlo_137 (fun μ => by
      show (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ ≤ _
      by_cases h0 : g μ = 0
      · have : com_125.mat_100 p g μ = 0 := by
          unfold com_125.mat_100
          by_cases hμ : μ ∈ ima_100 p
          · rw [Set.indicator_of_mem hμ, h0]
          · rw [Set.indicator_of_notMem hμ]
        rw [this, NNReal.coe_zero, mul_zero]
        exact Set.indicator_nonneg (fun _ _ => K.2) μ
      · rw [Set.indicator_of_mem (show μ ∈ Set.Icc (lo : ℝ) hi from hgs μ h0)]
        have e1 : (com_125.mat_100 p f μ : ℝ) ≤ K := by exact_mod_cast hcf μ
        have e2 : (com_125.mat_100 p g μ : ℝ) ≤ 1 := by exact_mod_cast hcg μ
        calc (com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ ≤ K * 1 :=
              mul_le_mul e1 e2 (by positivity) K.2
          _ = K := mul_one _)
  have hl := log_127 hle_130 hlo_137 hhi
  calc pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) ≤ K * Real.log (hi / lo) := h
    _ ≤ K * 1 := mul_le_mul_of_nonneg_left hl K.2
    _ = K := mul_one _

section Pair

variable (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)

include ha hc hac in
theorem profile_pairing_smul_sub (σ : ℝ≥0) (m : ℕ) :
    pri_101 p (com_125.mat_100 p ((σ • a + σ • c) m)) (com_125.mat_100 p (c m)) +
            pri_101 p (com_125.mat_100 p ((σ • c) m + (σ • (a - c)) m)) (com_125.mat_100 p (a m - c m)) =
      σ * (pri_101 p (com_125.mat_100 p (a m)) (com_125.mat_100 p (a m)) + pri_101 p (com_125.mat_100 p (c m)) (com_125.mat_100 p (c m))) := by
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  have map_tensor_action_1 := ha.1 m
  have com_124 := hc.1 m
  have evr_100 : ∀ μ, (σ • a + σ • c) m μ ≤ σ * Dua_101 + σ * Int_101 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (h_le_6021 m μ) zero_le) (mul_le_mul_of_nonneg_left (hBc m μ) zero_le)
  have blm_100 : ∀ μ, ((σ • c) m + (σ • (a - c)) m) μ ≤ σ * Int_101 + σ * Dua_101 := fun μ =>
    add_le_add (mul_le_mul_of_nonneg_left (hBc m μ) zero_le) (mul_le_mul_of_nonneg_left (tsub_le_self.trans (h_le_6021 m μ)) zero_le)
  have ist_101 : Integrable (fun μ => (com_125.mat_100 p ((σ • a + σ • c) m) μ : ℝ) * com_125.mat_100 p (c m) μ) (rea_101 p) :=
    int_107 (p := p) ((map_tensor_action_1.const_smul σ).add (com_124.const_smul σ)) com_124 evr_100 (hBc m)
  have ite_101 : Integrable (fun μ => (com_125.mat_100 p ((σ • c) m + (σ • (a - c)) m) μ : ℝ) * com_125.mat_100 p (a m - c m) μ)
      (rea_101 p) :=
    int_107 (p := p) ((com_124.const_smul σ).add ((map_tensor_action_1.sub com_124).const_smul σ)) (map_tensor_action_1.sub com_124) blm_100
    (fun μ => tsub_le_self.trans (h_le_6021 m μ))
  have ite_102 := int_107 (p := p) map_tensor_action_1 map_tensor_action_1 (h_le_6021 m) (h_le_6021 m)
  have fou_104 := int_107 (p := p) com_124 com_124 (hBc m) (hBc m)
  unfold pri_101
  rw [← integral_add ist_101 ite_101, ← integral_add ite_102 fou_104, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · have hca := (hac m μ hμ).1
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub hca]
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem pro_105 {lo : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ) (m : ℕ) :
    pri_101 p (com_125.mat_100 p (fun _ => lo)) (com_125.mat_100 p (c m)) +
            pri_101 p (com_125.mat_100 p (fun μ : ℝ => min lo μ.toNNReal)) (com_125.mat_100 p (a m - c m)) =
      lo * prime_profile_value p (com_125.mat_100 p (a m)) := by
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  have map_tensor_action_1 := ha.1 m
  have com_124 := hc.1 m
  have ist_101 := int_107 (p := p) (measurable_const (a := lo)) com_124 (fun _ => le_rfl) (hBc m)
  have ite_101 := int_107 (p := p) (measurable_const.min measurable_real_toNNReal) (map_tensor_action_1.sub com_124)
    (fun μ => min_le_left lo μ.toNNReal) (fun μ => tsub_le_self.trans (h_le_6021 m μ))
  unfold pri_101 prime_profile_value
  rw [← integral_add ist_101 ite_101, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · have hca := (hac m μ hμ).1
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := le_trans lo.2 h1
      have stable_subspace_of_commuting_span : min lo μ.toNNReal = lo := min_eq_left ((Real.le_toNNReal_iff_coe_le hμ0).2 h1)
      rw [stable_subspace_of_commuting_span, NNReal.coe_sub hca]
      ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

include ha hc hac in
theorem pro_107 {hi : ℝ≥0} (hsupp : ∀ m μ, a m μ ≠ 0 → μ ≤ hi) (m : ℕ) :
    pri_101 p (com_125.mat_100 p (fun _ => hi)) (com_125.mat_100 p (c m)) +
            pri_101 p (com_125.mat_100 p (fun μ : ℝ => min hi μ.toNNReal)) (com_125.mat_100 p (a m - c m)) =
      hi * prime_profile_value p (com_125.mat_100 p (c m)) + ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p := by
  obtain ⟨Dua_101, h_le_6021⟩ := ha.2.1
  obtain ⟨Int_101, hBc⟩ := hc.2.1
  have map_tensor_action_1 := ha.1 m
  have com_124 := hc.1 m
  have ist_101 := int_107 (p := p) (measurable_const (a := hi)) com_124 (fun _ => le_rfl) (hBc m)
  have ite_101 := int_107 (p := p) (measurable_const.min measurable_real_toNNReal) (map_tensor_action_1.sub com_124)
    (fun μ => min_le_left hi μ.toNNReal) (fun μ => tsub_le_self.trans (h_le_6021 m μ))
  have ite_102 : Integrable (fun μ => (hi : ℝ) * com_125.mat_100 p (c m) μ) (rea_101 p) :=
    (int_103 (com_124.indicator mea_101).coe_nnreal_real Int_101 fun μ => by
      rw [abs_of_nonneg (NNReal.coe_nonneg _)]
      exact_mod_cast (Set.indicator_le_self _ _ μ).trans (hBc m μ)).const_mul _
  have fou_104 : Integrable ((ima_100 p).indicator fun μ => ((a m μ : ℝ) - c m μ) * μ) (rea_101 p) := by
    refine int_103 ((((map_tensor_action_1.coe_nnreal_real).sub com_124.coe_nnreal_real).mul measurable_id).indicator
      mea_101) ((Dua_101 + Int_101) * p) fun μ => ?_
    by_cases hμ : μ ∈ ima_100 p
    · rw [Set.indicator_of_mem hμ, abs_mul]
      have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold ima_100 at h
        exact h
      have e1 : |(a m μ : ℝ) - c m μ| ≤ Dua_101 + Int_101 := by
        rw [abs_le]
        have := h_le_6021 m μ
        have := hBc m μ
        constructor <;> push_cast <;> nlinarith [NNReal.coe_nonneg (a m μ), NNReal.coe_nonneg (c m μ),
          (show (a m μ : ℝ) ≤ Dua_101 by exact_mod_cast h_le_6021 m μ), (show (c m μ : ℝ) ≤ Int_101 by exact_mod_cast hBc m μ)]
      have e2 : |μ| ≤ p := by
        rw [abs_of_pos (by linarith [hμ'.1])]
        linarith [hμ'.2]
      exact mul_le_mul e1 e2 (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  rw [← integral_indicator mea_101]
  unfold pri_101 prime_profile_value
  rw [← integral_add ist_101 ite_101, ← integral_const_mul, ← integral_add ite_102 fou_104]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · have hca := (hac m μ hμ).1
    have hμ' : μ ∈ Set.Ioo (1 : ℝ) p := by
        have h := hμ
        unfold ima_100 at h
        exact h
    simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.sub_apply]
    by_cases h0 : a m μ = 0
    · have hc0 : c m μ = 0 := le_antisymm (h0 ▸ hca) zero_le
      simp [h0, hc0]
    · have h1 := hsupp m μ h0
      have hμ0 : (0 : ℝ) ≤ μ := by linarith [hμ'.1]
      have stable_subspace_of_commuting_span : min hi μ.toNNReal = μ.toNNReal := min_eq_right ((Real.toNNReal_le_iff_le_coe).2 h1)
      rw [stable_subspace_of_commuting_span, NNReal.coe_sub hca, Real.coe_toNNReal _ hμ0]
      ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

end Pair

section Clause

variable (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (hac : ∀ m, ∀ μ ∈ ima_100 p, c m μ ≤ a m μ ∧ a (m + 1) μ ≤ c m μ)
  (harnack_imaginary_part : ∀ m μ, a m μ ≤ 1) {σ lo hi : ℝ≥0} (hσ : σ ≤ lo) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
  (hhi : (hi : ℝ) ≤ 19 / 10 * lo) (hsupp : ∀ m μ, a m μ ≠ 0 → (lo : ℝ) ≤ μ ∧ μ ≤ hi)

include ha hc harnack_imaginary_part hlo hlh hhi hsupp in
theorem mea_100 {f : ℝ → ℝ≥0} (hf : Measurable f) {K : ℝ≥0} (hfK : ∀ μ, f μ ≤ K) (m : ℕ) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p (a m - c m)) ≤ K :=
  int_112 (p := p) hf ((ha.1 m).sub (hc.1 m)) hfK (fun μ => tsub_le_self.trans (harnack_imaginary_part m μ)) hlo hlh hhi
    (fun μ h => hsupp m μ fun h0 => h (by show a m μ - c m μ = 0; rw [h0, zero_tsub]))

include ha hc harnack_imaginary_part hlo hlh hhi hsupp in
theorem sub_self_pairing_le : sum_100 p n (a - c) (a - c) ≤ n := by
  unfold sum_100
  calc ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((a - c) i)) (com_125.mat_100 p ((a - c) i))
        ≤ ∑ _i ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h := mea_100 (p := p) ha hc harnack_imaginary_part hlo hlh hhi hsupp ((ha.1 i).sub (hc.1 i)) (K := 1)
            (fun μ => tsub_le_self.trans (harnack_imaginary_part i μ)) i
          rw [NNReal.coe_one] at h
          exact h
    _ = n := by simp

include ha hc in
theorem measurable_profile_component (j : Fin 3) (m : ℕ) : Measurable (truncated_interval_weights σ lo hi a c j m) := by
  fin_cases j
  · exact ((ha.1 m).sub (hc.1 m)).const_smul σ
  · exact measurable_const.min measurable_real_toNNReal
  · exact measurable_const.min measurable_real_toNNReal

include harnack_imaginary_part hσ hlh in
theorem midpoint_representative_identity (j : Fin 3) (m : ℕ) (μ : ℝ) : truncated_interval_weights σ lo hi a c j m μ ≤ hi := by
  fin_cases j
  · show σ * (a m μ - c m μ) ≤ hi
    exact (mul_le_of_le_one_right zero_le (tsub_le_self.trans (harnack_imaginary_part m μ))).trans (hσ.trans hlh)
  · exact (min_le_left _ _).trans hlh
  · exact min_le_left _ _

include ha hc harnack_imaginary_part hσ hlo hlh hhi hsupp in
theorem profile_pairing_le_mul_hi (j : Fin 3) :
    ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (truncated_interval_weights σ lo hi a c j m)) (com_125.mat_100 p (a m - c m)) ≤ n * hi := by
  calc ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (truncated_interval_weights σ lo hi a c j m)) (com_125.mat_100 p (a m - c m))
        ≤ ∑ _m ∈ Finset.range n, (hi : ℝ) := Finset.sum_le_sum fun m _ =>
          mea_100 (p := p) ha hc harnack_imaginary_part hlo hlh hhi hsupp (measurable_profile_component ha hc j m) (midpoint_representative_identity harnack_imaginary_part hσ hlh j m) m
    _ = n * hi := by simp

include ha hc hac hsupp in
theorem profile_pairing_eq_interval (j : Fin 3) :
    sum_100 p n (scaled_lower_upper_family n σ lo hi a j + first_coordinate_weight σ c j) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (first_coordinate_weight σ c j m + truncated_interval_weights σ lo hi a c j m)) (com_125.mat_100 p (a m - c m)) =
      paired_integral_sum p n σ lo hi a c j := by
  fin_cases j
  · show sum_100 p n (σ • a + σ • c) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((σ • c) m + (σ • (a - c)) m)) (com_125.mat_100 p (a m - c m)) =
      σ * (sum_100 p n a a + sum_100 p n c c)
    unfold sum_100
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => profile_pairing_smul_sub ha hc hac σ m
  · show sum_100 p n (pri_103 n (fun _ => lo) + 0) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m))
          (com_125.mat_100 p (a m - c m)) = lo * com_125.Cone.paired_integrals_eq_diagonal p n a
    unfold sum_100 com_125.Cone.paired_integrals_eq_diagonal
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (pri_103 n (fun _ => lo) + 0) m = fun _ => lo := by
      funext μ
      simp [pri_103, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min lo μ.toNNReal) m = fun μ : ℝ => min lo μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact pro_105 ha hc hac (fun m μ h => (hsupp m μ h).1) m
  · show sum_100 p n (pri_103 n (fun _ => hi) + 0) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p ((0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m))
          (com_125.mat_100 p (a m - c m)) =
      hi * com_125.Cone.paired_integrals_eq_diagonal p n c + ∑ m ∈ Finset.range n, ∫ μ in ima_100 p, ((a m μ : ℝ) - c m μ) * μ ∂rea_101 p
    unfold sum_100 com_125.Cone.paired_integrals_eq_diagonal
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := Finset.mem_range.1 hm
    have e1 : (pri_103 n (fun _ => hi) + 0) m = fun _ => hi := by
      funext μ
      simp [pri_103, hm']
    have e2 : (0 : ℕ → ℝ → ℝ≥0) m + (fun _ μ => min hi μ.toNNReal) m = fun μ : ℝ => min hi μ.toNNReal := by
      funext μ
      simp
    rw [e1, e2]
    exact pro_107 ha hc hac (fun m μ h => (hsupp m μ h).2) m

include ha hc hac harnack_imaginary_part hσ hlo hlh hhi hsupp in
theorem coo_101 (j : Fin 3) {ε : ℝ} (hε : 0 ≤ ε) :
    paired_integral_sum p n σ lo hi a c j - ε * (n * hi) ≤
      sum_100 p n (scaled_lower_upper_family n σ lo hi a j + first_coordinate_weight σ c j) c +
        ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (first_coordinate_weight σ c j m + truncated_interval_weights σ lo hi a c j m)) (com_125.mat_100 p (a m - c m)) -
        ε * ∑ m ∈ Finset.range n, pri_101 p (com_125.mat_100 p (truncated_interval_weights σ lo hi a c j m)) (com_125.mat_100 p (a m - c m)) := by
  rw [profile_pairing_eq_interval ha hc hac hsupp j]
  linarith [mul_le_mul_of_nonneg_left (profile_pairing_le_mul_hi ha hc harnack_imaginary_part hσ hlo hlh hhi hsupp (p := p) j) hε]

end Clause

end ExtendedRiemannHypothesis_1.BlockNormalForm.IntegrableFamilies
