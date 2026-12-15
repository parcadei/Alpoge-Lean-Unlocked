module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.WeightIntegralEqDoubleSum_M09873

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace NumberFieldMeasures_1

theorem interval_index_unique_1 (g : FiniteSetWithZeroAndFinset) {i t : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (ht : μ ∈ g.tendsto_centered_value_log t) : i = t := by
  have key : ∀ {a b : ℕ}, a < b → μ ∈ g.tendsto_centered_value_log a → μ ∈ g.tendsto_centered_value_log b → False := by
    intro a b hab ha hb
    have h_lt_1109 : a + 1 ≤ b := hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast h_lt_1109
    have h1 : g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.inv_sq_pos.le)) g.beta_condition.le
    simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at ha hb
    linarith [ha.2, hb.1]
  rcases lt_trichotomy i t with h | h | h
  · exact (key h hi ht).elim
  · exact h
  · exact (key h ht hi).elim

theorem cell_index_lt_count (E : BlowupSequenceOpenCover L) {j t : ℕ} (hj : j < E.preserves_product_and_polynomial) (ht : t ∈ E.eli_100 j) : t < E.g.K := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
  rw [E.canonical_order_change_frame]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.preserves_product_and_polynomial := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem unique_elimination_index (E : BlowupSequenceOpenCover L) {j j' t : ℕ} (h : t ∈ E.eli_100 j) (h' : t ∈ E.eli_100 j') : j = j' := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at h h'
  have key : ∀ {a b : ℕ}, a < b → t < (a + 1) * E.N₁ - 1 → b * E.N₁ ≤ t → False := by
    intro a b hab ha hb
    have h1 : (a + 1) * E.N₁ ≤ b * E.N₁ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hab)
    exact lt_irrefl t (lt_of_lt_of_le (lt_of_lt_of_le ha (Nat.sub_le _ _)) (h1.trans hb))
  rcases lt_trichotomy j j' with hl | hl | hl
  · exact (key hl h.2 h'.1).elim
  · exact hl
  · exact (key hl h'.2 h.1).elim

theorem mem_real_slice_iff (E : BlowupSequenceOpenCover L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendsto_centered_value_log i) :
    μ ∈ E.real_slice j ↔ i ∈ E.eli_100 j := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [interval_index_unique_1 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem real_slice_index_unique_1 (E : BlowupSequenceOpenCover L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.real_slice j) (h' : μ ∈ E.real_slice j') : j = j' := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_loc_17532⟩ := h'
  rw [interval_index_unique_1 E.g hμt h_loc_17532] at ht
  exact unique_elimination_index E ht ht'

theorem measurable_set_real_slice (E : BlowupSequenceOpenCover L) (j : ℕ) : MeasurableSet (E.real_slice j) := by
  unfold BlowupSequenceOpenCover.real_slice
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

open Classical in
theorem interval_weight_eq (E : BlowupSequenceOpenCover L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) (r : ℕ) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.prime_data_of_galois_weights σ r τ j k =
      if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < r then (σ (τ, j) k / (E.A : ℝ)).toNNReal else 0 := rfl

theorem mem_configuration_of_fixed (E : BlowupSequenceOpenCover L) {τ : L ≃ₐ[ℚ] L} {j : ℕ} (hj : j < E.preserves_product_and_polynomial) (ht : E.galois_index_step (τ, j) = (τ, j)) :
    (τ, j) ∈ E.configuration_weight_sum := by
  classical
  simp only [BlowupSequenceOpenCover.configuration_weight_sum, Finset.mem_image]
  exact ⟨(τ, j), by simp [hj], ht⟩

theorem galois_weight_le_one (E : BlowupSequenceOpenCover L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.configuration_weight_sum, ∀ k, σ V k ≤ E.A) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) : E.prime_data_of_galois_weights σ r τ j k ≤ 1 := by
  rw [interval_weight_eq]
  split_ifs with hc
  · have h1 : σ (τ, j) k / (E.A : ℝ) ≤ 1 :=
      div_le_one_of_le₀ (hσ _ (mem_configuration_of_fixed E hc.1 hc.2.1) k) E.A.coe_nonneg
    exact (Real.toNNReal_le_toNNReal h1).trans_eq Real.toNNReal_one
  · exact zero_le_one

theorem prime_data_succ_le (E : BlowupSequenceOpenCover L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} (r : ℕ)
    (hσ : ∀ V ∈ E.configuration_weight_sum, Antitone (σ V)) (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.prime_data_of_galois_weights σ r τ j (k + 1) ≤ E.prime_data_of_galois_weights σ r τ j k := by
  rw [interval_weight_eq, interval_weight_eq]
  by_cases hc : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k + 1 < r
  · have h_le_3296 : k < r := by have := hc.2.2; omega
    have hc' : j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < r := ⟨hc.1, hc.2.1, h_le_3296⟩
    rw [if_pos hc, if_pos hc']
    exact Real.toNNReal_le_toNNReal
      (div_le_div_of_nonneg_right (hσ _ (mem_configuration_of_fixed E hc.1 hc.2.1) (Nat.le_succ k)) E.A.coe_nonneg)
  · rw [if_neg hc]
    exact zero_le

theorem prime_data_eq_zero_of_le (E : BlowupSequenceOpenCover L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {r k : ℕ} (hk : r ≤ k)
    (τ : L ≃ₐ[ℚ] L) (j : ℕ) : E.prime_data_of_galois_weights σ r τ j k = 0 := by
  rw [interval_weight_eq, if_neg]
  rintro ⟨_, _, h⟩
  omega

theorem frame_weight_le_one (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} (wed_100 : ∀ τ j k, v τ j k ≤ 1) (τ : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.frame_vanishing_and_independence v τ k μ ≤ 1 := by
  classical
  simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
  by_cases hμ : ∃ j₀ ∈ Finset.range E.preserves_product_and_polynomial, μ ∈ E.real_slice j₀
  · obtain ⟨j₀, degree_budget, h_arg_109⟩ := hμ
    rw [Finset.sum_eq_single j₀]
    · rw [Set.indicator_of_mem h_arg_109, Pi.one_apply, mul_one]
      exact wed_100 τ j₀ k
    · intro b _ hb
      have hb' : μ ∉ E.real_slice b := fun h => hb (real_slice_index_unique_1 E h h_arg_109)
      simp [Set.indicator_apply, hb']
    · intro h
      exact (h degree_budget).elim
  · rw [Finset.sum_eq_zero]
    · exact zero_le_one
    · intro j hj
      have hj' : μ ∉ E.real_slice j := fun h => hμ ⟨j, hj, h⟩
      simp [Set.indicator_apply, hj']

theorem frame_satisfies_ball_bound (E : BlowupSequenceOpenCover L) (v : PrimeSumParameters_1 L) (τ : L ≃ₐ[ℚ] L) : E.g.is_ball_bound (E.frame_vanishing_and_independence v τ) := by
  classical
  refine ⟨fun k i _ μ hμ μ' hμ' => ?_, fun k μ hμ => ?_⟩
  · simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    congr 1
    by_cases hc : i ∈ E.eli_100 j
    · rw [Set.indicator_of_mem ((mem_real_slice_iff E hμ).2 hc),
        Set.indicator_of_mem ((mem_real_slice_iff E hμ').2 hc)]
      rfl
    · have h1 : μ ∉ E.real_slice j := fun h => hc ((mem_real_slice_iff E hμ).1 h)
      have h2 : μ' ∉ E.real_slice j := fun h => hc ((mem_real_slice_iff E hμ').1 h)
      simp [Set.indicator_apply, h1, h2]
  · simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
    refine Finset.sum_eq_zero (fun j hj => ?_)
    have h1 : μ ∉ E.real_slice j := by
      intro h
      simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h
      obtain ⟨t, ht, hμt⟩ := h
      exact hμ t (cell_index_lt_count E (Finset.mem_range.mp hj) ht) hμt
    simp [Set.indicator_apply, h1]

theorem frame_weight_family_bounded (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} {m : ℕ} (wed_100 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) :
    nonnegative_function_family_bound m (E.frame_vanishing_and_independence v τ) := by
  refine ⟨fun k => ?_, ⟨1, fun k μ => frame_weight_le_one E wed_100 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.preserves_product_and_polynomial, v τ j k * (E.real_slice j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_set_real_slice E j)).const_mul _)
  · simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem frame_power_series_condition_1 (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} {m : ℕ} (wed_100 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) :=
  fun τ => ⟨frame_weight_family_bounded E wed_100 hanti hm τ, frame_satisfies_ball_bound E v τ, fun k μ => frame_weight_le_one E wed_100 τ k μ⟩

theorem galois_weight_configuration_sum (E : BlowupSequenceOpenCover L) (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m)
    (h0 : ∀ V j, 0 ≤ σ V j) (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) ^ 2 * galois_weight_pairing_2 m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) =
      ∑ V ∈ E.configuration_weight_sum, E.arithmetic_measure_constant * ∑ j ∈ Finset.range F, σ V j ^ 2 := by
  classical
  have hind : ∀ j μ, (E.real_slice j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.eli_100 j, (E.g.tendsto_centered_value_log t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.real_slice j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.eli_100 j, μ ∈ E.g.tendsto_centered_value_log t := by
        simpa [BlowupSequenceOpenCover.real_slice] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (fun h => ht' (interval_index_unique_1 E.g h hμt)) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.eli_100 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.two_le_threshold
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [BlowupSequenceOpenCover.eli_100, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_loc_11633 : ∀ j, IntegrableOn (fun μ : ℝ => (E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ContinuousFieldMeasure.integrable_indicator_div_on_positive E.g t
  have h_loc_8839 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ = E.arithmetic_measure_constant := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ContinuousFieldMeasure.integrable_indicator_div_on_positive E.g t]
    simp_rw [ContinuousFieldMeasure.integral_indicator_div_eq_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, BlowupSequenceOpenCover.arithmetic_measure_constant]
  have hsq : ∀ τ k μ, ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) * ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 * (E.real_slice j).indicator (1 : ℝ → ℝ) μ := by
    intro τ k μ
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, NNReal.coe_sum]
    by_cases hμ : ∃ j₀ ∈ Finset.range E.preserves_product_and_polynomial, μ ∈ E.real_slice j₀
    · obtain ⟨j₀, degree_budget, h_arg_109⟩ := hμ
      have hz : ∀ b ∈ Finset.range E.preserves_product_and_polynomial, b ≠ j₀ → μ ∉ E.real_slice b :=
        fun b _ hb h => hb (real_slice_index_unique_1 E h h_arg_109)
      have e1 : ∑ j ∈ Finset.range E.preserves_product_and_polynomial, ((E.prime_data_of_galois_weights σ F τ j k * (E.real_slice j).indicator 1 μ : ℝ≥0) : ℝ) =
          E.prime_data_of_galois_weights σ F τ j₀ k := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_arg_109]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h degree_budget).elim
      have e2 : ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 * (E.real_slice j).indicator (1 : ℝ → ℝ) μ =
          (E.prime_data_of_galois_weights σ F τ j₀ k : ℝ) ^ 2 := by
        rw [Finset.sum_eq_single j₀]
        · simp [Set.indicator_apply, h_arg_109]
        · intro b hb hbj
          simp [Set.indicator_apply, hz b hb hbj]
        · intro h
          exact (h degree_budget).elim
      rw [e1, e2, sq]
    · have hz : ∀ j ∈ Finset.range E.preserves_product_and_polynomial, μ ∉ E.real_slice j := fun j hj h => hμ ⟨j, hj, h⟩
      have e1 : ∑ j ∈ Finset.range E.preserves_product_and_polynomial, ((E.prime_data_of_galois_weights σ F τ j k * (E.real_slice j).indicator 1 μ : ℝ≥0) : ℝ) = 0 :=
        Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      have e2 : ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 * (E.real_slice j).indicator (1 : ℝ → ℝ) μ =
          0 := Finset.sum_eq_zero fun j hj => by simp [Set.indicator_apply, hz j hj]
      rw [e1, e2, mul_zero]
  have h_loc_1352 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ),
      ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) * ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) / μ =
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 * E.arithmetic_measure_constant := by
    intro τ k
    have h : (fun μ : ℝ => ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) *
        ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 * ((E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      rw [hsq, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => mul_div_assoc _ _ _
    rw [h, integral_finsetSum _ fun j _ => (h_loc_11633 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_loc_8839]
  have hθ : ∀ τ j k, (E.A : ℝ) ^ 2 * (E.prime_data_of_galois_weights σ F τ j k : ℝ) ^ 2 =
      if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k ^ 2 else 0 := by
    intro τ j k
    rw [← mul_pow]
    unfold BlowupSequenceOpenCover.prime_data_of_galois_weights
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_loc_21736 := h1 (τ, j) k
        rw [hA] at h_loc_21736 ⊢
        have : σ (τ, j) k = 0 := le_antisymm h_loc_21736 (h0 _ _)
        rw [this]
        ring
      · field_simp
    · simp
  have hfix : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.preserves_product_and_polynomial →
      E.galois_index_step (E.galois_index_step x) = E.galois_index_step x ∧ (E.galois_index_step x).2 < E.preserves_product_and_polynomial := by
    rintro ⟨τ', j'⟩ hj'
    have hm := E.one_le_initial_index
    have h1 := Nat.mod_add_div (E.preserves_product_and_polynomial - 1 - j') E.m₁
    have h2 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - j') (by omega : 0 < E.m₁)
    rw [mul_comm] at h1
    have matrix_comparison_of_local_data : (E.preserves_product_and_polynomial - 1 - (j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁)) / E.m₁ = 0 :=
      Nat.div_eq_of_lt (by simp only at hj'; omega)
    refine ⟨?_, ?_⟩
    · show (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - (j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁)) / E.m₁) *
          (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - j') / E.m₁) * τ'),
          j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁ + (E.preserves_product_and_polynomial - 1 - (j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
        (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - j') / E.m₁) * τ', j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁)
      rw [matrix_comparison_of_local_data, pow_zero, one_mul, zero_mul, add_zero]
    · show j' + (E.preserves_product_and_polynomial - 1 - j') / E.m₁ * E.m₁ < E.preserves_product_and_polynomial
      simp only at hj'
      omega
  have h_loc_23393 : E.configuration_weight_sum = (Finset.univ ×ˢ Finset.range E.preserves_product_and_polynomial).filter (fun x => E.galois_index_step x = x) := by
    ext x
    simp only [BlowupSequenceOpenCover.configuration_weight_sum, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold galois_weight_pairing_2 profile_comparison
  simp_rw [h_loc_1352]
  rw [h_loc_23393, Finset.sum_filter, Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp_rw [Finset.mul_sum, ← mul_assoc, hθ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < E.preserves_product_and_polynomial := Finset.mem_range.1 hj
  by_cases ht : E.galois_index_step (τ, j) = (τ, j)
  · simp only [hj', ht, true_and, if_true, ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have e : (Finset.range m).filter (· < F) = Finset.range F := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [e]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · simp [ht]

end NumberFieldMeasures_1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDistributions

end
