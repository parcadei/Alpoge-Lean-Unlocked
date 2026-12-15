module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.GaloisIndexStepSpec_M77663
public import P.GaloisPowerSeriesBound_M56326

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace LocalVolume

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

open Classical in
def transform_polynomial_bounds (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) : PolynomialListBounds L := fun τ j =>
  if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) then E.conjugate_index_1 f (τ, j) else 0

open Classical in
theorem galois_fixed_weight_apply (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    transform_polynomial_bounds E f τ j = if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) then E.conjugate_index_1 f (τ, j) else 0 := rfl

theorem conjugate_weight_le (E : BlowupSequenceOpenCover L) {f : PolynomialListBounds L} {F : ℕ} (hF : ∀ V, E.conjugate_index_1 f V ≤ F) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    transform_polynomial_bounds E f τ j ≤ F := by
  rw [galois_fixed_weight_apply]
  split_ifs
  · exact hF _
  · exact Nat.zero_le _

theorem conjugate_index_apply (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.conjugate_index_1 (transform_polynomial_bounds E f) V = transform_polynomial_bounds E f V.1 V.2 := by
  classical
  unfold BlowupSequenceOpenCover.conjugate_index_1
  refine Finset.sum_eq_single V (fun b hb eva_108 => ?_) (fun hV => ?_)
  · rw [Finset.mem_filter] at hb
    rw [galois_fixed_weight_apply, if_neg]
    rintro ⟨_, ht⟩
    have ht' : E.galois_index_step b = b := ht
    exact eva_108 (ht'.symm.trans hb.2)
  · rw [galois_fixed_weight_apply, if_neg]
    rintro ⟨hj, ht⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hj⟩, ht⟩)

theorem frame_vanishing_of_support (E : BlowupSequenceOpenCover L) {σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ} {f : PolynomialListBounds L} (r : ℕ)
    (hσ1 : ∀ V ∈ E.configuration_weight_sum, ∀ k, σ V k ≤ E.A) (h_le_6533 : ∀ V ∈ E.configuration_weight_sum, ∀ k, E.conjugate_index_1 f V ≤ k → σ V k = 0)
    (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) : E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ r) τ k μ ≤ E.exists_multiple_of_eigenvalue_mem (transform_polynomial_bounds E f) τ k μ := by
  classical
  simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < transform_polynomial_bounds E f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (galois_weight_le_one E r hσ1 τ j k)
  · rw [if_neg hk]
    have h0 : E.prime_data_of_galois_weights σ r τ j k = 0 := by
      rw [interval_weight_eq]
      split_ifs with hc
      · rw [galois_fixed_weight_apply, if_pos ⟨hc.1, hc.2.1⟩, not_lt] at hk
        rw [h_le_6533 _ (mem_configuration_of_fixed E hc.1 hc.2.1) k hk, zero_div, Real.toNNReal_zero]
      · rfl
    rw [h0, zero_mul]

end LocalVolume

open LocalVolume in
theorem frame_power_series_condition (hH : Quantitative_1.galois_field_measure_condition L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : BlowupSequenceOpenCover L, E.AffineRelationSystem c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → PolynomialListBounds L) (n m F : ℕ) (Λ : ℝ), E.PolynomialListSizeBounds f n m F Λ →
      galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) ∧
        E.galois_weight_bound_1 m F (E.Z ^ k)⁻¹ (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) := by
  intro k
  obtain ⟨c, hc⟩ := galois_power_series_bound hH k
  refine ⟨c, fun E hE ι _ _ f n m F Λ h => ?_⟩
  have h_loc_12459 : ∀ V ∈ E.configuration_weight_sum, ∀ j, E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j ≤ E.A := fun V hV j =>
    (E.combined_conjugate_bound_le h hV j).trans h.scaled_quotient_le
  have h_mem_851 : ∀ V ∈ E.configuration_weight_sum, Antitone (E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V) := fun V hV =>
    (E.conjugate_bounds_nonneg (combine_polynomial_list_bounds f) hV).1
  have h_le_6533 : ∀ V ∈ E.configuration_weight_sum, ∀ j, E.conjugate_index_1 (combine_polynomial_list_bounds f) V ≤ j → E.conjugate_bound_sequence (combine_polynomial_list_bounds f) V j = 0 :=
    fun V hV j hj => E.conjugate_sequence_eq_zero (combine_polynomial_list_bounds f) hV hj
  have hon : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights (E.conjugate_bound_sequence (combine_polynomial_list_bounds f)) F)) :=
    frame_power_series_condition_1 E (galois_weight_le_one E F h_loc_12459) (prime_data_succ_le E F h_mem_851)
      (fun τ j k' hk' => prime_data_eq_zero_of_le E _ (h.degree_le_size.trans hk') τ j)
  refine ⟨hon, ?_⟩
  have hm1 : 1 ≤ m := h.one_le_parameter.trans h.n_le_m
  have map_zeta_ratio : (1 : ℝ) ≤ E.Z := by linarith [E.number_field_measure_eq]
  have polynomial_data_16 : (F : ℝ) ≤ E.Z ^ 3 := by
    calc (F : ℝ) ≤ m := by exact_mod_cast h.degree_le_size
      _ ≤ E.Z := h.m_le_z
      _ ≤ E.Z ^ 3 := le_self_pow₀ map_zeta_ratio (by norm_num)
  refine hc E hE m F _ (transform_polynomial_bounds E (combine_polynomial_list_bounds f)) hm1 h.m_le_z h.nat_abs_le_level_bound polynomial_data_16 (fun τ j => ?_) hon
    (fun τ k' μ => frame_vanishing_of_support E F h_loc_12459 h_le_6533 τ k' μ) (fun V => ?_)
  · exact (conjugate_weight_le E h.flat_sum_le τ j).trans h.degree_le_size
  · rw [conjugate_index_apply]
    exact conjugate_weight_le E h.flat_sum_le V.1 V.2

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
