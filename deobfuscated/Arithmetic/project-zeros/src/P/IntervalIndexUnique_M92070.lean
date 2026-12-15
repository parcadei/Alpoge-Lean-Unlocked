module
public import P.PolynomialListSizeBounds_M65761
public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisIndexStepSpec_M77663
public import P.EncodingBoundsOfSmallRange_M23469
public import P.ExistsDerivationOverAlgebraicExtension_M42796

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace PolynomialLocus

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

theorem real_slice_index_unique_1 (E : BlowupSequenceOpenCover L) {j j' : ℕ} {μ : ℝ} (h : μ ∈ E.real_slice j) (h' : μ ∈ E.real_slice j') :
    j = j' := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at h h'
  obtain ⟨t, ht, hμt⟩ := h
  obtain ⟨t', ht', h_loc_17532⟩ := h'
  rw [interval_index_unique_1 E.g hμt h_loc_17532] at ht
  exact unique_elimination_index E ht ht'

theorem mem_real_slice_iff (E : BlowupSequenceOpenCover L) {i j : ℕ} {μ : ℝ} (hμ : μ ∈ E.g.tendsto_centered_value_log i) :
    μ ∈ E.real_slice j ↔ i ∈ E.eli_100 j := by
  simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop]
  constructor
  · rintro ⟨t, ht, hμt⟩
    rwa [interval_index_unique_1 E.g hμ hμt]
  · intro hi
    exact ⟨i, hi, hμ⟩

theorem cell_index_lt_count (E : BlowupSequenceOpenCover L) {j t : ℕ} (hj : j < E.preserves_product_and_polynomial) (ht : t ∈ E.eli_100 j) : t < E.g.K := by
  simp only [BlowupSequenceOpenCover.eli_100, Finset.mem_Ico] at ht
  rw [E.canonical_order_change_frame]
  have h1 : (j + 1) * E.N₁ ≤ E.N₁ * E.preserves_product_and_polynomial := by
    rw [mul_comm]; exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hj)
  exact lt_of_lt_of_le ht.2 ((Nat.sub_le _ _).trans h1)

theorem measurable_set_real_slice (E : BlowupSequenceOpenCover L) (j : ℕ) : MeasurableSet (E.real_slice j) := by
  unfold BlowupSequenceOpenCover.real_slice
  exact Finset.measurableSet_biUnion _ (fun t _ => measurableSet_Ioc)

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

theorem frame_power_series_condition_1 (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} {m : ℕ} (wed_100 : ∀ τ j k, v τ j k ≤ 1)
    (hanti : ∀ τ j k, v τ j (k + 1) ≤ v τ j k) (hm : ∀ τ j k, m ≤ k → v τ j k = 0) : galois_weight_type.power_series_evaluation_condition E.g m (E.frame_vanishing_and_independence v) := by
  intro τ
  refine ⟨⟨fun k => ?_, ⟨1, fun k μ => frame_weight_le_one E wed_100 τ k μ⟩, fun k μ => ?_, fun k hk => ?_⟩,
    frame_satisfies_ball_bound E v τ, fun k μ => frame_weight_le_one E wed_100 τ k μ⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.preserves_product_and_polynomial, v τ j k * (E.real_slice j).indicator 1 μ)
    exact Finset.measurable_sum _
      (fun j _ => (measurable_one.indicator (measurable_set_real_slice E j)).const_mul _)
  · simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence]
    exact Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (hanti τ j k) (zero_le))
  · funext μ
    have h0 : ∀ j, v τ j k = 0 := fun j => hm τ j k hk
    simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, h0, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

theorem frame_weight_le (E : BlowupSequenceOpenCover L) {v : PrimeSumParameters_1 L} {g : PolynomialListBounds L} (wed_100 : ∀ τ j k, v τ j k ≤ 1)
    (h0 : ∀ τ j k, ¬ k < g τ j → v τ j k = 0) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.frame_vanishing_and_independence v τ k μ ≤ E.exists_multiple_of_eigenvalue_mem g τ k μ := by
  classical
  simp only [BlowupSequenceOpenCover.frame_vanishing_and_independence, BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem]
  refine Finset.sum_le_sum (fun j _ => ?_)
  by_cases hk : k < g τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left (zero_le) (wed_100 τ j k)
  · rw [if_neg hk, h0 τ j k hk, zero_mul]

theorem galois_index_step_idempotent_1 (E : BlowupSequenceOpenCover L) (x : (L ≃ₐ[ℚ] L) × ℕ) : E.galois_index_step (E.galois_index_step x) = E.galois_index_step x := by
  have hm := E.one_le_initial_index
  have h1 := Nat.div_add_mod' (E.preserves_product_and_polynomial - 1 - x.2) E.m₁
  have h2 := Nat.mod_lt (E.preserves_product_and_polynomial - 1 - x.2) (show E.m₁ > 0 by omega)
  have h3 := Nat.div_mul_le_self (E.preserves_product_and_polynomial - 1 - x.2) E.m₁
  have h0 : (E.preserves_product_and_polynomial - 1 - (x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0 := by
    apply Nat.div_eq_of_lt
    omega
  show (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - (x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁) *
      (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - x.2) / E.m₁) * x.1),
    x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁ + (E.preserves_product_and_polynomial - 1 - (x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ * E.m₁) =
      (E.DifferentialGeneratingSystem⁻¹ ^ ((E.preserves_product_and_polynomial - 1 - x.2) / E.m₁) * x.1, x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁)
  rw [h0, pow_zero, one_mul, zero_mul, add_zero]

theorem index_step_lt (E : BlowupSequenceOpenCover L) {x : (L ≃ₐ[ℚ] L) × ℕ} (hx : x.2 < E.preserves_product_and_polynomial) : (E.galois_index_step x).2 < E.preserves_product_and_polynomial := by
  have h3 := Nat.div_mul_le_self (E.preserves_product_and_polynomial - 1 - x.2) E.m₁
  show x.2 + (E.preserves_product_and_polynomial - 1 - x.2) / E.m₁ * E.m₁ < E.preserves_product_and_polynomial
  omega

end PolynomialLocus

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldIntegration_8
