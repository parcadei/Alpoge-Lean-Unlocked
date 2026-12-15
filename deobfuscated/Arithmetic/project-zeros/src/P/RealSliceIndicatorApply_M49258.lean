module

public import P.ScaledCoordinateMeasure_M95856
public import P.GaloisFieldMeasureCondition_M09036
public import P.ResidueReindexOfCoordinateAgreement_M27845

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem real_slice_indicator_apply (E : BlowupSequenceOpenCover L) (τ : L ≃ₐ[ℚ] L) (i F : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i F) τ' k μ =
      if τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k < F then (E.real_slice i).indicator 1 μ else 0 := by
  unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem galois_polynomial_bounds
  by_cases hτ : τ' = τ
  · by_cases hi : i < E.preserves_product_and_polynomial
    · rw [Finset.sum_eq_single i]
      · by_cases hk : k < F <;> simp [hτ, hi, hk]
      · intro j _ hj
        simp [hj]
      · intro h
        exact absurd (Finset.mem_range.2 hi) h
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro j hj
        have hji : j ≠ i := fun h => hi (by rw [← h]; exact Finset.mem_range.1 hj)
        simp [hji]
  · rw [Finset.sum_eq_zero]
    · simp [hτ]
    · intro j _
      simp [hτ]

theorem coordinate_eigenvalue_bound (E : BlowupSequenceOpenCover L) (f : PolynomialListBounds L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (τ' : L ≃ₐ[ℚ] L) (k : ℕ)
    (μ : ℝ) : E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f τ i)) τ' k μ ≤ E.exists_multiple_of_eigenvalue_mem f τ' k μ := by
  rw [real_slice_indicator_apply]
  by_cases hc : τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k < f τ i
  · rw [if_pos hc, hc.1]
    unfold BlowupSequenceOpenCover.exists_multiple_of_eigenvalue_mem
    calc (E.real_slice i).indicator 1 μ
        = (fun j => if k < f τ j then (E.real_slice j).indicator (1 : ℝ → ℝ≥0) μ else 0) i := by
          simp [hc.2.2]
      _ ≤ _ := Finset.single_le_sum
          (f := fun j => if k < f τ j then (E.real_slice j).indicator (1 : ℝ → ℝ≥0) μ else 0)
          (fun _ _ => zero_le) (Finset.mem_range.2 hc.2.1)
  · rw [if_neg hc]
    exact zero_le

theorem galois_polynomial_coordinate_bound (E : BlowupSequenceOpenCover L) {m : ℕ} {f : PolynomialListBounds L} (h : galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem f))
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) : galois_weight_type.power_series_evaluation_condition E.g m (E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f τ i))) := by
  intro τ'
  obtain ⟨⟨-, -, -, hz⟩, -, h1⟩ := h τ'
  have hle := coordinate_eigenvalue_bound E f τ i τ'
  refine ⟨⟨?_, ⟨1, fun k μ => (hle k μ).trans (h1 k μ)⟩, ?_, ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · intro k
    by_cases hc : τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k < f τ i
    · have hf : E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f τ i)) τ' k = (E.real_slice i).indicator 1 :=
        funext fun μ => by rw [real_slice_indicator_apply, if_pos hc]
      rw [hf]
      exact measurable_const.indicator (NumberFieldMeasure_3.measurable_set_real_slice_1 E i)
    · have hf : E.exists_multiple_of_eigenvalue_mem (galois_polynomial_bounds τ i (f τ i)) τ' k = 0 :=
        funext fun μ => by rw [real_slice_indicator_apply, if_neg hc]; rfl
      rw [hf]
      exact measurable_const
  · intro k μ
    rw [real_slice_indicator_apply, real_slice_indicator_apply]
    by_cases h2 : τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k + 1 < f τ i
    · rw [if_pos h2, if_pos ⟨h2.1, h2.2.1, (Nat.lt_succ_self k).trans h2.2.2⟩]
    · rw [if_neg h2]
      exact zero_le
  · intro k hk
    funext μ
    exact le_antisymm ((hle k μ).trans (congrFun (hz k hk) μ).le) (zero_le)
  · intro k t _ μ hμ μ' hμ'
    rw [real_slice_indicator_apply, real_slice_indicator_apply]
    by_cases hc : τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k < f τ i
    · rw [if_pos hc, if_pos hc]
      by_cases hti : t ∈ E.eli_100 i
      · simp [Set.indicator_of_mem ((NumberFieldMeasure_3.mem_real_slice_iff_1 E hμ).2 hti),
          Set.indicator_of_mem ((NumberFieldMeasure_3.mem_real_slice_iff_1 E hμ').2 hti)]
      · simp [Set.indicator_of_notMem (fun h => hti ((NumberFieldMeasure_3.mem_real_slice_iff_1 E hμ).1 h)),
          Set.indicator_of_notMem (fun h => hti ((NumberFieldMeasure_3.mem_real_slice_iff_1 E hμ').1 h))]
    · rw [if_neg hc, if_neg hc]
  · intro k μ hμ
    rw [real_slice_indicator_apply]
    by_cases hc : τ' = τ ∧ i < E.preserves_product_and_polynomial ∧ k < f τ i
    · rw [if_pos hc]
      refine Set.indicator_of_notMem (fun hp => ?_) _
      simp only [BlowupSequenceOpenCover.real_slice, Set.mem_iUnion, exists_prop] at hp
      obtain ⟨t, ht, hμt⟩ := hp
      exact hμ t (NumberFieldMeasure_3.iterate_parameter_lt_bound E ht hc.2.1) hμt
    · rw [if_neg hc]

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.NumberFieldDensity

end
