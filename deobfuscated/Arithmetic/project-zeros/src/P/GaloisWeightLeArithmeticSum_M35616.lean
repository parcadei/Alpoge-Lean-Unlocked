module

public import P.PolynomialListSizeBounds_M65761
public import P.GaloisFieldMeasureCondition_M09036
public import P.WeightIntegralEqDoubleSum_M09873
public import P.DisjointOfIndexNe_M04793

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : BlowupSequenceOpenCover L)

theorem galois_weight_le_arithmetic_sum (σ : (L ≃ₐ[ℚ] L) × ℕ → ℕ → ℝ) {m F : ℕ} (hF : F ≤ m) (h0 : ∀ V j, 0 ≤ σ V j)
    (h1 : ∀ V j, σ V j ≤ E.A) :
    (E.A : ℝ) * galois_weight_bound_2 m (E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F)) = ∑ V ∈ E.configuration_weight_sum, E.arithmetic_measure_constant * ∑ j ∈ Finset.range F, σ V j := by
  classical
  have hind : ∀ j μ, (E.real_slice j).indicator (1 : ℝ → ℝ) μ =
      ∑ t ∈ E.eli_100 j, (E.g.tendsto_centered_value_log t).indicator (1 : ℝ → ℝ) μ := by
    intro j μ
    by_cases h : μ ∈ E.real_slice j
    · obtain ⟨t, ht, hμt⟩ : ∃ t ∈ E.eli_100 j, μ ∈ E.g.tendsto_centered_value_log t := by
        simpa [real_slice] using h
      rw [Set.indicator_of_mem h, Finset.sum_eq_single t (fun t' _ ht' => Set.indicator_of_notMem
        (Set.disjoint_left.1 (FiniteSetWithZeroAndFinset.disjoint_of_index_ne _ ht'.symm) hμt) _) (fun h' => absurd ht h'),
        Set.indicator_of_mem hμt]
    · rw [Set.indicator_of_notMem h]
      refine (Finset.sum_eq_zero fun t ht => Set.indicator_of_notMem (fun hμ => h ?_) _).symm
      simp only [real_slice, Set.mem_iUnion]
      exact ⟨t, ht, hμ⟩
  have hcard : ∀ j, ((E.eli_100 j).card : ℝ) = (E.N₁ : ℝ) - 1 := by
    intro j
    have h2 := E.two_le_threshold
    have e : (j + 1) * E.N₁ - 1 - j * E.N₁ = E.N₁ - 1 := by rw [Nat.add_mul, one_mul]; omega
    rw [eli_100, Nat.card_Ico, e, Nat.cast_sub (by omega), Nat.cast_one]
  have h_loc_11633 : ∀ j, IntegrableOn (fun μ : ℝ => (E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ) (Set.Ioi 0) := by
    intro j
    simp_rw [hind, Finset.sum_div]
    exact integrable_finset_sum _ fun t _ => ContinuousFieldMeasure.integrable_indicator_div_on_positive E.g t
  have h_loc_8839 : ∀ j, ∫ μ in Set.Ioi (0 : ℝ), (E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ = E.arithmetic_measure_constant := by
    intro j
    simp_rw [hind, Finset.sum_div]
    rw [integral_finsetSum _ fun t _ => ContinuousFieldMeasure.integrable_indicator_div_on_positive E.g t]
    simp_rw [ContinuousFieldMeasure.integral_indicator_div_eq_eta]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, arithmetic_measure_constant]
  have h_loc_1352 : ∀ τ k, ∫ μ in Set.Ioi (0 : ℝ), ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) / μ =
      ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) * E.arithmetic_measure_constant := by
    intro τ k
    have h : (fun μ : ℝ => ((E.frame_vanishing_and_independence (E.prime_data_of_galois_weights σ F) τ k μ : ℝ≥0) : ℝ) / μ) = fun μ =>
        ∑ j ∈ Finset.range E.preserves_product_and_polynomial, (E.prime_data_of_galois_weights σ F τ j k : ℝ) * ((E.real_slice j).indicator (1 : ℝ → ℝ) μ / μ) := by
      funext μ
      simp only [frame_vanishing_and_independence, NNReal.coe_sum, NNReal.coe_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ContinuousFieldMeasure.coe_indicator_one, mul_div_assoc]
    rw [h, integral_finsetSum _ fun j _ => (h_loc_11633 j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, h_loc_8839]
  have hθ : ∀ τ j k, (E.A : ℝ) * (E.prime_data_of_galois_weights σ F τ j k : ℝ) =
      if j < E.preserves_product_and_polynomial ∧ E.galois_index_step (τ, j) = (τ, j) ∧ k < F then σ (τ, j) k else 0 := by
    intro τ j k
    unfold prime_data_of_galois_weights
    split_ifs with h
    · rw [Real.coe_toNNReal _ (div_nonneg (h0 _ _) E.A.coe_nonneg)]
      rcases eq_or_ne (E.A : ℝ) 0 with hA | hA
      · have h_loc_21736 := h1 (τ, j) k
        rw [hA] at h_loc_21736 ⊢
        rw [zero_mul]
        linarith [h0 (τ, j) k]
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
    simp only [configuration_weight_sum, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_range]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨(hfix y hy).2, (hfix y hy).1⟩
    · rintro ⟨hx, hx'⟩
      exact ⟨x, hx, hx'⟩
  unfold galois_weight_bound_2 weight_family_integral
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

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover

end
