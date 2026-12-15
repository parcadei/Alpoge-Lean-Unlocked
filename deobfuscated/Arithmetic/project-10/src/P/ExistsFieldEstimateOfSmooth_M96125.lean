module
public import P.RationalFiberCardBound_M40494
public import P.FiniteMeasureCondition_M74365

@[expose] public section

namespace Corollaries_1.PrimeWeights_3

open AbcStatement_1

theorem exists_field_estimate_of_smooth (h : SmoothHypersurfaceEstimates) : ∃ K : ℕ → ℕ, number_field_estimate K := by
  choose K hK using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈K n⌉₊, fun n a b c ha hb hab habc => ?_⟩
  refine (hK n a b c ha hb hab habc).trans ?_
  gcongr
  exact Nat.le_ceil _

theorem exists_finset_bound_of_polynomial (h : multivariate_degree_condition) : ∃ C : ℕ → ℕ, uniform_measure_bound C := by
  choose C hC using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  refine ⟨fun n => ⌈C n⌉₊, fun n X Y hX hY S hS => (hC n X Y hX hY S hS).trans ?_⟩
  have : 0 ≤ Y * X ^ (1 / ((n : ℝ) + 1)) := by positivity
  calc C n * Y * X ^ (1 / ((n : ℝ) + 1)) = C n * (Y * X ^ (1 / ((n : ℝ) + 1))) := by ring
    _ ≤ ⌈C n⌉₊ * (Y * X ^ (1 / ((n : ℝ) + 1))) := by gcongr; exact Nat.le_ceil _
    _ = _ := by ring

theorem finset_estimate_of_computations (h₁ : effective_count_condition_1) (h₂ : effective_size_bound)
    (h₃ : finite_enumeration_condition_2) (h₄ : computable_majorant_condition) (h₅ : computable_finset_condition) (h₆ : finite_computability_condition_2)
    (h₇ : effective_cardinality_condition) (h₈ : effective_finset_bound_1) : finite_set_bound_of_measure_estimates :=
  fun K C hK hC => h₈ (h₃ h₁ (h₂ h₁)) K C (h₄ K hK)
    (h₇ (h₃ h₁ (h₂ h₁)) (h₅ h₁) h₆ K C hK (h₄ K hK) hC)

theorem finset_estimate_of_pair_count (h : finite_set_bound_of_measure_estimates) (h₆ : finite_computability_condition_2)
    (h₉ : finite_search_bound) (h₁₀ : integer_pair_count_bound) (h₁₁ : computable_card_bound) : finite_count_bound_of_uniform_measure_bound :=
  fun K C hK hC => h₁₁ _ (h K C hK hC) (h₉ h₆) h₁₀

theorem combined_finset_estimate (h : finite_set_bound_of_measure_estimates) (h' : finite_count_bound_of_uniform_measure_bound)
    (h₁₂ : finite_computation_condition) (h₁₃ : finite_search_condition) : finite_set_condition_15 :=
  fun K C hK hC => h₁₃ _ _ (h K C hK hC) (h' K C hK hC) h₁₂

theorem finite_set_condition_of_measure_estimates (h : finite_set_bound_of_measure_estimates) (h₁ : finite_measure_hypothesis_1)
    (h₂ : planar_volume_tail_bound) (h₃ : finite_measure_condition_1) (h₄ : signed_region_volume_sum_error_bound) (h₅ : integer_pair_region_finite)
    (h₆ : measurable_finset_condition) (h₇ : finite_measure_estimate_7) (h₈ : finite_measure_condition_10)
    (h₉ : finite_volume_condition) (h₁₀ : finite_measure_condition_30) (h₁₁ : finite_measure_condition_4) :
    finite_set_condition_12 :=
  fun K C hK hC => h₁₁ _ (h₉ h₁ h₂ (h₆ h₃ h₄ h₅) h₅ h₇ h₈) h₁ h₅ (h₁₀ _ (h K C hK hC))

theorem finset_count_of_basic_estimate (h : finite_set_bound_of_measure_estimates) : finite_family_condition_36 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_field_estimate_of_smooth hA
  obtain ⟨C, hC⟩ := exists_finset_bound_of_polynomial hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨combined_measure_bound K C n, fun X Z hX int_109 S hS => (h K C hK hC n X Z hX int_109 S hS).trans ?_⟩
  gcongr

theorem finset_bound_of_pair_estimate (h : finite_count_bound_of_uniform_measure_bound) : finite_sum_condition_3 := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_field_estimate_of_smooth hA
  obtain ⟨C, hC⟩ := exists_finset_bound_of_polynomial hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨combined_growth_bound_1 (combined_measure_bound K C) n, fun X hX S hS => (h K C hK hC n X hX S hS).trans ?_⟩
  gcongr

theorem finset_bound_of_combined_estimate (h : finite_set_condition_15) : finite_card_condition := by
  intro hA hC ε hε
  obtain ⟨K, hK⟩ := exists_field_estimate_of_smooth hA
  obtain ⟨C, hC⟩ := exists_finset_bound_of_polynomial hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨combined_measure_bound_1 (combined_measure_bound K C) (combined_growth_bound_1 (combined_measure_bound K C)) n,
    fun X Z hX int_109 S hS => (h K C hK hC n X Z hX int_109 S hS).trans ?_⟩
  gcongr

theorem finset_bound_of_finite_set_condition (h : finite_set_condition_12) : finite_subset_condition := by
  intro hA hC σ hσ ε hε
  obtain ⟨K, hK⟩ := exists_field_estimate_of_smooth hA
  obtain ⟨C, hC⟩ := exists_finset_bound_of_polynomial hC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨derived_measure_bound (combined_measure_bound K C) n, fun X hX => ?_⟩
  obtain ⟨S, hS, hb⟩ := h K C hK hC σ hσ n X hX
  refine ⟨S, hS, hb.trans ?_⟩
  gcongr

end Corollaries_1.PrimeWeights_3
