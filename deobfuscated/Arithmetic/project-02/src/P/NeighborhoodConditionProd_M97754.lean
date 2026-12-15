import P.PlaceBoundConstMul_M30367

noncomputable section
namespace w_arith.EffectiveForm_1.FiniteSupportSpan
open IntermediateFieldIndependence_2 IdealGenerators_1
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)

omit [IsCurveFunctionField k K] in
theorem frame_ne_scalar (X : Frame k K) : ∀ c : k, X.x ≠ algebraMap k K c := by
  intro c h
  have := X.hD
  rw [h, Derivation.map_algebraMap] at this
  exact zero_ne_one this

omit [IsCurveFunctionField k K] in
theorem frame_coordinate_ne_zero (X : Frame k K) : X.x ≠ 0 := by
  have := frame_ne_scalar X 0
  rwa [map_zero] at this

include L

theorem exists_normalized_local_derivation (X : Frame k K) (P : Place_1 k K) : ∃ (z : K) (ReductionBounds : Derivation k K K),
    P.valuation_pow_degree_le_of_total_degree_le z = 1 ∧ ReductionBounds z = 1 ∧ (∀ f, X.D f = X.D z * ReductionBounds f) ∧ X.K P = -P.valuation_pow_degree_le_of_total_degree_le (X.D z) := by
  obtain ⟨z, hz⟩ := L.algebraic_extension_condition_3 k K P
  obtain ⟨ReductionBounds, hDz⟩ := L.continuous_polynomial_eq k K z (uniformizer_ne_constant_1 L hz)
  refine ⟨z, ReductionBounds, hz, hDz, fun f => ?_, L.field_extension_condition_11 k K X P z hz⟩
  have h := L.field_algebra_condition_10 k K ReductionBounds X.D z hDz
  conv_lhs => rw [h]
  rw [Derivation.smul_apply, smul_eq_mul]

theorem neighborhood_condition_prod (P : Place_1 k K) : P.valuation_pow_degree_le_of_total_degree_le (1 : K) = 0 := by
  have := L.field_algebra_condition k K P 1 one_ne_zero
  rwa [map_one] at this

theorem canonical_divisor_pole_bound (X : Frame k K) (P : Place_1 k K) :
    max 0 (-X.K P) ≤ 2 * max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x) ∧ (X.K P < 0 → P.valuation_pow_degree_le_of_total_degree_le X.x < 0) := by
  obtain ⟨z, ReductionBounds, hz, hDz, h_loc_4093, hK⟩ := exists_normalized_local_derivation L X P
  have h1 : X.D z * ReductionBounds X.x = 1 := by rw [← h_loc_4093]; exact X.hD
  have ha : X.D z ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hb : ReductionBounds X.x ≠ 0 := right_ne_zero_of_mul_eq_one h1
  have h2 := L.intermediate_field_polynomial_condition_holds_6 k K P _ _ ha hb
  rw [h1, neighborhood_condition_prod L] at h2
  have hx := frame_coordinate_ne_zero X
  by_cases h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le X.x
  · have h3 := derivation_mem_of_is_algebraic L hz ReductionBounds hDz (Or.inr h0 : P.finrank_le_sum_local_contributions 0 X.x)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun h => absurd h (by omega)⟩
    simp only [max_def]; split_ifs <;> omega
  · have h3 := derivative_order_lower_bound L hz ReductionBounds hDz hx
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    refine ⟨?_, fun _ => by omega⟩
    simp only [max_def]; split_ifs <;> omega

theorem degree_derivative_le_1 (X : Frame k K) (P : Place_1 k K) {f : K} (hf : f ≠ 0) (hD : X.D f ≠ 0) :
    max 0 (-P.valuation_pow_degree_le_of_total_degree_le (X.D f)) ≤ max 0 (X.K P) + 2 * max 0 (-P.valuation_pow_degree_le_of_total_degree_le f) := by
  obtain ⟨z, ReductionBounds, hz, hDz, h_loc_4093, hK⟩ := exists_normalized_local_derivation L X P
  rw [h_loc_4093] at hD ⊢
  have ha : X.D z ≠ 0 := (mul_ne_zero_iff.mp hD).1
  have hb : ReductionBounds f ≠ 0 := (mul_ne_zero_iff.mp hD).2
  rw [L.intermediate_field_polynomial_condition_holds_6 k K P _ _ ha hb]
  by_cases h0 : 0 ≤ P.valuation_pow_degree_le_of_total_degree_le f
  · have h3 := derivation_mem_of_is_algebraic L hz ReductionBounds hDz (Or.inr h0 : P.finrank_le_sum_local_contributions 0 f)
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega
  · have h3 := derivative_order_lower_bound L hz ReductionBounds hDz hf
    rcases h3 with h3 | h3
    · exact absurd h3 hb
    simp only [max_def]; split_ifs <;> omega

end w_arith.EffectiveForm_1.FiniteSupportSpan
