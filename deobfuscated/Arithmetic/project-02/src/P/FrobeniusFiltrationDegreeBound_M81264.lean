import P.NeighborhoodConditionProd_M97754

noncomputable section
namespace w_arith.EffectiveForm_1.FiniteSupportSpan
open IntermediateFieldIndependence_2 IdealGenerators_1
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : Bou_101)
include L

theorem frobenius_filtration_degree_bound (X : Frame k K) (s : Finset (Place_1 k K)) (hs1 : X.K.support ⊆ s)
    (det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le X.x ≠ 0 → P ∈ s) :
    ∑ P ∈ s, max 0 (X.K P) ≤ 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 2 + 2 * frobenius_filtration_independence_bound k X.x := by
  have exists_weighted_homogeneous_monic_relation : X.K.finrank_adjoin_le_card_of_galois_labels = 2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) - 2 := L.algebraic_extension_condition_2 k K X
  rw [map_ne_zero_and_degree_eq X.K s hs1] at exists_weighted_homogeneous_monic_relation
  have h1 : ∑ P ∈ s, max 0 (X.K P) = ∑ P ∈ s, X.K P + ∑ P ∈ s, max 0 (-X.K P) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun P _ => by simp only [max_def]; split_ifs <;> omega
  have h2 : ∑ P ∈ s, max 0 (-X.K P) ≤ 2 * frobenius_filtration_independence_bound k X.x := by
    rw [pole_bound_eq_sum L (frame_coordinate_ne_zero X) s det_eq_weight_two_minor, Finset.mul_sum]
    exact Finset.sum_le_sum fun P _ => (canonical_divisor_pole_bound L X P).1
  linarith

theorem canonical_support_card_le (X : Frame k K) :
    {P | X.K P ≠ 0}.ncard ≤ 2 * prime_matrix_condition_of_siegel_geometry k K + 4 * frobenius_filtration_independence_bound k X.x := by
  let s := X.K.support ∪ (IntermediateFieldIndependence_2.hol_100 k X.x).support
  have hs1 : X.K.support ⊆ s := Finset.subset_union_left
  have det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_of_order_ne_zero L (frame_coordinate_ne_zero X) h)
  have e1 : {P | X.K P ≠ 0} = ↑X.K.support := by ext P; simp
  rw [e1, Set.ncard_coe_finset]
  have hc : (X.K.support.card : ℤ) ≤ ∑ P ∈ s, (max 0 (X.K P) + max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x)) := by
    calc (X.K.support.card : ℤ) = ∑ P ∈ X.K.support, (1 : ℤ) := by simp
      _ ≤ ∑ P ∈ X.K.support, (max 0 (X.K P) + max 0 (-P.valuation_pow_degree_le_of_total_degree_le X.x)) :=
          Finset.sum_le_sum fun P hP => by
            have hK : X.K P ≠ 0 := Finsupp.mem_support_iff.mp hP
            have h2 := (canonical_divisor_pole_bound L X P).2
            by_cases h : X.K P < 0
            · have := h2 h; simp only [max_def]; split_ifs <;> omega
            · simp only [max_def]; split_ifs <;> omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs1 fun P _ _ => by
          simp only [max_def]; split_ifs <;> omega
  rw [Finset.sum_add_distrib, ← pole_bound_eq_sum L (frame_coordinate_ne_zero X) s det_eq_weight_two_minor] at hc
  have := frobenius_filtration_degree_bound L X s hs1 det_eq_weight_two_minor
  have hp : (0 : ℤ) ≤ frobenius_filtration_independence_bound k X.x := by positivity
  zify; linarith

theorem frame_section_height_le (X : Frame k K) (w : ℕ) :
    ∀ φ ∈ X.R w 0, frobenius_filtration_independence_bound k φ ≤ w * (2 * prime_matrix_condition_of_siegel_geometry k K + 2 * frobenius_filtration_independence_bound k X.x) := by
  intro φ hφ
  by_cases h0 : φ = 0
  · rw [h0, frobenius_filtration_bound_zero]; exact Nat.zero_le _
  have hφ' : φ ∈ galois_double_theta_translate k ((w : ℤ) • X.K + 0) := hφ
  have hm : ∀ P : Place_1 k K, P.finrank_le_sum_local_contributions (-((w : ℤ) * X.K P)) φ := by
    intro P
    have := (L.algebraic_extension_condition_1 k K _ φ).mp hφ' P
    simpa using this
  let s := X.K.support ∪ (IntermediateFieldIndependence_2.hol_100 k X.x).support ∪ (IntermediateFieldIndependence_2.hol_100 k φ).support
  have hs1 : X.K.support ⊆ s := fun P h => Finset.mem_union_left _ (Finset.mem_union_left _ h)
  have det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_of_order_ne_zero L (frame_coordinate_ne_zero X) h))
  have h_le_7763 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le φ ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_of_order_ne_zero L h0 h)
  have hw : (0 : ℤ) ≤ w := by positivity
  have hK := frobenius_filtration_degree_bound L X s hs1 det_eq_weight_two_minor
  zify
  rw [pole_bound_eq_sum L h0 s h_le_7763]
  calc ∑ P ∈ s, max 0 (-P.valuation_pow_degree_le_of_total_degree_le φ) ≤ ∑ P ∈ s, (w : ℤ) * max 0 (X.K P) :=
        Finset.sum_le_sum fun P _ => by
          rcases hm P with h | h
          · exact absurd h h0
          rcases le_total 0 (X.K P) with hk | hk
          · rw [max_eq_right hk]; exact max_le (mul_nonneg hw hk) (by linarith)
          · rw [max_eq_left hk, mul_zero]
            exact max_le le_rfl (by nlinarith [mul_nonneg hw (neg_nonneg.mpr hk)])
    _ = (w : ℤ) * ∑ P ∈ s, max 0 (X.K P) := by rw [Finset.mul_sum]
    _ ≤ (w : ℤ) * (2 * (prime_matrix_condition_of_siegel_geometry k K : ℤ) + 2 * frobenius_filtration_independence_bound k X.x) :=
        mul_le_mul_of_nonneg_left (by linarith) hw

theorem frame_derivative_height_le (X : Frame k K) (f : K) :
    frobenius_filtration_independence_bound k (X.D f) ≤ 2 * frobenius_filtration_independence_bound k f + 2 * prime_matrix_condition_of_siegel_geometry k K + 2 * frobenius_filtration_independence_bound k X.x := by
  by_cases hf : f = 0
  · rw [hf, map_zero, frobenius_filtration_bound_zero]; exact Nat.zero_le _
  by_cases hD : X.D f = 0
  · rw [hD, frobenius_filtration_bound_zero]; exact Nat.zero_le _
  let s := X.K.support ∪ (IntermediateFieldIndependence_2.hol_100 k X.x).support ∪ (IntermediateFieldIndependence_2.hol_100 k f).support ∪
    (IntermediateFieldIndependence_2.hol_100 k (X.D f)).support
  have hs1 : X.K.support ⊆ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have det_eq_weight_two_minor : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le X.x ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (mem_support_of_order_ne_zero L (frame_coordinate_ne_zero X) h)))
  have h_le_7763 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le f ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (mem_support_of_order_ne_zero L hf h))
  have h_le_1065 : ∀ P : Place_1 k K, P.valuation_pow_degree_le_of_total_degree_le (X.D f) ≠ 0 → P ∈ s := fun P h =>
    Finset.mem_union_right _ (mem_support_of_order_ne_zero L hD h)
  zify
  rw [pole_bound_eq_sum L hD s h_le_1065]
  have h1 : ∑ P ∈ s, max 0 (-P.valuation_pow_degree_le_of_total_degree_le (X.D f)) ≤
      ∑ P ∈ s, (max 0 (X.K P) + 2 * max 0 (-P.valuation_pow_degree_le_of_total_degree_le f)) :=
    Finset.sum_le_sum fun P _ => degree_derivative_le_1 L X P hf hD
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← pole_bound_eq_sum L hf s h_le_7763] at h1
  have := frobenius_filtration_degree_bound L X s hs1 det_eq_weight_two_minor
  linarith

end w_arith.EffectiveForm_1.FiniteSupportSpan
