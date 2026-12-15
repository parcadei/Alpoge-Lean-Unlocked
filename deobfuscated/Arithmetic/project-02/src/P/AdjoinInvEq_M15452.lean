import P.ExistsRationalShiftDiagonal_M83051

namespace w_arith.IntermediateFieldIndependence_2

open scoped Classical

namespace IntermediateFieldCoordinates_1

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem adjoin_inv_eq {x : F} :
    IntermediateField.adjoin k {x⁻¹} = IntermediateField.adjoin k {x} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self k x)
  · rw [IntermediateField.adjoin_simple_le_iff]
    simpa using inv_mem (IntermediateField.mem_adjoin_simple_self k x⁻¹)

private theorem finite_support_pole_order_1 (int_109 : finite_place_support) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (Function.support fun P : Place_1 k F => max 0 (-P.valuation_pow_degree_le_of_total_degree_le x)).Finite :=
  (int_109 k F x hx).subset fun P hP => by
    simp only [Function.mem_support] at hP
    simp only [Set.mem_ofPred_eq]
    omega

private theorem holomorphic_divisor_degree (int_109 : finite_place_support) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (hol_100 k x).divisor_degree_1 = ∑ P ∈ (int_109 k F x hx).toFinset, max 0 (-P.valuation_pow_degree_le_of_total_degree_le x) := by
  unfold CartierDivisor.divisor_degree_1
  rw [Finsupp.sum_of_support_subset _ (s := (int_109 k F x hx).toFinset)]
  · exact Finset.sum_congr rfl fun P _ => by rw [holomorphic_order_eq_valuation_exponent int_109 hx]
  · intro P hP
    rw [Finsupp.mem_support_iff, holomorphic_order_eq_valuation_exponent int_109 hx] at hP
    simpa using hP
  · intro _ _
    simp

private theorem pole_order_sum (int_109 : finite_place_support) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    (element_cartier_divisor k x).finrank_adjoin_le_card_of_galois_labels = ∑ P ∈ (int_109 k F x hx).toFinset, max 0 (-P.valuation_pow_degree_le_of_total_degree_le x) := by
  have hsupp := finite_support_pole_order_1 (k := k) int_109 hx
  unfold CartierDivisor.finrank_adjoin_le_card_of_galois_labels
  rw [Finsupp.sum_of_support_subset _ (s := (int_109 k F x hx).toFinset)]
  · unfold element_cartier_divisor
    exact Finset.sum_congr rfl fun P _ => by rw [CartierDivisor.divisor_of_function_apply _ hsupp]
  · intro P hP
    unfold element_cartier_divisor at hP
    rw [Finsupp.mem_support_iff, CartierDivisor.divisor_of_function_apply _ hsupp] at hP
    simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    omega
  · intro _ _
    rfl

private theorem element_cartier_divisor_nonneg (int_109 : finite_place_support) [IsCurveFunctionField k F] {x : F} (hx : x ≠ 0) :
    0 ≤ element_cartier_divisor k x := by
  have hsupp := finite_support_pole_order_1 (k := k) int_109 hx
  intro P
  unfold element_cartier_divisor
  rw [CartierDivisor.divisor_of_function_apply _ hsupp]
  simp

end IntermediateFieldCoordinates_1

open IntermediateFieldCoordinates_1 in
theorem valuation_extension_7 : valuation_extension_condition_28 := by
  intro hPL h_le_7942 _ h_loc_3728 h_loc_10562 int_109 hM k F _ _ _ _ x hx
  obtain ⟨-, hfin⟩ := h_loc_10562 k F x hx
  refine ⟨hfin, ?_⟩
  have hx0 : x ≠ 0 := by simpa using hx 0
  set n : ℤ := (Module.finrank (IntermediateField.adjoin k {x}) F : ℤ)
  set d : ℤ := ∑ P ∈ (int_109 k F x hx0).toFinset, max 0 (-P.valuation_pow_degree_le_of_total_degree_le x) with hd
  rw [holomorphic_divisor_degree int_109 hx0, ← hd]
  apply le_antisymm
  · have hinv : ∀ c : k, x⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply hx c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    have h := h_le_7942 k F x⁻¹ (int_109 k F x hx0).toFinset hinv
    rw [adjoin_inv_eq] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun P _ => ?_)) h
    rw [P.valuation_exponent_inv_3 hM hx0]
  · obtain ⟨c, hc⟩ := hPL k F x hx
    set l : ℤ := (Module.finrank k (galois_double_theta_translate k (0 : CartierDivisor k F)) : ℤ)
    have hbound : ∀ r : ℕ, (r : ℤ) * n - c ≤ l + r * d := by
      intro r
      have hle : (0 : CartierDivisor k F) ≤ (r : ℤ) • element_cartier_divisor k x :=
        smul_nonneg (by positivity) (element_cartier_divisor_nonneg int_109 hx0)
      have h := h_loc_3728 k F 0 _ hle
      rw [sub_zero, CartierDivisor.integral_relation_over_fraction_field, pole_order_sum int_109 hx0, ← hd] at h
      exact le_trans (hc r) h
    by_contra hlt
    rw [not_le] at hlt
    have h := hbound (c + l).toNat.succ
    push_cast at h
    nlinarith [Int.self_le_toNat (c + l)]

end w_arith.IntermediateFieldIndependence_2
