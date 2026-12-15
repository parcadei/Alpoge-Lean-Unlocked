import P.MapProductLeDegreeFiltration_M38354
import P.SeparatingFormFamily_M85440

noncomputable section

namespace w_arith.PlaneOctic_1

open NumberField IsDedekindDomain Height Module w_arith.LevelSeven_1 w_arith.LevelSeven_1.Field w_arith.BaseValGeom w_arith.ValueGroupArithmetic

namespace number_field_integrality_condition_holds

theorem exists_compatible_eighth_power_lifts {K : Type} [Field K] (α A B C E : K)
    (h1 : (A ^ 2 + B ^ 2) ^ 2 = (α * C * E) ^ 2) (h2 : (C ^ 2 + E ^ 2) ^ 2 = (α * A * B) ^ 2) :
    ∃ B' C' : K, B' ^ 8 = B ^ 8 ∧ C' ^ 8 = C ^ 8 ∧ A ^ 2 + B' ^ 2 = α * C' * E ∧
      C' ^ 2 + E ^ 2 = α * A * B' := by
  obtain ⟨C', hC', e1⟩ : ∃ C' : K, C' ^ 2 = C ^ 2 ∧ A ^ 2 + B ^ 2 = α * C' * E := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | h
    · exact ⟨C, rfl, h⟩
    · exact ⟨-C, by ring, by rw [h]; ring⟩
  obtain ⟨B', hB', e2⟩ : ∃ B' : K, B' ^ 2 = B ^ 2 ∧ C' ^ 2 + E ^ 2 = α * A * B' := by
    rw [hC']
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨B, rfl, h⟩
    · exact ⟨-B, by ring, by rw [h]; ring⟩
  refine ⟨B', C', ?_, ?_, ?_, e2⟩
  · rw [show B' ^ 8 = (B' ^ 2) ^ 4 by ring, hB']; ring
  · rw [show C' ^ 8 = (C' ^ 2) ^ 4 by ring, hC']; ring
  · rw [hB']; exact e1

theorem norm_bound_operator_action {K : Type} [Field K] [IsAlgClosed K] (e p q d i : K) (hi : i ^ 2 = -1)
    (hpq : p * q = d ^ 2) :
    ∃ A B : K, A ^ 4 = e * p ∧ B ^ 4 = e * q ∧ A ^ 2 * B ^ 2 = -(e * d) := by
  obtain ⟨A, hA⟩ := IsAlgClosed.exists_pow_nat_eq (e * p) (by norm_num : 0 < 4)
  obtain ⟨B, hB⟩ := IsAlgClosed.exists_pow_nat_eq (e * q) (by norm_num : 0 < 4)
  have hsq : (A ^ 2 * B ^ 2) ^ 2 = (e * d) ^ 2 := by
    linear_combination B ^ 4 * hA + e * p * hB + e ^ 2 * hpq
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · refine ⟨A, i * B, hA, ?_, ?_⟩
    · linear_combination (i ^ 2 - 1) * B ^ 4 * hi + hB
    · linear_combination A ^ 2 * B ^ 2 * hi - h
  · exact ⟨A, B, hA, hB, h⟩

end number_field_integrality_condition_holds

theorem number_field_integrality_condition_holds : number_field_integrality_condition_28 := by
  intro h_loc_2915 K _ _ _ u hsum h_ne_88
  obtain ⟨j, hj⟩ := h_ne_88
  have hvs : ∑ i, (u ∘ conjugate_dual_list_criterion j) i = 0 := by
    simp only [Function.comp]
    rw [Equiv.sum_comp (conjugate_dual_list_criterion j) u]
    exact hsum
  obtain ⟨c, hc⟩ := (h_loc_2915 K (u ∘ conjugate_dual_list_criterion j)).1 ⟨hvs, hj⟩
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by norm_num : 0 < 4)
  obtain ⟨e, he⟩ := IsAlgClosed.exists_pow_nat_eq c (by norm_num : 0 < 2)
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 2)
  suffices H : ∃ A B C E : K, A ^ 8 = u (conjugate_dual_list_criterion j 0) ∧ B ^ 8 = u (conjugate_dual_list_criterion j 1) ∧
      C ^ 8 = -u (conjugate_dual_list_criterion j 2) ∧ E ^ 8 = -u (conjugate_dual_list_criterion j 3) ∧
      (A ^ 2 + B ^ 2) ^ 2 = (α * C * E) ^ 2 ∧ (C ^ 2 + E ^ 2) ^ 2 = (α * A * B) ^ 2 by
    obtain ⟨A, B, C, E, h0, h1, h2, h3, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := H
    obtain ⟨B', C', hB', hC', e1, e2⟩ := number_field_integrality_condition_holds.exists_compatible_eighth_power_lifts α A B C E bracket_quadratic_form_le definable_formula_exists_arrays
    exact ⟨conjugate_dual_list_criterion j, α, A, B', C', E, hα, h0, hB'.trans h1, hC'.trans h2, h3, e1, e2⟩
  have wed_100 : ∀ k, u (conjugate_dual_list_criterion j k) = (u ∘ conjugate_dual_list_criterion j) k := fun k => rfl
  simp only [wed_100]
  rcases hc with hc | ⟨P, hP, hc⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := number_field_integrality_condition_holds.norm_bound_operator_action e 1 1 1 i hi (by ring)
    obtain ⟨C, hC⟩ := IsAlgClosed.exists_pow_nat_eq (-(α ^ 2 * e)) (by norm_num : 0 < 4)
    rw [hc]
    refine ⟨A, B, C, 0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp
      linear_combination (A ^ 4 + e) * hA + he
    · simp
      linear_combination (B ^ 4 + e) * hB + he
    · simp
      linear_combination (C ^ 4 - α ^ 2 * e) * hC + e ^ 2 * hα + 2 * he
    · simp
    · linear_combination hA + hB + 2 * hAB
    · linear_combination hC - α ^ 2 * hAB
  · obtain ⟨x, y⟩ := P
    have hP' : y ^ 2 = x ^ 3 + x + 2 := hP
    obtain ⟨A, B, hA, hB, hAB⟩ := number_field_integrality_condition_holds.norm_bound_operator_action e (x ^ 2 + 3 - 2 * y) (x ^ 2 + 3 + 2 * y)
      ((x - 1) ^ 2) i hi (by linear_combination (-4) * hP')
    obtain ⟨E, hE⟩ := IsAlgClosed.exists_pow_nat_eq (-4 * α ^ 2 * e) (by norm_num : 0 < 4)
    obtain ⟨C, hC⟩ := IsAlgClosed.exists_pow_nat_eq (-(x + 1) * E ^ 2 / 2) (by norm_num : 0 < 2)
    have h_loc_1703 : C ^ 8 = (x + 1) ^ 4 * (E ^ 4) ^ 2 / 16 := by
      rw [show C ^ 8 = (C ^ 2) ^ 4 by ring, hC]; ring
    have h_loc_24171 : E ^ 8 = 32 * c := by
      rw [show E ^ 8 = (E ^ 4) ^ 2 by ring, hE]
      linear_combination 16 * e ^ 2 * hα + 32 * he
    rw [hc]
    refine ⟨A, B, C, E, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [exists_bounded_integral_realization]
      linear_combination (A ^ 4 + e * (x ^ 2 + 3 - 2 * y)) * hA + (x ^ 2 + 3 - 2 * y) ^ 2 * he
    · simp [exists_bounded_integral_realization]
      linear_combination (B ^ 4 + e * (x ^ 2 + 3 + 2 * y)) * hB + (x ^ 2 + 3 + 2 * y) ^ 2 * he
    · simp [exists_bounded_integral_realization]
      rw [h_loc_1703, hE]
      linear_combination (x + 1) ^ 4 * e ^ 2 * hα + 2 * (x + 1) ^ 4 * he
    · simp [exists_bounded_integral_realization]
      linear_combination h_loc_24171
    · linear_combination hA + hB + 2 * hAB - α ^ 2 * E ^ 2 * hC + α ^ 2 * (x + 1) / 2 * hE
        - 2 * (x + 1) * e * hα
    · linear_combination (C ^ 2 - (x + 1) / 2 * E ^ 2 + 2 * E ^ 2) * hC
        + ((1 - x) / 2) ^ 2 * hE - α ^ 2 * hAB

end w_arith.PlaneOctic_1
