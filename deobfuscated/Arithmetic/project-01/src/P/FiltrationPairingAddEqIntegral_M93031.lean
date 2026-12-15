import Mathlib
import P.ExistsIndependentSubsetRankBound_M90007
import P.BinaryPolynomial_M57542

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

namespace X

lemma filtration_pairing_add_eq_integral {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : local_derivation_defect v M = matrix_abs_value v M := rfl

lemma log_factorial_four_pow_le (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma log_level_le_twice_height {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (mem_level_three_of_related v r) ≤ 2 * RationalBoxApproximation.local_log_height v r := by
  by_cases wed_100 : IsNonarchimedean ⇑v
  · simp [mem_level_three_of_related, RationalBoxApproximation.local_log_height, wed_100]
  · have h1 : mem_level_three_of_related v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [mem_level_three_of_related, wed_100]
    have h2 : RationalBoxApproximation.local_log_height v r = 2 * r * Real.log r := by simp [RationalBoxApproximation.local_log_height, wed_100]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := log_factorial_four_pow_le r
      linarith

theorem exists_minor_bounded_coordinates : RationalBoxApproximation.exists_minor_with_bounded_coordinates_1 := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, dif_105, hle⟩ := NumberFieldPolynomials_1.exists_minor_with_bounded_coordinates_1 v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, dif_105, hle⟩

theorem log_product_ratio_matrix_bound : RationalBoxApproximation.log_product_ratio_le_matrix_bound := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT submodule_integrality h_loc_15859 ha hla h_exists_168
  have h := determinant_comparison_of_injective_map v M M' S T la la' a a' hM hM' hT submodule_integrality h_loc_15859 ha hla h_exists_168
  have hk := log_level_le_twice_height v r
  rw [filtration_pairing_add_eq_integral, filtration_pairing_add_eq_integral]
  linarith

theorem finite_sum_identity : RationalBoxApproximation.sum_finite_place_le_height := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := NumberFieldPolynomials_1.sum_finite_place_le_height M hM
  have hl := log_factorial_four_pow_le r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [filtration_pairing_add_eq_integral]
    linarith
  · have h := h2 v
    rw [filtration_pairing_add_eq_integral]
    linarith

theorem spanning_family_vanishing : RationalBoxApproximation.spanning_family_vanishing_criterion := by
  intro L WittCoordinateLift ι _ _ V V' g Z Z' h_le_4700 hg h_loc_13196
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := NumberFieldPolynomials_1.spanning_family_vanishing_criterion V V' g Z Z' h_le_4700 hg h_loc_13196
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla h_exists_168 => ?_⟩
  have h := H v s t a a' hst ht ha hla h_exists_168
  have hk := log_level_le_twice_height v (exi_111 V Z)
  rw [filtration_pairing_add_eq_integral, filtration_pairing_add_eq_integral]
  linarith

end X

end NumberFieldPolynomials_1
