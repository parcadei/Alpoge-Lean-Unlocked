module
public import P.NumberFieldPolynomialCondition_M80055

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
open Polynomial NumberField Height Module w_arith.quadratic_field_conjugate_height_bound.Frame

namespace number_field_polynomial_reduction_2

theorem log_height_algebra_map_eq_finrank_mul_4 (hB : dedekind_integrality_condition_23) (F L : Type) [Field F] [NumberField F] [Field L]
    [NumberField L] [Algebra F L] (x : F) :
    logHeight₁ (algebraMap F L x) = finrank F L * logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight₁_eq_logHeight, ← hB F L ![x, 1]]
  congr 1
  funext i
  fin_cases i <;> simp

theorem number_field_polynomial_height_nonneg {F : Type} [Field F] [NumberField F] (g : F[X]) : 0 ≤ number_field_polynomial_height g :=
  div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)

theorem eval_prod_sub_eq_zero {L : Type} [Field L] {M : ℕ} (e : Fin M → L) (i : Fin M) :
    (∏ j, (X - C (e j))).eval (e i) = 0 := by
  rw [eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

end number_field_polynomial_reduction_2

open number_field_polynomial_reduction_2 in
theorem number_field_polynomial_reduction : number_field_polynomial_reduction_2 := by
  intro hS hC hB hM hE M hM3
  obtain ⟨A', hA'⟩ := hS M hM3
  set B := max A' 0
  have hB0 : 0 ≤ B := le_max_right _ _
  have hAB : A' ≤ B := le_max_left _ _
  refine ⟨M * B + M * Real.log 2 + B + 1, ?_⟩
  intro F _ _ f h_monic_17 exists_weighted_homogeneous_monic_relation hsep h0 h1 η hη hlt_103 h_le_3447
  subst exists_weighted_homogeneous_monic_relation
  obtain ⟨L, _, _, _, e, he, hfe⟩ := hE F f h_monic_17 hsep
  set k : ℕ := finrank F L with hk
  have : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  have h_lt_380 : (0 : ℝ) < k := by exact_mod_cast Module.finrank_pos
  have h_le_6417 : (finrank ℚ L : ℝ) = finrank ℚ F * k := by
    rw [hk, ← Module.finrank_mul_finrank ℚ F L]; push_cast; ring
  have h_le_5099 : 0 ≤ η := (number_field_polynomial_height_nonneg f).trans hη
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have h_loc_5194 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have h_loc_5016 : (0 : ℝ) ≤ f.natDegree := Nat.cast_nonneg _
  have com_102 : ∀ x : F, (∏ j, (X - C (e j))).eval (algebraMap F L x) = algebraMap F L (f.eval x) := by
    intro x; rw [← hfe, eval_map_apply]
  have scaled_root_bound : ∀ x : F, f.eval x ≠ 0 → ∀ j, e j ≠ algebraMap F L x := by
    intro x hx j hj
    have := eval_prod_sub_eq_zero e j
    rw [hj, com_102] at this
    exact hx ((map_eq_zero_iff _ (algebraMap F L).injective).1 this)
  have h_loc_20222 : number_field_polynomial_height (∏ j, (X - C (e j))) ≤ k * η := by
    rw [← hfe, (hM F L).1]; exact mul_le_mul_of_nonneg_left hη h_lt_380.le
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ t : F, point_height (∏ j, (X - C (e j))) (algebraMap F L t) = k * point_height f t := by
    intro t; rw [← hfe, (hM F L).2]
  have h_le_5898 : point_height (∏ j, (X - C (e j))) 0 ≤ k * η := by
    rw [← map_zero (algebraMap F L), exists_ad_nilpotent_eigenvector_of_row_pairings]; exact mul_le_mul_of_nonneg_left hlt_103 h_lt_380.le
  have h_loc_4584 : point_height (∏ j, (X - C (e j))) 1 ≤ k * η := by
    rw [← map_one (algebraMap F L), exists_ad_nilpotent_eigenvector_of_row_pairings]; exact mul_le_mul_of_nonneg_left h_le_3447 h_lt_380.le
  have he0 : ∀ j, e j ≠ 0 := fun j => by simpa using scaled_root_bound 0 h0 j
  have he1 : ∀ j, e j ≠ 1 := fun j => by simpa using scaled_root_bound 1 h1 j
  obtain ⟨hroots, h_loc_6125⟩ := hA' L e he he0 he1 (k * η) h_loc_20222 h_le_5898 h_loc_4584
  constructor
  · intro i
    have hci := hC L e i
    rw [← hfe, coeff_map, log_height_algebra_map_eq_finrank_mul_4 hB] at hci
    have hsum : ∑ j, logHeight₁ (e j) ≤ f.natDegree * (A' * (finrank ℚ L + k * η)) := by
      calc ∑ j, logHeight₁ (e j) ≤ ∑ _j : Fin f.natDegree, A' * (finrank ℚ L + k * η) :=
            Finset.sum_le_sum fun j _ => hroots j
        _ = _ := by simp
    have h_loc_3471 : k * logHeight₁ (f.coeff i) ≤
        k * (f.natDegree * A' * (finrank ℚ F + η) + f.natDegree * finrank ℚ F * Real.log 2) := by
      rw [h_le_6417] at hci hsum
      linarith
    have hc := le_of_mul_le_mul_left h_loc_3471 h_lt_380
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η := by linarith
    have h_loc_21736 : f.natDegree * A' * (finrank ℚ F + η) ≤ f.natDegree * B * (finrank ℚ F + η) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB h_loc_5016) hx
    have h2' : f.natDegree * finrank ℚ F * Real.log 2 ≤ f.natDegree * Real.log 2 * (finrank ℚ F + η) := by
      nlinarith [mul_nonneg h_loc_5016 h_loc_5194]
    nlinarith [mul_nonneg (add_nonneg hB0 zero_le_one) hx]
  · intro t ht
    have h := h_loc_6125 (algebraMap F L t) (scaled_root_bound t ht)
    rw [log_height_algebra_map_eq_finrank_mul_4 hB, exists_ad_nilpotent_eigenvector_of_row_pairings, h_le_6417] at h
    have h_loc_3471 : k * logHeight₁ t ≤ k * (A' * (finrank ℚ F + η + point_height f t)) := by linarith
    have hc := le_of_mul_le_mul_left h_loc_3471 h_lt_380
    have hx : 0 ≤ (finrank ℚ F : ℝ) + η + point_height f t := by
      linarith [number_field_polynomial_height_nonneg (translate_polynomial f t), show point_height f t = number_field_polynomial_height (translate_polynomial f t) from rfl]
    have hBA : A' ≤ f.natDegree * B + f.natDegree * Real.log 2 + B + 1 := by
      nlinarith [mul_nonneg h_loc_5016 hB0, mul_nonneg h_loc_5016 h_loc_5194]
    exact hc.trans (mul_le_mul_of_nonneg_right hBA hx)

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
