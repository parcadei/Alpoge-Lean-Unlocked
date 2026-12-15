import P.BinaryNatFunctionCondition_M02387
import P.DehomogenizeHomogenization_M40965
import P.CoeffPderiv_M72334
import P.HeightAddNaturalLe_M80029

namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open D Polynomial

private theorem exists_eval_ne_zero_le_degree {F : Type} [Field F] [CharZero F] {f : F[X]}
    (hf : f ≠ 0) :
    ∃ j ≤ f.natDegree, f.eval (j : F) ≠ 0 := by
  by_contra! H
  apply hf
  refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero f (ι := Fin (f.natDegree + 1))
    (f := fun i => ((i : ℕ) : F)) (fun i k hik => Fin.ext (Nat.cast_injective hik))
    (fun i => H i (Nat.lt_succ_iff.mp i.2)) ?_
  simp

theorem polynomial_bound_add_two : binary_nat_function_condition_1 (fun _ m => m + 2) := by
  intro N m a F _ _ hN ha hm f hf hfm
  have eq_zero_of_rat_mul_integral : f ≠ 0 := hf.ne_zero
  have harnack_imaginary_part : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with rfl | h
    · simp at ha
    · exact h
  have hN1 : 1 ≤ N := by omega
  have haN : 1 ≤ a * N := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have exists_weighted_homogeneous_monic_relation : f.natDegree = a * N ∨ f.natDegree + 1 = a * N := by rw [hfm]; exact hm
  have hle : f.natDegree ≤ a * N := by omega
  obtain ⟨j, hj, h_loc_7991⟩ := exists_eval_ne_zero_le_degree eq_zero_of_rat_mul_integral
  refine ⟨auxiliary_polynomial_lift f (a * N) N, 1, (j : F), 0, ⟨harnack_imaginary_part, hN, auxiliary_etale_chart f hN1,
    MvPolynomial.isHomogeneous_zero _ _ _, auxiliary_map_closure hf hN1 exists_weighted_homogeneous_monic_relation haN,
        fun h h1 h2 => ?_⟩,
    ?_, fun s t hst => ?_⟩
  · rw [auxiliary_derivative_specialization hf hN1 exists_weighted_homogeneous_monic_relation h_loc_7991 h1 h2, zero_add]
    have h3 : 3 * N ≤ a * (N - 1) * N := Nat.mul_le_mul_right N ha
    have h4 : a * N * (N - 1) = a * (N - 1) * N := by ring
    omega
  · have hG := auxiliary_height_le (N := N) hle hN1
    have hU : 0 ≤ hU_1 f := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
    have h1 : AbcStatement_1.ht (1 : F) = 0 := by simp [AbcStatement_1.ht, Height.logHeight₁_one]
    have h0 : hP_1 (0 : OrthogonalTripotentDecomposition F) = 0 := by simp [hP_1]
    have hj' : AbcStatement_1.ht (j : F) ≤ m := by
      have h := Curves_1.height_add_natural_le (0 : F) j
      rw [zero_add, show AbcStatement_1.ht (0 : F) = 0 by
          simp [AbcStatement_1.ht, Height.logHeight₁_zero], zero_add] at h
      have hl : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
      have hjm : (j : ℝ) ≤ m := by exact_mod_cast hfm ▸ hj
      nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
    push_cast
    rw [h1, h0]
    nlinarith [mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) hU]
  · rw [auxiliary_eval_eq_sub hle, hst, sub_self]

end ExplicitBounds_1.ArithmeticCoordinates
