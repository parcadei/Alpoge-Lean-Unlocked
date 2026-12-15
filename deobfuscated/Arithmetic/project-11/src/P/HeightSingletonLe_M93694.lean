import P.BinaryNatFunctionCondition_M02387
import P.EvalBinaryFormSmul_M77648
import P.DifferentialHeightData_M79497
import P.KerCoordinateStrictMonoStep_M96097
import P.DvdSpecializedDerivative_M83681
import P.HtNatCastLeLog_M39125
import P.EvalBinaryFormSmul_M99687
import P.HeightAddNaturalLe_M80029

noncomputable section
namespace ExplicitBounds_1.ArithmeticCoordinates
open w_arith
open D

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

private theorem ht_nonneg_of_number_field (x : F) : 0 ≤ AbcStatement_1.ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem height_singleton_le : AbcStatement_1.ht (1 : F) = 0 := by
  rw [AbcStatement_1.ht, Height.logHeight₁_one, zero_div]

private theorem ht_nat_cast_le_log (n : ℕ) : AbcStatement_1.ht (n : F) ≤ n := by
  have h := Curves_1.height_add_natural_le (0 : F) n
  have h0 : AbcStatement_1.ht (0 : F) = 0 := by rw [AbcStatement_1.ht, Height.logHeight₁_zero, zero_div]
  rw [zero_add, h0, zero_add] at h
  have hl : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

private theorem polynomial_height_const_le {σ : Type} (c : F) : hP_1 (MvPolynomial.C c : MvPolynomial σ F) ≤
    AbcStatement_1.ht c := by
  classical
  unfold hP_1
  by_cases hc : c = 0
  · subst hc
    simp [ht_nonneg_of_number_field]
  · simp [MvPolynomial.support_C, hc]

private theorem polynomial_height_nonneg_3 {σ : Type} (P : MvPolynomial σ F) : 0 ≤ hP_1 P :=
  Finset.sum_nonneg fun _ _ => ht_nonneg_of_number_field _

end number_field_zeta_condition

theorem sextic_growth_bound : scaled_observable_family_condition (fun N => 100 * (N + 1) ^ 6) := by
  intro N F _ _ hN G hS
  have hne_106 : G ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := hS.2 (fun _ => 1) fun h => one_ne_zero (congrFun h 0)
    simp at hi
  obtain ⟨u, v, hu, wed_100, hc⟩ := absolute_value_condition_12.exists_nonzero_multihomogeneous_eval hS.1 hne_106
  obtain ⟨j, hj, hR⟩ := absolute_value_condition_12.dvd_specialized_derivative hN hS hc
  have hH := absolute_value_condition_12.root_presentation_height_le (F := F) hS.1 hu wed_100
  have hA := polynomial_height_nonneg_3 G
  set A := hP_1 G with h_arg_14139
  set Q : ℝ := ((N : ℝ) + 1) ^ 6 with h_loc_22225
  have h_loc_3705 : (1 : ℝ) ≤ Q := one_le_pow₀ (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have h_le_3344 : ((N : ℝ) + 1) ^ 2 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_loc_21546 : ((N : ℝ) + 1) ^ 3 ≤ Q := pow_le_pow_right₀ hN1 (by norm_num)
  have h_le_4957 : 0 ≤ Q * A := mul_nonneg (by linarith) hA
  refine ⟨absolute_value_condition_12.exists_full_root_presentation G u v, 1, j, MvPolynomial.C ((j : F) ^ 2),
    ⟨le_rfl, by omega, absolute_value_condition_12.etale_chart_of_eval_ne_zero hS.1 hc, MvPolynomial.isHomogeneous_C _ _,
      absolute_value_condition_12.separable_full_root_presentation hS hc, hR⟩, ?_, ?_⟩
  · have hj1 : (j : ℝ) ≤ 2 * Q := by
      have : j ≤ 2 * (N + 1) ^ 6 :=
        hj.trans (Nat.mul_le_mul_left 2 ((Nat.pow_le_pow_left (Nat.le_succ N) 3).trans
          (Nat.pow_le_pow_right (Nat.succ_pos N) (by norm_num))))
      rw [h_loc_22225]
      exact_mod_cast this
    have hj2 : ((j ^ 2 : ℕ) : ℝ) ≤ 4 * Q := by
      have : j ^ 2 ≤ 4 * (N + 1) ^ 6 := by
        calc j ^ 2 ≤ (2 * N ^ 3) ^ 2 := Nat.pow_le_pow_left hj 2
          _ = 4 * N ^ 6 := by ring
          _ ≤ 4 * (N + 1) ^ 6 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.le_succ N) 6)
      rw [h_loc_22225]
      exact_mod_cast this
    have h3 := ht_nat_cast_le_log (F := F) j
    have h4 : hP_1 (MvPolynomial.C ((j : F) ^ 2) : OrthogonalTripotentDecomposition F) ≤ ((j ^ 2 : ℕ) : ℝ) := by
      refine (polynomial_height_const_le _).trans ?_
      have := ht_nat_cast_le_log (F := F) (j ^ 2)
      rwa [Nat.cast_pow] at this
    rw [height_singleton_le]
    push_cast
    nlinarith
  · intro P _ hPG i k hi
    push_cast
    rcases absolute_value_condition_12.ternary_zero_height_bound hS.1 hu wed_100 hc hPG hi with h | ⟨s, t, hst, h⟩
    · left
      nlinarith
    · right
      refine ⟨s, t, hst, ?_⟩
      have hT := ht_nonneg_of_number_field t
      have h5 : 3 * ((N : ℝ) + 1) ^ 3 * (1 + AbcStatement_1.ht t) ≤ 3 * Q * (1 + AbcStatement_1.ht t) := by
        gcongr
      have h_loc_21966 : 0 ≤ Q * AbcStatement_1.ht t := mul_nonneg (by linarith) hT
      nlinarith

end ExplicitBounds_1.ArithmeticCoordinates
