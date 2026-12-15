import P.PrimeResidueBoundAddTwoLe_M79380
import P.StableLiftOfFibreAndHigh_M96925

namespace w_arith.D.ExplicitConstantsForm_1

def Poly (y e a : ℕ) : Prop := a ≤ (y + 2) ^ e
def entire_function_condition (y e a : ℕ) : Prop := a ≤ 2 ^ (y + 2) ^ e

variable {y e e' a b : ℕ}

theorem Poly.mono (h : Poly y e a) (he : e ≤ e') : Poly y e' a := h.trans (Nat.pow_le_pow_right (by omega) he)
theorem Poly.const (e : ℕ) (h : a ≤ 2 ^ e) : Poly y e a := h.trans (Nat.pow_le_pow_left (by omega) e)
theorem Poly.mul (h : Poly y e a) (h' : Poly y e' b) : Poly y (e + e') (a * b) :=
  (Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm
theorem Poly.add (h : Poly y e a) (h' : Poly y e' b) : Poly y (max e e' + 1) (a + b) := by
  have h₁ : a ≤ _ := h.mono (le_max_left e e')
  have h₂ : b ≤ _ := h'.mono (le_max_right e e')
  rw [Poly, pow_succ, mul_add]
  omega
theorem Poly.fg_adjoin_and_is_transcendence_basis (h : Poly y e a) : Poly y e (a - b) := (Nat.sub_le _ _).trans h
theorem Poly.pow (h : Poly y e a) : Poly y (e * b) (a ^ b) := (Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm
theorem Poly.lie_factor_iso_scale (h : Poly y e a) : entire_function_condition y e (2 ^ a) := Nat.pow_le_pow_right two_pos h
theorem Poly.exists_polynomial_gl_curve_of_nilpotent (h : Poly y e a) : entire_function_condition y e a := Nat.lt_two_pow_self.le.trans h.lie_factor_iso_scale
theorem entire_function_condition.mono (h : entire_function_condition y e a) (he : e ≤ e') : entire_function_condition y e' a := h.trans (Poly.lie_factor_iso_scale (Poly.mono le_rfl he))
theorem entire_function_condition.mul (h : entire_function_condition y e a) (h' : entire_function_condition y e' b) : entire_function_condition y (max e e' + 1) (a * b) :=
  ((Nat.mul_le_mul h h').trans_eq (pow_add _ _ _).symm).trans (Poly.add (y := y) le_rfl le_rfl).lie_factor_iso_scale
theorem entire_function_condition.add (h : entire_function_condition y e a) (h' : entire_function_condition y e' b) : entire_function_condition y (max e e' + 1) (a + b) :=
  have two : ∀ e, 2 ≤ 2 ^ (y + 2) ^ e := fun e => Nat.le_self_pow (by positivity) 2
  ((Nat.add_le_add h h').trans (Nat.add_le_mul (two e) (two e'))).trans (entire_function_condition.mul (y := y) le_rfl le_rfl)
theorem entire_function_condition.fg_adjoin_and_is_transcendence_basis (h : entire_function_condition y e a) : entire_function_condition y e (a - b) := (Nat.sub_le _ _).trans h
theorem entire_function_condition.pow (h : entire_function_condition y e a) (h' : Poly y e' b) : entire_function_condition y (e + e') (a ^ b) :=
  ((Nat.pow_le_pow_left h b).trans_eq (pow_mul _ _ _).symm).trans (Poly.mul (y := y) le_rfl h').lie_factor_iso_scale
theorem entire_function_condition.counting_profile_condition_factorial (h : Poly y e a) : entire_function_condition y (e + e) a.factorial := (Nat.factorial_le_pow a).trans (h.exists_polynomial_gl_curve_of_nilpotent.pow h)

theorem prime_power_window_aux_bounds (a N d : ℕ) :
    AnalyticDomainData ArithmeticGrowth.recursive_complexity_bound blockSize_1 (prime_case_bound arithmetic_degree_bound) a N d ≤ 2 ^ (a + N + d + 2) ^ 16000 := by
  have var : ∀ {x}, x ≤ a + N + d → Poly (a + N + d) 1 x := fun h => by rw [Poly, pow_one]; omega
  have ha := var (x := a) (by omega)
  have hN := var (x := N) (by omega)
  have hd := var (x := d) (by omega)
  have complex_linear_part_basis := ha.exists_polynomial_gl_curve_of_nilpotent
  have lie_adjoint_matrix := hN.exists_polynomial_gl_curve_of_nilpotent
  have exists_valuation_witnesses := hd.exists_polynomial_gl_curve_of_nilpotent
  generalize a + N + d = y at ha hN hd complex_linear_part_basis lie_adjoint_matrix exists_valuation_witnesses ⊢
  have h : Poly y 190 (blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d)) ∧ entire_function_condition y 100 (prime_case_bound arithmetic_degree_bound a N d) := by
    delta blockSize_1 packing_polynomial_degree_bound_1 normFormConstant_1 primitiveElementConstant_1 self_pairing_eq_one_of_not_isomorphic polynomial_degree_bound_1 prime_case_bound combined_polynomial_bound_1 combine_ternary_degree_bounds derived_degree_bound combined_degree_bound_3 recursive_degree_estimate_1 logarithmic_degree_bound_parameter ternary_function_degree_bound
      auxiliary_degree_bound_2 arithmetic_degree_bound integral_ring_bound integer_height_bound scaled_pred_sum polynomial_coefficient_bound_5 degree_cutoff_2 degree_growth_bound_7
      degree_sum_le_cubic_bound cross_ratios_in_subfield
    refine ⟨?_, ?_⟩
    all_goals
      first | with_reducible apply Poly.mono | with_reducible apply entire_function_condition.mono
      case h =>
        repeat' with_reducible first
          | assumption | apply Poly.add | apply Poly.mul | apply Poly.fg_adjoin_and_is_transcendence_basis | apply Poly.pow | apply entire_function_condition.add
          | apply entire_function_condition.mul | apply entire_function_condition.fg_adjoin_and_is_transcendence_basis | apply entire_function_condition.pow | apply entire_function_condition.counting_profile_condition_factorial | apply Poly.exists_polynomial_gl_curve_of_nilpotent
          | exact Poly.const 1 (by decide) | exact Poly.const 3 (by decide) | exact Poly.const 7 (by decide)
      decide
  have hB : entire_function_condition y _ (ArithmeticGrowth.recursive_complexity_bound (blockSize_1 (self_pairing_eq_one_of_not_isomorphic a N d))) := (h.1.add (Poly.const 1 le_rfl)).pow.lie_factor_iso_scale
  have one : entire_function_condition y 1 1 := (Poly.const 1 one_le_two).exists_polynomial_gl_curve_of_nilpotent
  exact (h.2.mul ((hB.add ((hB.add one).mul h.1.exists_polynomial_gl_curve_of_nilpotent)).add one)).mono (by norm_num)

end w_arith.D.ExplicitConstantsForm_1

namespace w_arith.D

theorem independent_sum_pair_exp_bound : independent_sum_pair_condition fun a N d => 2 ^ (a + N + d + 2) ^ 16000 :=
  fun a N d F _ _ hF G α β lam hD s t hst =>
    (independent_sum_pair_of_curve_bounds ArithmeticGrowth.recursive_complexity_bound_spec block_size_spec (polynomial_bound_of_perfect_field_case arithmetic_degree_bound_spec) polynomial_computability analytic_domain_condition_holds_1 a N d F hF G α β lam hD s t
      hst).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (ExplicitConstantsForm_1.prime_power_window_aux_bounds a N d)) (by
        have h₀ : ∀ x : F, 0 ≤ AbcStatement_1.ht x := fun x => div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)
        have h₁ : 0 ≤ bivariate_coefficient_height G := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => h₀ _
        have h₂ : 0 ≤ hP_1 lam := Finset.sum_nonneg fun _ _ => h₀ _
        have h₃ : 1 ≤ 1 + Real.log |(NumberField.discr F : ℝ)| := translated_modular_norm.one_le_number_field_log_bound_1 F
        linarith [h₀ α, h₀ β]))

end w_arith.D
