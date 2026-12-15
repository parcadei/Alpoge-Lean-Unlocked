import P.ExistsNonzeroPolyVanishingOnExceptiona_M02045
import P.AuxiliaryPowerBounds_M20567
import P.ErdosSzemerediConjecture_M99711

set_option autoImplicit false

namespace ArithmeticPolynomial_2
open NumberFieldPolynomials_1 w_arith.FieldPointFunctor

variable (hQ : polynomial_log_height_bound fun g => 2 ^ 2 ^ 2 ^ (10 ^ 15 * ((g + 1) ^ 3 + 1) ^ 5) + 1)
include hQ

theorem exists_small_entry_of_triangle_sum_le {de : ℕ} (hde : 2 ≤ de) : ∃ c, 0 < c ∧ 2 * c ≤ const de ∧ weierstrass_degree_condition_for_torsion_bound de c := by
  obtain ⟨N, hN⟩ : ∃ N, N = 832 * ((2 * de + 2) * (de + 1)) * (4 * local_log_height de) + 4 := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, de ^ (Nat.log de N + 1) = e := ⟨_, rfl⟩
  have e₁ : N < e := he ▸ Nat.lt_pow_succ_log_self (by omega) _
  have e₂ : e ≤ de * N := by
    rw [← he, pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have e₃ : 3 * e ≤ (16 * de) ^ 5 := (Nat.mul_le_mul_left 3 e₂).trans (by rw [hN]; exact positive_and_scaled_bounds hde)
  have e₄ : 4 ^ 2 ≤ e ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have n₁ : de ≤ e := he ▸ Nat.le_self_pow (Nat.succ_ne_zero _) _
  have n₂ : local_log_height de ≤ e := by
    have := Nat.le_mul_of_pos_left (4 * local_log_height de) (show 0 < 832 * ((2 * de + 2) * (de + 1)) by positivity)
    omega
  obtain ⟨m, hm⟩ : ∃ m, e ^ 2 + e ^ 2 = m + 3 := ⟨e ^ 2 + e ^ 2 - 3, by omega⟩
  have hT := number_field_bound_of_card hQ (m := m) (by omega) rfl
  obtain ⟨b₁, b₂⟩ := auxiliary_power_bounds e₃ hm (by omega)
  beta_reduce at hT
  generalize 10 ^ 15 * ((m * (m + 4) + 1) ^ 3 + 1) ^ 5 = y at hT b₁ b₂
  have c₁ := lifting_degree_decomposition (E := 2 ^ 2 ^ 2 ^ y + 1) n₁ n₂ hm (by omega) (b₁.trans ((Nat.lt_two_pow_self.le.trans
    (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)).trans (Nat.le_succ _)))
  have c₂ := prime_submodule_le_sup (m := m) (le_trans ((Nat.le_self_pow four_ne_zero _).trans
    (Nat.le_mul_of_pos_left _ (by norm_num))) b₁) b₂
  generalize 2 ^ 2 ^ 2 ^ y + 1 = E at hT c₁ c₂
  generalize (2 ^ (E + 2)) ^ (E + 1) ^ m = P at hT c₁
  have hC : (1 : ℝ) ≤ 4 * local_log_height de := by linarith [one_le_max_abs_mul_max_inv de]
  have d0 : (0 : ℝ) < de := by exact_mod_cast (by omega : 0 < de)
  have e0 : (0 : ℝ) < e := by exact_mod_cast (by omega : 0 < e)
  have exi_138 := finite_set_bound_of_finite_ball hde hC (exists_uniform_prime_thresholds hde) he (by rw [hN] at e₁; exact_mod_cast e₁) (height_bound_of_polynomial_bound (by omega) hm hT)
  refine ⟨_, Nat.mul_pos two_pos (pow_pos (Nat.mul_pos (by omega) (Nat.succ_pos _)) _),
    c₁.trans (Nat.pow_le_pow_right two_pos c₂),
    finite_set_height_bound hde hC (exists_uniform_prime_thresholds hde) (by positivity) (by positivity) (by positivity) exi_138 ?_⟩
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), one_div, inv_inv, lie_word_functional_of_graph_condition]
  push_cast
  exact le_rfl

theorem arithmetic_degree_bound_holds : erdos_szemeredi_conjecture := fun _ hde =>
  have ⟨_, h₀, h₁, h⟩ := exists_small_entry_of_triangle_sum_le hQ hde
  h.mono hde h₀ ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)

theorem finite_number_field_bound_1 : binary_map_point_card_bound := fun de hde => weierstrass_degree_condition_for_torsion_bound.card_le_degree_pow hde (arithmetic_degree_bound_holds hQ de hde)

theorem weierstrass_arithmetic_bound : elliptic_torsion_finset_card_bound := fun K _ _ _ W _ T hT =>
  have ⟨_, _, h₁, h⟩ := exists_small_entry_of_triangle_sum_le hQ (by norm_num : 2 ≤ 4)
  (h.torsion_card_le_degree_pow K W T hT).trans (Nat.mul_le_mul_right _ h₁)

theorem number_field_degree_condition_33 : binary_map_height_lower_bound := fun de hde K _ _ f x hx => by
  obtain ⟨c, h₀, h₁, h⟩ := exists_small_entry_of_triangle_sum_le hQ hde
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  exact le_trans (div_le_div_of_nonneg_left ((Nat.cast_nonneg _).trans (arithmetic_coefficient_condition_holds_2 de hde K f ∅).1)
    (pow_pos (zero_lt_one.trans_le D1) _) (pow_le_pow_right₀ D1 (Nat.mul_le_mul_right _ h₁))) (h.size_div_pow_le_binary_height hde h₀ K f x hx)

end ArithmeticPolynomial_2
