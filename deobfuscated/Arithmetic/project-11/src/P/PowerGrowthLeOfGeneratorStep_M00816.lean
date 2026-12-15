import P.IntegralMatrixWitness_M04338
import P.RecursiveDegreeBoundMono_M56668

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
open w_arith

private theorem recursive_degree_bound_le_exponential (N c n : ℕ) : PolynomialAlgebra_2.affine_recursive_degree_bound N c n ≤ 2 * c * (N + 2) ^ n :=
    by
  induction n with
  | zero => simp only [PolynomialAlgebra_2.affine_recursive_degree_bound, pow_zero]; omega
  | succ n ih =>
    rw [PolynomialAlgebra_2.affine_recursive_degree_bound, pow_succ]
    nlinarith [Nat.mul_le_mul_left (N + 1) ih,
      Nat.le_mul_of_pos_right (2 * c) (show 0 < (N + 2) ^ n by positivity)]

private theorem mul_pow_le_growth_bound {a N c n : ℕ} (hn : n ≤ a) :
    2 * c * (N + 2) ^ n ≤ power_growth_bound a (N + c) := by
  set B := a + (N + c) + 2 with hB
  have h1 : 1 ≤ B := by omega
  have h2 : 2 * c ≤ B ^ 2 := by nlinarith
  have h3 : (N + 2) ^ n ≤ B ^ a :=
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right h1 hn)
  have h4 : 2 + a ≤ (a + 10) ^ 2 := by nlinarith
  calc 2 * c * (N + 2) ^ n ≤ B ^ 2 * B ^ a := Nat.mul_le_mul h2 h3
    _ = B ^ (2 + a) := (pow_add B 2 a).symm
    _ ≤ B ^ ((a + 10) ^ 2) := Nat.pow_le_pow_right h1 h4
    _ = power_growth_bound a (N + c) := rfl

private theorem power_growth_le_of_generator_step {a : ℕ} {G G' : ℕ → ℕ} (h : SiegelGeneratorStep a G G') (b : ℕ) :
    power_growth_bound a b ≤ G' b := by
  obtain ⟨⟨hmono, h_le_3110⟩, exists_strip_exp_power⟩ := h
  have local_valuation_transfer_of_variable_family : id ≤ G := fun x =>
    ((show x ≤ a + x + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (h_le_3110 x)
  have h_loc_9582 : b ≤ G^[8] b := Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 8 b
  calc power_growth_bound a b ≤ G b := h_le_3110 b
    _ ≤ G (G^[8] b) := hmono h_loc_9582
    _ = G^[9] b := (Function.iterate_succ_apply' G 8 b).symm
    _ ≤ G' b := exists_strip_exp_power b

theorem arithmetic_polynomial_bound_holds : height_condition_of_siegel_generator_step := by
  intro a G G' h N c n hn
  exact ⟨PolynomialAlgebra_2.affine_recursive_degree_bound N c n, (recursive_degree_bound_le_exponential N c n).trans ((mul_pow_le_growth_bound hn).trans
    (power_growth_le_of_generator_step h _)), PolynomialAlgebra_2.recursive_degree_bound_spec N c n⟩

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

end
