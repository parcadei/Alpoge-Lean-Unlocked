module
public import P.NumberFieldExtensionProperty_M49231

public section

namespace Corollaries_1.ConductorCount_1

private lemma lattice_pair_sum_add (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    lattice_pair_sum m (fun A B => φ A B + ψ A B) = lattice_pair_sum m φ + lattice_pair_sum m ψ := by
  simp only [lattice_pair_sum, Finset.sum_add_distrib, add_div]

private lemma lattice_pair_sum_sub (m : ℕ) (φ ψ : ℤ → ℤ → ℝ) :
    lattice_pair_sum m (fun A B => φ A B - ψ A B) = lattice_pair_sum m φ - lattice_pair_sum m ψ := by
  simp only [lattice_pair_sum, Finset.sum_sub_distrib, sub_div]

private lemma lattice_pair_sum_neg (m : ℕ) (φ : ℤ → ℤ → ℝ) :
    lattice_pair_sum m (fun A B => -φ A B) = -lattice_pair_sum m φ := by
  simp only [lattice_pair_sum, Finset.sum_neg_distrib, neg_div]

private lemma lattice_pair_sum_mul_right (m : ℕ) (φ : ℤ → ℤ → ℝ) (c : ℝ) :
    lattice_pair_sum m (fun A B => φ A B * c) = lattice_pair_sum m φ * c := by
  simp only [lattice_pair_sum, ← Finset.sum_mul, div_mul_eq_mul_div]

private lemma lattice_pair_sum_zero (m : ℕ) : lattice_pair_sum m (fun _ _ => 0) = 0 := by
  simp [lattice_pair_sum]

private lemma pair_expression_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) (A B : ℤ) :
    integer_pair_expression (p ^ e) A B = prime_power_residue p e A B := by
  rw [integer_pair_expression, hp.factorization_pow, Finsupp.prod_single_index (by simp [prime_power_residue])]

private lemma counting_estimate_prime_pow (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (hp : p.Prime) (e : ℕ)
    (A B : ℤ) : counting_estimate f (p ^ e) A B = prime_power_weight f p e A B := by
  rw [counting_estimate, hp.factorization_pow, Finsupp.prod_single_index (by simp [prime_power_weight])]

private lemma prime_power_weight_succ_succ (f : ℕ → ℤ → ℤ → ℕ) {p : ℕ} (five_le_prime_1 : 5 ≤ p) (k : ℕ) (A B : ℤ) :
    prime_power_weight f p (k + 2) A B = (p : ℝ) ^ k := by
  simp [prime_power_weight, show ¬ p < 5 by omega]

private lemma prime_power_density_eq_ite (height_bound_scaled_monomial : congruence_indicator_lattice_sum_formula) (h_loc_6437 : prime_curve_indicator_lattice_sum_formula) {p : ℕ}
    (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (k : ℕ) :
    lattice_pair_sum (p ^ ((k + 2) * 6)) (fun A B => local_indicator_difference p A B k) =
      if k = 1 ∨ k = 2 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 2)
      else if k = 4 ∨ k = 6 ∨ k = 7 ∨ k = 8 then (1 - 1 / (p : ℝ)) / (p : ℝ) ^ (k + 1)
      else 0 := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases (show k ≤ 8 ∨ 9 ≤ k by omega) with hk | hk
  · interval_cases k <;>
      simp (disch := omega) [local_indicator_difference, lattice_pair_sum_sub, lattice_pair_sum_zero,
        height_bound_scaled_monomial p hp.one_lt.le, h_loc_6437 p hp five_le_prime_1]
    all_goals field_simp
    all_goals ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 9 := ⟨k - 9, by omega⟩
    split_ifs with h₁ h₂
    · omega
    · omega
    · exact lattice_pair_sum_zero _

private lemma lattice_sum_prime_power_residue (hsplit : prime_finset_bound_3) (h_loc_3722 : prime_measure_bound_condition)
    (height_bound_scaled_monomial : congruence_indicator_lattice_sum_formula) (h_loc_6437 : prime_curve_indicator_lattice_sum_formula) {p : ℕ} (hp : p.Prime) (five_le_prime_1 : 5 ≤ p) (k : ℕ) :
    lattice_pair_sum (p ^ ((k + 2) * 6)) (fun A B => (prime_power_residue p (k + 2) A B : ℝ)) =
      prime_weight_at_index p k := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [(hsplit p hp five_le_prime_1 _ _).2.1, lattice_pair_sum, prime_weight_at_index]
  have h_loc_25190 : (fun A B => (prime_power_residue p (k + 2) A B : ℝ)) = fun A B =>
      prop_indicator (prime_pair_condition_1 p (k + 1) A B) - prop_indicator (prime_pair_condition_1 p (k + 2) A B) +
      ((if 5 ≤ k then
        prop_indicator (prime_curve_condition p (k - 4) A B) - prop_indicator (prime_curve_condition p (k - 3) A B)
      else 0) + local_indicator_difference p A B k) := by
    funext A B
    rw [(hsplit p hp five_le_prime_1 A B).2.2 k hk, add_assoc]
  rw [h_loc_25190, lattice_pair_sum_add, lattice_pair_sum_sub, lattice_pair_sum_add,
    prime_power_density_eq_ite height_bound_scaled_monomial h_loc_6437 hp five_le_prime_1,
    h_loc_3722 p hp five_le_prime_1 _ _ (by omega) (by omega), h_loc_3722 p hp five_le_prime_1 _ _ (by omega) (by omega)]
  rcases lt_or_ge k 5 with h5 | h5
  · simp only [not_le.mpr h5, hk.ne', ↓reduceIte, lattice_pair_sum_zero, prime_weight_at_index]
    field_simp
    ring
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 5 := ⟨k - 5, by omega⟩
    rw [show j + 5 - 4 = j + 1 by omega, show j + 5 - 3 = j + 2 by omega]
    simp only [h5, hk.ne', ↓reduceIte, lattice_pair_sum_sub, prime_weight_at_index,
      h_loc_6437 p hp five_le_prime_1 (j + 1) ((j + 5 + 2) * 6) (by omega) (by omega),
      h_loc_6437 p hp five_le_prime_1 (j + 2) ((j + 5 + 2) * 6) (by omega) (by omega)]
    field_simp
    ring

theorem prime_support_weight_formula : prime_finset_hypothesis := by
  intro hsplit h_loc_3722 height_bound_scaled_monomial h_loc_6437 f p hp five_le_prime_1
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  refine ⟨?_, fun k => ?_⟩
  · have hcoeff : arithmetic_count_weight f p = arithmetic_count_weight f (p ^ 1) := by rw [pow_one]
    have h_loc_25190 : (fun A B => (prime_power_residue p 1 A B : ℝ)) = fun A B =>
        -(prop_indicator (prime_pair_condition_1 p 2 A B) + prop_indicator (prime_pow_dvd_pair   p 1 2 A B)) :=
      funext₂ fun A B => (hsplit p hp five_le_prime_1 A B).1
    rw [hcoeff, arithmetic_count_weight]
    simp only [pair_expression_prime_pow hp, counting_estimate_prime_pow f hp]
    simp only [prime_power_weight, Nat.one_lt_two, ↓reduceIte, Real.one_rpow, mul_one, ← pow_mul, h_loc_25190,
      lattice_pair_sum_neg, lattice_pair_sum_add, h_loc_3722 p hp five_le_prime_1 2 (1 *      6) (by omega) (by omega),
      height_bound_scaled_monomial p hp.one_lt.le 1 2 (1 * 6) (by omega) (by omega)]
    field_simp
    ring
  · simp only [arithmetic_count_weight, pair_expression_prime_pow hp, counting_estimate_prime_pow f hp,
      prime_power_weight_succ_succ f five_le_prime_1, lattice_pair_sum_mul_right, ← pow_mul,
      lattice_sum_prime_power_residue hsplit h_loc_3722 height_bound_scaled_monomial h_loc_6437 hp five_le_prime_1]

end Corollaries_1.ConductorCount_1
