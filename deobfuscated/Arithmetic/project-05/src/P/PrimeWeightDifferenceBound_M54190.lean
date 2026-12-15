module
public import P.PrimeFactorCondition_M77324

@[expose] public section

noncomputable section

namespace Corollaries_1.power_nonresonance

open Polynomial Finset

private lemma one_le_polynomial_count_bound (K : ℕ → ℕ → ℕ → ℕ) (d H k : ℕ) :
    1 ≤ polynomial_family_size_bound_1 K d H k := by
  unfold polynomial_family_size_bound_1 polynomial_count_bound iterated_polynomial_family_bound
  omega

private lemma reciprocal_four_mul_add_one_lt {T : ℝ} (hT : 0 < T) :
    1 / (4 * T + 1) < 1 / (2 * T) := by
  apply one_div_lt_one_div_of_lt (by positivity)
  linarith

open scoped Classical in
theorem prime_weight_difference_bound : prime_polynomial_hypothesis_4 := by
  intro h_loc_24452 h_loc_23040 K hK f hf H hH k hk hloc N hN
  set T : ℝ := 4 ^ (k * polynomial_degree_height_bound f.natDegree H) with h_arg_14208
  have hT : 0 < T := by positivity
  have hN1 : 1 ≤ N := (one_le_polynomial_count_bound K _ _ _).trans hN
  have h_le_1119 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hbound := h_loc_24452 K hK f hf H hH k hk 0 (4 * 4 ^ (k * polynomial_degree_height_bound f.natDegree H)) N N
    hN (by simp) le_rfl
  have hc : 1 / (2 * T) ≤ polynomial_density f k := by
    have := h_loc_23040 f hf H hH k hk hloc
    simpa [polynomial_sieve_constant, h_arg_14208] using this
  have hb : ((4 * 4 ^ (k * polynomial_degree_height_bound f.natDegree H) : ℕ) : ℝ) + 1 = 4 * T + 1 := by
    push_cast [h_arg_14208]; ring
  rw [hb] at hbound
  have hei_109 := (abs_le.mp hbound).1
  have weight_difference_bound := reciprocal_four_mul_add_one_lt hT
  have hpos : (0 : ℝ) < count_interval_polynomial_values f k N N := by
    have h1 : (N : ℝ) / (4 * T + 1) = N * (1 / (4 * T + 1)) := by ring
    rw [h1] at hei_109
    nlinarith
  have hcard : 0 < count_interval_polynomial_values f k N N := by exact_mod_cast hpos
  unfold count_interval_polynomial_values at hcard
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  exact ⟨m, hm.1.1, by linarith [hm.1.2], hm.2⟩

end Corollaries_1.power_nonresonance
