module

public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Real

private theorem disjoint_factorization_support {m n : ℕ} (h : m.Coprime n) :
    Disjoint m.factorization.support n.factorization.support := by
  simpa [Nat.support_factorization] using h.disjoint_primeFactors

private theorem integer_pair_expression_mul_of_coprime {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    integer_pair_expression (m * n) A B = integer_pair_expression m A B * integer_pair_expression n A B := by
  rw [integer_pair_expression, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjoint_factorization_support h)]
  rfl

private theorem counting_estimate_mul_of_coprime (f : ℕ → ℤ → ℤ → ℕ) {m n : ℕ} (h : m.Coprime n) (A B : ℤ) :
    counting_estimate f (m * n) A B = counting_estimate f m A B * counting_estimate f n A B := by
  rw [counting_estimate, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint (disjoint_factorization_support h)]
  rfl

private theorem periodic_weighted_pair_expression (hper : factorization_products_congr_mod_sixth_power) {f : ℕ → ℤ → ℤ → ℕ}
    (hf : prime_family_bound_spec f) (n : ℕ) :
    integer_pair_weight_condition (n ^ 6) fun A B =>
      (integer_pair_expression n A B : ℝ) * counting_estimate f n A B ^ ((5 : ℝ) / 6) := by
  intro A B A' B' hA hB
  dsimp only
  push_cast at hA hB
  obtain ⟨hs, aev_102⟩ := hper f hf n A B A' B' hA hB
  by_cases h0 : integer_pair_expression n A B = 0
  · simp [h0, ← hs]
  · rw [hs, aev_102 h0]

theorem prime_finset_estimate_5 : prime_finset_condition_1 := by
  intro h_loc_3284 hper noe_100 f hf
  refine ⟨by simp [arithmetic_count_weight, lattice_pair_sum], by simp [arithmetic_count_weight, lattice_pair_sum, integer_pair_expression,
    counting_estimate], fun m n hmn => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [(Nat.coprime_zero_left _).mp hmn, arithmetic_count_weight, lattice_pair_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [(Nat.coprime_zero_right _).mp hmn, arithmetic_count_weight, lattice_pair_sum]
  calc arithmetic_count_weight f (m * n)
      = lattice_pair_sum (m ^ 6 * n ^ 6) fun A B =>
          ((integer_pair_expression m A B : ℝ) * counting_estimate f m A B ^ ((5 : ℝ) / 6)) *
            ((integer_pair_expression n A B : ℝ) * counting_estimate f n A B ^ ((5 : ℝ) / 6)) := by
        rw [arithmetic_count_weight, mul_pow]
        congr 1
        funext A B
        rw [integer_pair_expression_mul_of_coprime hmn, counting_estimate_mul_of_coprime f hmn, Int.cast_mul,
          mul_rpow ((noe_100 f m A B).2 hm).1.le ((noe_100 f n A B).2 hn).1.le]
        ring
    _ = arithmetic_count_weight f m * arithmetic_count_weight f n :=
        h_loc_3284 _ _ _ _ (pow_pos hm 6) (pow_pos hn 6) (hmn.pow 6 6)
          (periodic_weighted_pair_expression hper hf m) (periodic_weighted_pair_expression hper hf n)

end Corollaries_1.ConductorCount_1
