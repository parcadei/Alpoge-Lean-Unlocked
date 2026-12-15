module
public import P.NumberFieldExtensionProperty_M49231

@[expose] public section

namespace Corollaries_1.ConductorCount_1

open Corollaries_1.PrimeWeights_3 Filter

private lemma one_le_local_polynomial_weight (h_loc_14658 : number_field_extension_property_3) (f : ℕ → ℤ → ℤ → ℕ) (p : Nat.Primes)
    (h2 : (p : ℕ) ≠ 2) (h3 : (p : ℕ) ≠ 3) : 1 ≤ local_polynomial_weight f p := by
  have h5 : 5 ≤ (p : ℕ) := p.2.five_le_of_ne_two_of_ne_three h2 h3
  rw [local_polynomial_weight, ite_eq_right (by omega)]
  exact (h_loc_14658 p h5).2.2

private lemma small_prime_product_le_finset_product (h_loc_14658 : number_field_extension_property_3) (h_arg_14125 : small_prime_weight_series_bounds)
    (f : ℕ → ℤ → ℤ → ℕ) (two three : Nat.Primes) (h2 : (two : ℕ) = 2) (h3 : (three : ℕ) = 3)
    (s : Finset Nat.Primes) (hs : {two, three} ⊆ s) :
    prime_weight_of_function f 2 * prime_weight_of_function f 3 ≤ ∏ p ∈ s, local_polynomial_weight f p := by
  have h_mem_588 : 1 ≤ ∏ p ∈ s \ {two, three}, local_polynomial_weight f p := by
    refine Finset.one_le_prod₀ fun p hp => ?_
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    exact one_le_local_polynomial_weight h_loc_14658 f p (fun h => hp.2.1 (Subtype.ext (h.trans h2.symm)))
      (fun h => hp.2.2 (Subtype.ext (h.trans h3.symm)))
  have eva_108 : two ≠ three := ne_of_apply_ne (fun p : Nat.Primes => (p : ℕ)) (by omega)
  rw [← Finset.prod_sdiff hs, Finset.prod_pair eva_108, h2, h3, local_polynomial_weight, local_polynomial_weight,
    ite_eq_left (by norm_num), ite_eq_left (by norm_num)]
  have exists_norm_reduction := (h_arg_14125 f 2 (Or.inl rfl)).2.1
  have h_le_4175 := (h_arg_14125 f 3 (Or.inr rfl)).2.1
  exact le_mul_of_one_le_left (mul_pos exists_norm_reduction h_le_4175).le h_mem_588

theorem finite_prime_product_estimate : prime_finset_product_condition := by
  intro h_loc_6431 h_loc_14658 h_arg_14125 h_loc_13026 f hf
  obtain ⟨hmul, -⟩ := h_loc_6431 f hf
  refine ⟨hmul, mul_pos ?_ ?_⟩
  · exact add_pos (h_loc_13026 1 (Or.inl rfl)).2.1 (h_loc_13026 (-1) (Or.inr rfl)).2.1
  · have exists_norm_reduction := (h_arg_14125 f 2 (Or.inl rfl)).2.1
    have h_le_4175 := (h_arg_14125 f 3 (Or.inr rfl)).2.1
    exact (mul_pos exists_norm_reduction h_le_4175).trans_le <| ge_of_tendsto hmul.hasProd <|
      (eventually_ge_atTop _).mono <|
        small_prime_product_le_finset_product h_loc_14658 h_arg_14125 f ⟨2, Nat.prime_two⟩ ⟨3, Nat.prime_three⟩ rfl rfl

end Corollaries_1.ConductorCount_1
