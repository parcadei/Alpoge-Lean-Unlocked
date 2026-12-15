import P.AbsoluteValueOfGaloisModel_M25305

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
open NumberField IsDedekindDomain

namespace galois_prime_comparison

theorem local_value_eq {L : Type} [Field L] (v : L → ℝ) (y : L) :
    IntegralPolynomialModel.local_value v y = v y + max (v (1 - y)) 0 := by
  have h := max_zero_sub_max_neg_zero_eq_self (v y)
  unfold IntegralPolynomialModel.local_value
  linarith

theorem local_weight_eq_zero {L : Type} [Field L] [NumberField L] (w :
    IntegralPolynomialModel.number_field_prime_space L)
    (q : ℕ) {y : L}
    (h : w.valuation L y = 1) : IntegralPolynomialModel.local_valuation_weight w q y = 0 := by
  simp [IntegralPolynomialModel.local_valuation_weight, IntegralPolynomialModel.submodule_exponent, h]

theorem height_le_one_sub {F : Type} [Field F] [NumberField F] (x : F) :
    AbcStatement_1.ht x ≤ AbcStatement_1.ht (1 - x) + Real.log 2 := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := Height.logHeight₁_sub_le (1 : F) (1 - x)
  rw [sub_sub_cancel, Height.logHeight₁_one, totalWeight_eq_finrank] at h
  unfold AbcStatement_1.ht
  rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
  linarith

end galois_prime_comparison

open galois_prime_comparison in
theorem galois_prime_comparison_holds : galois_prime_comparison := by
  intro hP hC hH L F _ _ _ _ _ σ w τ x S hw hx0 hx1 hS
  have h_le_6533 : σ x ≠ 0 := (map_ne_zero σ).2 hx0
  have h0 := hP L w τ (σ x) hw h_le_6533
  have hh := hH hC L F σ w τ (1 - x) hw (sub_ne_zero.2 (Ne.symm hx1))
  have hn : (0 : ℝ) < Nat.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Nat.card_pos
  unfold IntegralPolynomialModel.weighted_place_sum at h0 hh
  simp only [map_sub, map_one, finsum_eq_sum_of_fintype] at h0 hh ⊢
  simp only [local_value_eq, map_sub, map_one]
  have hA : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L, id (IntegralPolynomialModel.local_valuation_weight (w q) q (g (σ x))) *
      Real.log (q : ℕ)) =
      ∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, IntegralPolynomialModel.local_valuation_weight (w q) q (g (σ x)) * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_mem_1460
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [local_weight_eq_zero _ _ (hS q h_mem_1460 g).1]
  have hB : (∑ᶠ q : Nat.Primes, ∑ g : L ≃ₐ[ℚ] L,
      max (IntegralPolynomialModel.local_valuation_weight (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ)) = ∑ q ∈ S, ∑ g : L
          ≃ₐ[ℚ] L,
          max (IntegralPolynomialModel.local_valuation_weight (w q) q (1 - g (σ x))) 0 * Real.log (q : ℕ) := by
    refine finsum_eq_sum_of_support_subset _ fun q hq => ?_
    by_contra h_mem_1460
    refine hq (Finset.sum_eq_zero fun g _ => ?_)
    simp [local_weight_eq_zero _ _ (hS q h_mem_1460 g).2]
  rw [hA] at h0
  rw [hB] at hh
  have hsplit : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L,
      (IntegralPolynomialModel.local_valuation_weight (w q) q (g (σ x)) + max (IntegralPolynomialModel.local_valuation_weight (w q) q (1 - g
          (σ x))) 0) *
        Real.log (q : ℕ)) + ∑ g : L ≃ₐ[ℚ] L,
        (-Real.log ‖τ (g (σ x))‖ + max (-Real.log ‖1 - τ (g (σ x))‖) 0) =
      ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, IntegralPolynomialModel.local_valuation_weight (w q) q (g (σ x)) * Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖) +
        ((∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, max (IntegralPolynomialModel.local_valuation_weight (w q) q (1 - g (σ x))) 0 *
            Real.log (q : ℕ)) +
          ∑ g : L ≃ₐ[ℚ] L, max (-Real.log ‖1 - τ (g (σ x))‖) 0) := by
    simp only [add_mul, Finset.sum_add_distrib]
    ring
  have hz : (∑ q ∈ S, ∑ g : L ≃ₐ[ℚ] L, IntegralPolynomialModel.local_valuation_weight (w q) q (g (σ x)) * Real.log (q :
      ℕ)) +
      ∑ g : L ≃ₐ[ℚ] L, -Real.log ‖τ (g (σ x))‖ = 0 := by
    simpa [div_eq_zero_iff, hn.ne'] using h0
  rw [hsplit, hz, zero_add]
  linarith [height_le_one_sub x]

end ExplicitBounds_1.NumberFieldPolynomials_7.bounded_directional_polynomial_tests
