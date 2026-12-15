module
public import P.LocalLogBounds_M04352

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound

open AbcStatement_1 MvPolynomial

variable {p : ℕ}

private lemma scaled_period_vector_zero (Λ : PeriodPair) : scaled_period_vector Λ (0 : Fin 2 → ZMod 2) = 0 := by
  simp [scaled_period_vector]

private lemma aeval_rename_torsion (Λ : PeriodPair) (h : Fin 2 → ZMod 2) (a : Fin 2 → ZMod p)
    (P : MvPolynomial (Fin 3) ℤ) :
    aeval (torsion_weierstrass_value Λ) (rename (prime_coefficient_triple h a) P) =
      aeval ![Λ.weierstrassP (torsion_period_value Λ h a), Λ.derivWeierstrassP (torsion_period_value Λ h a),
        Λ.g₂ / 2] P := by
  have wed_100 : torsion_weierstrass_value Λ ∘ prime_coefficient_triple h a = ![Λ.weierstrassP (torsion_period_value Λ h a),
      Λ.derivWeierstrassP (torsion_period_value Λ h a), Λ.g₂ / 2] := by
    funext i
    fin_cases i <;> rfl
  rw [aeval_rename, wed_100]

private lemma aeval_weighted_torsion_sum [NeZero p] (Λ : PeriodPair) {N : ℕ}
    (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (b : Fin N → ℤ)
    (m : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    aeval (torsion_weierstrass_value Λ) (∑ i, C (b i) * ∑ x ∈ S i m, (6 * X (some (false, 0, x)) ^ 2 - X none) :
        MvPolynomial (prime_coefficient_space p) ℤ) =
      ∑ i, (b i : ℂ) * torsion_subset_value Λ (S i m) := by
  simp [torsion_subset_value, torsion_weierstrass_value, torsion_period_value, scaled_period_vector_zero]

theorem intermediate_field_polynomial_reduction : adjoin_generation_condition := by
  intro h_loc_21147 h_loc_18205 p _ Λ Q N S b a k hp hQ
  rw [h_loc_18205 p Λ _ _ k hp, residue_auxiliary_polynomial, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, aeval_weighted_torsion_sum, map_sum]
  congr 1
  · simp [Finset.sum_apply]
  · refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul, map_mul, aeval_rename_torsion, aeval_rename_torsion,
      ← hQ _ _ (h_loc_21147 p Λ (m 0) hp).1, ← hQ _ _ (h_loc_21147 p Λ (m 1) hp).2]
    simp [mul_assoc]

end Corollaries_1.zilber_pink_conjecture_1.LogarithmicPolynomialBound
