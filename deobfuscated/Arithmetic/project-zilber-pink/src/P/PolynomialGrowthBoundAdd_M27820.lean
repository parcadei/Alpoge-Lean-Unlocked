import P.PolynomialGrowthBoundMono_M87434

noncomputable section
namespace w_arith.AllDegreesForm_1
open MvPolynomial

private lemma polynomial_growth_zero {r : ℕ} (ℓ : ℝ) (k : ℕ) :
    integral_polynomial_growth_condition ℓ k (0 : MvPolynomial (Fin r) ℤ) 0 := by
  refine ⟨fun i => by simp [degreeOf_zero], fun μ => by simp⟩

private lemma polynomial_growth_bound_variable {r : ℕ} (ℓ : ℝ) (i : Fin r) :
    integral_polynomial_growth_condition ℓ 1 (X i : MvPolynomial (Fin r) ℤ) (Real.exp ℓ) := by
  classical
  refine ⟨fun j => ?_, fun μ => ?_⟩
  · rw [degreeOf_X]
    split_ifs <;> simp
  · rw [coeff_X]
    split_ifs with h
    · subst h
      simp [Finsupp.degree_single]
    · simpa using (Real.exp_pos ℓ).le

private lemma polynomial_growth_bound_add {r : ℕ} {ℓ B B' : ℝ} {k : ℕ} {P Q : MvPolynomial (Fin r) ℤ}
    (hP : integral_polynomial_growth_condition ℓ k P B) (hQ : integral_polynomial_growth_condition ℓ k Q B') : integral_polynomial_growth_condition ℓ k (P + Q) (B + B') := by
  refine ⟨fun i => (degreeOf_add_le i P Q).trans (max_le (hP.1 i) (hQ.1 i)), fun μ => ?_⟩
  have hw : 0 ≤ Real.exp (ℓ * μ.degree) := (Real.exp_pos _).le
  calc |((P + Q).coeff μ : ℝ)| * Real.exp (ℓ * μ.degree)
      ≤ (|(P.coeff μ : ℝ)| + |(Q.coeff μ : ℝ)|) * Real.exp (ℓ * μ.degree) := by
        rw [show ((P + Q).coeff μ : ℝ) = P.coeff μ + Q.coeff μ by simp]
        exact mul_le_mul_of_nonneg_right (abs_add_le _ _) hw
    _ = |(P.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) +
          |(Q.coeff μ : ℝ)| * Real.exp (ℓ * μ.degree) := add_mul _ _ _
    _ ≤ B + B' := add_le_add (hP.2 μ) (hQ.2 μ)

private lemma polynomial_growth_bound_const_mul {r : ℕ} {ℓ B : ℝ} {k : ℕ} {P : MvPolynomial (Fin r) ℤ} (n : ℤ)
    (hP : integral_polynomial_growth_condition ℓ k P B) : integral_polynomial_growth_condition ℓ k (C n * P) (|(n : ℝ)| * B) := by
  refine ⟨fun i => (degreeOf_C_mul_le P i n).trans (hP.1 i), fun μ => ?_⟩
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hP.2 μ) (abs_nonneg _)

private lemma polynomial_growth_mono {r : ℕ} {ℓ B B' : ℝ} {k k' : ℕ} {P : MvPolynomial (Fin r) ℤ}
    (hk : k ≤ k') (hB : B ≤ B') (hP : integral_polynomial_growth_condition ℓ k P B) : integral_polynomial_growth_condition ℓ k' P B' :=
  ⟨fun i => (hP.1 i).trans hk, fun μ => (hP.2 μ).trans hB⟩

theorem arithmetic_polynomial_condition_holds_13 : polynomial_growth_bound_mono := fun _ _ _ ℓ _ _ =>
  ⟨polynomial_growth_zero ℓ _, polynomial_growth_bound_variable ℓ, fun _ _ hP hQ => polynomial_growth_bound_add hP hQ,
    fun _ n hP => polynomial_growth_bound_const_mul n hP, fun _ hk hB hP => polynomial_growth_mono hk hB hP⟩

theorem polynomial_specialization_estimate_1 : polynomial_growth_bound_mono := arithmetic_polynomial_condition_holds_13

end w_arith.AllDegreesForm_1
