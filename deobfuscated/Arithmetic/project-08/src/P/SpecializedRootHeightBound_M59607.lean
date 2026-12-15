module
public import P.WeierstrassRamificationCondition_M49703

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module PowerSeries Matrix

noncomputable def bivariate_of_coeffs (D : ℕ) (b : Fin (D + 1) × Fin (D + 1) → ℚ) :
    MvPolynomial (Fin 2) ℚ :=
  ∑ k, MvPolynomial.C (b k) * MvPolynomial.X 0 ^ (k.1 : ℕ) * MvPolynomial.X 1 ^ (k.2 : ℕ)

def bivariate_modular_condition (p M : ℕ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (j₀ : ℤ) (u : K) (φ : K⟦X⟧), prime_j_condition p j₀ u →
    matrix_orbit_condition (j₀ : K) u φ → (X : K⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : K) + X, C (j₀ : K) + φ] B

def bivariate_height_bound_1 (H : ℝ) (B : MvPolynomial (Fin 2) ℚ) : Prop :=
  ∀ m, ∃ z : ℤ, B.coeff m = z ∧ |(z : ℝ)| ≤ H

def number_field_integrality_condition_21 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (x : L) (S : Finset (HeightOneSpectrum (𝓞 L))), x ≠ 0 →
    ∑ w ∈ S, (max (finite_place_order w x) 0 : ℝ) * log (Ideal.absNorm w.asIdeal) ≤ Height.logHeight₁ x

def prime_j_uniqueness_up_to_inverse : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (j₀ : ℤ) (u u' : K), p.Prime →
    prime_j_condition p j₀ u → prime_j_condition p j₀ u' → u' = u ∨ u' * u = 1

def bivariate_modular_kernel_representation : Prop :=
  matrix_orbit_elliptic_reduction_condition → prime_j_uniqueness_up_to_inverse → ∀ p D M : ℕ, p.Prime → weierstrass_degree_bound_1 ≤ p → D ≤ 10 ^ 9 →
    M ≤ 10 ^ 16 → ∃ A : Matrix (Fin (4 * M)) (Fin (D + 1) × Fin (D + 1)) ℤ,
      (∀ i k, |(A i k : ℝ)| ≤ (p : ℝ) ^ (10 * M)) ∧ ∀ b : Fin (D + 1) × Fin (D + 1) → ℚ,
        (A.map (Int.cast : ℤ → ℚ)) *ᵥ b = 0 ↔ bivariate_modular_condition p M (bivariate_of_coeffs D b)

def number_field_order_condition : Prop :=
  matrix_orbit_elliptic_reduction_condition → prime_j_uniqueness_up_to_inverse → bivariate_modular_kernel_representation → ∀ p : ℕ, p.Prime → weierstrass_degree_bound_1 ≤ p →
    ∃ B : MvPolynomial (Fin 2) ℚ, B ≠ 0 ∧ (∀ i, B.degreeOf i < 10 ^ 5) ∧
      bivariate_height_bound_1 ((p : ℝ) ^ 10 ^ 11) B ∧ bivariate_modular_condition p (10 ^ 9) B

def number_field_discriminant_condition_5 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (B : MvPolynomial (Fin 2) ℚ) (H : ℝ) (M : ℕ) (j₀ : ℤ) (φ : L⟦X⟧) (x y : L),
    bivariate_height_bound_1 H B →
    (X : L⟦X⟧) ^ M ∣ MvPolynomial.aeval ![C (j₀ : L) + X, C (j₀ : L) + φ] B →
    (∀ μ, w.valuation L (coeff μ φ) ≤ 1) → w.valuation L (x - j₀) < 1 →
    (∀ μ, w.valuation L (y - j₀ - (trunc μ φ).eval (x - j₀)) ≤ w.valuation L (x - j₀) ^ μ) →
      w.valuation L (MvPolynomial.aeval ![x, y] B) ≤ w.valuation L (x - j₀) ^ M

def number_field_local_condition_2 : Prop :=
  ∀ (R : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (A : Matrix (Fin R) ι ℤ) (H : ℝ), 1 ≤ H →
    (∀ i k, |(A i k : ℝ)| ≤ H) → ∃ s : Finset (ι → ℤ),
      (∀ v ∈ s, A *ᵥ v = 0 ∧ ∀ k, |(v k : ℝ)| ≤ ((R + 1) * H) ^ R) ∧
      ∀ b : ι → ℚ, A.map (Int.cast : ℤ → ℚ) *ᵥ b = 0 →
        b ∈ Submodule.span ℚ ((fun v : ι → ℤ => fun k => (v k : ℚ)) '' (s : Set (ι → ℤ)))

def number_field_prime_condition_11 : Prop :=
  matrix_orbit_elliptic_reduction_condition → weierstrass_arithmetic_hypothesis_2 → series_eval_eq_zero_of_high_order → prime_j_uniqueness_up_to_inverse → bivariate_modular_kernel_representation →
    ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → weierstrass_degree_bound_1 ≤ p → B ≠ 0 →
      (∀ i, B.degreeOf i < 10 ^ 5) → ∃ b,
        bivariate_modular_condition p (3 * 10 ^ 15) (bivariate_of_coeffs (2 * 10 ^ 8) b) ∧
          IsRelPrime (bivariate_of_coeffs (2 * 10 ^ 8) b) B

def number_field_place_condition_9 : Prop :=
  matrix_orbit_elliptic_reduction_condition → weierstrass_arithmetic_hypothesis_2 → series_eval_eq_zero_of_high_order → prime_j_uniqueness_up_to_inverse → bivariate_modular_kernel_representation → number_field_local_condition_2 →
    number_field_prime_condition_11 → ∀ (p : ℕ) (B : MvPolynomial (Fin 2) ℚ), p.Prime → weierstrass_degree_bound_1 ≤ p →
      B ≠ 0 → (∀ i, B.degreeOf i < 10 ^ 5) → ∃ A : MvPolynomial (Fin 2) ℚ,
        (∀ i, A.degreeOf i ≤ 2 * 10 ^ 8) ∧ bivariate_height_bound_1 ((p : ℝ) ^ 10 ^ 33) A ∧
          bivariate_modular_condition p (3 * 10 ^ 15) A ∧ IsRelPrime A B

def specialized_root_height_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (f : Polynomial ℤ) (x : L), f ≠ 0 →
    Polynomial.aeval x f = 0 → ht x ≤ log (∑ i ∈ f.support, |(f.coeff i : ℝ)|)

def number_field_norm_condition_18 : Prop :=
  ∀ (A B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ), 1 ≤ H → IsRelPrime A B →
    (∀ i, A.degreeOf i ≤ D) → (∀ i, B.degreeOf i ≤ D) → bivariate_height_bound_1 H A →
    bivariate_height_bound_1 H B → ∃ f : Polynomial ℤ, f ≠ 0 ∧
      (∑ i ∈ f.support, |(f.coeff i : ℝ)|) ≤ (4 * (D + 1) ^ 2 * H) ^ (2 * D) ∧
      ∀ (K : Type) [Field K] [CharZero K] (x y : K), MvPolynomial.aeval ![x, y] A = 0 →
        MvPolynomial.aeval ![x, y] B = 0 → Polynomial.aeval x f = 0

def bivariate_height_bound : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (B : MvPolynomial (Fin 2) ℚ) (D : ℕ) (H : ℝ) (x y : L),
    1 ≤ H → (∀ i, B.degreeOf i ≤ D) → bivariate_height_bound_1 H B →
      ht (MvPolynomial.aeval ![x, y] B) ≤ Real.log H + 2 * Real.log (D + 1) + D * (ht x + ht y)

def dedekind_number_field_condition_52 : Prop :=
  rational_function_height_lower_bound → matrix_orbit_elliptic_reduction_condition → weierstrass_arithmetic_hypothesis_2 → series_eval_eq_zero_of_high_order → torsion_value_truncation_error_bound →
    number_field_integrality_condition_21 → prime_j_uniqueness_up_to_inverse → bivariate_modular_kernel_representation → number_field_order_condition → number_field_discriminant_condition_5 →
    number_field_local_condition_2 → number_field_prime_condition_11 → number_field_place_condition_9 → specialized_root_height_bound → number_field_norm_condition_18 → bivariate_height_bound →
      weierstrass_ramification_condition_1

end Corollaries_1
