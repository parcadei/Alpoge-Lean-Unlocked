import Mathlib
import P.NumberFieldCoordinateConditions_M83901

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

open MvPolynomial

noncomputable section

theorem derivation_on_variable {σ : Type} (ξ : σ → Fin 3 → ℚ) (k : σ) :
    EllipticFunctionArithmetic.I.aev_100 ξ (X k) = EllipticFunctionArithmetic.I.ternary_rational_polynomial (ξ k) k := by
  simp [EllipticFunctionArithmetic.I.aev_100, mkDerivation_X]

theorem ternary_polynomial_derivative_identity {σ : Type} (ξ : σ → Fin 3 → ℚ) (p : Fin 3 → ℚ) (k : σ) :
    EllipticFunctionArithmetic.I.aev_100 ξ (EllipticFunctionArithmetic.I.ternary_rational_polynomial p k) =
      (C (p 1 : ℂ) + C (2 * p 2 : ℂ) * X k) * EllipticFunctionArithmetic.I.ternary_rational_polynomial (ξ k) k := by
  simp only [EllipticFunctionArithmetic.I.ternary_rational_polynomial, map_add, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, derivation_on_variable, smul_eq_mul, mul_zero, add_zero, zero_add]
  push_cast
  simp only [map_mul, map_ofNat]
  ring_nf

theorem deriv_add_1 {σ : Type} (ξ coordinate_values : σ → Fin 3 → ℚ) :
    EllipticFunctionArithmetic.I.aev_100 (ξ + coordinate_values) = EllipticFunctionArithmetic.I.aev_100 ξ + EllipticFunctionArithmetic.I.aev_100 coordinate_values := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.add_apply, derivation_on_variable, EllipticFunctionArithmetic.I.ternary_rational_polynomial, Pi.add_apply]
  push_cast
  simp only [map_add, add_mul]
  ring

theorem derivation_rational_smul {σ : Type} (q : ℚ) (ξ : σ → Fin 3 → ℚ) :
    EllipticFunctionArithmetic.I.aev_100 (q • ξ) = (q : ℂ) • EllipticFunctionArithmetic.I.aev_100 ξ := by
  apply MvPolynomial.derivation_ext
  intro k
  simp only [Derivation.smul_apply, derivation_on_variable, EllipticFunctionArithmetic.I.ternary_rational_polynomial, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [map_mul, MvPolynomial.smul_eq_C_mul]
  ring

theorem derivation_vanishes_on_generated {σ : Type} : EllipticFunctionArithmetic.I.aev_100 (0 : σ → Fin 3 → ℚ) = 0 := by
  apply MvPolynomial.derivation_ext
  intro k
  simp [derivation_on_variable, EllipticFunctionArithmetic.I.ternary_rational_polynomial]

theorem zero_mem_elliptic_polynomial_space {n : ℕ} (α0 : EllipticFunctionArithmetic.FinitePadicDifferentialData n) (S0 : Finset (Fin n)) : (0 : MvPolynomial S0 ℂ) ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0 :=
  fun u _ => by simp

theorem add_mem_elliptic_polynomial_space {n : ℕ} {α0 : EllipticFunctionArithmetic.FinitePadicDifferentialData n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0) (h' : Q' ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0) : Q + Q' ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0 :=
  fun u hu => by simp [map_add, h u hu, h' u hu]

theorem sub_mem_elliptic_polynomial_space {n : ℕ} {α0 : EllipticFunctionArithmetic.FinitePadicDifferentialData n} {S0 : Finset (Fin n)} {Q Q' : MvPolynomial S0 ℂ}
    (h : Q ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0) (h' : Q' ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0) : Q - Q' ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0 :=
  fun u hu => by simp [map_sub, h u hu, h' u hu]

theorem smul_mem_elliptic_polynomial_space {n : ℕ} {α0 : EllipticFunctionArithmetic.FinitePadicDifferentialData n} {S0 : Finset (Fin n)} (c : ℂ) {Q : MvPolynomial S0 ℂ}
    (h : Q ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0) : c • Q ∈ EllipticFunctionArithmetic.I.differential_polynomial_set α0 S0 :=
  fun u hu => by simp [MvPolynomial.smul_eval, h u hu]

end

end EllipticFunctionArithmetic.I.ContinuousPolynomialFamilies

namespace EllipticFunctionArithmetic.I

open MvPolynomial

theorem elliptic_finite_index_property : EllipticFunctionArithmetic.I.differential_polynomial_condition_9 := by
  intro σ ξ coordinate_values
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply]
  simp only [ContinuousPolynomialFamilies.derivation_on_variable]
  simp only [ContinuousPolynomialFamilies.ternary_polynomial_derivative_identity]
  simp only [EllipticFunctionArithmetic.I.combine_triples, EllipticFunctionArithmetic.I.exists_integral_commutator_expansion, EllipticFunctionArithmetic.I.ternary_rational_polynomial,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  push_cast
  simp only [map_sub, map_mul, map_ofNat]
  ring

theorem elliptic_finite_set_criterion : EllipticFunctionArithmetic.I.rational_coordinate_triples_closed_under_combine := by
  intro n α0 S0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Q _
    rw [ContinuousPolynomialFamilies.derivation_vanishes_on_generated]
    exact ContinuousPolynomialFamilies.zero_mem_elliptic_polynomial_space α0 S0
  · intro ξ hξ coordinate_values h_loc_11991 Q hQ
    rw [ContinuousPolynomialFamilies.deriv_add_1, Derivation.add_apply]
    exact ContinuousPolynomialFamilies.add_mem_elliptic_polynomial_space (hξ Q hQ) (h_loc_11991 Q hQ)
  · intro q ξ hξ Q hQ
    rw [ContinuousPolynomialFamilies.derivation_rational_smul, Derivation.smul_apply]
    exact ContinuousPolynomialFamilies.smul_mem_elliptic_polynomial_space _ (hξ Q hQ)
  · intro ξ hξ coordinate_values h_loc_11991 Q hQ
    rw [EllipticFunctionArithmetic.I.elliptic_finite_index_property, Derivation.commutator_apply]
    exact ContinuousPolynomialFamilies.sub_mem_elliptic_polynomial_space (hξ _ (h_loc_11991 Q hQ)) (h_loc_11991 _ (hξ Q hQ))

end EllipticFunctionArithmetic.I
