import P.ArithmeticAction_M26055

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace NumberFieldPolynomials_1

def permuted_pair_value {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  ∏ i, (y (σ (.inl i)) - y (σ (.inr i)))

def permuted_coordinate_product_1 {K : Type} [Field K] {r : ℕ} (y : Fin r ⊕ Fin r → K) (σ : Equiv.Perm (Fin r ⊕ Fin r)) : K :=
  (∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inl j)) - y (σ (.inl i)))) *
    ∏ i, ∏ j ∈ Finset.Ioi i, (y (σ (.inr j)) - y (σ (.inr i)))

def basis_coordinate_space (r : ℕ) : Prop :=
  ∃ (Θ : MvPolynomial (Fin r ⊕ Fin r) ℤ) (C : ℝ) (B : ℕ), Θ ≠ 0 ∧
    ∀ (K : Type) [Field K] [NumberField K] (y : Fin r ⊕ Fin r → K), Function.Injective y →
      MvPolynomial.aeval y Θ ≠ 0 →
        Height.logHeight (permuted_pair_value y) / (Module.finrank ℚ K : ℝ) ≤
          13 / (2 * (r : ℝ)) * (Height.logHeight (permuted_coordinate_product_1 y) / (Module.finrank ℚ K : ℝ)) +
            C * Real.log (2 * (Module.finrank ℚ K : ℝ)) ^ B *
              (1 + Real.log |((NumberField.discr K : ℤ) : ℝ)| / (Module.finrank ℚ K : ℝ))

def bounded_degree_arithmetic_condition (de : ℕ) : Prop := 2 ≤ de → (∀ r, 16 ≤ r → basis_coordinate_space r) → ContainsSpecialLinear_1 de

end NumberFieldPolynomials_1
