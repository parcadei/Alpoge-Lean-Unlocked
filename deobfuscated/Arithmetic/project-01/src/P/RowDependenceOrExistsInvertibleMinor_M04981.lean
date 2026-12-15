module
public import P.DifferentialExactness_M81153

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests

open MvPolynomial w_arith.V.EffectiveForm_1 Fintype

def row_100 {N : ℕ} {μ : Type} (rel : μ → MvPolynomial (Fin N) ℤ) (B : Finset (Fin N)) (e : B → μ) :
    MvPolynomial (Fin N) ℤ :=
  (Matrix.of fun i j : B => pderiv (j : Fin N) (rel (e i))).det

def integral_polynomial_condition_37 : Prop := local_relation_bound → ∀ (K : Type) [Field K] [CharZero K] (N n : ℕ) (z : Fin N → K)
  (b : Fin (n + 2) → Fin N) (rel : ℕ → MvPolynomial (Fin N) ℤ) (Δ : MvPolynomial (Fin (n + 2)) ℤ),
  AlgebraicIndependent ℚ (z ∘ b) → (∀ k, IsIntegral (number_field_absolute_value_condition_33.rat_adjoin_range (z ∘ b)) (z k)) →
  IsIntegrallyClosed (number_field_absolute_value_condition_33.rat_adjoin_range z) →
  RingHom.ker (aeval (R := ℚ) z) = Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) →
  Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0 →
    ∃ r : MvPolynomial (Fin (n + 1)) ℚ, r ≠ 0 ∧ rename (b ∘ Fin.succ) r ∈
      Ideal.span ((Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ∪
        {map (Int.castRingHom ℚ) (rename b Δ)} ∪
        {p | ∃ (B : Finset (Fin N)) (e : B → ℕ), B.card + (n + 2) = N ∧ p = map (Int.castRingHom ℚ) (row_100 rel B e)})

def integral_multivariate_condition_1 : Prop := ∀ G, Num_100 G → number_field_absolute_value_condition_33.polynomial_jet_compatibility G → ∀ (g N m : ℕ) (κ : Type) [Fintype κ]
  (f : κ → MvPolynomial (Fin N) ℤ) (b : Fin m → Fin N), N + m + card κ ≤ g → (∀ j, Bounded_1 g (f j)) →
  (∃ r : MvPolynomial (Fin m) ℚ, r ≠ 0 ∧ rename b r ∈ number_field_absolute_value_condition_33.ideal_of_integer_polynomials ℚ f) →
    ∃ r : MvPolynomial (Fin m) ℤ, r ≠ 0 ∧ Bounded_1 (G^[9] g) r ∧ rename b r ∈ Ideal.span (Set.range f)

end w_arith.AbelianHeights_1.GradedOperatorExpansion.substitution_of_integral_polynomial_tests
