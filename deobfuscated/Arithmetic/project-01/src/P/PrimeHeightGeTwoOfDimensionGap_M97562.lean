module
public import Mathlib

@[expose] public section

namespace w_arith.AbelianHeights_1.dedekind_fiber

def polynomial_integral_condition : Prop :=
  ∀ (S R : Type) [CommRing S] [CommRing R] [Algebra S R], Function.Injective (algebraMap S R) →
    Algebra.IsIntegral S R → ringKrullDim R = ringKrullDim S

def polynomial_order_hypothesis : Prop :=
  ∀ (k : Type) [Field k] (d : ℕ) (h : MvPolynomial (Fin d) k), h ≠ 0 → ¬ IsUnit h →
    ringKrullDim (MvPolynomial (Fin d) k ⧸ Ideal.span {h}) + 1 = d

def krull_dim_quotient_height_one_formula : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A],
    ∃ d : ℕ, ringKrullDim A = d ∧
      ∀ Q : Ideal A, Q.IsPrime → Q.height = 1 → ringKrullDim (A ⧸ Q) + 1 = d

def height_one_dimension_formula_of_integrality : Prop :=
  polynomial_order_hypothesis → polynomial_integral_condition → krull_dim_quotient_height_one_formula

def prime_height_ge_two_of_dimension_gap : Prop :=
  ∀ (k S R : Type) [Field k] [CommRing S] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.FiniteType k R] [Algebra S R] [Algebra.IsIntegral S R] (I : Ideal S),
    Function.Injective (algebraMap S R) → I ≠ ⊥ → ringKrullDim (S ⧸ I) + 2 ≤ ringKrullDim S →
    ∀ Q : Ideal R, Q.IsPrime → I.map (algebraMap S R) ≤ Q → 2 ≤ Q.height

def two_le_height_of_integral_dimension_drop : Prop :=
  krull_dim_quotient_height_one_formula → polynomial_integral_condition → prime_height_ge_two_of_dimension_gap

end w_arith.AbelianHeights_1.dedekind_fiber
