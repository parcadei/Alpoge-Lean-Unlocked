import P.DistLeOfRareResidueError_M86397
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IrreducibilityBoundsOfStandardGrowth_M12420
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l p N M : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : transform_compatible n A} {Z : complex_coordinate_condition n A} {φ : A →+* A}
theorem weighted_basis_of_adic_completeness {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieBasis n l) μ Λ c, p.Prime → 3 < p →
      (∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A) → Q p H μ Λ c) : weighted_basis_bound_spec (h_arg_2719 := (Nat.mul 30 (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2))) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) Q :=
  fun n l H s => (irreducibility_bounds_of_standard_growth s).projective_point_condition_mono fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c hp (a.2 p μ hp b w).1 (a.2 p μ hp b w).2⟩
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
