import P.ExistsBoundedCounterexampleCondition_M04601
import P.ExistsBoundedAnnihilatorOfAeval_M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open Matrix
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
variable {n l p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k : transform_compatible n A} {x y Z Z' : complex_coordinate_condition n A} {S T U : Set (Fin l → ℤ)}
theorem irreducibility_bounds_of_standard_growth (s : growth_subalgebra.Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → 3 < p ∧
    ∀ (A : Type) [CommRing A] (I : Ideal A), IsAdicComplete I A → (p : A) ∈ I → PairedRepresentationBounds H μ A := by
  refine ⟨(scaled_mul_mem_filtration H.L ℤ).det.natAbs + 6, by omega, fun p μ hp c w => ⟨by omega, fun A _ I _ m => ?_⟩⟩
  have u : ∀ z : ℤ, z ≠ 0 → z.natAbs < p → IsUnit (z : A) := fun z z0 h => by
    obtain ⟨a, b, e⟩ := (Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd.2 fun d =>
      z0 (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d h)
    have := Ideal.mem_jacobson_bot.1 (IsAdicComplete.le_jacobson_bot I m) (-a)
    have e' : (a * p + b * z : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) e
    exact isUnit_of_mul_isUnit_right (x := (b : A)) (by convert this using 1; linear_combination e')
  have d : ∀ (A : Type) [CommRing A], (scaled_mul_mem_filtration H.L A).det = (scaled_mul_mem_filtration H.L ℤ).det := fun A _ =>
    (((Int.castRingHom A).map_det _).trans (congrArg det (map_scaled_matrix _))).symm
  exact ⟨d A ▸ u _ (fun z => s.scaled_mul_mem_filtration (by rw [d, z, Int.cast_zero])) (by omega), by simpa using u 6 (by norm_num) (by omega), w⟩
namespace PairedRepresentationBounds
variable (G : PairedRepresentationBounds H μ A)
include G
end PairedRepresentationBounds
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
