import P.WittCoordinateLift_M45598
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuativeIdealCondition_M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace
open Matrix IsHypersurfacePresentation
open multivariate_polynomial_analytic_hypothesis (Pad_200 WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
section
variable (p : ℕ) {n l m : ℕ} (H : WeightedLieBasis n l) (μ : Fin l → ℤ) (Λ : growth_subalgebra.IntegralLieBracketBasis l) {A R : Type} [CommRing A] [CommRing R]
variable (a : ScaledLaurentMonomialData n m R)
end
def weighted_basis_bound_spec (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop) : Prop :=
  growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun H c Λ => ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → Q p H μ Λ c
theorem weighted_basis_bound_spec.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : weighted_basis_bound_spec (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : weighted_basis_bound_spec (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := finite_scale_index.growth_subalgebra.uniform_presentation_condition_1.up h_arg_10291
section
variable {p : ℕ} (e : Loc p)
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p)
variable {e}
variable (e)
def uniform_prime_matrix_condition_1 (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop) : Prop :=
  ∀ (D : IsHypersurfacePresentation) (C : D.LevelIndexedCoordinateFamily) (g : LocalSubgroupData D C), Top.is_admissible_form D → PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds D).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds C).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds g).eve_100 (Sₜ)))) h_arg_2719 PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧
    ∀ (p : ℕ) [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), e.toLocalSubgroupData = g → c < p → Q e c
theorem uniform_prime_matrix_condition_1.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q} (h_arg_10291 : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) Q) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) Q := @fun x0 x1 deformed_anticommutator cubic_parameter_bound => (@h_arg_10291 x0 x1 deformed_anticommutator cubic_parameter_bound).lift h_loc_15278
def exists_level_correspondence_lifting : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 35)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e c => ∃ Y, LevelCorrespondenceLifting e c Y
end finite_scale_index.RankedValueSpace
