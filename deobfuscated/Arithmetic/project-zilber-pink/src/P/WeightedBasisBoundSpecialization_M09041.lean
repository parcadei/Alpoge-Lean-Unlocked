import P.DerivEvalEqSumLinearCoeffMulDeriv_M04843
import P.ExistsBoundedAnnihilatorOfAeval_M86607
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
variable {n l p m : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ : growth_subalgebra.IntegralLieBracketBasis l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : ScaledLaurentMonomialData n m R} {x x' : R →+* A} {Y G G' : transform_compatible n A} {φ : A →+* A} {ψ : B →+* B}
theorem weighted_basis_bound_specialization {h_arg_7954 h_arg_8037 : ℕ} {h_arg_7919 h_arg_4700 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : weighted_basis_bound_spec (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : weighted_basis_bound_spec (h_arg_2719 := h_arg_8037) (Sₜ := h_arg_4700) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : weighted_basis_bound_spec (h_arg_2719 := (Nat.mul 30 (Nat.add (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954) h_arg_8037))) (Sₜ := (h_arg_7919).eve_100 (h_arg_4700)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end finite_scale_index.RankedValueSpace.BoundedLieFiltration
