import P.AevalPreservesCongruence_M25740
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.UniformPrimeMatrixCondition_M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over admissible_real_coordinates)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
abbrev local_coefficient_condition (h_arg_2719 : ℕ) (Sₜ : PolynomialMethods.Y.BoundedCoefficientFamily) (P : scale_growth_condition) : Prop := uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) fun e _ => P e
theorem local_coefficient_condition.up {h_arg_6028 h_arg_2719 h_arg_4810 : ℕ} {Sₜ h_arg_9256 : PolynomialMethods.Y.BoundedCoefficientFamily} {P} (h_arg_10291 : local_coefficient_condition (h_arg_2719 := h_arg_6028) (Sₜ := h_arg_9256) P) [h_loc_15278 : PolynomialMethods.Y.has_normalized_inverse_data Sₜ h_arg_9256 h_arg_4810]
    [PolynomialMethods.Y.Le (Nat.add h_arg_6028 h_arg_4810) h_arg_2719] : local_coefficient_condition (h_arg_2719 := h_arg_2719) (Sₜ := Sₜ) P := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up h_arg_10291
theorem local_coefficient_condition.eve_100 {h_arg_7954 h_arg_8037 : ℕ} {h_arg_7919 h_arg_4700 : PolynomialMethods.Y.BoundedCoefficientFamily} {P Q : scale_growth_condition} (a : local_coefficient_condition (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) P) (b : local_coefficient_condition (h_arg_2719 := h_arg_8037) (Sₜ := h_arg_4700) Q) : local_coefficient_condition (h_arg_2719 := (Nat.mul 30 (Nat.add (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954) h_arg_8037))) (Sₜ := (h_arg_7919).eve_100 (h_arg_4700)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem local_coefficient_condition.mono {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {P Q : scale_growth_condition} (a : local_coefficient_condition (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) P) (h : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), P e → Q e) : local_coefficient_condition (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem local_coefficient_bound_3 : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : transform_compatible D.n ℚ} {y y' : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {a : AnalyticLocalSection e.w 𝒞 e.s L} {b : AnalyticLocalSection e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : OrthogonalTripotentDecomposition e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : WittCoordinateLift e}
variable (h3 : 3 < p)
include h3
end finite_scale_index.RankedValueSpace.X
