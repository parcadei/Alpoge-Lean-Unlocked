import P.ExistsNsmulMemLatticeSpan_M11612
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open Lie (ProductFieldAutomorphism)
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses Over permutation_support_condition)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop}
  {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → Prop}
theorem prime_reduction_of_matrix_case (h : ∀ D C p [Fact p.Prime] (e : RationalMatrixAlgebraConditions D C p), Top.is_admissible_form D → 3 < p → Q e) : uniform_prime_matrix_condition_1 (h_arg_2719 := (Nat.mul 30 (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1))) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem bounded_coeff_family_transfer {h_arg_7954 h_arg_8037 : ℕ} {h_arg_7919 h_arg_4700 : PolynomialMethods.Y.BoundedCoefficientFamily} (h : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) P) (k : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_8037) (Sₜ := h_arg_4700) fun e _ => ∀ c, P e c → Q e) : uniform_prime_matrix_condition_1 (h_arg_2719 := (Nat.mul 30 (Nat.add (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954) h_arg_8037))) (Sₜ := (h_arg_7919).eve_100 (h_arg_4700)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem local_ideal_estimate {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : local_coefficient_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) P) : uniform_prime_matrix_condition_1 (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toHomogeneousMonomialCircuit).projective_point_condition_mono fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg LocalSubgroupData.toHomogeneousMonomialCircuit u) l⟩
theorem weighted_basis_reduction {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {P : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (h : weighted_basis_bound_spec (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) P) :
    local_coefficient_condition_1 (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).projective_point_condition_mono fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : RingExtensionWithParameters p W m}
variable (w : FourierJacobiConditions p W)
include w
end
section
variable {n l m m' : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {g g' G G' G'' : transform_compatible n A} {φ : A →+* A}
end
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {α β : transform_compatible D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : OrthogonalParitySystem e L} {b : OrthogonalParitySystem e L'} {κ : transform_compatible D.n (EventuallyRingHom p)} {y : complex_coordinate_condition D.n ℝ}
end finite_scale_index.period_coordinate_list
