import P.ExistsMonicDivisionDegreeBound_M76765
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.RingMatrixProperty_M73320
import P.BoundedProductCondition_M94339
import P.EventualPrimeDeterminantBound_M09601
import P.EventuallyAndOfFieldExtensions_M26016
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.X
open Matrix IsHypersurfacePresentation K BoundedLieFiltration IsLocalRing MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection Over)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p}
theorem valuation_ideal_reduction {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → ℕ → growth_subalgebra.IntegralLieBracketBasis l → Prop} (h : growth_subalgebra.uniform_presentation_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) : local_coefficient_condition (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem weighted_basis_bound_transfer_1 {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ (_ : ℕ) {n l : ℕ}, multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l → (Fin l → ℤ) → growth_subalgebra.IntegralLieBracketBasis l → ℕ → Prop} (h : weighted_basis_bound_spec (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) :
    local_coefficient_condition (h_arg_2719 := (Nat.mul 810000 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) h_arg_7954))) (Sₜ := h_arg_7919) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( (valuation_ideal_reduction h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ prod_vars_is_homogeneous l (weight_add_degree_le e.toHomogeneousMonomialCircuit)⟩)
theorem local_coefficient_bound_1 {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : local_coefficient_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) : local_coefficient_condition (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.toHomogeneousMonomialCircuit; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem uniform_prime_matrix_specialization {h_arg_7954 : ℕ} {h_arg_7919 : PolynomialMethods.Y.BoundedCoefficientFamily} {Q : ∀ {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime], RationalMatrixAlgebraConditions D C p → ℕ → Prop} (h : uniform_prime_matrix_condition_1 (h_arg_2719 := h_arg_7954) (Sₜ := h_arg_7919) Q) : local_coefficient_condition (h_arg_2719 := (Nat.mul 30 (Nat.add (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 1) h_arg_7954))) (Sₜ := h_arg_7919) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem eventual_prime_determinant_bound (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (w : automorphic_norm_condition_1) : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses := finite_scale_index.RankedValueSpace.X.local_coefficient_condition.up ( ((weighted_basis_bound_transfer_1 (MonotoneOrbitBounds.eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates)).eve_100 ((weighted_basis_bound_transfer_1 fb).eve_100
  (valuation_ideal_reduction growth_subalgebra.ring_matrix_property))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (affine_relation_system_of_lt_prime w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : AnalyticLocalSection e.w 𝒞 e.s L} {b : AnalyticLocalSection e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : transform_compatible e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : transform_compatible D.n ℚ}
namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : BoundedMatrixComparison p I π) (m : dist_le_of_observable_family_close (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : comm_ring_condition p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : WeightedPullbackData D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end PrimeAdicLiftingHypotheses
theorem local_coefficient_prime_criterion (k : local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) PrimeAdicLiftingHypotheses) : prime_ideal_lifting_condition := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.matrix_condition_mul_iff ha P l hb c h o, fun _ _ _ _ P m => κ.matrix_lift_change_basis ha P m hb o⟩)
end finite_scale_index.RankedValueSpace.X
