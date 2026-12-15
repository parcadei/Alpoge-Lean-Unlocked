import P.ExistsQuarticDuplicationMatrix_M01975
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.ValuativeIdealConditionHolds_M02182
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LocalUnitEstimates
open Matrix finite_scale_index.L finite_scale_index.growth_subalgebra
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
open Lie (ProductFieldAutomorphism)
open binary_lie_comparison_property (SeparatedWeightBounds IsUniformizer_1)
open RankedValueSpace (comm_ring_condition Lift bounded_bilinear_relation_complexity)
open period_coordinate_list (differential_lie_comparison_reindex val_166 PeriodPairCorrespondence satisfies_polynomial_system integral_exponent_matrix)
variable {n l p N : ℕ} {H : WeightedLieBasis n l} {R O W : Type} [CommRing R] [CommRing O] [CommRing W] {μ : Fin l → ℤ} {σ : W →+* W}
theorem weighted_bounds_local_valuation (exists_bounded_degree_coefficients : RankedValueSpace.automorphic_norm_condition_1) (s : RankedValueSpace.HomogeneousMonomialCircuit) (c₁ : ℕ) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds s).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds c₁)) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => 0 < c ∧ ∀ p (e : RankedValueSpace.Loc p), e.toHomogeneousMonomialCircuit = s → c < p → c₁ < p ∧ p.Prime ∧ comm_ring_condition p e.W ∧
    (differential_lie_comparison_reindex p e.W).IsMaximal ∧ Lift p e.valuation_ring_endomorphism ∧ (∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1) ∧ Core p e.H e.μ e.valuation_ring_endomorphism ∧ ∃ c₀, InvariantTensorStabilizer e.H c₀ ∧
    ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → SeparatedWeightHypotheses e.H R ∧ SeparatedWeightBounds e.H R ∧ IsUnit (c₀.factorial : R) := by
  obtain ⟨a, a0, ha⟩ := s.hH.1.standard_determinant_equations
  obtain ⟨b, -, hb⟩ := valuative_ideal_condition_holds _ _ s.H s.hH.1
  refine ⟨a + b + c₁, by omega, ?_⟩
  rintro p e rfl h
  have hp := e.v.hp.1
  obtain ⟨d, P, -, L, -⟩ := exists_bounded_degree_coefficients.2 p e
  have weighted_projectors_mul_inverse : InvariantTensorStabilizer e.H b := (hb ⊤).imp fun _ x => x.2
  have q : ∀ (R : Type) [CommRing R] [IsLocalRing R], ¬ IsUnit (p : R) → SeparatedWeightHypotheses e.H R ∧ SeparatedWeightBounds e.H R ∧ IsUnit (b.factorial : R) :=
    fun R _ _ u => and_assoc.1 ⟨ha a le_rfl R (is_unit_factorial_of_lt_prime_1 hp u (by omega)), is_unit_factorial_of_lt_prime_1 hp u (by omega)⟩
  have M : (differential_lie_comparison_reindex p e.W).IsMaximal := by
    obtain ⟨-, x, y⟩ := d
    rw [show (⟨e.ϖ.1, x⟩ : e.W) = p from Subtype.ext e.hϖ] at y
    rw [differential_lie_comparison_reindex, ← y]
    exact IsLocalRing.maximalIdeal.isMaximal e.W
  have hμ : ∀ i, |e.H.wt i ⬝ᵥ e.μ| ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; rw [abs_le]; omega
  have U := binary_lie_comparison_property.valuation_ideal_data_of_condition d
  let c := Rat.castHom e.K
  let ϖ : ℚˣ := .mk0 p (Nat.cast_ne_zero.2 hp.ne_zero)
  have e1 : Units.map c ϖ = e.ϖ := Units.ext ((map_natCast c p).trans e.hϖ.symm)
  let ι : (e.W.comap c).toSubring →+* e.W := (c.comp (Subring.subtype _)).codRestrict e.W fun a => a.2
  have : IsLocalRing (e.W.comap c).toSubring := inferInstanceAs (IsLocalRing (e.W.comap c))
  have bracket_quadratic_form_le := q (e.W.comap c).toSubring fun u => exists_fixed_tripotent_of_idempotent M (map_natCast ι p ▸ u.map ι)
  refine ⟨by omega, hp, P, M, L, hμ, exists_quartic_duplication_matrix (ϖ := ϖ) rfl ⟨natCast_mem _ p, fun r => ?_, fun x => ?_⟩ ι
    (fun x => Subtype.ext (map_ratCast e.σ x.1)) bracket_quadratic_form_le.2.1 bracket_quadratic_form_le.2.2 weighted_projectors_mul_inverse hμ hp, b, weighted_projectors_mul_inverse, q⟩
  · rw [← U.pow r, ← e1, ← map_zpow]; rfl
  · obtain ⟨r, ε, h1, h2⟩ := U.fac (Units.map c x)
    rw [← e1, ← map_zpow, ← inv_mul_eq_iff_eq_mul, ← map_inv, ← map_mul] at h2
    exact ⟨r, (ϖ ^ r)⁻¹ * x, by subst h2; exact h1, (mul_inv_cancel_left _ _).symm⟩
end finite_scale_index.LocalUnitEstimates
