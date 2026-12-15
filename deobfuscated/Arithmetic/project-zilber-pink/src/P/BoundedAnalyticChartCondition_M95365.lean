import P.WeightedIrreducibilityBounds_M90463
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.StandardDeterminantEquations_M22567
import P.ValuativeIdealCondition_M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration IsLocalRing
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
section
variable {n l : ℕ} {H : WeightedLieBasis n l}
theorem bounded_analytic_chart_condition (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (σ : growth_subalgebra.Std H) : PolynomialMethods.Y.determinant_product_equations ((PolynomialMethods.Y.WeightedIrreducibilityBounds n).eve_100 ((PolynomialMethods.Y.WeightedIrreducibilityBounds l).eve_100 (PolynomialMethods.Y.WeightedIrreducibilityBounds H))) (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 2) PolynomialMethods.Y.WeightedIrreducibilityBounds fun c => BoundedAnalyticChart H c := by
  obtain ⟨c, -, h⟩ := σ.standard_determinant_equations
  obtain ⟨c', -, h'⟩ := weighted_projectors_mul_inverse n l H σ
  obtain ⟨𝒟, -, h'⟩ := h' ⊤
  replace h := h (c + c') (by omega)
  have transform_polynomial_pair : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → IsUnit (c'.factorial : R) := fun u =>
    isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial (by omega))) u
  have ok : ∀ {R : Type} [CommRing R], IsUnit ((c + c').factorial : R) → growth_subalgebra.AffineRelationSystem c' (⊤ : Subring R) := fun u =>
    (transform_polynomial_pair u).exists_left_inv.imp fun _ b => ⟨trivial, b⟩
  have a1 : ∀ {R : Type} [CommRing R] {Λ} {g : transform_compatible n R}, IsUnit ((c + c').factorial : R) → g ∈ growth_subalgebra.G H Λ ⊤ →
      valuation_transform_condition H Λ g ∧ g⁻¹ ∈ growth_subalgebra.G H Λ ⊤ := fun u m => ⟨⟨(h _ u).1.product_automorphism_of_fixed_vectors m, fun i j z => by_contra fun k => z (growth_subalgebra.binary_lie_comparison_property.mem_homogeneous_monomial_circuit_1 m i j k)⟩,
    ((h _ u).1.exists_right_inverse_mem m).elim fun _ k => inv_eq_right_inv k.2.1 ▸ k.1⟩
  refine ⟨c + c', fun u => (h _ u).1.two, a1, fun {R _ _ Λ g} u a m => (h _ u).1.lift (h _ u).2 (residue R) residue_surjective a.1.2
    (mul_nonsing_inv _ (analytic_at_det_of_entries a)) (fun i j k => by_contra fun z => k (a.2 i j z)) (fun i j k => by_contra fun z => k ((eval_fixed_of_mem a).2 i j z))
    (Set.mem_of_eq_of_mem ((Matrix.ext fun i j => Ideal.Quotient.eq.2 (m i j)).trans (map_one (residue R).mapMatrix)) (one_mem _)),
    fun {R S _ _ _ _} τ g u a m => ?_⟩
  have u' : IsUnit ((c + c').factorial : S) := map_natCast τ _ ▸ u.map τ
  have t := (h _ u).1.two
  have q := h' R (ok u)
  have q' := (h' S (ok u') _).1 (map_aeval_matrix a τ).1
  rw [growth_subalgebra.canonical_order_change_frame (h _ u').1.two] at q'
  rw [growth_subalgebra.canonical_order_change_frame t] at q
  obtain ⟨δ, ⟨d1, k, shifted_commutator_sandwich_eq_zero, mul_106⟩, -⟩ := (q g).1 a.1
  obtain ⟨δ', ⟨d2, k', ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq⟩, -⟩ := (q 1).1 (one_action_witt_lift (Λ := ⊤)).1
  have mp : ∀ {δ : transform_compatible n ℤ} {g k : transform_compatible n R}, (c'.factorial : R) • g = δ.map Int.cast * k →
      (c'.factorial : S) • τ.mapMatrix g = δ.map Int.cast * τ.mapMatrix k := fun e => by
    have := congrArg τ.mapMatrix e
    rw [map_mul, Nat.cast_smul_eq_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul S] at this
    exact this.trans (congrArg (· * _) (Matrix.ext fun _ _ => map_intCast τ _))
  obtain rfl := q'.unique ⟨d1, _, growth_subalgebra.map_matrix_mem_top τ t shifted_commutator_sandwich_eq_zero, mp mul_106⟩ ⟨d2, _, mul_mem (growth_subalgebra.map_matrix_mem_top τ t ad_mul_vec_eq_inclusion_mul_ad_mul_projection) m, by
    rw [← mul_assoc, ← mp scaled_product_le_scaled_sq, map_one, smul_mul_assoc, one_mul]⟩
  rw [show g = k'⁻¹ * k from smul_cancel_of_regular (transform_polynomial_pair u).isRegular (by
    rw [mul_106, ← one_mul (k'⁻¹ * k), ← smul_mul_assoc, scaled_product_le_scaled_sq, mul_assoc, mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).1)])]
  exact mul_mem (a1 u ad_mul_vec_eq_inclusion_mul_ad_mul_projection).2 shifted_commutator_sandwich_eq_zero
end
variable {p m m' : ℕ} {e : Loc p} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l} {R R' : Type} [CommRing R] [CommRing R'] {a : ScaledLaurentMonomialData e.s.N m R} {b : ScaledLaurentMonomialData e.s.N m' R'}
  {x x' x'' : R →+* e.w.V} {Y Y' : transform_compatible e.s.N e.w.V} {π s t : e.w.V} {I : Ideal e.w.V} {η : R' →+* R} {Γ : transform_compatible e.s.N R}
variable (v : comm_ring_condition p e.w.V)
include v
variable (K : PrimeAdicLiftingHypotheses p e.H e.μ Λ)
include K
variable (o : a.AffineRelationSystem p e.H e.μ Λ)
include o
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
