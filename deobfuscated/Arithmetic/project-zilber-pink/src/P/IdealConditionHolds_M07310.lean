import P.ExistsCongruentLiftOfSmallCoordinates_M63005
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.IdealCondition_M32157
import P.IrreducibilityBoundsOfStandardGrowth_M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.SelfAdjointLieProjection
open Matrix Filter finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration
open multivariate_polynomial_analytic_hypothesis (WeightedLieBasis)
variable {n l m m' m'' p : ℕ} {H : WeightedLieBasis n l} {μ : Fin l → ℤ} {Λ Λ' : growth_subalgebra.IntegralLieBracketBasis l} {R R' R'' A A' : Type} [CommRing R] [CommRing R']
  [CommRing R''] [CommRing A] [CommRing A'] {a : ScaledLaurentMonomialData n m R} {b : ScaledLaurentMonomialData n m' R'} {I : Ideal A} {π : A} {x x' x'' : R →+* A}
  {Y Y' : transform_compatible n A} {u : Fin m → A}
namespace SplitAdicFrameConditions
variable (o : SplitAdicFrameConditions p H Λ a)
include o
variable (hp : p.Prime) (h : BoundedMatrixComparison p I π)
include hp h
variable (dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (.span {π}) x x')
include dyadic_quadratic_valuation_bound
variable (t : SelfAdjointLieProjection H a I x x' Y)
include t
end SplitAdicFrameConditions
theorem matrix_ideal_property : matrix_ideal_condition_2 := fun _ _ H s => (irreducibility_bounds_of_standard_growth s).projective_point_condition_mono fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x x' h dyadic_quadratic_valuation_bound => by
  have o := local_condition_of_mem_1 ok
  refine ⟨o.exists_unique_self_adjoint_projection hp h dyadic_quadratic_valuation_bound, fun Y t => ?_⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h dyadic_quadratic_valuation_bound t
  have := h.2.2.1
  exact ⟨evr_100, fun i j => Ideal.mem_span_singleton.2 (blm_100 i j), fun e => ((g.2 p μ hp l w).2 A I this h.2.2.2.1).exists_weighted_intertwiner h.1
    (IsAdicComplete.le_jacobson_bot I h.2.2.2.1) evr_100 (low (e ▸ blm_100)), fun _ _ => o.lie_projection_comp hp h dyadic_quadratic_valuation_bound t⟩⟩
theorem ideal_ring_property : matrix_ideal_condition_1 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ hp _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ _ h_loc_15063 fl _ _ _ _ _ _ h dyadic_quadratic_valuation_bound t =>
  (local_condition_of_mem_1 ok).projection_intertwines_base_change hp h dyadic_quadratic_valuation_bound t (local_condition_of_mem_1 h_loc_15063) fl⟩
theorem ideal_condition_holds : ideal_condition := fun _ _ H s => (irreducibility_bounds_of_standard_growth s).projective_point_condition_mono fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ φ x pa affine_lie_morphism_of_torsion_fixed => by
  have o := local_condition_of_mem_1 ok
  have h := bounded_matrix_comparison_of_odd_prime hp (by have := (g.2 p μ hp l w).1; omega) pa
  have dyadic_quadratic_valuation_bound := fun x : R →+* A => frobenius_lifts_congruent (x := x) affine_lie_morphism_of_torsion_fixed ok.pad.2
  have := pa.2
  obtain ⟨Y, t, un⟩ := o.exists_unique_self_adjoint_projection hp h (dyadic_quadratic_valuation_bound x)
  refine ⟨⟨_, ⟨Y, t, rfl⟩, fun _ ⟨Y', t', e⟩ => un Y' t' ▸ e⟩, ?_⟩
  rintro _ ⟨Y, t, rfl⟩
  obtain ⟨evr_100, blm_100⟩ := o.projection_congruent_one hp h (dyadic_quadratic_valuation_bound x) t
  obtain ⟨Y', c1, c2⟩ := ((g.2 p μ hp l w).2 A _ this h.2.2.2.1).exists_weighted_intertwiner h.1 (IsAdicComplete.le_jacobson_bot _ h.2.2.2.1) evr_100 (low blm_100)
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := ok.wn
  refine ⟨⟨_, siegel_arithmetic_action_mul c1 (map_aeval_matrix shifted_commutator_sandwich_eq_zero x), by rw [mul_106, Matrix.map_mul, map_canonical_polynomial, ← mul_assoc, c2, mul_assoc]⟩, fun d => differential_transition_mul
    (o.derivation_compatibility_of_basis h.2.2.2.1 (differential_transform_identity ok) d) (o.differential_compatible_of_preserves_powers hp h (dyadic_quadratic_valuation_bound x) t (d.map_natCast p) (derivation_mem_prime_span_pow d)), ?_⟩
  rintro x' _ Z ⟨Y₁, t₁, rfl⟩ z
  have dot_product_singleton_words : dist_le_of_observable_family_close _ (x.comp a.φ) (x'.comp a.φ) := fun f => z.1 (a.φ f)
  obtain ⟨Y₂, t₂, -⟩ := o.exists_unique_self_adjoint_projection hp h dot_product_singleton_words
  have z' := self_adjoint_lie_projection_map_1 φ (witt_lift_of_coordinate_congruence φ) z
  have t₃ := o.lie_projection_comp hp h dot_product_singleton_words t₂ (dyadic_quadratic_valuation_bound x') t₁
  rw [com_120, mul_assoc, ← o.projection_intertwines_base_change hp h z.1 z o (differential_transform_identity ok) t₂, ← mul_assoc, ← mul_assoc,
    (o.exists_unique_self_adjoint_projection hp h t₃.1).unique t₃ (o.lie_projection_comp hp h (dyadic_quadratic_valuation_bound x) t z'.1 z')]⟩
theorem ideal_matrix_condition_holds : ideal_matrix_condition_1 := fun _ _ H s => (irreducibility_bounds_of_standard_growth s).projective_point_condition_mono fun c g => ⟨g.1, fun Λ p μ hp l w m R _ a ok A _ I π x h =>
  have := h.2.2.1
  have G := (g.2 p μ hp l w).2 A I this h.2.2.2.1
  ⟨ok.translated_coordinate_estimate.elim fun e he => (local_condition_of_mem_1 ok).split_frame_matrix_comparison hp h G e he x, fun _ => G.exists_unique_bifiltration_parameter h.2.1 (IsAdicComplete.le_jacobson_bot I h.2.2.2.2.1)⟩⟩
end finite_scale_index.SelfAdjointLieProjection
