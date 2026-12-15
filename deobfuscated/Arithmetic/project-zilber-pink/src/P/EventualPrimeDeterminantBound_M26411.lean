import P.ValuationBoundOfDerivationStability_M09883
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.IdealRepresentationCondition_M79009
import P.EventualPrimeDeterminantBound_M01517
import P.IdealConditionHolds_M07310
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.N
open Matrix RankedValueSpace RankedValueSpace.BoundedLieFiltration IsLocalRing
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L : ℕ} {a : OrthogonalParitySystem e L} {A : Type} [CommRing A] {U : weighted_degree e}
theorem eventual_prime_determinant_bound (w : automorphic_norm_condition_1) : X.local_coefficient_condition (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 4)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) X.PrimeAdicLiftingHypotheses := X.eventual_prime_determinant_bound finite_scale_index.SelfAdjointLieProjection.matrix_ideal_property finite_scale_index.SelfAdjointLieProjection.ideal_ring_property finite_scale_index.SelfAdjointLieProjection.ideal_matrix_condition_holds finite_scale_index.SelfAdjointLieProjection.ideal_condition_holds w
variable (ha : a ∈ e.𝒜 L)
include ha
omit ha
theorem prime_ring_of_ideal_matrix (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (el : polynomial_integrality_principle) (eval_eq_zero_of_aeval_eq_zero_of_indep : bounded_presentation_embedding) (eps : mv_polynomial_integrality_condition_1) (e1 : analytic_polynomial_family_condition_2) (e2 : ratio_multiplier_analytic_polynomial_condition) (spe_100 : mv_polynomial_integrality) (inc : matrix_criterion_of_field_specialization) (exists_filtered_evaluation : ideal_representation_condition) (integrality_of_matrix : matrix_ideal_condition_8) : valuation_polynomial_hypothesis_2 := finite_scale_index.RankedValueSpace.uniform_prime_matrix_condition_1.up (
  ((eventual_prime_determinant_bound exists_bounded_degree_coefficients).eve_100 ((X.weighted_basis_bound_transfer_1 inc).eve_100 ((X.weighted_basis_bound_transfer_1 exists_filtered_evaluation).eve_100 (X.weighted_basis_bound_transfer_1 integrality_of_matrix)))).mono fun {D _ p _} e ⟨κ, ⟨_, inc⟩, ⟨_, exists_filtered_evaluation⟩, _, integrality_of_matrix⟩ M scaled_observable_family a ha => by
  classical
  have w := exists_nonarchimedean_approximation exists_bounded_degree_coefficients e.toLoc
  obtain ⟨-, -, coordinate_condition_comp, -, exists_uniform_bound_of_bounded_displacement, -, exists_injective_matrix_extension, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨B, y, matrix_condition_of_principal_part, b⟩ := polynomial_sum_range_bound (W := e.W) eval_eq_zero_of_aeval_eq_zero_of_indep w.1 ⟨a.aeval_mem_span_of_quotient_span, a.tendsto_of_completion_fixed⟩ a.exists_unique_adic_variable_lift
  obtain ⟨n, ε, z, h⟩ := algebraic_relation_of_cofinite_specializations w e1 e2 spe_100 B
  have shifted_commutator_sandwich_eq_zero : ∀ (A : Type) [CommRing A] (j : e.W →+* A) (ξ : a.R →+* A), IsAdicComplete (differential_lie_comparison_reindex p A) A → PeriodGrowthBounds A → ∀ c ∈ parity_subring a, ξ c ∈ j.range :=
    fun A _ j ξ c q f k => by
      obtain ⟨v, ⟨rfl, rfl⟩, -⟩ := b A j ξ c
      exact (exists_independent_subfamily_span_eq h.1 q v).elim fun i t => ⟨_, (h.at t (annihilate_creation_prod_of_vanish ha y k)).symm⟩
  refine ⟨fun c k => ⟨fun x => shifted_commutator_sandwich_eq_zero _ _ x coordinate_condition_comp.2 period_growth_of_domain_1 c k, fun A _ j x P q => shifted_commutator_sandwich_eq_zero A j x P.2 (period_growth_of_prime P.2.toIsHausdorff q) c k⟩, ?_,
    fun U x nb => ⟨fun A _ v c q => ?_, fun T hT z s o ho E f on u => ?_, fun φ k l hu => ?_⟩⟩
  · let G := Finset.univ.filter fun i => ∃ s E, a.power_series_evaluation_condition ((e.ι.comp (z i)).comp y) s E
    obtain ⟨U, π, h1, h2, -, -, h5⟩ := (e1 p _ _ B w).2.2.2.2.1 (∑ i ∈ G, ε i)
    refine ⟨U, π.comp y, ⟨fun i => (congrArg π (matrix_condition_of_principal_part i)).trans (h1.2 i), fun v j => ?_⟩, fun A _ j ξ c ⟨h_loc_13854, s, E, o, k⟩ => ?_⟩
    · obtain ⟨i, m, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero (map_sum (v.comp π) ε G ▸ (h2.map v).ne_zero :)
      obtain ⟨s, E, o⟩ := (Finset.mem_filter.1 m).2
      exact galois_power_series_condition ha h y ((congrArg e.ι (h.2 i).2.1).trans (map_one _)) ((period_growth_of_domain_1.2 _ ((h.1.idem i).map _)).resolve_left t)
        (((h1.sec_103 v).trans j).trans (valuation_bound_of_derivation_stability (h.2 i).1).symm) o
    · obtain ⟨v, ⟨rfl, rfl⟩, unflatten_column⟩ := b A j ξ c
      obtain ⟨v₀, ⟨rfl, j₀⟩, -⟩ := b _ e.ι h_loc_13854 coordinate_condition_comp.2
      obtain ⟨i₀, t⟩ := exists_independent_subfamily_span_eq h.1 period_growth_of_domain_1 v₀
      have t : ∀ c ∈ parity_subring a, v₀ (y c) = e.ι (z i₀ (y c)) := fun c k => j₀ ▸ h.at t (annihilate_creation_prod_of_vanish ha y k)
      obtain ⟨r, q, u⟩ := h5 A v c (by
        rw [map_sum, Finset.sum_subset G.subset_univ fun i m g => ?_, ← map_sum, h.1.complete, map_one]
        · exact isUnit_one
        obtain ⟨c, m, g⟩ : ∃ c ∈ parity_subring a, ¬ (p : e.W) ∣ (z i).comp y c - (z i₀).comp y c := by
          by_contra! q
          exact g (Finset.mem_filter.2 ⟨m, a.ex _ _ s E o fun c k => (congrArg e.ι (b.germ_rigidity_of_local_constancy w
            ((Ideal.Quotient.isDomain_iff_prime _).1 (e.integral_matrix_bound_data.phi _ a ha).1) κ.has_lift exists_uniform_bound_of_bounded_displacement.1 h (parity_subring a) (fun _ => annihilate_creation_prod_of_vanish ha y)
            (fun c k i => a.aeval_mem_span_of_quotient_span.1 (by simpa using k i)) q c k)).trans (t c k).symm⟩)
        obtain ⟨r, q, q'⟩ := k c m
        obtain rfl := loc_embedding_injective _ (q.trans (t c m))
        refine ((is_unit_of_not_dvd w.2.1 w.2.2.1 g).map (v.comp B.j)).mul_left_eq_zero.1 ?_
        rw [map_sub, mul_sub, sub_eq_zero]
        exact ((map_mul v _ _).symm.trans (congrArg v ((h.2 i).2.2 _ (annihilate_creation_prod_of_vanish ha y m))).symm).trans
          ((map_mul v _ _).trans (congrArg _ q')))
      subst q
      exact ⟨r, ⟨rfl, (h1.sec_103 r).symm⟩, fun r' ⟨q, q'⟩ => u _ (unflatten_column _ ⟨q, (h1.sec_103 _).trans q'⟩)⟩
  · obtain ⟨n, ε, z, h⟩ := algebraic_relation_of_cofinite_specializations w e1 e2 spe_100 U
    obtain ⟨i, t⟩ := exists_independent_subfamily_span_eq h.1 (period_growth_of_prime c q) v
    obtain ⟨s, E, o⟩ := nb.2 _ (valuation_bound_of_derivation_stability (h.2 i).1)
    exact ⟨_, s, E, o, fun c k => ⟨_, rfl, h.at t (annihilate_creation_prod_of_vanish ha x k)⟩⟩
  · obtain ⟨π, ⟨rfl, j⟩, -⟩ := b U.S U.j x U.pad.2
    have h0 : SurjectiveParabolicLieEndomorphism B U π := ⟨j, fun i => (congrArg π (matrix_condition_of_principal_part i)).symm.trans (nb.1 i)⟩
    obtain ⟨V, ρ, h1, h2, -, -, h5⟩ := (e1 p _ _ U w).2.2.2.2.1 f
    obtain ⟨v, q, -⟩ := h5 _ (e.ι.comp z) coordinate_condition_comp.2 (u.map e.ι)
    obtain ⟨r, prime_condition_of_exponent_one, k⟩ := up coordinate_condition_comp.2 el eps w e1 spe_100 (fun c m => (X.exists_span_pow_le_span _ coordinate_condition_comp.1.ne_zero m).imp fun _ t =>
      t (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self c) _)) (fun c => (exists_injective_matrix_extension c).imp fun _ => (X.homogeneous_relation_matrix _ _).2) (h0.comp h1) v
    obtain ⟨n, c, g, t⟩ := b.gen r
    have t : ∀ ζ : B.S →+* e.w.V, ζ.comp B.j = e.ι → (p : e.w.V) ∣ ζ r - ∑ l, e.ι (c l) * ζ.comp y (g l) := fun ζ j => by
      simpa [← j] using prime_dvd_map ζ (mem_span_singleton.1 t)
    obtain ⟨α, ξ, E', al, finset_condition_4, u'⟩ := e.integral_matrix_bound_data.specialization_norm_condition M scaled_observable_family a ha T hT _ o ho E n (fun l => e.ι (c l)) g on
      (is_unit_of_congruent coordinate_condition_comp.2 ((congrArg IsUnit (DFunLike.congr_fun q (π r))).mp prime_condition_of_exponent_one) (dvd_sub_comm.1 (t ((e.ι.comp z).comp π) ((h0.sec_103 _).trans (valuation_bound_of_derivation_stability s)))))
    obtain ⟨ζ, ⟨rfl, j'⟩, -⟩ := b _ e.ι ξ coordinate_condition_comp.2
    obtain ⟨z', rfl⟩ := k ζ j' (is_unit_of_congruent coordinate_condition_comp.2 u' (t ζ j'))
    exact ⟨α, E', z'.comp ρ, al, (h0.sec_103 _).symm.trans j', finset_condition_4, h2.map z'⟩
  · have ok := MonotoneOrbitBounds.affine_relations_of_lift e ha l
    obtain ⟨I, rfl⟩ := (exists_filtered_evaluation _ _ _ ok _ rfl _ U w κ.has_lift).1 x nb.1 hu
    exact integrality_of_matrix _ _ _ ok _ rfl _ U w κ.has_lift I k (split_frame_polynomial_bound ha κ e1 inc l I))
end finite_scale_index.period_coordinate_list.N
