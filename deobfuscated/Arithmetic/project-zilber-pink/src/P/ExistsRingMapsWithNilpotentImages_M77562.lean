import P.EtaleSolution_M53493

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.PrimeIdealDerivations
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation IsLocalRing
open Ideal (mem_span_singleton)
open Lie (ProductFieldAutomorphism)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {k : ℕ} {J J' : PrimeToLevelData e k} {z : J.U.S →+* e.W}
  {z' : J'.U.S →+* e.W} {α β : transform_compatible D.n ℚ} {E E₀ : OrthogonalTripotentDecomposition e} {g g' s ε : valuation_polynomial_data_1 e} {𝔥 : IrreducibleChartCriterion}
def LieFactorIsomorphism (J : PrimeToLevelData e k) (z : J.U.S →+* e.W) (ε : valuation_polynomial_data_1 e) : Prop := ProductFieldAutomorphism e.H.L ε ∧ RingBifiltration e.H e.μ ε ∧ ∃ G,
  ControlledFiberMap p e.H (e.exi_103 J.a J.φ) e.valuation_ring_endomorphism (z.comp J.I.x) G ∧ com_120 e.valuation_ring_endomorphism G (bounded_bilinear_relation_complexity p e.H e.μ e.W) ε ∧ com_120 e.valuation_ring_endomorphism G (J.I.c.G.map z) (J.I.e.map z)
theorem intertwining_or_congruence_of_theta {T} (h : integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 T α) : int_102 D p α := let ⟨j, h⟩ := h.1
  ⟨_, (((Fact.out : p.Prime).coprime_iff_not_dvd.2 fun d => e.fix.1 ((d.mul_left 3).trans e.matrix_specialization_of_nonzero_coord.2.2.1)).symm).pow_left j, h⟩

namespace PrimeAdicLiftingHypotheses
variable (κ : PrimeAdicLiftingHypotheses e 𝔥)
include κ
theorem exists_intertwining_endomorphism (J : PrimeToLevelData e k) : ∃ (V : weighted_degree e) (I : complex_power_series_subring J.a V J.φ k), ∃ π, UniversalFiniteLift I π J.I.x ∧ ScaleDominates J.a V I.x := by
  obtain ⟨_, n⟩ := κ.nb
  obtain ⟨G, b, c⟩ := J.I.fr.2.2.2
  obtain ⟨V, I, π, t⟩ := ((n _ J.scaled_observable_family _ J.ha).2.2 _ _ J.nb).2.2 J.φ k J.affine_lie_morphism_of_torsion_fixed (is_unit_multiplicity_bound_map κ.coordinate_weight.1 J.U.pad κ.ana_101 (κ.projective_chart_valuation_estimate J) b
    (is_unit_of_bifiltration_1 (functional_vanishes_on_subspace e.toHomogeneousMonomialCircuit) J.U.pad.1 ((κ.ex J.U.pad J.I.ok.1.pad.2 (κ.projective_chart_valuation_estimate J) _).2 G b)
      (bifiltration_of_compatible J.I.fr.1.1.1 J.I.fr.2.1 (bifiltration_of_weight_splitting J.I.ok.2.2) c)))
  exact ⟨V, I, π, t, fun i => (I.matrix_lattice_of_coprime_level i).1, fun v j => by
    rw [t.hm.2.1]; exact J.nb.2 (v.comp π) ((t.hm.1.sec_103 v).trans j)⟩
variable (r : ArithmeticProjectorData e E₀)
include r
theorem definable_coordinate_bounds (b : int_102 D p β) (on : J.power_series_evaluation_condition z (trdeg_of_independent_coordinate_polynomials β D.y₀) E) : ∃ ε, bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses β = E₀ ∧ LieFactorIsomorphism J z ε := by
  obtain ⟨x, ε, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions⟩ := r.2 _ J.scaled_observable_family _ J.ha β _ E b on
  obtain rfl : z.comp J.I.x = x := RingHom.ext fun f => loc_embedding_injective e.toLoc (DFunLike.congr_fun e1 f)
  obtain ⟨G, f⟩ := (κ.ex κ.coordinate_weight.2.1 κ.affine_lie_morphism_of_torsion_fixed (κ.projective_chart_valuation_estimate J) (z.comp J.I.x)).1
  have c := integral_polynomial_hypothesis_of_aux_conditions G ⟨_, J.affine_lie_morphism_of_torsion_fixed, f⟩
  exact ⟨ε, finite_prime_condition_of_max_valuation_diff, e2, spe_100, G, f, c, κ.adjoint_commutator_estimate κ.coordinate_weight.2.1 κ.affine_lie_morphism_of_torsion_fixed f e2.1 spe_100 weight_matrix_splits_filtration c⟩
theorem exists_rescaled_parameter_bounds (b : int_102 D p β) (on : J.power_series_evaluation_condition z (trdeg_of_independent_coordinate_polynomials β D.y₀) E) (u : bounded_weighted_family_estimate e ε * E * intermediate_field_of_polynomial_hypotheses β = E₀) : LieFactorIsomorphism J z ε := by
  obtain ⟨ε', v, t⟩ := κ.definable_coordinate_bounds r b on
  obtain ⟨d, -, b⟩ := b
  have := congrArg (fun x : OrthogonalTripotentDecomposition e => x * intermediate_field_of_polynomial_hypotheses β⁻¹) (v.trans u.symm)
  simp only [Matrix.mul_assoc, pullback_factor_mul_inv b, Matrix.mul_one] at this
  exact eq_of_weighted_matrix_eq (mul_right_cancel_of_evaluation on this) ▸ t
theorem trdeg_quotient_ker_of_independent_vars (o : z ∈ compatible_ring_homs J.I E₀ g) (o' : z' ∈ compatible_ring_homs J'.I E₀ g') : LocalMatrixAlgebraData J.U (compatible_ring_homs J.I E₀ (g * s)) z → LocalMatrixAlgebraData J'.U (compatible_ring_homs J'.I E₀ (g' * s)) z' := by
  obtain ⟨s1, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨s2, β', E', ε', b', finset_condition_4, u', c'⟩ := o'
  have i := dyadic_weighted_fiber_estimate (κ.exists_rescaled_parameter_bounds r b on u).1.1
  have i' := dyadic_weighted_fiber_estimate (κ.exists_rescaled_parameter_bounds r b' finset_condition_4 u').1.1
  obtain ⟨d, -, hb⟩ := id b
  refine κ.trans (c := ε'⁻¹ * ε) (h := g' * ε * (J.I.e.map z)⁻¹) (E' := E') s1 s2 (projection_mul_vec_2 b' (intertwining_inv b)) on (by
    rwa [← action_iff_mul_action, mul_assoc, inv_mul_of_weighted_pullback hb, mul_one]) ?_ (valuation_endomorphism_trans (valuation_condition_mul_right _ c') (valuation_endomorphism_of_eq ?_))
    (valuation_endomorphism_trans (valuation_endomorphism_of_eq ?_) (valuation_endomorphism_trans (valuation_condition_mul_left (g' * ε * (J.I.e.map z)⁻¹) (valuation_condition_mul_right (ε⁻¹ * s) (valuation_endomorphism_condition_symm c))) (valuation_endomorphism_of_eq ?_)))
  · rw [← Matrix.one_mul E', ← weighted_estimate_one, ← nonsing_inv_mul _ i', action_mul_apply, action_mul_apply, matrix_lift_mul_2, Matrix.mul_assoc _ _ E', Matrix.mul_assoc,
      ← Matrix.mul_assoc (_ * E'), u', ← u]
    simp only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one]
  · rw [mul_assoc g', mul_nonsing_inv_cancel_left _ _ i', nonsing_inv_mul_cancel_right _ _ (J.bounded_doubled_coordinates z)]
  · rw [mul_assoc g, mul_nonsing_inv_cancel_left _ _ i]
  rw [← mul_assoc, nonsing_inv_mul_cancel_right _ _ (J.bounded_doubled_coordinates z), mul_assoc, mul_nonsing_inv_cancel_left _ _ i]
theorem mem_of_iterate_smul_relation (J : PrimeToLevelData e k) : J.U.polynomial_ideal_point_set_condition {z | ∃ α E, integral_matrix_polynomial_bound.ThetaRelationEmbedding D e.r 3 ⊤ α ∧ J.power_series_evaluation_condition z (trdeg_of_independent_coordinate_polynomials α D.y₀) E} := fun f v =>
  (𝔥.eval_sum_smul_basis p _ _ J.U κ.coordinate_weight).2.2.2.1 f fun z s _ => by_contra fun a => by
    obtain ⟨_, n⟩ := κ.nb
    obtain ⟨-, -, P, -, -, -, sj, -⟩ := 𝔥.exists_bounded_degree_coefficients.2 p e.toLoc
    obtain ⟨y, E, on⟩ := J.nb.2 (e.ι.comp z) (congrArg e.ι.comp s)
    obtain ⟨α, E', w, al, j, finset_condition_4, u⟩ := ((n _ J.scaled_observable_family _ J.ha).2.2 _ _ J.nb).2.1 ⊤ (.inl rfl) z s y ⟨mem_domain_of_admissible (integral_condition_of_series_eval on), L.mem_derivation_residue_set_top⟩ E f on
      (is_unit_of_not_dvd κ.coordinate_weight.2.1 κ.coordinate_weight.2.2.1 a)
    obtain ⟨x, -, h, -⟩ := r.2 _ J.scaled_observable_family _ J.ha α _ E' (intertwining_or_congruence_of_theta al) finset_condition_4
    obtain ⟨z₁, s₁, rfl⟩ := exists_section_factorization 𝔥.el 𝔥.eps P κ.coordinate_weight 𝔥.eval_sum_smul_basis (fun x => (sj x).imp fun a h u => by
      obtain ⟨t, q⟩ := IsUnit.exists_right_inv u
      refine (mul_lt_one_of_nonneg_of_lt_one_left (e.v.ν.nonneg _) h ((e.valuation_le_pow_of_mem_pow _).1 t.2)).ne ?_
      rw [← map_mul, ← map_one e.v.ν]
      exact congrArg (fun t : e.w.V => e.v.ν t.1) q) j fun i => (congrArg w (J.nb.1 i)).symm.trans (DFunLike.congr_fun h _)
    exact pm P (mem_span_singleton.2 (prime_dvd_map e.ι (v z₁ s₁ ⟨α, E', al, finset_condition_4⟩))) u
theorem self (o : z ∈ compatible_ring_homs J.I E₀ g) : LocalMatrixAlgebraData J.U (compatible_ring_homs J.I E₀ g) z := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero _ κ.coordinate_weight.1.ne_zero⟩
  obtain ⟨x, L⟩ := fin κ.coordinate_weight 𝔥.eval_sum_smul_basis (𝒪 := fun x : transform_compatible _ (ZMod (p ^ k)) => compatible_ring_homs J.I E₀ (finite_type_countable_fibre_relations _ x)) ((κ.mem_of_iterate_smul_relation r J).mono fun z s ⟨α, E, al, on⟩ =>
    let ⟨ε, u, a, f, _, b, c, _⟩ := κ.definable_coordinate_bounds r (intertwining_or_congruence_of_theta al) on
    (κ.weierstrass_invariants_and_torsion_mem κ.coordinate_weight.2.1 κ.affine_lie_morphism_of_torsion_fixed b a.1 f weight_matrix_splits_filtration c κ.coordinate_weight.2.2.1.isPrime).imp fun _ h => ⟨s, α, E, ε, intertwining_or_congruence_of_theta al, on, u, h⟩) z
  obtain ⟨y, -, o', L'⟩ := (L.is_algebraic_of_mem_adjoin_1 κ.coordinate_weight).bounded_multiplier_of_cell_bounds L
  simpa only [mul_one] using κ.trdeg_quotient_ker_of_independent_vars r (s := 1) o' o (by rwa [mul_one])
theorem algebraic_dependence_over_tower (c : SubspaceDivisorData J.U (compatible_ring_homs J.I E₀ g) z) : LocalMatrixAlgebraData J.U (compatible_ring_homs J.I E₀ g) z := c.algebraic_dependence_over_tower κ.coordinate_weight 𝔥.eval_sum_smul_basis fun _ _ => κ.self r
theorem exists_ring_maps_with_nilpotent_images (m : g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism) (o : z ∈ compatible_ring_homs J.I E₀ g') : ∃ (J₁ : PrimeToLevelData e k) (y : _), y ∈ compatible_ring_homs J₁.I E₀ (g * g') := by
  obtain ⟨s, β, E, ε, b, on, u, c⟩ := o
  obtain ⟨-, -, G, f, -, d⟩ := κ.exists_rescaled_parameter_bounds r b on u
  obtain ⟨V, I, π, t, n⟩ := κ.exists_intertwining_endomorphism J
  have a := valuation_transform_top κ.g_of_lefschetz_and_symmetric_operators m
  obtain ⟨y, ⟨rfl, h⟩, -⟩ := t.un _ _ z G _ _ κ.coordinate_weight.2.1 κ.affine_lie_morphism_of_torsion_fixed f (generated_function_algebra_mul (integral_transform κ.g_of_lefschetz_and_symmetric_operators m) (map_mem_chart J.I.fr.1 z)) (exists_leibniz_correction (bifiltration_of_transform a) (induced_homology_map J.I.fr.2.1 z))
    (weight_splitting_conjugate a (weight_splitting_map z J.I.ok.2.2)) (comparison_trans d (by rw [com_120, m.2, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries a)]))
  exact ⟨⟨_, J.scaled_observable_family, _, J.ha, V, _, I, J.affine_lie_morphism_of_torsion_fixed, n⟩, y, (t.hm.1.sec_103 y).symm.trans s, β, E, ε, b, by rw [t.hm.2.1]; exact on, u,
    valuation_endomorphism_trans h (valuation_endomorphism_trans (valuation_condition_mul_left g c) (valuation_endomorphism_of_eq (mul_assoc _ _ _).symm))⟩
theorem addition_formula_derivatives (m : g ∈ satisfies_polynomial_system e.H e.μ e.valuation_ring_endomorphism) (m' : g' ∈ finite_place_sum e k E₀) (o : z ∈ compatible_ring_homs J.I E₀ (g * g')) : SubspaceDivisorData J.U (compatible_ring_homs J.I E₀ g) z := by
  obtain ⟨J₁, y, q⟩ := κ.exists_ring_maps_with_nilpotent_images r (inv_mem_polynomial_system κ.g_of_lefschetz_and_symmetric_operators m) o
  have i := analytic_at_det_of_entries (valuation_transform_top κ.g_of_lefschetz_and_symmetric_operators m'.1)
  rw [nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (valuation_transform_top κ.g_of_lefschetz_and_symmetric_operators m))] at q
  have := κ.trdeg_quotient_ker_of_independent_vars r (s := g'⁻¹) q o (by rw [mul_nonsing_inv _ i]; exact κ.algebraic_dependence_over_tower r ((transformed_is_unit_iff.1 m').2 J₁ y q))
  rw [mul_nonsing_inv_cancel_right _ _ i] at this
  exact this.is_algebraic_of_mem_adjoin_1 κ.coordinate_weight
end PrimeAdicLiftingHypotheses

theorem valuation_criterion_of_auxiliary_bounds (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (eval_sum_smul_basis : analytic_polynomial_family_condition_2) (sum_range_double_even_odd : translation_integral_polynomial_condition) (el : polynomial_integrality_principle) (eps : mv_polynomial_integrality_condition_1) (ring_criterion_of_congruent_lifts : prime_integrality_condition_1) (exists_filtered_evaluation : integral_polynomial_condition_7) (nb : mul_pair_matrix_eq_mul_single) (span : number_field_valuation_criterion) (prime_bound_of_tuple_closure : valuation_transform_hypothesis) : valuation_polynomial_growth :=
  predicate_modus_ponens prime_bound_of_tuple_closure <| predicate_modus_ponens (exists_adic_lifting_threshold ⟨exists_bounded_degree_coefficients, eval_sum_smul_basis, sum_range_double_even_odd, el, eps, ring_criterion_of_congruent_lifts, exists_filtered_evaluation, nb, span⟩) <| determinant_equations_of_extension fun D _ p _ e _ _ _ κ _ prime_bound_of_tuple_closure k E₀ r => by
  refine ⟨fun g m g' m' => transformed_is_unit_iff.2 ⟨matrix_lift_mul m.1 m'.1, fun J z o f v => κ.addition_formula_derivatives r m.1 m' o f fun y _ u => (transformed_is_unit_iff.1 m).2 J y u f v⟩,
    fun g m h => transformed_is_unit_iff.2 ⟨m, fun J z ⟨s, β, E, ε, b, on, u, c⟩ f v => v z s ⟨s, ?_⟩⟩, fun M scaled_observable_family a ha U φ I affine_lie_morphism_of_torsion_fixed n z o θ y E c g m b t on u h => ?_⟩
  · obtain h | h := h
    · exact ⟨β, E, ε, b, on, u, valuation_endomorphism_trans c (valuation_condition_mul_right ε h)⟩
    obtain ⟨F, t, ht, f, rfl⟩ := r.1
    obtain ⟨θ, t', ht', b', q, w, h⟩ := (prime_bound_of_tuple_closure F f).1 k g ⟨h, m.2⟩
    obtain ⟨d, -, hb⟩ := id b'
    refine ⟨β * θ⁻¹, E, t' * ε, projection_mul_vec_2 b (intertwining_inv b'), by rwa [← q, ← action_iff_mul_action, mul_assoc, inv_mul_of_weighted_pullback hb, mul_one], ?_,
      valuation_endomorphism_trans c (valuation_endomorphism_trans (valuation_condition_mul_right ε (valuation_endomorphism_condition_symm h)) (valuation_endomorphism_of_eq (one_mul _).symm))⟩
    obtain ⟨t, rfl⟩ := exists_diagonal_with_prescribed_norms ht
    obtain ⟨t', rfl⟩ := exists_diagonal_with_prescribed_norms ht'.1
    have cm : bounded_weighted_family_estimate e (diagonal t') * diagonal t = diagonal t * bounded_weighted_family_estimate e (diagonal t') := by
      rw [show bounded_weighted_family_estimate e (diagonal t') = _ from diagonal_map (map_zero (e.w.V.subtype.comp e.ι))]
      exact commute_diagonal _ _
    rw [action_mul_apply, matrix_lift_mul_2, ← Matrix.mul_assoc, Matrix.mul_assoc _ _ E, Matrix.mul_assoc _ _ (intermediate_field_of_polynomial_hypotheses β), u, ← Matrix.mul_assoc, cm,
      Matrix.mul_assoc _ _ (bounded_weighted_family_estimate e F), ← action_mul_apply, ← w]
    simp only [Matrix.mul_assoc, pullback_factor_mul_inv hb, Matrix.mul_one]
  let J : PrimeToLevelData e k := ⟨M, scaled_observable_family, a, ha, U, φ, I, affine_lie_morphism_of_torsion_fixed, n⟩
  obtain ⟨s, o⟩ := (exists_filtered_section_with_divisor (J := J)).1 o
  have i := analytic_at_det_of_entries (valuation_transform_top κ.g_of_lefschetz_and_symmetric_operators m)
  obtain ⟨x, -, q, L⟩ := o.bounded_multiplier_of_cell_bounds (κ.trans (J := J) (J' := J) (h := g⁻¹) (g' := 1 * g⁻¹) s s b on (t.symm ▸ on) u
    (valuation_endomorphism_trans (valuation_endomorphism_of_eq (by rw [mul_assoc g, nonsing_inv_mul_cancel_left _ _ i])) (valuation_condition_mul_left g⁻¹ h)) (valuation_endomorphism_of_eq (by rw [mul_one, one_mul])) (κ.algebraic_dependence_over_tower r o))
  exact transformed_is_unit_iff.2 ⟨m, fun J' z' o' => mul_nonsing_inv _ i ▸ (κ.trdeg_quotient_ker_of_independent_vars r q o' L).is_algebraic_of_mem_adjoin_1 κ.coordinate_weight⟩

end finite_scale_index.period_coordinate_list.PrimeIdealDerivations
