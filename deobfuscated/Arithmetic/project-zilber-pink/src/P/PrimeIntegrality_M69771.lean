import P.MatrixBoundsOfEntrywiseApprox_M93594
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralityOfValuation_M82113
import P.ExistsWitnessOfSmallValuationRadius_M91968
import P.UniformPrimeMatrixOfIntegral_M31920
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
open Matrix BoundedLieFiltration K A MvPowerSeries
open integral_matrix_polynomial_bound (AnalyticLocalSection)
section
variable {n l p : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ : Fin l → ℤ} {A : Type} [CommRing A] {φ : A →+* A} {G G' G'' k k' : transform_compatible n A}
end
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q : WittCoordinateLift e} {η : transform_compatible D.n (EventuallyRingHom p)} {Λ : growth_subalgebra.IntegralLieBracketBasis e.l}
  {c c' : AnalyticLocalSection e.w C e.s 3} {h h' b b' g : transform_compatible e.s.N e.K} {k k' : transform_compatible e.s.N ℂ} {G G' j : transform_compatible e.s.N e.W} {Y : transform_compatible e.s.N e.w.V}
variable (E : AdicFiberLiftingHypotheses e)
include E
omit E
variable (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : prime_integral_condition)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red
theorem prime_integrality : prime_integrality_condition := fun D C g s => (uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s).projective_point_condition_mono fun _ h => ⟨h.1, fun p _ e q l => by
  have E := h.2 p e q l
  have K := E.K ⊤
  refine ⟨fun P Q n => ?_, fun P h b m => ?_⟩
  · obtain ⟨c, x, x', k, Y, u, v, t⟩ := exists_compatible_etale_solution n
    refine ⟨rational_matrix_condition_of_etale_solutions (compatible_valuation_family_symm E.binary_cubic_covariant_holds n.1) ((E.commuting_span_inverse_identity (projective_chart_valuation_estimate u.1) t).2.symm ▸ v) u (t.symm E.v K (projective_chart_valuation_estimate u.1)), fun S w => w.elim (E.trans n) (rational_point_congr n),
      fun η i => ?_, fun g => rational_matrix_condition_of_etale_solutions (exists_proportional_evaluation_1 n.1 g).2 (by rw [mul_assoc]; exact etale_solution_mul u g) (etale_solution_mul v g) t, fun c x h c' x' h' a a' i f => ?_⟩
    · obtain ⟨c', z, k', w⟩ := (E.hk Q c _ _ v η i).1
      obtain ⟨z', Z, w', t'⟩ := E.aeval_preserves_congruence n w
      exact rational_matrix_condition_of_etale_solutions (E.exists_residue_hom P Q n.1 η (eventual_transform_mem_fiber i)) w' w t'
    obtain ⟨z, Z, w, t'⟩ := E.exists_uniform_rank_threshold n a'
    obtain ⟨j, derivation_coordinate_eq_sum, deriv_eq_sub_base_value, tensor_valuation_bound⟩ := (E.hk P c _ _ a 1 one_mem_eventual_transform_1).2 _ _ _ ((val_151 P).symm ▸ w)
    have r : h⁻¹ * h' * (commuting_span_involution_bound e Z * j) = 1 := by
      rw [mul_assoc, ← mul_assoc h', ← tensor_valuation_bound, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 i)]
    have := ring_bifiltration_of_mul_right deriv_eq_sub_base_value (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) (adjoin_range_comp_eq_top derivation_coordinate_eq_sum)).1).isRegular
      (inv_eq_right_inv r ▸ exists_nonzero_product_inv_mem f (isUnit_det_of_right_inverse r))
    obtain ⟨rfl, rfl⟩ := t'.eq_of_coefficient_map_eq E.v K (projective_chart_valuation_estimate w.1) fun i j o => Subtype.ext (this i j o)
    rw [map_one, mul_one] at w
    exact eq_of_common_etale_solution E.binary_cubic_covariant_holds w n.1 a'
  obtain ⟨c, G, x, m⟩ := E.monodromy_sup m
  have u := m.2.1
  have o := projective_chart_valuation_estimate u.1
  have d := fun {g} (m : g ∈ growth_subalgebra.G e.H ⊤ (⊤ : Subring e.K)) => analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype m).1
  refine ⟨rational_matrix_condition_of_etale_solutions ?_ (by rwa [map_one, mul_one]) u (.exists_root_reflection_matrix E.v K o _), (E.exists_group_factorization m).elim fun j w => ⟨_, E.exists_simultaneous_valuation_decomposition.2 ⟨j, w.1, rfl⟩, w.2⟩,
    fun η i => ?_, fun g i => coordinate_product_multilinear.mk (G := G) (x := x) ⟨mul_mem i m.1, by rw [map_mul]; exact etale_solution_mul u g, m.2.2.1, ?_⟩,
    fun Q h' b' m' => ?_, fun Z z n => ?_⟩
  · obtain ⟨y, a, F, w, k, o⟩ := exists_data_of_etale_solution u
    exact matrix_reduction_of_height_bounds (matrix_relation_of_eq w) (matrix_relation_of_eq w) k (local_pair_relation.exists_root_reflection_matrix (integral_condition_of_series_eval o))
  · obtain ⟨c', z, k', w⟩ := (E.hk P c _ _ u η i).1
    obtain ⟨z, j, F, -, derivation_coordinate_eq_sum, w⟩ := E.multilinear_product_transform m i w
    exact ⟨_, w.mk, _, E.exists_simultaneous_valuation_decomposition.2 ⟨j, derivation_coordinate_eq_sum, rfl⟩, rfl⟩
  · rw [map_mul, ← mul_assoc, show g.map e.σ = is_term_fintype_sum e g from rfl, nonsing_inv_mul_cancel_right _ _ (d ((E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.2 _)),
      mul_assoc g, mul_assoc g, m.2.2.2, mul_smul_comm]
  · obtain ⟨c', G', x', m'⟩ := E.monodromy_sup m'
    refine ⟨fun n => ?_, fun r => ?_⟩
    · obtain ⟨z, j, derivation_coordinate_eq_sum, F, Y, mixed_anticommutator_eq_scaled_delta, w, t, q⟩ := E.adjoint_commutator_estimate m m' n.1
      obtain rfl : h = h' * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y := matrix_base_change_injective ((E.etale_multiplicity_eq_mul n u w.2.1 t).trans (map_mul (arithmetic_analytic_parametrization_base_change e) _ (bounded_weighted_family_estimate e Y)).symm)
      have s := homogeneous_relations_change_basis w.2.2.2 q
      rw [mul_assoc b'] at s
      have i := E.algebraic_adjoin_of_dimension_gap (.id _) (mul_mem derivation_coordinate_eq_sum mixed_anticommutator_eq_scaled_delta)
      exact ⟨(E.analytic_growth_of_local_bounds m.1 s).2.mul_right_cancel ((mul_assoc _ _ _).symm.trans (m.2.2.2.trans s.symm)), _, E.exists_simultaneous_valuation_decomposition.2 ⟨_, i.2.1, rfl⟩, by
        rw [mul_assoc h', ← map_mul, mul_assoc, ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries i.1), map_one, mul_one]⟩
    obtain ⟨z, j, derivation_coordinate_eq_sum, F, Y, mixed_anticommutator_eq_scaled_delta, w, t, -⟩ := E.adjoint_commutator_estimate m m' r
    have i := mul_mem w.1 ((E.algebraic_adjoin_of_dimension_gap (.id _) mixed_anticommutator_eq_scaled_delta).2.2 e.W.subtype)
    have s : ∀ g, arithmetic_analytic_parametrization_base_change e g * arithmetic_analytic_parametrization_base_change e (h' * bounded_weighted_family_estimate e j) * commuting_span_involution_bound e (Y.map e.ι) = arithmetic_analytic_parametrization_base_change e (g * (h' * bounded_weighted_family_estimate e j * bounded_weighted_family_estimate e Y)) := fun g => by
      rw [map_mul _ g, map_mul _ _ (bounded_weighted_family_estimate e Y), mul_assoc]; rfl
    exact ⟨_, ⟨mul_mem m.1 (E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.1, rational_matrix_condition_of_etale_solutions (exists_proportional_evaluation_1 r _).1 (by
      rwa [s, nonsing_inv_mul_cancel_right _ _ (d i)]) (etale_solution_mul w.2.1 _) t⟩, fun g n => by
        rw [matrix_base_change_injective ((E.etale_multiplicity_eq_mul n.2 u (etale_solution_mul w.2.1 g) t).trans (s g)), mul_nonsing_inv_cancel_right _ _ (d i)]⟩
  obtain ⟨x', Y, -, -, -, -, -, t, f⟩ := T.exists_congruent_lift_of_small_coordinates E.v K o (e.ι.comp x) z n
  obtain ⟨Q, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹)
  refine ⟨Q, c, x', _, rational_matrix_condition_of_etale_solutions r ((E.commuting_span_inverse_identity o t).1.symm ▸ u) v t, v, ?_⟩
  rwa [show e.C h = arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e Y from (E.commuting_span_inverse_identity o t).1.symm, mul_assoc _ (commuting_span_involution_bound e Y), nonsing_inv_mul_cancel_left _ _
    ((isUnit_iff_isUnit_det _).1 (((E.algebraic_adjoin_of_dimension_gap e.W.subtype m.1).1.1.1.map (arithmetic_analytic_parametrization_base_change e)).mul ((eval_fixed_of_mem (t.algebraic_adjoin_of_dimension_gap E.v K o).1).1.1.map (commuting_span_involution_bound e))))]⟩
theorem integral_prime_of_ideal_bounds (matrix_ideal_condition_holds_1 : weighted_basis_frobenius_lift) (ideal_bound_of_congruent_lifts : ideal_matrix_condition_2) : frobenius_lift_with_prescribed_matrix := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := matrix_ideal_condition_holds_1 _ _ g.H g.hH.1
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := ideal_bound_of_congruent_lifts _ _ g.H g.hH.1
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses, by omega, ?_⟩
  rintro p _ e rfl l Λ P h b _ m ⟨k, com_109, rfl⟩ i ⟨j, eventually_eq_of_equal_invariants, q⟩
  have E := h1 p e rfl (by omega)
  obtain ⟨c, G, x, m1, u, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2⟩ := E.monodromy_sup m
  obtain ⟨k, shifted_commutator_sandwich_eq_zero, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 com_109
  obtain ⟨j, derivation_coordinate_eq_sum, rfl⟩ := E.exists_simultaneous_valuation_decomposition.1 eventually_eq_of_equal_invariants
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  have ack_lower_bounds := (E.algebraic_adjoin_of_dimension_gap (.id _) shifted_commutator_sandwich_eq_zero).1
  have eval_tensor_polynomial := (E.algebraic_adjoin_of_dimension_gap (.id _) derivation_coordinate_eq_sum).1
  obtain ⟨n, a, o, exists_uniform_valuation_bound_of_is_algebraic, is_term_eval_section, symmetric_shear_conjugation⟩ := h2 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ e.valuation_ring_endomorphism _ w.2.1 w.2.2.2.1 w.2.2.2.2.1 ⟨_, eval_fixed_of_mem eval_tensor_polynomial, rfl⟩
  have cm : com_120 e.valuation_ring_endomorphism (a.G.map constantCoeff) G k := Matrix.map_injective (f := e.W.subtype) Subtype.val_injective
    ((E.analytic_growth_of_local_bounds m1 number_field_polynomial_data_2).1.mul_left_cancel (show _ * bounded_weighted_family_estimate e _ = _ * bounded_weighted_family_estimate e _ by
      rw [symmetric_shear_conjugation, map_mul, ← mul_assoc, number_field_polynomial_data_2, map_mul, show bounded_weighted_family_estimate e (k.map e.valuation_ring_endomorphism) = is_term_fintype_sum e (bounded_weighted_family_estimate e k) from rfl, ← mul_assoc, mul_assoc b, ← map_mul,
        ← mul_nonsing_inv_cancel_left _ b (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap e.W.subtype i).1), mul_assoc (h * bounded_weighted_family_estimate e k),
        show (h * bounded_weighted_family_estimate e k)⁻¹ * b * is_term_fintype_sum e (h * bounded_weighted_family_estimate e k) = _ from q, map_mul, show bounded_weighted_family_estimate e (bounded_bilinear_relation_complexity p e.H e.μ e.W) = _ from map_canonical_polynomial _,
        mul_assoc (h * bounded_weighted_family_estimate e k), mul_assoc (bounded_weighted_family_estimate e j), ← mul_assoc (e.H.exists_uniform_valuation_bound_of_is_algebraic _ _), (bilinear_complexity_mul_eq_prime_smul (finsupp_weight_bound e.toHomogeneousMonomialCircuit) e.hϖ).1, smul_one_mul, mul_smul_comm,
        ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries eval_tensor_polynomial), map_one, mul_smul_one, smul_mul_assoc]))
  obtain ⟨⟨F, κ⟩, ⟨f1, f2, ⟨G₁, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, Y, y, bracket_eq_zero_of_fixed⟩, -⟩ := h3 ⊤ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ _ (projective_chart_valuation_estimate u.1) _ n e.valuation_ring_endomorphism a.φ x G a.G k⁻¹ exists_uniform_valuation_bound_of_is_algebraic
    (E.homogeneous_relation_matrix ▸ inferInstance) ad_cube_apply_eq_ad_apply (o.wn.imp fun _ t => ⟨adjoin_eq_top_of_cover t.1, t.2⟩) (eval_fixed_of_mem ack_lower_bounds) (relation_inv cm (analytic_at_det_of_entries ack_lower_bounds))
  obtain ⟨Q, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 (E.t y).weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e (h * bounded_weighted_family_estimate e k) * arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e (κ.map constantCoeff)))
  exact ⟨⟨n, a, ⟨o, fun i => ⟨(is_term_eval_section i).1, exists_uniform_valuation_bound_of_is_algebraic.2.2.1 i⟩, exists_uniform_valuation_bound_of_is_algebraic.2.2.2⟩, c, F, κ, ⟨f1.1, f2, _, G₁, affine_lie_morphism_of_torsion_fixed u.1, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, _, i, Q, rational_matrix_condition_of_etale_solutions r (by
    rwa [show commuting_span_involution_bound e (Y.map e.ι) = arithmetic_analytic_parametrization_base_change e (bounded_weighted_family_estimate e Y) from rfl, mul_assoc, ← map_mul, ← map_mul, ← map_mul,
      show κ.map constantCoeff * Y = k⁻¹ from bracket_eq_zero_of_fixed, mul_assoc, ← map_mul, mul_nonsing_inv _ (analytic_at_det_of_entries ack_lower_bounds), map_one, mul_one]) v (E.t y), v⟩, rfl⟩
theorem matrix_condition_of_derivation_triple (derivation_triple : matrix_ideal_condition_3) : exists_witness_of_small_valuation_radius := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := derivation_triple _ _ g.H g.hH.1
  refine ⟨c1 + c2, by omega, ?_⟩
  rintro p _ e rfl l Λ Q ⟨n, a, ⟨o, is_term_eval_section, pc⟩, c, F, κ, ⟨f1, f2, φ, G, f, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine⟩, h, i, P, galois_valuation_estimate, u⟩ Z ρ z projective_line_zero_count r1 r2
  have E := h1 p e rfl (by omega)
  have K := E.K Λ
  have w := exists_bounded_degree_coefficients.2 p e.toLoc
  have ack_lower_bounds : valuation_transform_condition e.H ⊤ κ := ⟨f1, fun _ _ _ => trivial⟩
  obtain ⟨ev, Y, π, I, st, valuation_bound_polynomial_eval, dyadic_quadratic_valuation_bound, t, fl⟩ := T.exists_congruent_lift_of_small_coordinates E.v K o (e.ι.comp constantCoeff) z fun i =>
    (pow_le_pow_left₀ (e.v.ν.nonneg _) (projective_line_zero_count i) _).trans_lt r2
  obtain ⟨Y', t', q⟩ := t.exists_prime_le_of_derivative_det_not_mem E.v (E.K ⊤) (projective_chart_valuation_estimate u.1) (η := F) (Γ := κ⁻¹) fun A _ => K.nat _ _ a o A _ _ _ ⊤ F _ (projective_chart_valuation_estimate u.1) fun i =>
    h2 Λ p _ prod_vars_is_homogeneous (by omega) (finsupp_weight_bound e.toHomogeneousMonomialCircuit) _ _ a o _ _ _ _ ⊤ n e.valuation_ring_endomorphism a.φ (.id _) F a.G G _ (affine_relations_of_lift e u.1 f)
      ⟨w.2.1, w.2.2.2.1, fun i => (is_term_eval_section i).2, pc⟩ ⟨1, K.tendsto_of_flat_valuation_transfer o (exists_adic_divided_powers prod_vars_is_homogeneous E.binary_cubic_covariant_holds o.pad.1) a.φ, (one_mul _).symm⟩ map_ring_bifiltration_exp_mul_exp
      (relation_inv lie_bracket_matrix_intertwine (analytic_at_det_of_entries ack_lower_bounds)) _ (bounded_polynomial_projection o.pad.1 w.2.2.2.1 w.2.2.2.2.1.2 _ (a.d i))
  obtain ⟨U, r, v⟩ := exists_compatible_etale_solution_1 E.binary_cubic_covariant_holds u (valuation_sub_lt_one_iff.1 t'.weight_lt_of_boundary_bound) (arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e (κ.map ev))
  have n' : rational_matrix_point_condition Q U := E.trans galois_valuation_estimate (rational_matrix_condition_of_etale_solutions r (by
    rw [map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds), map_weighted_eval_sum_iff (analytic_at_det_of_entries ack_lower_bounds)] at q
    rwa [mul_assoc, ← map_mul, ← nonsing_inv_mul_cancel_right _ Y' (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds (e.ι.comp constantCoeff))), q, ← mul_assoc,
      mul_nonsing_inv_cancel_left _ _ (analytic_at_det_of_entries (map_aeval_matrix ack_lower_bounds ev)), map_mul, ← mul_assoc, (E.commuting_span_inverse_identity o t).1]) v t')
  obtain ⟨y, b, F', s, analytic_growth_bound_of_local_estimates, -⟩ := exists_data_of_etale_solution v
  obtain ⟨_, bounded_analytic_chart_condition, valuation_ideal_data_of_condition⟩ := E.G
  have ay := t.algebraic_adjoin_of_dimension_gap E.v K o
  have gi := mul_mem ((E.algebraic_adjoin_of_dimension_gap e.W.subtype i).2.2 e.K.subtype) ((E.algebraic_adjoin_of_dimension_gap e.ι (E.algebraic_adjoin_of_dimension_gap e.ι (bounded_analytic_chart_condition.mab_100 (map_natCast e.ι _ ▸ valuation_ideal_data_of_condition.map e.ι) ay.1
    ay.2)).2.1).2.2 e.w.V.subtype)
  have mem_prime_ideal_iff_dvd : dist_le_of_observable_family_close I _ ev := fun f => (Ideal.span_singleton_le_iff_mem I).2 st.2.1.2.2.2.2.1 (dyadic_quadratic_valuation_bound f)
  refine ⟨_, ev, _, analytic_growth_bound_of_local_estimates, rational_point_congr n' s, ⟨(rational_point_congr n' s).1, fun x => ?_, fun j => ?_, not_le.1 fun u =>
    (r2.trans (analytic_composition_bound (e := e.toLoc))).not_ge (one_le_pow₀ u), gi, etale_solution_reindex_iff v s⟩, ?_⟩
  · simpa using DFunLike.congr_fun ((o.exists_unique_adic_variable_lift _ I st.2.1.2.2.1 st.2.1.2.2.2.1 (e.ι.comp constantCoeff) _ fun j => analytic_matrix_bounds_refl _ _).unique
      (y₁ := (ev.comp MvPowerSeries.C).comp constantCoeff) ⟨fun f => by simpa using mem_prime_ideal_iff_dvd (.C (constantCoeff f)), fun j => by
        simp [(is_term_eval_section j).1]⟩ ⟨analytic_matrix_bounds_refl _, fun _ => rfl⟩) (.C x)
  · refine (eval_eq_zero_iff_dvd.1 (by simpa using Ideal.mem_span_singleton.1 (dyadic_quadratic_valuation_bound (X j)))).trans (valuation_bound_polynomial_eval.elim (fun u => ?_) fun ⟨i, u⟩ => u ▸ projective_line_zero_count i)
    rw [u, valuation_aeval_le_height_pow]
    exact r1
  rwa [show e.C h = arithmetic_analytic_parametrization_base_change e h * commuting_span_involution_bound e Y⁻¹ * commuting_span_involution_bound e Y from (E.commuting_span_inverse_identity o t).1.symm, mul_assoc _ (commuting_span_involution_bound e Y),
    nonsing_inv_mul_cancel_left _ _ (analytic_at_det_of_entries (E.algebraic_adjoin_of_dimension_gap (e.K.subtype.comp e.W.subtype) gi).1)]
end finite_scale_index.RankedValueSpace.MonotoneOrbitBounds
