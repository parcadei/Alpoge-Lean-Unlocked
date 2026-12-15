import P.FgAdjoinAndIsTranscendenceBasis_M88921
import P.BoundedLatticePairs_M92253

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integer_exponent_data.B
open Matrix finite_scale_index.valuation_polynomial_data_1 finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators.PadicComplexRealization MvPolynomial finite_scale_index.admissible_weight
open finite_scale_index.exists_large_orbit_image_subset (homogeneous_aeval_mul)
open finite_scale_index.dist_le_of_observable_family_close.T (is_unit_at_iff_valuation_eq_one)
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses PadicComplexValuation ScaledLaurentMonomialData admissible_real_coordinates has_normalized_inverse_data GermExpressionBound arithmetic_function_family_of_intertwining)
variable {T : CompatibleLevelOperators} {D D' : IsHypersurfacePresentation} {o : ProjectiveRealization T D} {α : Matrix (Fin D'.n) (Fin D.n) ℚ} {C : D'.LevelIndexedCoordinateFamily} {m : T.PadicComplexRealization} {x x' : T.X}
  {d M N a j p w : ℕ} {A : Subgroup T.G} {v : PadicComplexValuation p} {i : Fin (C.r 3)} {y y' : complex_coordinate_condition D'.n ℝ} {F : complex_coordinate_condition D'.n ℝ → ℂ} {V : ValuationSubring ℂ}

theorem exists_valuation_unit_coordinates {ι : Type} [Fintype ι] (b : ι → T.R) (fx : ∀ I, b I ∈ T.exists_base_coordinates_of_galois_stable_line m.Γ) (n : ∀ x, ∃ I, T.ev x (b I) ≠ 0) :
    eventual_valuation_property fun _ V => (∀ I, b I ∈ m.A V ⊤) ∧ ∀ x, m.WittCoordinateLift V x → ∃ I, V.valuation (T.ev x (b I)) = 1 := by
  choose N hN using fun c : m.χ => m.inv_product_pos_and_le_inv_mul_pow m.op.1 _ (Set.range_subset_iff.2 fx) (ThetaLevelHypotheses _).one_mem
    (fun x q => let ⟨I, z⟩ := n x; absurd (q _ ⟨I, rfl⟩) z) c.2
  choose a ha using fun c => Ideal.mem_span_range_iff_exists_fun.1 (hN c)
  refine valuation_prime_mono (valuation_property_and (eventual_valuation_forall_1 fun I => eventually_mem_coefficient_ring m (fx I)) (eventual_valuation_forall_1 fun c => eventual_valuation_forall_1 fun I => eventually_integral m (a c I))) fun p V _ _ ⟨i, j⟩ =>
    ⟨i, fun x ⟨z, c, k, u⟩ => by_contra fun q => ?_⟩
  have := congrArg (fun y => V.valuation (T.ev x y)) (ha ⟨c, k⟩)
  simp only [mul_one, map_pow, u, one_pow, map_sum, map_mul (T.ev x)] at this
  have s := fun I => m.mem_valuation_subring_of_is_integral (T.ev x : T.R →+* ℂ) V (m.eval_mem_of_generators_mem_1 z) (j ⟨c, k⟩ I)
  exact (Valuation.map_sum_lt _ one_ne_zero fun I _ => by_contra fun r => q ⟨I, (valuation_factors_eq_one_of_mul_eq_one (s I) (m.eval_mem_of_generators_mem_1 z _ (i I))
    ((is_unit_at_iff_valuation_eq_one V (mul_mem (s I) (m.eval_mem_of_generators_mem_1 z _ (i I)))).2 r)).2⟩).ne this
theorem eventually_paired_representation_bounds (sp : intermediate_field_valuation_condition_14) (m : T.PadicComplexRealization) : eventual_valuation_property fun p V => IntegralValuations.PairedRepresentationBounds m V p :=
  let ⟨K, π, s, d, k⟩ := sp T m; valuation_prime_mono (k K le_rfl d.1).2 fun _ _ hp _ g => ⟨hp, K, π, s, d, g⟩
theorem exists_homogeneous_coordinate_polynomial {f} (k : f ∈ m.A V ⊤) (dg : T.ideal_tuple_condition j f) :
    ∃ P : MvPolynomial m.κ V, P.IsHomogeneous j ∧ ∀ x, T.ev x f = aeval (fun i => T.ev x (m.z i)) P := by
  classical
  obtain ⟨P, e⟩ := m.generated_subring_le (S := (aeval (R := V) fun i x => T.ev x (m.z i)).range.toSubring.comap (Pi.ringHom fun x => (T.ev x : T.R →+* ℂ)))
    (fun c q => ⟨.C ⟨c, q⟩, (aeval_C _ _).trans (_root_.funext fun x => ((T.ev x).commutes c).symm)⟩) (fun i => ⟨X i, aeval_X _ _⟩) k
  have q : ∀ x c (r : V), aeval (fun i => T.ev x (m.z i)) (monomial c r) = r * T.ev x (m.compare_compatible_matrix_images c) := fun x c r => by
    simp [aeval_monomial, PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod]
  refine ⟨_, homogeneousComponent_isHomogeneous j P, fun x => (eval_coefficient_linear_combination (a := fun c : P.support => (P.coeff c).1) (b := fun c => m.compare_compatible_matrix_images c) dg
    (fun x => ?_) x).trans ?_⟩
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x (m.compare_compatible_matrix_images c)]
    simp only [← q, ← map_sum, ← P.as_sum]
    exact (congrFun e x).symm.trans (mv_polynomial_aeval_function_apply _ P x)
  · rw [Finset.sum_coe_sort _ fun c => (P.coeff c).1 * T.ev x ((T.recursive_weight_bound (m.compare_compatible_matrix_images c)).coeff j), homogeneousComponent_apply, map_sum,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [weight_eq_monomial (m.monomial_degree_condition c), Polynomial.coeff_monomial, q]
    split_ifs <;> simp
theorem normalized_inverse_theta_ratios {h : MvPolynomial _ v.V} (k : h.IsHomogeneous j) (i) : has_normalized_inverse_data v C 3 i fun y => aeval (fun j => C.θ 3 y j / C.θ 3 y i) h :=
  ⟨fun y q => (aeval_algebraMap_apply ℂ (fun l => (⟨_, q.2.2.1 l⟩ : v.V)) h).symm.subst (motive := (· ∈ v.V)) (Subtype.prop _),
    fun y _ n => ⟨j, _, X i ^ j, k.map (algebraMap _ ℂ), isHomogeneous_X_pow i j, by simp [n], fun y _ n => by
      simp only [map_pow, eval_X, ← homogeneous_aeval_mul k, div_mul_cancel₀ _ n, eval_map, ← aeval_def]⟩⟩
namespace FilteredCoefficientConditions
variable {b : (Fin (a + 1) → Fin (C.r 3)) → T.R} (c : FilteredCoefficientConditions o α C m v w b) (analytic_integral_condition_holds : analytic_integral_condition_1)
include c
theorem double_pair_ring_condition (ta : valuative_polynomial_condition) : m.SplitInvariantFrame v.V m.Γ := ta T m _ p c.g_of_lefschetz_and_symmetric_operators _ ⟨m.op.1, le_rfl, by rw [Subgroup.subgroupOf_self]; infer_instance⟩
  (by rw [Subgroup.relIndex_self]; exact c.g_of_lefschetz_and_symmetric_operators.1.not_dvd_one)
theorem exists_simultaneous_ratio_lifts (q : GermExpressionBound v C N j y y') : ∃ x x', field_range_le_of_ratios_generate o α x = y ∧ field_range_le_of_ratios_generate o α x' = y' :=
  let ⟨_, s, t, _⟩ := q; let ⟨x, e, _⟩ := c.chordal_distance_affine s; let ⟨x', e', _⟩ := c.chordal_distance_affine t; ⟨x, x', e, e'⟩
include analytic_integral_condition_holds
theorem exists_finite_valuation_neighborhood (p0 : 0 < N) (t0 : 3 ∣ N) (norm_sq_mul_pow_le_sum_of_squares : has_normalized_inverse_data v C N i F) {S} (l : subgroup_transform_condition o α S A) (s : ∀ γ ∈ S, γ ∈ D'.norm_kronecker_eq_mul N) (e : Ari_100 m v.V p A)
    (k : m.WittCoordinateLift v.V x) (q : ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x) ∧ v.V.valuation (F (field_range_le_of_ratios_generate o α x)) = 1) : ∃ j, ∃ f ∈ m.B v.V A, T.ideal_tuple_condition j f ∧
      v.V.valuation (T.ev x f) = 1 ∧ ∀ x', m.WittCoordinateLift v.V x' → m.cartier_image_condition Alg_100 x' → v.V.valuation (T.ev x' f) = 1 →
        ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x') ∧ v.V.valuation (F (field_range_le_of_ratios_generate o α x')) = 1 :=
  let ⟨j, f, ist_101, ite_101, ite_102, fou_104⟩ := valuation_unit_factors analytic_integral_condition_holds e (c.fif_100 p0 t0 norm_sq_mul_pow_le_sum_of_squares l fun γ r _ => arithmetic_action_invariant p0 t0 norm_sq_mul_pow_le_sum_of_squares (s γ r)) k (c.valuation_constant_evaluation_eq_one k q.1) q.2
  ⟨j, f, ist_101, ite_101, ite_102, fun x' r t u => (fou_104 x' r t u).imp_left (c.scaled_value_eq_twice r)⟩
theorem coordinate_field_condition_matrix (fr : continuous_measure_condition) (ta : valuative_polynomial_condition) (p1 : 0 < M) (t1 : 3 ∣ M) (l₀ : Sig_100 o α M m.Γ) (p0 : 0 < N) (t : M ∣ N)
    (l : subgroup_transform_condition o α (arithmetic_function_family_of_intertwining v D' N j) A) (exists_unique_adic_variable_lift : m.SplitInvariantFrame v.V A) : (∀ y y', GermExpressionBound v C M 0 y y' → ∃ γ ∈ D'.norm_kronecker_eq_mul M, GermExpressionBound v C N j (arithmeticAction_1 γ y) y') ∧
      (∀ y, ∀ γ ∈ D'.norm_kronecker_eq_mul M, GermExpressionBound v C N j (arithmeticAction_1 γ y) y → γ ∈ arithmetic_function_family_of_intertwining v D' N j) ∧ ∀ y y', GermExpressionBound v C N j y y' → GermExpressionBound v C M 0 y y' := by
  have le := le_group_of_transport l₀ t l
  have s0 := c.period_lattice_iff_smul p1 t1 analytic_integral_condition_holds (valuation_condition_transport l₀) le_rfl (c.double_pair_ring_condition ta)
  have s1 := c.period_lattice_iff_smul p0 (t1.trans t) analytic_integral_condition_holds l le exists_unique_adic_variable_lift
  have op := (c.fg_adjoin_and_is_transcendence_basis p0 l).2.1
  refine ⟨fun y y' q => ?_, fun y γ k q => ?_, fun y y' q => ?_⟩
  · obtain ⟨x, x', rfl, rfl⟩ := c.exists_simultaneous_ratio_lifts q
    obtain ⟨s, s', k⟩ := (s0 _ _).1 q
    obtain ⟨B, r, u⟩ := m.monomial_circuit_antitone op
    obtain ⟨g, z, k⟩ := (fr T m _ p c.g_of_lefschetz_and_symmetric_operators B).2 u _ _ k
    exact ((l₀ g).1 z).imp fun γ => And.imp_right fun e => ratio_map_equivariant e x ▸ (s1 _ _).2 ⟨s, s', T.adjoint_commutator_estimate g s x ▸ conjugate_lattice_of_inclusion r k⟩
  · obtain ⟨-, x, -, rfl⟩ := c.exists_simultaneous_ratio_lifts q
    obtain ⟨g, r⟩ := lift c.hk.choose_spec o k
    obtain ⟨s, s', q⟩ := (s1 _ _).1 (ratio_map_equivariant r x ▸ q)
    have z := (l₀ g).2 ⟨γ, k, r⟩
    obtain ⟨n, u⟩ := exists_coordinate_valuation_one_1 q.1
    have ist_101 := evaluation_pair_mem q (m.top_bound_le_subgroup_bound le (m.coordinate_mem_of_irreducible_chart _ n))
    have u' := valuation_one_of_bounded_projection ist_101 u
    have e : (s' * s⁻¹).1 = (T.ev (s • g • x) (m.z n))⁻¹ * T.ev (s' • x) (m.z n) := by
      rw [eq_inv_mul_iff_mul_eq₀ (window_unit_ne_zero u), eval_chart_coordinate, eval_chart_coordinate, eval_smul_of_invariant (m.mem_subgroup_space_of_mem_top n) z, mul_right_comm, ← Units.val_mul, mul_comm s', mul_inv_cancel_left]
    have := coordinate_congruence_smul q (t := s' * s⁻¹) (t' := 1) (by
      rw [e, Units.val_one, ← inv_mul_cancel₀ (window_unit_ne_zero u')]; exact mul_mem (bounded_projection_inv ist_101 u) (diagonal_mem_projection ist_101.2.1)) (by simp only [e, map_mul, map_inv₀, u, u']; simp)
    rw [mul_smul, inv_smul_smul, one_smul, ← T.adjoint_commutator_estimate] at this
    obtain ⟨γ', ite_101, ite_102⟩ := (l g).1 ((fr T m _ p c.g_of_lefschetz_and_symmetric_operators A).1 op le exists_unique_adic_variable_lift g z _ this)
    exact group_eq_of_equal_action c.hk.choose_spec (ite_102.symm.trans r) ▸ ite_101
  · obtain ⟨x, x', rfl, rfl⟩ := c.exists_simultaneous_ratio_lifts q
    exact (s0 _ _).2 (((s1 _ _).1 q).imp fun _ => Exists.imp fun _ => conjugate_lattice_of_inclusion le)
end FilteredCoefficientConditions
section
variable {e : m.κ ≃ (Fin (a + 1) → Fin (C.r 3))} (c : FilteredCoefficientConditions o α C m v 0 fun I => m.z (e.symm I))
include c
theorem isi_100 (q : ScaledLaurentMonomialData v C i y) : ∃ x, field_range_le_of_ratios_generate o α x = y ∧ m.WittCoordinateLift v.V x ∧ ∀ I, T.ev x (m.z (e.symm I)) = ∏ l, C.θ 3 y (I l) / C.θ 3 y i := by
  obtain ⟨x, rfl, k⟩ := c.chordal_distance_affine q
  have u := c.valuation_constant_evaluation_eq_one k q
  exact ⟨(Units.mk0 _ (window_unit_ne_zero u))⁻¹ • x, exists_smul_projective_repr _ _, k.exists_adjoin_coeffs_of_valuation_cover (by simp [u]), fun I => by
    rw [eval_chart_coordinate, (c.vr x).eq q.2.1 I, Units.val_inv_eq_inv_val, Units.val_mk0, inv_mul_cancel_left₀ (window_unit_ne_zero u)]⟩
theorem dist_le_of_rare_residue_error (analytic_integral_condition_holds : analytic_integral_condition_1) (ta : valuative_polynomial_condition) (l : Sig_100 o α 3 m.Γ) (y y') : GermExpressionBound v C 3 0 y y' ↔ ∃ i, ScaledLaurentMonomialData v C i y ∧ ScaledLaurentMonomialData v C i y' ∧
    ∀ j, v.V.valuation (C.θ 3 y j / C.θ 3 y i - C.θ 3 y' j / C.θ 3 y' i) < 1 := by
  refine ⟨Exists.imp fun i q => ⟨q.1, q.2.1, fun j => ?_⟩, fun ⟨i, q, q', r⟩ => ?_⟩
  · have norm_sq_mul_pow_le_sum_of_squares := normalized_inverse_theta_ratios (v := v) (isHomogeneous_X _ j) i
    simpa only [aeval_X] using q.2.2 _ (by rwa [pow_zero, mul_one]) fun γ k _ => arithmetic_action_invariant three_pos dvd_rfl norm_sq_mul_pow_le_sum_of_squares k.1
  obtain ⟨x, s, k, z⟩ := isi_100 c q
  obtain ⟨x', s', k', z'⟩ := isi_100 c q'
  obtain ⟨-, _, _, _, -, g⟩ := c.g_of_lefschetz_and_symmetric_operators
  refine s ▸ s' ▸ c.theta_level_comparison three_pos dvd_rfl analytic_integral_condition_holds (valuation_condition_transport l) le_rfl (c.double_pair_ring_condition ta) ⟨k, k', fun f t => (m.generated_subring_le (S := (BoundedProjectionData v.V).comap (valuation_bound_polynomial_eval x x'))
    (fun a u => ?_) (e.symm.surjective.forall.2 fun I => ?_) (g.exi_104 (m.sum_smul_div_pow_mem.1 t).1 (m.sum_smul_div_pow_mem.1 t).2)).2.2⟩ <;>
      change (T.ev x _, T.ev x' _) ∈ BoundedProjectionData v.V
  · rw [AlgHom.commutes, AlgHom.commutes]; exact diagonal_mem_projection u
  · rw [z, z', prod_mk_prod]
    exact prod_mem fun _ _ => ⟨q.2.2.1 _, q'.2.2.1 _, r _⟩
theorem valuation_unit_criterion {f} (k : f ∈ m.A v.V ⊤) (dg : T.ideal_tuple_condition j f) : ∃ k h, IsHomogeneous h k ∧ ∀ x, m.WittCoordinateLift v.V x →
    (integral_matrix_polynomial_bound.PeriodIsogenyData v C h (field_range_le_of_ratios_generate o α x) ↔ v.V.valuation (T.ev x f) = 1) := by
  obtain ⟨P, ist_101, ite_101⟩ := exists_homogeneous_coordinate_polynomial k dg
  obtain ⟨Q, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := exists_homogeneous_polynomial_over_algebra v.V (ist_101.rename_isHomogeneous (f := e))
  refine ⟨_, Q, derivation_coordinate_eq_sum, fun x r => ?_⟩
  have := fun i (q : ScaledLaurentMonomialData v C i (field_range_le_of_ratios_generate o α x)) => congrArg v.V.valuation (deriv_eq_sub_base_value (fun l => _ / _) _ _ ((c.vr x).eq q.2.1))
  simp only [aeval_rename, Function.comp_def, e.symm_apply_apply, ← ite_101, map_mul, map_pow] at this
  exact ⟨fun ⟨i, q, u⟩ => by rw [this i q, u, c.valuation_constant_evaluation_eq_one r q, one_pow, one_mul], fun u => (c.arithmetic_family_of_ratio_map r).imp fun i q => ⟨q, by
    rw [← u, this i q, c.valuation_constant_evaluation_eq_one r q, one_pow, mul_one]⟩⟩
end
theorem valuation_criterion_of_auxiliary_hypotheses (weighted_projectors_mul_inverse : SiegelGeometry.F.complex_automorphism_orbit_laws) (polynomial_continuity_condition_holds_1 : finite_scale_index.F.polynomial_continuity_condition_4) (polynomial_elimination_of_local_criteria : finite_scale_index.F.polynomial_elimination_condition_11) (exists_rational_intertwiner_of_weight_vanishing : analytic_differential_condition_101) (analytic_integral_condition_holds : analytic_integral_condition_1) (differential_system_pairing : simultaneous_projective_realization) (sp : intermediate_field_valuation_condition_14) (sr : local_coordinate_bound_of_large_subset) (evr_100 : polynomial_valuation_principle_2)
    (fr : continuous_measure_condition) (ta : valuative_polynomial_condition) : ValuationLinearAlgebra.unit_valuation_locus_realization := by
  intro D C M T o m p0 t0 is
  obtain ⟨d, h⟩ := val_151 D
  have e : ∀ x, o.pr x = field_range_le_of_ratios_generate (D' := D) o 1 x := fun x => (trace_one_ne_zero_of_finite_extension _).symm
  obtain ⟨T', o', q⟩ := differential_system_pairing D 2 (fun _ => D) (fun _ => C) (fun _ => 1) ![3, M] two_pos
    (Fin.forall_fin_two.2 ⟨⟨⟨d, h⟩, three_pos, dvd_rfl⟩, ⟨d, h⟩, p0, t0⟩)
  obtain ⟨m₃, i₃⟩ : ∃ m, Is o' 1 C 3 m := q 0
  obtain ⟨m', i'⟩ : ∃ m, Is o' 1 C M m := q 1
  obtain ⟨A', l', polynomial_model_element, -⟩ := (evr_100 T' D D o' 1 C m₃ ⟨d, h⟩ i₃).2.2.2.2 M p0 t0
  obtain ⟨_, _, c₃⟩ := filtered_coefficients_zero exists_rational_intertwiner_of_weight_vanishing h i₃
  obtain ⟨A₃, l₃⟩ := exists_signed_level_realization (D' := D) o 1 3
  obtain ⟨a, w, b, dg, vr, -⟩ := eval_coordinate_ne_zero h p0 t0 is exists_rational_intertwiner_of_weight_vanishing 3 A₃ three_pos dvd_rfl l₃
  simp only [ValuationLinearAlgebra.subgroup_domain_condition_1, e, Set.mem_setOf_eq]
  refine ⟨fun y k => exists_cartier_preimage h p0 t0 is k.1 (fib_100.int_102.theta_ratio_algebraic weighted_projectors_mul_inverse polynomial_continuity_condition_holds_1 polynomial_elimination_of_local_criteria C p0 t0 k), valuation_prime_mono (valuation_property_and (valuation_property_and (eventually_paired_representation_bounds sp m) (eventually_paired_representation_bounds sp m₃))
    (valuation_property_and (exists_valuation_unit_coordinates (m := m) b (fun I g k => (dg I).2 g ((l₃ g).2 (((is.norm_kronecker_eq_mul g).1 k).imp fun _ => And.imp_left fun s => fib_100.generated_le_of_subset t0 s)))
      fun x => let ⟨l, n⟩ := Function.ne_iff.1 ((C.base 3 three_pos dvd_rfl).1.model.ne _ (combined_coordinates_mem_range (o := o) h x)); ⟨_, ((vr x).eval_ne_zero_iff_eventually l).2 n⟩)
      (valuation_property_and ((sr T' m₃ m').1 1) (Q := fun p _ => ¬ p ∣ A'.relIndex m₃.Γ) ⟨_, Nat.pos_of_ne_zero (m₃.op.2 _ polynomial_model_element.op), fun _ _ k _ _ => k⟩)))
    fun p V hp _ ⟨⟨g_of_lefschetz_and_symmetric_operators, valuation_derivation_estimate_1⟩, un, iso, nd⟩ lt => ?_⟩
  replace c₃ := c₃ p ⟨V, lt⟩ valuation_derivation_estimate_1
  have c : FilteredCoefficientConditions o 1 C m ⟨V, lt⟩ w b := ⟨⟨d, h⟩, eval_coordinate_ne_zero h p0 t0 is exists_rational_intertwiner_of_weight_vanishing, g_of_lefschetz_and_symmetric_operators, fun I => ⟨(dg I).1, un.1 I⟩, vr, un.2, fun x => by
    obtain ⟨x', r⟩ := exists_projective_preimage h o' (combined_coordinates_mem_range (o := o) h x)
    rw [exists_theta_valuation_chart h p0 t0 is, ← r, ← exists_theta_valuation_chart h p0 t0 i', ← c₃.compatible_lift_of_unit_eval]
    exact exists_congr fun t => by simpa only [one_smul] using iso.2 (t • x')⟩
  refine ⟨g_of_lefschetz_and_symmetric_operators, fun x => (c.compatible_lift_of_unit_eval x).symm, fun k P hP x r ⟨i, s⟩ => ?_, ?_, fun N j A co l exists_unique_adic_variable_lift => ?_⟩
  · obtain ⟨j, f, ist_101, ite_101, ite_102, fou_104⟩ := c.exists_finite_valuation_neighborhood analytic_integral_condition_holds three_pos dvd_rfl (normalized_inverse_theta_ratios hP i) (S := D.norm_kronecker_eq_mul M) is.norm_kronecker_eq_mul (fun _ s => fib_100.generated_le_of_subset t0 s)
      ⟨g_of_lefschetz_and_symmetric_operators, m.op.1, le_rfl, c.double_pair_ring_condition ta⟩ r s
    exact ⟨j, f, ist_101, ite_101, ite_102, fun x' r t u => ⟨i, fou_104 x' r t u⟩⟩
  · rintro rfl
    obtain ⟨_, _, z⟩ := filtered_coefficients_zero exists_rational_intertwiner_of_weight_vanishing h is
    exact ⟨dist_le_of_rare_residue_error (z p _ g_of_lefschetz_and_symmetric_operators) analytic_integral_condition_holds ta is.norm_kronecker_eq_mul, fun _ _ => valuation_unit_criterion (z p _ g_of_lefschetz_and_symmetric_operators)⟩
  have n0 : 0 < N := Nat.pos_of_ne_zero fun z => hp.ne_one (by simpa [z] using co)
  have p1 := Nat.mul_pos p0 n0
  replace l : subgroup_transform_condition o 1 (arithmetic_function_family_of_intertwining ⟨V, lt⟩ D (M * N) j) A := fun g => by simpa only [Matrix.one_mul, Matrix.mul_one] using l g
  have le := le_group_of_transport is.norm_kronecker_eq_mul (Dvd.intro _ rfl) l
  obtain ⟨ist_101, ite_101, ite_102⟩ := c.coordinate_field_condition_matrix analytic_integral_condition_holds fr ta p0 t0 is.norm_kronecker_eq_mul p1 (Dvd.intro _ rfl) l exists_unique_adic_variable_lift
  obtain ⟨derivation_coordinate_eq_sum, deriv_eq_sub_base_value, -⟩ := c₃.coordinate_field_condition_matrix analytic_integral_condition_holds fr ta three_pos dvd_rfl i₃.norm_kronecker_eq_mul p0 t0 (valuation_condition_transport l') (ta _ _ _ _ valuation_derivation_estimate_1 _ polynomial_model_element nd)
  refine ⟨fun y y' s => ⟨?_, fun γ k s => ite_101 y γ (deriv_eq_sub_base_value y γ k (ite_102 _ _ s)).1 s⟩, c.period_lattice_iff_smul p1 (t0.mul_right _) analytic_integral_condition_holds l le exists_unique_adic_variable_lift, fun i F norm_sq_mul_pow_le_sum_of_squares x =>
    c.exists_finite_valuation_neighborhood analytic_integral_condition_holds (Nat.mul_pos three_pos n0) (Dvd.intro _ rfl) norm_sq_mul_pow_le_sum_of_squares l (fun _ s => fib_100.generated_le_of_subset (mul_dvd_mul_right t0 N) s.1)
      ⟨g_of_lefschetz_and_symmetric_operators, (c.fg_adjoin_and_is_transcendence_basis p1 l).2.1, le, exists_unique_adic_variable_lift⟩⟩
  obtain ⟨γ, k, s⟩ := derivation_coordinate_eq_sum _ _ s
  obtain ⟨γ', k', s⟩ := ist_101 _ _ s
  exact ⟨γ' * γ, mul_mem (fib_100.generated_le_of_subset t0 k') k, (local_approximation_bound.matrix_mul_action_eq_comp_apply γ' γ y).symm ▸ s⟩

end finite_scale_index.integer_exponent_data.B
