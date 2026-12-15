import P.FieldRangeLeOfRatiosGenerate_M97992
import P.ExistsValuationAdaptedCoordinates_M92156
import P.FiniteExtensionAnd_M26238
set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.M.polynomial_differential_condition_15
open finite_scale_index Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations finite_scale_index.ValuationLinearAlgebra AckermannBounds_1
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1 hiding eventually_after_finite_extension analytic_parametrization_of_fin_condition holds_after_finite_extension_mono finite_extension_of_finite_family analytic_parametrization_and analytic_parametrization_not_dvd eventually_mem_of_algebraic eventually_valuation_eq_one_1 eventually_powers_mem_filtration preserves_product_of_weighted_pullback
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData root_coroot_compatibility pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates)
open Filter Topology

theorem is_transcendence_basis_sum_elim {n : ℕ} {W : Set (Fin n → ℂ)} (h : Submodule.span ℂ W = ⊤) : ∃ E E' : Matrix (Fin n) (Fin n) ℂ, (∀ i, E i ∈ W) ∧ E' * E = 1 := by
  obtain ⟨s, a, b, c⟩ := exists_linearIndependent ℂ W
  let B := Module.Basis.mk c (by rw [Subtype.range_coe, b, h])
  let B' := B.reindex (B.indexEquiv (Pi.basisFun ℂ _))
  refine ⟨.of B', .of fun i => B'.repr (Pi.single i 1), fun i => a ?_, Matrix.ext fun i j => ?_⟩
  · change B' i ∈ s
    simp [B', B]
  · simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm] using congrFun (B'.sum_repr (Pi.single i 1)) j
theorem exists_uniform_lattice_bound_1 {σ K : Type} [CommRing K] (x : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.bind₁ (fun i => MvPolynomial.C (σ := Empty) (x i)) P = .C (MvPolynomial.aeval x P) := by
  induction P using MvPolynomial.induction_on <;> simp [*]
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance} (transfer_invariant_valuation_predicate : GradedFractionGenerators F) {R M r : ℕ} {D : IsHypersurfacePresentation} {T T' : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {m' : T'.PadicComplexRealization} {x : T.X} {y : T'.X} {f : T.R}
include transfer_invariant_valuation_predicate
theorem dependent_eval_of_germ_bound (z : integer_exponent_data m R) (h : sequence_index_bound m R x) (k : GermExpressionBound m R f) : is_dependent_over_set (F R) (T.ev x f) := by
  obtain ⟨P, p, rfl⟩ := k
  have := (zero_free_polydisc_bind_1 (σ := Empty) (by simp) z.2.1 (K.P.exists_rescaled_parameter_bounds z.1) (fun i => zero_free_polydisc_const (x := (⟨_, algebraic_of_dependent_1 (h.exists_bounded_projective_scaling i)⟩ : Alg_100))
    (K.P.dependent_of_injective_map (algebraMap Alg_100 ℂ) (h.exists_bounded_projective_scaling i))) p).2 0
  rw [exists_uniform_lattice_bound_1, MvPolynomial.coeff_zero_C] at this
  have e := K.P.dependent_map (algebraMap Alg_100 ℂ) this
  rw [← MvPolynomial.aeval_algebraMap_apply ℂ] at e
  rw [MvPolynomial.comp_aeval_apply]
  exact is_dependent_over_set_mono_1 e ((special_linear_small_rank z.1).trans transfer_invariant_valuation_predicate.image_mem_of_dual_frames)
theorem bounded_eval_of_lowering (z : integer_exponent_data m R) (h : sequence_index_bound m R x) (k : lowering_eq_inv_smul_raising m R f) : is_dependent_over_set (F (F R)) (T.ev x f) := by
  obtain ⟨Q, a, b, c, e⟩ := k
  have B : ContainsSpecialLinear_1 (F R) := z.1.trans (transfer_invariant_valuation_predicate.m768693 R)
  refine is_dependent_over_set_mono_1 (dependent_of_aeval_eq_zero (p := Q.map (T.ev x : T.R →+* ℂ)) (K.P.exists_rescaled_parameter_bounds B) (a.map _).ne_zero (Polynomial.natDegree_map_le.trans (b.trans (transfer_invariant_valuation_predicate.m768693 R)))
    (fun i => ?_) ?_) ((special_linear_small_rank B).trans transfer_invariant_valuation_predicate.image_mem_of_dual_frames)
  · rw [Polynomial.coeff_map]; exact dependent_eval_of_germ_bound transfer_invariant_valuation_predicate z h (c i)
  · exact (Polynomial.eval_map_apply (T.ev x : T.R →+* ℂ) f).trans (by rw [e, map_zero])
theorem dependent_of_quartic_eq_one {s : ℂ} {b : ℕ} (h : is_dependent_over_set R (s ^ b)) (exi_122 : 0 < b) (l : b ≤ R) (B : 65536 ≤ R) : is_dependent_over_set (F R) s := by
  obtain ⟨P, a, d, c, e⟩ := h
  refine ⟨Polynomial.expand ℤ b P, (Polynomial.expand_ne_zero exi_122).2 a, (Polynomial.natDegree_expand ..).trans_le (transfer_invariant_valuation_predicate.mul R), fun i => ?_,
    (Polynomial.expand_aeval ..).trans e⟩
  rw [Polynomial.coeff_expand exi_122]
  split_ifs
  · exact (c _).trans (Nat.cast_le.2 (transfer_invariant_valuation_predicate.m768693 R))
  · simp
theorem exists_scalars_sequence_bound (L : SeparatingLevelCoordinates T T') (z : integer_exponent_data m' R) (ry : sequence_index_bound m' R y) (reindex_sum_matrix : sequence_index_bound m R x) (separating_coordinates_smul : iterated_ratio_closure m' R m L) (lb : L.b ≤ R)
    (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), sequence_index_bound m' (F (F (F (F (F R))))) (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨s, t, a, -, e, k⟩ := exists_valuation_adapted_coordinates L ry.exists_intermediate_field_with_indep_generators reindex_sum_matrix.exists_intermediate_field_with_indep_generators h
  have := transfer_invariant_valuation_predicate.exi_103 z.1
  obtain ⟨i, n⟩ := ne_zero_of_order_eq_one m x
  have q : T.ev x (m.z i) = s ^ (L.b * 1) * T'.ev y (L.lam a (m.z i)) := by
    rw [k, ← eval_lift_eq_eval_smul L e]; exact (L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)).1 s y
  have u := transfer_invariant_valuation_predicate.joint_dependence_bound ((reindex_sum_matrix.exists_bounded_projective_scaling i).up (R' := F (F R))) (bounded_eval_of_lowering transfer_invariant_valuation_predicate z ry (separating_coordinates_smul.2 a i))
  rw [q, mul_div_cancel_right₀ _ (right_ne_zero_of_mul (q ▸ n)), mul_one] at u
  exact ⟨s, t, a, .reindex_bounded_family fun j => eval_chart_coordinate s y j ▸ transfer_invariant_valuation_predicate.siegel_arithmetic_action_mul (dependent_of_quartic_eq_one transfer_invariant_valuation_predicate u L.ev.1 (by omega) (by omega)) (ry.exists_bounded_projective_scaling j).up, e, k⟩
theorem unit_valuation_abundance (z : entrywise_finite_place_sum m R) (h : sequence_index_bound m R x) {c I} (n : T.ev x (transfer_derivation_bounds m c I) ≠ 0) : Ab (F R) fun _ V => V.valuation (T.ev x (transfer_derivation_bounds m c I)) = 1 := by
  simp only [transfer_derivation_bounds, map_mul, mul_ne_zero_iff] at n ⊢
  intro p hp t V v
  have l := (transfer_invariant_valuation_predicate.m768693 R).trans_lt t
  rw [valuation_eq_one_of_dependent (h.exists_bounded_projective_scaling _) n.2.1 p hp l V v, valuation_eq_one_of_dependent (dependent_eval_of_germ_bound transfer_invariant_valuation_predicate z.1 h (z.2 I)) n.2.2 p hp t V v, mul_one, mul_one]
  simp only [PadicComplexRealization.compare_compatible_matrix_images, Finsupp.prod, map_prod, map_pow]
  exact Finset.prod_eq_one fun i q => by rw [valuation_eq_one_of_dependent (h.exists_bounded_projective_scaling i) ((m.auxiliary_bound_of_tangent_identity (T.ev x : T.R →+* ℂ)).1 n.1 i q) p hp l V v, one_pow]
theorem filtration_bound_of_matrix_reduction (valuation_bound_of_integrality : mv_polynomial_valuation_criterion F S) (al : even_theta_integrality F S) (z : Z S r o (S.C D) M m) (hr : r.Prime) :
    AnalyticParametrization (F r) fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, WeightedPullbackData D D (r ^ j) (o.mat η)) → preserves_product_and_polynomial m v.V Δ := by
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_bound_of_integrality _ _ _ _ o m r z)) (eventually_powers_mem_filtration transfer_invariant_valuation_predicate r D.n hr.pos z.padic_complex_valuation_partial_deriv.2.2.2.2 le_rfl z.sd.1))
    (analytic_parametrization_of_fin_condition (admissible_action al rfl z.sd))) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a c _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)

theorem analytic_extension_of_height_estimates (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (lv : finite_scale_index.F.CanonicalHeights_1) (tm : ValuationLinearAlgebra.admissible_weight.valuative_polynomial_condition) (ideal_condition_of_analytic_extension : ValuationLinearAlgebra.differential_height_valuation_condition) (u0 : IntegralValuations.threshold_subspace_1) (sub : IntegralValuations.parabolic_automorphism_condition) (inj : IntegralValuations.ratio_data_of_finite_fiber_images)
    (structure_map_mem_centralizer : ValuationLinearAlgebra.intermediate_field_valuation_condition_10) (parabolic_continuation : ValuationLinearAlgebra.differential_height_valuation_extension) (h_arg_4748 : ValuationLinearAlgebra.tagged_matrix_inverse_separation_condition) (exists_dual_derivations_of_transcendence_basis : ValuationLinearAlgebra.valuation_parametrization_condition) (partial_derivative_relations : ValuationLinearAlgebra.repeated_block_matrix) (polynomial_valuation_of_period : ValuationLinearAlgebra.kernel_vector_polynomial_valuation_condition) (ext : ValuationLinearAlgebra.intermediate_field_matrix_condition_4) (differential_system_pairing : analytic_integrality_condition F S) (admissible_weight_of_valuation : polynomial_valuation_condition_12 F)
    (polynomial_relation_of_integral : analytic_regularity_1 F) (cp : ultrafilter_weight_splitting_principle F S) (weighted_monomial_mem : tagged_matrix_inverse_separation_condition F) (dynamical_setting_of_local_bounds : DynamicalSetting_1 F S) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization F S) (closed_of_homogeneous_reparametrization : integral_matrix_witness_of_compatibility F) (chart_criterion_of_matrix_extension : affine_projective_realization_transport F S) (valuation_bound_of_integrality : mv_polynomial_valuation_criterion F S)
    (al : even_theta_integrality F S) (exists_unique_power_series_lift : intermediate_field_ideal_condition_2 F) (norm_kronecker_eq_mul : multivariate_polynomial_condition_14) : polynomial_valuation_condition_20 (mem_succ_of_bounded_iteration F) S := by
  intro D c 𝔱 M T o m R definable_vector_combination adjoint_conjugate_bracket_coordinates
  classical
  have := transfer_invariant_valuation_predicate.exi_103 definable_vector_combination.1.1
  obtain ⟨M0, -, is, -⟩ := adjoint_conjugate_bracket_coordinates.padic_complex_valuation_partial_deriv
  refine holds_after_finite_extension_mono (finite_extension_of_finite_family (b := mem_succ_of_bounded_iteration F R) (P := fun (U : {U // root_coroot_compatibility c 𝔱 U}) r _ => root_coroot_valuation_condition r (mem_succ_of_bounded_iteration F r) (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_)
    fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_arg_2064, φ, z, l, b₁, h_mem_2181, sz⟩ := closed_of_homogeneous_reparametrization D c 𝔱 R definable_vector_combination U rk
  obtain ⟨T₁, o₁, m₁, z₁⟩ := differential_system_pairing.exists_ring_maps_with_nilpotent_images rfl b₁.1 arithmetic_family_of_base
  have h_loc_17521 := z₁.is
  obtain ⟨ρ, h_arg_11470⟩ := polynomial_relation_of_integral _ _ _ l.one.1 b₁
  obtain ⟨T', m', e, L, -, ms, separating_coordinates_smul, lb, lp, integral_of_derivation_valuation_bounds⟩ := chart_criterion_of_matrix_extension _ _ _ _ o m (F (F R)) adjoint_conjugate_bracket_coordinates.up _ _ _ _ o₁ m₁ _ z z₁ (sq_le_sq_add_error h_mem_2181) (weight_condition_mono sz) l.affine_lie_morphism_of_torsion_fixed.1
  refine analytic_parametrization_mono (dynamical_setting_of_local_bounds _ _ ρ _ _ _ o₁ m₁ _ h_arg_11470 z₁) fun r _ hr exists_integral_commutator_expansion den x base_bound_of_witness reindex_sum_matrix I => ?_
  have := transfer_invariant_valuation_predicate.exi_103 (show ContainsSpecialLinear_1 r from show 65536 ≤ r by omega)
  have c1 : c = exists_positive_trace_ratio (φ.map Int.cast) *ᵥ D₁.y₀ + z := trace_transform_int_cast (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, filtered_coefficient_height_estimate, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), sequence_index_bound m' (F (F (F (F (F r))))) y ∧ o₁.pr (e.x y) = D₁.y₀ ∧
      t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o₁ m₁ _ z₁).1 _ (partial_derivative_relations _ _ _ l.one.1.1).1 z₁.sd.2.2
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := exists_scalars_sequence_bound transfer_invariant_valuation_predicate L (y := y) ms.1.up (.reindex_bounded_family fun i => by rw [e.dyadic_quadratic_valuation_bound.1, (e.act y).2.2]; exact (r1.exists_bounded_projective_scaling _).up) reindex_sum_matrix separating_coordinates_smul.up
      (by omega) fun t => (o.im.2 _ _).1 (by rw [lp, (e.act y).1, projection_smul_2, p1, base_bound_of_witness, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, projection_smul_2, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_common_valuation (eventual_valuation_of_ab (admissible_weight_of_valuation T' m' _ ms)) (eventual_valuation_of_ab ry.field_range_le_of_ratios_generate)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := c₀.2.1
  replace mem_subfield_of_algebraic_sequence : T'.ev y (transfer_derivation_bounds m' u I₁) ≠ 0 := fun t => by simp [t] at mem_subfield_of_algebraic_sequence
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩ b
    exact (exists_unique_power_series_lift T' m' _ ms.1.up y I₁ τ₁ _ k ry (right_ne_zero_of_mul (map_mul (T'.ev y) _ _ ▸ mem_subfield_of_algebraic_sequence)) c₀.2.2 (separating_coordinates_smul.2 a _).up).up
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c definable_vector_combination.2.1.1.1).1.trans base_bound_of_witness.symm)
    obtain ⟨tez_100, twm_100⟩ := det_scaled_evaluations_eq_smul L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, wei_121, k, rfl⟩)
    · exact tez_100
    obtain ⟨w₁, exi_122, evr_100, blm_100⟩ := exists_curve_through_base_point ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap l a wei_121 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans filtered_coefficient_height_estimate.symm)
    refine twm_100 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, exi_122, h']))
      (congrArg _ wei_121) (fun j f d => ?_) (fun i => differentiable_at_of_chart (differentiable_germ_section_coordinate M0 is i) a.2.1 (orbit_mem_and_coordinates a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (blm_100 _ (integral_of_derivation_valuation_bounds j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, projection_smul_2, e.x.apply_symm_apply, (o₁.sc _ (evr_100 s u).1).1, (o.sc _ (a.2.1 s u)).1, trace_transform_int_cast, (evr_100 s u).2])
  obtain ⟨A, legendre_parameter, transformed_component, dA⟩ := norm_kronecker_eq_mul T' m' _ (Finset.univ.image fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2))
    (Finset.forall_mem_image.2 fun q _ => separating_coordinates_smul.2 q.1 q.2)
  obtain ⟨Δ₁, -, g₁, -⟩ := (polynomial_valuation_of_period _ _ _ _ o₁ m₁ three_pos dvd_rfl h_loc_17521).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (by omega) M0
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m _ adjoint_conjugate_bracket_coordinates).2)) (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r)
    (eventually_after_finite_extension (admissible_weight_of_valuation T₁ m₁ _ z₁.lie_comparison_of_root_relations))) (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension (admissible_weight_of_valuation T' m' _ ms))))) (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension (weighted_monomial_mem T' m' r ms.1.up T m L
    adjoint_conjugate_bracket_coordinates.lie_comparison_of_root_relations.1.up separating_coordinates_smul.up))) (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension (cp _ _ ρ _ _ _ o₁ m₁ _ h_arg_11470 z₁))) (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension reindex_sum_matrix.field_range_le_of_ratios_generate)))))
    (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension ry.field_range_le_of_ratios_generate)) (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (eventually_after_finite_extension (unit_valuation_abundance transfer_invariant_valuation_predicate ms.up ry mem_subfield_of_algebraic_sequence)))
      (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (analytic_parametrization_large_primes (F (F (F R))))))) (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (filtration_bound_of_matrix_reduction transfer_invariant_valuation_predicate valuation_bound_of_integrality al adjoint_conjugate_bracket_coordinates.up hr))
      (analytic_parametrization_and (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) (filtration_bound_of_matrix_reduction transfer_invariant_valuation_predicate valuation_bound_of_integrality al z₁.up hr)) (analytic_parametrization_mono_1 (b := mem_succ_of_bounded_iteration F r) den)))))
    (fun p v hp ⟨⟨⟨⟨G, exists_integral_commutator_expansion, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, LocalScaleSystem⟩, ⟨complex_coordinate_families_condition, triple_sub_one_mul_eq_zero, n⟩, K, K₁, den⟩ => ?_) (by simp only [max_self, le_refl])
  have compatible_lift_of_unit_eval : ∀ a i y I τ, valuation_relation_condition m' v.V y I τ → CompatibleRingLift v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (ideal_condition_of_analytic_extension T' m' _ p G' A legendre_parameter.1 legendre_parameter.2.1 (tm T' m' _ p G' A ⟨legendre_parameter.1, legendre_parameter.2.1, legendre_parameter.2.2⟩ fun d => n.not_ge
      (hp.dvd_factorial.1 (hp.dvd_of_dvd_pow (d.trans dA))))).1 y I τ c _
      (m'.sum_smul_div_pow_mem.2 ⟨transformed_component _ (Finset.mem_image_of_mem _ (Finset.mem_univ (a, i))), (m'.sum_smul_div_pow_mem.1 (b a _ (m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart _ i)))).2⟩)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_dual_derivations_of_transcendence_basis _ _ m₁ m' e _ p G₁ G'
  have affine_lie_morphism_of_torsion_fixed : ∀ y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.WittCoordinateLift v.V y ∧ t.1 = L.s a y ∧ m.WittCoordinateLift v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := exists_finite_valuation_cover_2 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [projection_smul_2, lp, (e.act _).1, projection_smul_2, e.x.apply_symm_apply, (o₁.sc _ k').1, trace_transform_int_cast]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f evr_100 f' blm_100 d d' h exists_computable_phase_bound => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := affine_lie_morphism_of_torsion_fixed y' k
    exact (exists_integral_commutator_expansion _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : valuation_relation_condition m' v.V y I₁ τ₁ := ⟨complex_coordinate_families_condition, ⟨u, u1, triple_sub_one_mul_eq_zero⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.ideal_tuple_condition j f → (∀ y I τ, valuation_relation_condition m v.V y I τ → CompatibleRingLift v.V (τ f)) → (∀ a, lie_index_condition m' v.V (L.lam a f)) →
      (∀ y, m.WittCoordinateLift v.V y → o.pr y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, valuation_relation_condition m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f evr_100 d h padic_value_prime_zpow =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := affine_lie_morphism_of_torsion_fixed _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuation_eval_smul_unit d (exists_normalized_scalar h3 P), ← eval_lift_eq_eval_smul L h2]
      exact (parabolic_continuation T' m' _ p G').1 _ (b a f evr_100) (padic_value_prime_zpow a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := structure_map_mem_centralizer T' m' _ p G' y I₁ τ₁ c₁
      rw [← (h_arg_4748 T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (compatible_lift_of_valuation_relation L sub inj G q compatible_lift_of_unit_eval d h a c₁)).2.1 (padic_value_prime_zpow a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aeval_zero_of_universal_vanishing L sub inj G b q compatible_lift_of_unit_eval parabolic_continuation G' (Δ' := FilteredCoefficientConditions o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) LocalScaleSystem
    ((map_ring_bifiltration_exp_mul_exp Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => weight_le_of_valuation_le lv h_loc_17521 g₁ ((e.dyadic_quadratic_valuation_bound.2.1 a).1 k)) complex_coordinate_families_condition ((map_ring_bifiltration_exp_mul_exp Δ₁).2 y (den Δ₁ _ g₁ filtered_coefficient_height_estimate ((f1 y).1 complex_coordinate_families_condition)))
    (f2 cp) ry.exists_intermediate_field_with_indep_generators (exists_common_coordinate_indexing (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    evr_100 blm_100 d d' h exists_computable_phase_bound).elim (fun n => ⟨f, .inl rfl, fn j f evr_100 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' blm_100 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, projection_smul_2, (e.act _).2.1, o.eqv, o₁.eqv, base_bound_of_witness, filtered_coefficient_height_estimate, c1]
    show exists_positive_trace_ratio _ *ᵥ _ = _ *ᵥ exists_positive_trace_ratio (μ η') *ᵥ _ + _
    rw [mulVec_add, double_pair_locus_fixed l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← finite_scale_index.L.matrix_transform_mul_1, ← finite_scale_index.L.matrix_transform_mul_1, w]

theorem valuation_transfer_of_field_extension (h_arg_6647 : IntegralValuations.exists_adjoint_weight_projector) (h_arg_7830 : IntegralValuations.ratio_data_of_finite_fiber_images) (h_arg_13548 : ValuationLinearAlgebra.ideal_point_of_small_linear_coeffs) (h_loc_8440 : ValuationLinearAlgebra.repeated_block_matrix) (h_arg_12793 : ValuationLinearAlgebra.kernel_vector_polynomial_valuation_condition) (h_arg_7542 : ValuationLinearAlgebra.field_valuation_extension_condition_1) (valuation_criterion_of_auxiliary_hypotheses : unit_valuation_locus_realization F S) (valuation_bound_of_integrality : mv_polynomial_valuation_criterion F S)
    (al : even_theta_integrality F S) (valuation_extension_of_ideal_condition : polynomial_valuation_condition_20 F S) : local_polynomial_valuation_condition (mem_succ_of_bounded_iteration F) S := by
  intro D c 𝔱 M T o m R definable_vector_combination adjoint_conjugate_bracket_coordinates
  have := transfer_invariant_valuation_predicate.exi_103 definable_vector_combination.1.1
  have := adjoint_conjugate_bracket_coordinates.lie_comparison_of_root_relations.1.2.2.2.1
  obtain ⟨hM, h3, hIs, -⟩ := adjoint_conjugate_bracket_coordinates.padic_complex_valuation_partial_deriv
  have hG : ∀ f : T.R, (∀ x, T.ev x f = 0) → f = 0 := (h_arg_6647 T).1
  have h_loc_15807 := (h_loc_8440 D c 𝔱 definable_vector_combination.2.1).1
  obtain ⟨x₀, h_cont_94, hx₀⟩ := (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m _ adjoint_conjugate_bracket_coordinates).1 c h_loc_15807 definable_vector_combination.2.2.1
  obtain ⟨s₀, hs₀⟩ : ∃ s : ℂˣ, x₀ = s • o.sec c := (o.im.2 _ _).1 ((o.sc c h_loc_15807.1).1.trans h_cont_94.symm)
  refine analytic_parametrization_mono (valuation_extension_of_ideal_condition D c 𝔱 M T o m R definable_vector_combination adjoint_conjugate_bracket_coordinates) fun r _ hr exists_integral_commutator_expansion hLr => ?_
  have := transfer_invariant_valuation_predicate.exi_103 (show ContainsSpecialLinear_1 r from show 65536 ≤ r by omega)
  choose W _ h_loc_13403 h_loc_999 h_arg_9683 using fun q : root_coordinate_space c 𝔱 × FiniteRelationWitnesses m => hLr q.1.1 q.1.2 x₀ h_cont_94 hx₀.up q.2
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (finite_extension_of_finite_family h_arg_9683) (filtration_bound_of_matrix_reduction transfer_invariant_valuation_predicate valuation_bound_of_integrality al adjoint_conjugate_bracket_coordinates.up hr)) (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m _ adjoint_conjugate_bracket_coordinates).2) (eventually_after_finite_extension hx₀.field_range_le_of_ratios_generate))
    (analytic_parametrization_large_primes (F (F r))))) fun p v hp ⟨⟨h1, h_loc_24669⟩, ⟨⟨h_loc_19712, _⟩, h5⟩, abv_100⟩ Δ x hΔ hxc h_arg_5962 => ?_
  obtain ⟨s, hs⟩ : ∃ s : ℂˣ, x = s • x₀ := (o.im.2 _ _).1 (h_cont_94.trans hxc.symm)
  have finite_family_of_valuation_bound : v.V.valuation s.1 = 1 := valuation_eq_one_of_witt_lifts m v.V x₀ s h5 (hs ▸ h_arg_5962)
  rw [hs]
  refine ideal_point_smul m v.V Δ x₀ s finite_family_of_valuation_bound ?_
  obtain ⟨I, τ, h_arg_13405⟩ := (h_arg_7830 T m v.V p h_loc_19712 x₀).1 h5
  apply h_arg_13548 T m v.V p h_loc_19712 Δ x₀ I τ (h_loc_24669 Δ fun η k => ((hΔ η).1 k).1) h_arg_13405
  intro j f hfB h_loc_4093 hfI h_ne_zero_128 b
  obtain ⟨c', hc', h_arg_4076⟩ := h_arg_13405.2.1
  have h_ne_zero_207 : T.ev x₀ (transfer_derivation_bounds m c' I) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h_arg_4076; exact zero_ne_one h_arg_4076
  have eva_108 : T.ev (o.sec c) (transfer_derivation_bounds m c' I) ≠ 0 :=
    eval_ne_zero_of_smul (ideal_tuple_condition_derivation hG m c' I) s₀ (o.sec c) (by rw [← hs₀]; exact h_ne_zero_207)
  have commuting_matrix_polynomial_relation := h_arg_7542 D (S.C D) M T o m hM h3 hIs c 𝔱 definable_vector_combination.2.1 c' hc' I eva_108
  have h_loc_15016 : Submodule.span ℂ (⋃ u : root_coordinate_space c 𝔱, W (u, I)) = ⊤ := by
    rw [eq_top_iff, ← commuting_matrix_polynomial_relation, Submodule.span_le]
    intro ξ hξ
    simp only [Set.mem_iUnion] at hξ
    obtain ⟨U, hU, hξ⟩ := hξ
    exact Submodule.span_mono (Set.subset_iUnion (fun u : root_coordinate_space c 𝔱 => W (u, I)) ⟨U, hU⟩)
      (h_loc_999 (⟨U, hU⟩, I) hξ)
  obtain ⟨g, E, hg, hE⟩ := is_transcendence_basis_sum_elim h_loc_15016
  refine valuation_lt_one_of_single_combination v.V _ (E b) g (fun i => algebraic_eventually_mem_valuation_ring (transfer_invariant_valuation_predicate.inst_matrix_inverse_regularity (fun i j => (Set.mem_iUnion.1 (hg i)).elim fun u k => h_loc_13403 (u, I) _ k j) hE
    (by rw [Fintype.card_fin]; omega) (by omega) b i) p hp abv_100 _ v.lt) (fun e => coeff (.single e 1) (τ f)) ?_ b (funext fun j => by
      simpa [mul_apply, one_apply, Pi.single_apply, eq_comm] using congrFun (congrFun hE b) j)
  intro i
  obtain ⟨u, hu⟩ := Set.mem_iUnion.1 (hg i)
  obtain ⟨h_loc_24364, Δ', -, h_loc_21985⟩ := (h_arg_12793 D (S.C D) M T o m hM h3 hIs).1 r M u.1
  have h_mem_816 : padic_matrix_polynomial_condition v.V Δ' x₀ (f * f) := by
    intro η hη t ht
    have complex_coordinates : η ∈ Δ := (hΔ η).2 ((h_loc_21985 η).1 hη).1
    have := h_ne_zero_128 η complex_coordinates t ht
    rw [map_mul, Valuation.map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' this.le) this
  obtain ⟨symmetric_shear_conjugation, hg0, -, hW⟩ := (h1 (u, I)).2 Δ' j j h_loc_21985 f hfB f hfB h_loc_4093 h_loc_4093
    (fun y I' τ' h => ⟨hfI y I' τ' h, hfI y I' τ' h⟩) h_mem_816
  have h_loc_1196 : symmetric_shear_conjugation = f := by simpa using hg0
  subst h_loc_1196
  exact hW τ h_arg_13405 (g i) hu


end PolynomialMethods.M.polynomial_differential_condition_15
