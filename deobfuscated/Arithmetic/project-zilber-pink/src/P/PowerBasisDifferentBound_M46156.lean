import P.ExistsFractionOfAdjoinEq_M55812

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.RankedValueSpace.Y
open Matrix K A MvPowerSeries IsLocalRing
open BoundedLieFiltration (map_aeval_matrix eval_fixed_of_mem analytic_at_det_of_entries siegel_arithmetic_action_mul one_action_witt_lift induced_homology_map exists_leibniz_correction exists_nonzero_product_inv_mem map_weighted_eval_sum_iff map_canonical_polynomial)
open MonotoneOrbitBounds hiding adjoin_eq_top_of_cover
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p N M L : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {P Q U U' : WittCoordinateLift e} {h : transform_compatible e.s.N e.K} {r : BoundedProductRing e.toLoc}
  {G k k' : transform_compatible e.s.N (BasePointFreeForms 1 e.W)} {c c' : AnalyticLocalSection e.w 𝒞 e.s 3} {y : complex_coordinate_condition D.n ℝ} {α β : transform_compatible D.n ℚ} {F F' : OrthogonalTripotentDecomposition e}
theorem eq_of_transformed_eq (not_countable_image_ball : E.UnitRatioConditions D) (f : integral_matrix_polynomial_bound.Frame e.s y F) (q : F * intermediate_field_of_polynomial_hypotheses α = F * intermediate_field_of_polynomial_hypotheses β) : α = β := Matrix.ext fun i j =>
  sub_eq_zero.1 (congrFun (not_countable_image_ball (fun i => α i j - β i j) fun y' m => funext fun l => Complex.ofReal_eq_zero.1 (congrFun (by
    rw [L.complexify_mul_vec_1, ← L.ad_complexification]
    refine (f.2.2.1 _).1 (funext fun a => ?_) y' m
    simpa [mulVec, dotProduct, mul_apply, finite_scale_index.block_mem_lie_algebra_iff, cartier_operator_of_perfect_field, mul_sub, sub_eq_zero] using congrFun₂ q a j : finite_scale_index.block_mem_lie_algebra_iff _ = 0) l)) i)
theorem over_implies_bifiltration {a : AnalyticLocalSection e.w 𝒞 e.s L} {η g} (o : integral_matrix_polynomial_bound.Over a c η g α) : valuation_transform_condition e.H ⊤ g.1 ∧ RingBifiltration e.H e.μ g.1 :=
  ⟨⟨⟨g.isUnit, fun x => by simpa [e.hH.2.1] using o.2.2.1 x⟩, fun _ _ _ => trivial⟩, fun i j l => o.2.1 i j (by
    have := e.hH.2.2 i
    have := e.hH.2.2 j
    rw [Fin.lt_def]; omega)⟩
theorem lift (m : c ∈ e.𝒜 3) (q : M.Coprime p) {x} (o : c.power_series_evaluation_condition x y F) :
    ∃ a ∈ e.𝒜 (3 * M ^ 2), ∃ x' η g, (∃ F, a.power_series_evaluation_condition x' y F) ∧ RingHom.comp x' η = x ∧ integral_matrix_polynomial_bound.Over a c η g 1 :=
  e.integral_matrix_bound_data.exists_pullback_evaluation 1 M 1 y c m x F (Nat.coprime_one_left p) q
    (weighted_pullback_self (Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using q))) (mem_domain_of_admissible (integral_condition_of_series_eval o)) ((trace_one_ne_zero_of_finite_extension y).symm ▸ o)
theorem pow_100 (h3 : 3 < p) (q : M.Coprime p) {a : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} {x₀ x z F₀ F₁} (u : CompatibleValuationFamily P U) (polynomial_degree_bound_1 : P.a ∈ exists_subgroup_matrix_decomposition D p 3)
    (h_loc_11046 : U.a ∈ exists_subgroup_matrix_decomposition D p 3) (h_loc_18639 : a.power_series_evaluation_condition x₀ P.y F₀) (o : a.power_series_evaluation_condition x y F₁) (n : IsBoundedIndependentPresentation x₀ x) (s : c.power_series_evaluation_condition z y F) (s' : c.power_series_evaluation_condition z U.y F') :
    ∃ γ ∈ D.norm_kronecker_eq_mul 3, U.y = trdeg_of_independent_coordinate_polynomials (inv_height_bound_iff_mul_mem γ) y ∧ F' * intermediate_field_of_polynomial_hypotheses (inv_height_bound_iff_mul_mem γ) = F ∧ matrix_congruent_at_level (3 * M) (skew_adjoint_of_hermitian_contraction p (inv_height_bound_iff_mul_mem γ) * P.a) U.a := by
  obtain ⟨γ, g, v, w⟩ := ((c.fr _ _ _ s).2.2 _ _).1 s'
  obtain ⟨γ', g', v', w'⟩ := local_pair_of_subgroup h3 u BoundedThetaHom.exists_root_reflection_matrix BoundedThetaHom.exists_root_reflection_matrix polynomial_degree_bound_1 h_loc_11046 M
    (Nat.pos_of_ne_zero fun z => (prod_vars_is_homogeneous (p := p)).ne_one (by simpa [z] using q)) q
  exact ⟨γ, g, v.trans (matrix_action_eq_arithmetic_action _ _).symm, (complex_matrix_eq_int_cast γ).symm ▸ w, conjugate_period_lattice_trans (conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv polynomial_degree_bound_1)
    (inertia_action_of_finite_order e q g g' (germ_expression_trans e q (germ_bound_arithmetic_action e q g (theta_level_comparison h_loc_18639 o n)) (germ_expression_bound_transport (v ▸ v'))))) w'⟩
variable (E : AdicFiberLiftingHypotheses e) (zero_free_polydisc_iff_ring_bifiltration : prime_ideal_condition_5) {ideal_bound_of_congruent_lifts : matrix_ideal_hypothesis} (abs_sum_le_of_forall_le : local_basis_condition ideal_bound_of_congruent_lifts e.toLoc) {ideal_bound_of_adic_lifting : differential_system_prime_ideal_lifting} (fd : matrix_algebra_property ideal_bound_of_adic_lifting e)
include E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le fd
theorem exists_prime_le_of_derivative_det_not_mem {a : AnalyticLocalSection e.w 𝒞 e.s (3 * M)} (map_tensor_action_1 : a ∈ e.𝒜 _) (m : c ∈ e.𝒜 3) {η g f f'} (o : integral_matrix_polynomial_bound.Over a c η g 1) (u : IsUnit h.det)
    (wn : differential_family_bound p e.H e.μ ⊤ G) (t : witt_matrix_compatibility c r P h G f k) (t' : witt_matrix_compatibility a r P h G f' k')
    (q : (e.ι.comp (constantCoeff.comp f')).comp η = e.ι.comp (constantCoeff.comp f)) : f'.comp η = f ∧ k' = k * g.1.map f' := by
  have z := zero_free_polydisc_iff_ring_bifiltration p 1 _ _ prod_vars_is_homogeneous E.coordinate_weight (has_lift E)
  have l := z.2.1 _ r.exists_uniform_valuation_bound_of_is_algebraic.1
  obtain ⟨k₁, rfl⟩ : ∃ k₁, k' = k₁ * g.1.map f' := ⟨_, (nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries (map_aeval_matrix (over_implies_bifiltration o).1 f'))).symm⟩
  obtain ⟨φ', l', evr_100, blm_100, G₂, def_100, par_102⟩ := ((fd _ _ a map_tensor_action_1 c m η g 1 1 (Nat.coprime_one_left p) orbit_approximation_even_scale o _ f').1 _ G k₁ z.2.2.1 l).1 t'.1
  obtain ⟨⟨φ, l₀, a1, a2, G₁, a3, le_one_sub_inv_mul⟩, F, s, w⟩ := t
  obtain ⟨F', s', w'⟩ := t'.2
  have s₁ := power_series_evaluation_comp E.binary_cubic_covariant_holds (Dvd.intro M rfl) o s'
  rw [q] at s₁
  rw [w, power_series_evaluation_unique E.binary_cubic_covariant_holds dvd_rfl s s₁, ← Matrix.mul_assoc] at w'
  have w₁ : h * bounded_weighted_family_estimate e (k.map constantCoeff) * bounded_weighted_family_estimate e ((g.1.map f').map constantCoeff) = h * bounded_weighted_family_estimate e ((k₁ * g.1.map f').map constantCoeff) :=
    matrix_base_change_injective ((map_mul _ _ _).trans (mul_right_cancel_of_evaluation s' w'))
  rw [Matrix.mul_assoc, ← map_mul, Matrix.map_mul] at w₁
  have com_109 := (map_aeval_matrix (map_aeval_matrix (over_implies_bifiltration o).1 f') constantCoeff).1.1.mul_right_cancel (eq_of_weighted_matrix_eq (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel w₁))
  have q₀ : constantCoeff.comp (f'.comp η) = constantCoeff.comp f :=
    RingHom.ext fun x => Subtype.ext (Subtype.ext (congrArg Subtype.val (RingHom.congr_fun q x) :))
  have v := block_mem_lie_algebra_iff zero_free_polydisc_iff_ring_bifiltration prod_vars_is_homogeneous r.exists_uniform_valuation_bound_of_is_algebraic.1
  have one := (E.K ⊤).tendsto_of_flat_valuation_transfer (affine_relations_of_lift e m l₀) E.deriv_eval_eq_sum_linear_coeff_mul_deriv (constantCoeff.comp f)
  have := (abs_sum_le_of_forall_le ⊤ _ _ _ (affine_relations_of_lift e m l₀) _ _ _ r.φ₁ _ _ G _ r.exists_uniform_valuation_bound_of_is_algebraic.1 (witt_constant_coeff_1 E zero_free_polydisc_iff_ring_bifiltration) (controlled_fiber_map_base_change a3 _ v) wn (map_aeval_matrix a1 _) (map_of_intertwining le_one_sub_inv_mul _ v)).unique
    (y₁ := (f'.comp η, k₁)) (y₂ := (f, k)) ⟨evr_100, blm_100, ⟨G₂, controlled_fiber_of_oscillation e (E.K ⊤) m l' l₀ z.2.2.1 l def_100, par_102⟩, 1, q₀.symm ▸ one,
      (Matrix.mul_one _).trans com_109.symm⟩ ⟨a1, a2, ⟨G₁, a3, le_one_sub_inv_mul⟩, 1, one, Matrix.mul_one _⟩
  exact ⟨congrArg Prod.fst this, congrArg (·.2 * g.1.map f') this⟩
theorem hom_congruence_of_trace_nondegenerate {etale_section_comparison : prime_ideal_reduction_condition} (rc : matrix_algebra_property etale_section_comparison e) {valuation_eq_one_and_power_bound : ideal_reduction_condition} (real_imag_entry_realizations : matrix_algebra_property valuation_eq_one_and_power_bound e) {exists_local_automorphic_expansion : subspace_weight_under_matrix_action} (exists_integral_regular_representation : matrix_algebra_property exists_local_automorphic_expansion e) (ψ : LaurentSeriesSpecialization e) (𝔟 : period_map_absolute_value_bound r N)
    (q : M.Coprime p) (st : 𝔟.RationalBoxApproximation P Q) (polynomial_degree_bound_1 : P.a ∈ exists_subgroup_matrix_decomposition D p 3) (h_loc_16070 : Q.a ∈ exists_subgroup_matrix_decomposition D p 3) (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {f f'}
    (pr : Pair p e.H e.μ ⊤ r.φ₁ (2 * N) 𝔟.G (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N))
    (t : witt_matrix_compatibility c r P 𝔟.h 𝔟.G f k) (t' : witt_matrix_compatibility c' r Q (e.twisted_mul_iterate 𝔟.b N 𝔟.h') (𝔟.G'.map (r.φ₁ ^ N : _ →+* _)) f' k') {j d : ℕ}
    (chart_linear_comp_eq_transition : r.idempotent_transform_condition ⊤ j (coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N)) (le : 2 * j ≤ d) {i : BasePointFreeForms 1 e.W →+* r.A d} {u π : r.A d} (hi : (r.A d).subtype.comp i = r.ι)
    (hu : u.1 = p * r.τ⁻¹.1 ^ d) (hπ : π.1 = p * r.τ⁻¹.1 ^ j) (pd : BoundedMatrixComparison p (Ideal.span {u}) π) {x Y}
    (dyadic_quadratic_valuation_bound : dist_le_of_observable_family_close (Ideal.span {π}) (i.comp f') x) (ty : matrix_lift_condition c' (Ideal.span {u}) (i.comp f') x Y)
    (fl : RingBifiltration e.H e.μ (Y * (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N * k).map i)) {s ev} (v : r.IntegralMatrixHypotheses d s ev)
    (n : dist_le_of_observable_family_close (Ideal.span {s}) (e.ι.comp constantCoeff) (ev.comp i)) (n' : ev π ∈ Ideal.span {s}) (exists_uniform_power_eq : CompatibleValuationFamily P U) (h_loc_2625 : CompatibleValuationFamily Q U')
    (h_loc_11046 : U.a ∈ exists_subgroup_matrix_decomposition D p 3) (h_arg_7396 : U'.a ∈ exists_subgroup_matrix_decomposition D p 3) (o : c.power_series_evaluation_condition (ev.comp (i.comp f)) U.y F) (o' : c'.power_series_evaluation_condition (ev.comp x) U'.y F') :
    ∃ α, WeightedPullbackData D D (p ^ (2 * N)) α ∧ U'.y = trdeg_of_independent_coordinate_polynomials α U.y ∧ matrix_congruent_at_level (3 * M ^ 2) (skew_adjoint_of_hermitian_contraction p α * U.a) U'.a ∧
      (p : ℂ) ^ (2 * N) • (F' * intermediate_field_of_polynomial_hypotheses α) = commuting_span_involution_bound e ((Y * (k'⁻¹ * coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N * k).map i).map ev) * F := by
  have h3 := E.binary_cubic_covariant_holds
  have definable_formula_exists_arrays := q.pow_left 2
  have un : ∀ {P : WittCoordinateLift e} {h b}, DifferentialGeneratingSystem P h b → IsUnit h.det := fun {_ h _} ⟨k, _, _, w⟩ => isUnit_of_mul_isUnit_left (det_mul h k ▸ is_unit_det_of_mem_group w.1)
  obtain ⟨a, map_tensor_action_1, _, η, g, ⟨_, s1⟩, s2, exists_invariant_of_bounded_degree⟩ := t.2.elim fun _ w => lift m q w.1
  obtain ⟨a', ma', _, η', g', ⟨_, s1'⟩, s2', h_loc_9410⟩ := t'.2.elim fun _ w => lift m' q w.1
  obtain ⟨_, _, rfl, rfl, -, -, -, -, f₁, _, f₂, _, rfl, rfl, t₁, t₂, transcendence_basis_specialization_step⟩ := rc r ψ N 𝔟 M P Q q st.1 (st.2.2 M q) polynomial_degree_bound_1 h_loc_16070 a map_tensor_action_1 a' ma' _ _ _ _ s1 s1'
  obtain ⟨rfl, rfl⟩ := exists_prime_le_of_derivative_det_not_mem E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le fd map_tensor_action_1 m exists_invariant_of_bounded_degree (un st.1) pr.wn.1 t t₁ s2
  obtain ⟨rfl, rfl⟩ := exists_prime_le_of_derivative_det_not_mem E zero_free_polydisc_iff_ring_bifiltration abs_sum_le_of_forall_le fd ma' m' h_loc_9410 (un st.2.1) pr.wn.2 t' t₂ s2'
  obtain ⟨⟨_, -, a1, -⟩, -⟩ := t
  obtain ⟨⟨φ, l, a2, -⟩, -⟩ := t'
  obtain ⟨x', Y', md', ty', exists_local_orthogonal_decomposition, exi_200⟩ := real_imag_entry_realizations r ψ _ definable_formula_exists_arrays a map_tensor_action_1 a' ma' N _ _ _ _ _ _ j d transcendence_basis_specialization_step pr.up (by
    rintro _ (rfl | rfl)
    exacts [t₁.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩, t₂.1.elim fun _ w => ⟨w.2.1, w.2.2.1⟩]) chart_linear_comp_eq_transition le i u π hi hu hπ
  have integral_projection_criterion := fun {A : Type} [CommRing A] (x : a.R →+* A) => map_aeval_matrix (over_implies_bifiltration exists_invariant_of_bounded_degree).1 x
  have h_loc_18215 := fun {A : Type} [CommRing A] (x : a'.R →+* A) => map_aeval_matrix (over_implies_bifiltration h_loc_9410).1 x
  have f1 := (((exists_integral_regular_representation _ N a map_tensor_action_1 a' ma' _ _ _ _ _ _).2 exists_local_orthogonal_decomposition).2.1 r.matrix_bound_of_embedding_weights.1).2
  have weierstrass_invariants_and_torsion_mem := is_regular_det_of_prime_regular pd.1 (padic_subfield_map pr.up i)
  generalize coordinate_bounds_double_dim r.φ₁ 𝔟.G 𝔟.Γ N = Γ at *
  generalize hΘ : Y' * ((k' * g'.1.map f₂)⁻¹ * Γ * (k * g.1.map f₁)).map i = Θ at f1 exi_200
  have e1 : g'.1.map x' * Y' * g'⁻¹.1.map (i.comp f₂) * (k'⁻¹ * Γ * k).map i = g'.1.map x' * Θ * (g.1.map (i.comp f₁))⁻¹ := by
    rw [← hΘ, Matrix.mul_inv_rev, ← map_weighted_eval_sum_iff (analytic_at_det_of_entries (over_implies_bifiltration h_loc_9410).1), coe_units_inv]
    simp only [Matrix.map_mul, Matrix.mul_assoc]
    rw [show (g.1.map f₁).map i = g.1.map (i.comp f₁) from rfl, auxiliary_quartic_bounds (integral_projection_criterion _), Matrix.mul_one]
    rfl
  obtain ⟨rfl, rfl⟩ := lift_unique_of_jacobian (E.K ⊤) (affine_relations_of_lift e m' l) pd dyadic_quadratic_valuation_bound (fun w => md' (η' w)) (ty φ)
    ((fd _ _ a' ma' c' m' η' g' 1 1 (Nat.coprime_one_left p) orbit_approximation_even_scale h_loc_9410 _ _).2 _ _ _ _ pd md' ty' φ) fl
    (e1 ▸ exists_leibniz_correction (exists_leibniz_correction (induced_homology_map (over_implies_bifiltration h_loc_9410).2 _) fun a b l => Subtype.ext (f1 a b l)) (exists_nonzero_product_inv_mem (induced_homology_map (over_implies_bifiltration exists_invariant_of_bounded_degree).2 _) (analytic_at_det_of_entries (integral_projection_criterion _)))) (by
      rw [Matrix.map_mul, Matrix.map_mul, det_mul, det_mul]
      exact ((analytic_at_det_of_entries (map_aeval_matrix (eval_fixed_of_mem a2) i)).isRegular.mul weierstrass_invariants_and_torsion_mem).mul (analytic_at_det_of_entries (map_aeval_matrix a1 i)).isRegular)
  obtain ⟨α, y, hk, cg, F₁, F₂, o₁, o₂, w⟩ := exi_200 s ev v
  obtain ⟨γ, g1, mixed_anticommutator_eq_scaled_delta, tez_100, c1⟩ := pow_100 h3 definable_formula_exists_arrays exists_uniform_power_eq polynomial_degree_bound_1 h_loc_11046 s1 o₁ (valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds v.1 fun w => n (f₁ w))) (power_series_evaluation_comp h3 (Dvd.intro _ rfl) exists_invariant_of_bounded_degree o₁) o
  obtain ⟨γ', g2, y2, twm_100, c2⟩ := pow_100 h3 definable_formula_exists_arrays h_loc_2625 h_loc_16070 h_arg_7396 s1' o₂ (valuation_sub_lt_one_iff.1 (valuation_sub_lt_one_of_analytic_matrix_bounds v.1 (weighted_partial_coeff_matrix (fun w => n (f₂ w)) (map_derivation_det ev md' n'))))
    (power_series_evaluation_comp h3 (Dvd.intro _ rfl) h_loc_9410 o₂) o'
  have lift_compatibility_of_intertwining := exists_intertwining_congruence_element g1
  refine ⟨inv_height_bound_iff_mul_mem γ' * (α * (inv_height_bound_iff_mul_mem γ)⁻¹), by simpa using weighted_pullback_comp (exists_intertwining_congruence_element g2) (weighted_pullback_comp hk (exists_left_inverse_pullback lift_compatibility_of_intertwining)),
    by rw [y2, mixed_anticommutator_eq_scaled_delta, ← action_iff_mul_action, ← action_iff_mul_action, Matrix.mul_assoc, Matrix.mul_assoc, inv_mul_of_weighted_pullback lift_compatibility_of_intertwining, Matrix.mul_one], ?_, ?_⟩
  · have curve_point_vanishing_of_fiber_hypotheses := valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ⁻¹) (is_symm_congr c1)
    have integer_ring_criterion_of_saturation := conjugate_period_lattice_of_intertwining (fun _ => cartier_operator_and_inv polynomial_degree_bound_1) cg
    rw [inv_transform_mul_transform_mul_cancel] at curve_point_vanishing_of_fiber_hypotheses
    rw [mul_assoc, inv_mul_of_mem_fiber h3 polynomial_degree_bound_1.1, mul_one] at integer_ring_criterion_of_saturation
    rw [local_matrix_map_mul, local_matrix_map_mul, matrix_mul_inv_and_inv_mul, mul_assoc, mul_assoc]
    exact conjugate_period_lattice_trans (valuation_relation_mul_left (fun _ => cartier_operator_of_transform γ') (conjugate_period_lattice_trans (valuation_relation_mul_left (fun b => (valuation_condition_iff_cartier_1.1 cg b).cartier_of_sub (padic_inv_norm_le_of_dvd b _)
      (cartier_operator_and_inv (mul_mem_matrix_set h_loc_16070 (inv_mem_matrix_set h3 polynomial_degree_bound_1)))) curve_point_vanishing_of_fiber_hypotheses) integer_ring_criterion_of_saturation)) c2
  rw [e1, ← Matrix.mul_one F, ← pullback_factor_mul_inv lift_compatibility_of_intertwining, ← Matrix.mul_assoc F, tez_100, matrix_lift_mul_2, matrix_lift_mul_2, ← Matrix.mul_assoc F', twm_100, Matrix.mul_assoc,
    ← Matrix.mul_assoc F₂, ← Matrix.mul_smul, ← Matrix.smul_mul, w, ← Matrix.mul_assoc (commuting_span_involution_bound e _), ← Matrix.mul_assoc (commuting_span_involution_bound e _),
    show (g.1.map (ev.comp (i.comp f₁))).map e.w.V.subtype = commuting_span_involution_bound e ((g.1.map (i.comp f₁)).map ev) from rfl, ← map_mul,
    ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (analytic_at_det_of_entries (integral_projection_criterion _)), Matrix.map_mul, map_mul]
  simp only [Matrix.mul_assoc]
  rfl

end finite_scale_index.RankedValueSpace.Y
