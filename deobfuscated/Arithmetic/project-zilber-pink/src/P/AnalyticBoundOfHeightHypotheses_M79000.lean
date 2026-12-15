import P.SpecializeAtVanishingParameter_M97802
import P.CombinedCoordinatesMemRange_M68637
import P.DerivationComparisonOfTranscendenceBas_M65828

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.G
open Matrix MvPolynomial Filter Topology Metric finite_scale_index ArithmeticMatrix.A PeriodDomainRepresentation
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators exists_valuation_comparison_family Closed_1 matrix_domain_condition)
open is_admissible_matrix (ThresholdIndexedPath.mono ThresholdIndexedPath.eve_100)
open finite_scale_index.G (generator_of_polynomial_representation hom div_eq_of_sub_lt_inv_sq analytic_at_aeval)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem exists_cone_coordinates_1 (exists_congruent_lift_of_small_coordinates : finite_scale_index.G.is_admissible_selector) {D : IsHypersurfacePresentation} {M : ℕ} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (b : D.Base M θ 𝒯)
    (c : holds_after_finite_extension.HomogeneousConePresentation D) {y₁} (hy : y₁ ∈ D.X) : ∃ (c₀ : κ) (k : ℕ) (h : MvPolynomial κ ℂ), h.IsHomogeneous k ∧ eval (θ y₁) h ≠ 0 ∧
      (∀ i, AnalyticOnNhd ℂ (fun v => θ (c.pt v) i) c.Ω) ∧ (∀ y ∈ D.X, eval (θ y) h ≠ 0 → θ y c₀ ≠ 0) ∧
      ScaledLaurentMonomialData {v ∈ c.Ω | eval (θ (c.pt v)) h ≠ 0} (fun v => exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) (fun v => D.exi_101 (c.pt v)) (D.exi_101 D.y₀) 1 := by
  obtain ⟨c₀, k, h, H, prepend_coordinate_pair, a, B, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := exists_congruent_lift_of_small_coordinates D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b c y₁ hy
  refine ⟨c₀, k, h, g1, g2, lift_compatibility_of_intertwining, fun y u v => ?_, isOpen_iff_mem_nhds.2 fun v u => Eventually.and (c.op.1.mem_nhds u.1)
    ((analytic_at_aeval (γ := fun v => θ (c.pt v)) (fun i => lift_compatibility_of_intertwining i v u.1) h).continuousAt.eventually_ne u.2), _, inferInstance, some,
    fun v => generator_of_polynomial_representation θ c₀ h (c.pt v), H, prepend_coordinate_pair, a, B, fun z u => ?_, fun v u => ?_⟩
  · have := polynomial_bound_of_joint_filtration _ (c.bij.2 y u).1
    rw [(c.bij.2 y u).2.1] at this
    exact (this v).1
  · obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ := level_subgroup_of_matrix_and_polynomial z fun f x => u f fun v m => x _ (c.bij.1 v m.1).1 m.2
    rw [← (c.bij.2 y mixed_anticommutator_eq_scaled_delta).2.1] at y2 h_le_4472
    exact ⟨_, ⟨(c.bij.2 y mixed_anticommutator_eq_scaled_delta).1, y2⟩, h_le_4472⟩
  obtain ⟨x0, x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := polynomial_bound_of_joint_filtration v u.1 u.2
  have r := fun i => (lift_compatibility_of_intertwining i v u.1).div (lift_compatibility_of_intertwining c₀ v u.1) x0
  exact ⟨⟨rfl, cubic_parameter_bound, delta_le_initial_mul_pow_two, (one_mul _).trans (mul_one _).symm⟩, fun o => o.rec ((analytic_at_aeval (γ := fun v => exists_intermediate_field_with_indep_generators θ c₀ (c.pt v)) r h).inv
    (show eval _ h ≠ 0 by rw [div_eq_of_sub_lt_inv_sq, hom g1]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero x0)) u.2)) r, x1, deformed_anticommutator, differential_criterion_of_chordal_bounds⟩
theorem countable_rational_submodules {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] [Countable V] : Countable (Submodule ℚ V) :=
  Function.Surjective.countable (f := fun s : Finset V => Submodule.span ℚ (s : Set V)) fun U => IsNoetherian.noetherian U

theorem analytic_bound_of_height_hypotheses (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (j : SiegelAnalyticHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (atlas : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_12) (analytic_extension_theorem : finite_scale_index.G.analytic_extension_condition_55) (height_bound_of_valuation_bounds : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2)
    (exi_119 : relation_witness_polynomial_condition) (period_lattice_transform : arithmetic_height_compatibility) (al : arithmetic_polynomial_degree_condition_2) (wei_121 : infinite_place_bound_condition_2) (rel : theta_uniformity) (as : indexed_infinite_place_condition_1) : global_valuation_condition_6 := fun g =>
  ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (period_lattice_transform g) (uniform_matrix_estimate_of_arithmetic a polynomial_bound_of_canonical_heights period_lattice_transform al g)) (ThresholdIndexedPath.eve_100 (wei_121 g) (derivation_comparison_of_transcendence_basis a y rel g))) (ThresholdIndexedPath.eve_100 (ThresholdIndexedPath.eve_100 (as g) (atlas g))
    (ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (a.b.admissible_submodule_condition_1 g)))) fun M m0 ⟨⟨⟨period_lattice_transform, al⟩, wei_121, rel⟩, ⟨as, atlas⟩, ⟨c, h_arg_1246, g_of_lefschetz_and_symmetric_operators⟩, mu⟩ r _ _ h3 B κ _ θ 𝒯 b V hV => by
  obtain ⟨𝒟⟩ := mu r ⊥ fun S u => by rw [show S = 0 from u]; exact isSymm_zero
  obtain ⟨⟨h_arg_14064, local_congruence_of_intertwining⟩, q, -⟩ := period_lattice_transform r _ 𝒟 h3 B κ θ 𝒯 b
  have exists_diagonalizing_matrix : ∀ p ∈ B.X r, ∀ z ∈ analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g ⊥, ⊥) p, z = p := fun p hp z v => by
    obtain ⟨v1, v2⟩ := (mem_product_bottom_iff a polynomial_bound_of_canonical_heights 𝒟.symm hp).1 v
    obtain ⟨S, s1, s2⟩ := (((a.l.module_condition_1 g r).2.2 _ hp.1).2.2.2.2.2 _ 𝒟.symm).2.2.2.le v1
    exact Prod.ext (by rw [s2, show S = 0 by simpa [is_admissible_matrix.extend_matrix_subspace] using s1]; simp [is_admissible_matrix.idempotent_glue_mul]) v2
  have e : Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = Closed_1 (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := funext fun W => propext
    (((q ⊤).1 W).trans (and_iff_left_of_imp fun c p u z v => (exists_diagonalizing_matrix p (is_admissible_matrix.N.closed_subset c u) z v).symm ▸ u))
  have e1 : matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) = matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ)) := by unfold SiegelGeometry.F.matrix_domain_condition; rw [e]
  obtain ⟨tez_100, twm_100⟩ := wei_121 r _ 𝒟 h3 B κ θ 𝒯 b
  rw [SiegelGeometry.F.zilber_pink_height_bound_2, e1] at tez_100
  rw [e, e1] at twm_100
  obtain ⟨G, -⟩ := valuation_condition_of_height_and_analytic a x j g r M M B 1
  have : ∀ l : B.L r, ∃ m, ∀ z, lie_subspace_compatible l z → dyadic_quadratic_valuation_bound l z = m := fun l => (em (∃ z, lie_subspace_compatible l z)).elim
    (fun ⟨z, n⟩ => ⟨_, fun _ n' => canonical_height_box_estimate a polynomial_bound_of_canonical_heights n' n⟩) fun n => ⟨0, fun z u => (n ⟨z, u⟩).elim⟩
  choose mU hU using this
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℚ) := inferInstanceAs (Countable (_ → _ → ℚ))
  have := @countable_rational_submodules
  have : Countable (SiegelGeometry.Lie (g + r)) := (LieSubalgebra.toSubmodule_injective).countable
  obtain ⟨-, -, 𝓗, hH, -, -, co, -⟩ := a.homogeneous_relation_matrix g r
  refine countable_coordinate_family_bound a.G.f.complex_norm_data a.G.f.siegel_field a.G.f.siegel_finiteness a.G.f.symplectic_shift a.G.f.siegel_polynomial_condition_4 analytic_extension_theorem (pl := elimination_ideal) (π := elimination_ideal (0, B.D.y₀)) (ε := fromBlocks 1 0 0 0) (mU := mU)
    (period_function_space_2 := period_function_space_2 M ⊥) (lie_subspace_compatible := lie_subspace_compatible) (ws := analytic_sequence_of_auxiliary_hypotheses) (mem_of_iterate_smul_relation := mem_of_iterate_smul_relation M) (Ω := G.exists_iterate_stable_prime_subset.X) (pt := G.field_range_le_of_ratios_generate) local_congruence_of_intertwining
    (fun S => exists₂_congr fun l z => and_congr_right fun _ => and_iff_right (doubled_bot_le a _)) tez_100 twm_100
    (fun l z n => hU l z n ▸ al r _ 𝒟 h3 B κ θ 𝒯 b l z n) (rel r _ 𝒟 h3 B κ θ 𝒯 b)
    ⟨_, fun p hp => ⟨((l1 g r B).1 ⊥ 𝒟.symm p hp).2.1, ?_⟩⟩ (fun _ _ => mem_orbit_closure_of_mem) (fun l p => (Set.countable_range
      fun t : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.D.n => aeval_preserves_congruence t.1 t.2 p).mono fun z u => ?_) G.op (fun _ => combined_coordinates_mem_range G)
    (fun i v u => (analytic_at_comp_reindex _ (((hH _).1 (co M i.1)).1 _ u.1)).mul (analytic_at_comp_reindex _ ((exists_cone_coordinates_1 x.exists_congruent_lift_of_small_coordinates m0 h3 b G.c holds_after_finite_extension.NaturalScalarFamilyCondition.base_point_mem_1).elim
      fun _ ⟨_, _, h⟩ => h.2.2.1 i.2 _ u.2))) (fun y₁ hy => ?_) (fun W W' c₀ l z hW hW' exists_bezout_on_zero_locus h0 n local_orbit_comparison => ?_)
    (fun c₀ β Q n hβ hQ rk cl ne => ?_) hV
  · rintro _ ⟨γ, c1, δ, c2, z, curve_point_vanishing_of_fiber_hypotheses, rfl⟩
    obtain rfl := exists_diagonalizing_matrix p hp z curve_point_vanishing_of_fiber_hypotheses
    obtain ⟨_, -, -, m, -⟩ := (height_bound_of_valuation_bounds g r B).1 γ (is_admissible_matrix.germ_computable_of_mem a.l c1) δ (generated_le_of_subset x.lv _ h3 c2)
    obtain ⟨s, s0, d1⟩ := (((a.b.adm_100 g r M c _ g_of_lefschetz_and_symmetric_operators).mem γ).1 c1).2 _ hp.1
    obtain ⟨s', s1, d2⟩ := (b.sep _ hp.2 _ (m z hp).1.2).2 ⟨δ, c2, rfl⟩
    exact ⟨(m z hp).1, s * s', mul_ne_zero s0 s1, funext fun i =>
      (congrArg₂ (· * ·) (congrFun d1 i.1) (congrFun d2 i.2)).trans (mul_mul_mul_comm _ _ _ _)⟩
  · obtain ⟨_, rfl, ⟨γ, -, δ, -, _, rfl, e⟩, -⟩ := exists_mutual_orbit_representative a (Set.singleton_subset_iff.2 (L.mem_of_image_kernel u.1.1.1 u.1.2.1)) u.2
    exact ⟨(γ, δ), e.symm⟩
  · obtain ⟨⟨c₁, _⟩, n₁⟩ := Function.ne_iff.1 (local_congruence_of_intertwining.ne _ hy)
    replace n₁ := left_ne_zero_of_mul n₁
    obtain ⟨c₂, k, h, g1, g2, -, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := exists_cone_coordinates_1 x.exists_congruent_lift_of_small_coordinates m0 h3 b G.c hy.2
    obtain ⟨L, -, -, 𝒞, f, local_orbit_comparison⟩ := atlas r c₁
    have common_divisor_coordinates : ∀ z : B.P r, eval (exists_generators_with_coordinate_ratios (is_admissible_matrix.co M) θ z) (.X (c₁, c₂) * rename (c₁, ·) h) =
        is_admissible_matrix.co M z.1 c₁ * θ z.2 c₂ * (is_admissible_matrix.co M z.1 c₁ ^ k * eval (θ z.2) h) := fun z => by
      rw [map_mul, eval_X, eval_rename, ← hom g1]; rfl
    refine ⟨(c₁, c₂), _, _, (isHomogeneous_X ℂ (c₁, c₂)).mul (g1.rename_isHomogeneous (f := (c₁, ·))), (common_divisor_coordinates _).trans_ne
      (mul_ne_zero (mul_ne_zero n₁ (lift_compatibility_of_intertwining _ hy.2 g2)) (mul_ne_zero (pow_ne_zero _ n₁) g2)), fun z _ n => left_ne_zero_of_mul (common_divisor_coordinates z ▸ n), _,
      f.image fun Y => {v : holds_after_finite_extension.invariant_forms_submodule G.exists_iterate_stable_prime_subset | v ∘ .inl ∈ Y.U.Ω ∧ v ∘ .inr ∈ {v ∈ G.c.Ω | eval (θ (G.c.pt v)) h ≠ 0}}, fun v u n => ?_,
      Set.forall_mem_image.2 fun Y _ => ⟨fun v u => ⟨⟨Y.mu.mem _ u.1, u.2.1⟩, mul_ne_zero (Y.rat _ u.1).1
        (lift_compatibility_of_intertwining _ (G.c.bij.1 _ u.2.1).1 u.2.2)⟩, ?_⟩⟩
    · rw [common_divisor_coordinates] at n
      obtain ⟨Y, c1, c2⟩ := local_orbit_comparison _ u.1 (left_ne_zero_of_mul (left_ne_zero_of_mul n))
      exact ⟨_, ⟨Y, c1, rfl⟩, c2, u.2, right_ne_zero_of_mul (right_ne_zero_of_mul n)⟩
    · exact (congrArg (ScaledLaurentMonomialData _ · _ _ _) (funext fun v => funext fun k => div_mul_div_comm _ _ _ _)).mp ((differential_valuation_family_of_cone a j Y).witt_filtration_finset_prod level_subgroup_of_matrix_and_polynomial)
  · obtain ⟨l', z', c1, c2, curve_point_vanishing_of_fiber_hypotheses, i, s, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation⟩ := analytic_coordinate_estimate a x j height_bound_of_valuation_bounds exi_119 g_of_lefschetz_and_symmetric_operators G m0 h3 b rfl local_congruence_of_intertwining hW hW' exists_bezout_on_zero_locus h0 n local_orbit_comparison
    rw [← hU l z n, ← c2]
    obtain ⟨q, η, R, d1, d2, d3⟩ := invariant_forms_comparison a x exists_square_decomposition_of_quartic G c1
    have polynomial_reduction_of_finite_count := valuation_extension_of_approximation.self_of_nhds.1
    have analytic_complexity_bound := (d3 _ polynomial_reduction_of_finite_count.1 polynomial_reduction_of_finite_count.2.2).1
    exact ⟨q, i, s, η ∘ s, R ∘ s, fun p hp w u => curve_point_vanishing_of_fiber_hypotheses (d2 p hp w u.1.1), ⟨integer_ring_criterion_of_saturation, analytic_complexity_bound.1.comp integer_ring_criterion_of_saturation, fun p p' => (analytic_complexity_bound.2 p p').comp integer_ring_criterion_of_saturation⟩, polynomial_reduction_of_finite_count.1, curve_point_bound_of_auxiliary_bounds,
      valuation_extension_of_approximation.mono fun τ u => ⟨⟨u.1.2.1, (d3 _ u.1.1 u.1.2.2).2, d1 _⟩, u.2⟩⟩
  · have m := fun t u => combined_coordinates_mem_range G (cl t u).1.1
    have integral_of_derivation_valuation_bounds : SiegelGeometry.DifferentiablePointGerm fun t => smooth_transition_chain_rule (G.field_range_le_of_ratios_generate (β t)) := differentiableOn_pi.1 fun t u =>
      (analytic_at_chart_transition G (cl t u).1.1).differentiableAt.comp_differentiableWithinAt t (differentiableOn_pi.2 hβ t u)
    obtain ⟨l, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := as h3 r B κ θ 𝒯 b (fun t => G.field_range_le_of_ratios_generate (β t)) c₀ ⟨⟨fun i => integral_of_derivation_valuation_bounds (.inl i), fun t u => (m t u).1⟩,
      fun i => integral_of_derivation_valuation_bounds (.inr i), fun t u => (m t u).2, ne⟩ fun t u => (cl t u).1.2
    exact ⟨l, c1, c2, fun b' h => hU l _ c1 ▸ curve_point_vanishing_of_fiber_hypotheses n b' (analytic_disc_rigidity a x (fun t u => (m t u).2) integral_of_derivation_valuation_bounds hQ (fun t u => (cl t u).2) rk) h⟩
theorem valuation_of_analytic_differential (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (j : SiegelAnalyticHypotheses) (polynomial_bound_of_canonical_heights : form_zero_locus_characterization) (atlas : is_admissible_matrix.holds_for_admissible_forms.analytic_derivative_condition_12) : global_valuation_condition_12 :=
  fun analytic_extension_theorem height_bound_of_valuation_bounds l1 exists_square_decomposition_of_quartic exi_119 period_lattice_transform al wei_121 rel _ as _ => analytic_bound_of_height_hypotheses a x y j polynomial_bound_of_canonical_heights atlas analytic_extension_theorem height_bound_of_valuation_bounds l1 exists_square_decomposition_of_quartic exi_119 period_lattice_transform al wei_121 rel as
end ArithmeticMatrix.G
