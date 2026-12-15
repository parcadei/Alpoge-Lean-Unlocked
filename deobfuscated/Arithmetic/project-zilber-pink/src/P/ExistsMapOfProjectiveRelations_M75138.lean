import P.EstimateOfSingleDepthWeight_M12816
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.RationalBoxApproximation
open Matrix Complex Set Filter Topology Sym_100.B Sym_100.MatrixDifferential
open finite_scale_index.analytic_on_complex_ball (local_parameter has_normalized_inverse_data)
open differential_continuity_condition.ControlledDifferentialFactorization (saturation_of_divisor_data SeparatingFormFamily)
variable {D : IsHypersurfacePresentation} {Λ Γ : Subgroup (matrix_transformation_group D.n)} {W : Set (complex_coordinate_condition D.n ℝ)}

theorem subset_group_saturation {n : ℕ} (Γ : Subgroup (matrix_transformation_group n)) (W : Set (complex_coordinate_condition n ℝ)) : W ⊆ mem_of_iterate_smul_relation Γ W := fun x u =>
  ⟨1, one_mem _, x, u, (one_matrix_action x).symm⟩
theorem relation_closure_subset (le : Λ ≤ Γ) (W : Set (complex_coordinate_condition D.n ℝ)) : mem_of_iterate_smul_relation Γ (mem_of_iterate_smul_relation Λ W) = mem_of_iterate_smul_relation Γ W :=
  Subset.antisymm (fun _ ⟨γ, u, _, ⟨δ, v, x, w, e⟩, e'⟩ => ⟨γ * δ, mul_mem u (le v), x, w, by rw [matrix_mul_action_eq_comp_apply, ← e, e']⟩)
    fun _ ⟨γ, u, x, w, e⟩ => ⟨γ, u, x, subset_group_saturation _ _ w, e⟩

theorem exists_nonzero_specialization_factor : valuative_condition_of_period_tuple := fun lv count_le_succ_height_mul_pi nu zero_free_polydisc_iff_ring_bifiltration cn D M κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B Λ U y f N => by
  have le : Λ ≤ D.norm_kronecker_eq_mul 1 := fun _ u => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv (f.1 u))
  obtain ⟨s, c, sp⟩ := zero_free_polydisc_iff_ring_bifiltration D Λ le
  have K := (nu D).2 Λ le
  refine ⟨(c _).2 ⟨saturation_of_divisor_data.2 ⟨fun _ ⟨γ, g, x, v, e⟩ => e ▸ matrix_action_mem_of_maps_le lv (le g) v.1, fun q hq n => by_contra fun z => n ?_⟩,
    relation_closure_subset le_rfl _⟩, ⟨y, subset_group_saturation _ _ (mem_analytic_sequence_of_transform N)⟩, fun Y Z y' z' u => ?_⟩
  · have := f.2
    obtain ⟨k, w⟩ := B.full
    obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := sp q hq ((range fun a : D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M) => arithmeticAction_1 a.out⁻¹.1 q) ∩
      {t | q ∉ mem_of_iterate_smul_relation Λ {t}}) (fun _ ⟨⟨a, e⟩, _⟩ => e ▸ matrix_action_mem_of_maps_le lv a.out⁻¹.2 hq) ((finite_range _).inter_of_left _)
      fun ⟨γ, a, t, v, e⟩ => v.2 ⟨γ, a, t, rfl, e⟩
    obtain ⟨j, -, l, -⟩ := id g1
    have lattice_span_locus_mono := (dyadic_quadratic_valuation_bound D).pow_mem (s g1) k
    obtain ⟨r, tendsto_inv_pow_at_top_zero, x, hx, e⟩ := cn D M κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply B k j Λ U y _ lattice_span_locus_mono w f (adic_lifting_conditions_pow l k) N
      (Sum.elim (θ q) fun _ => (g ^ k) q) (fun R hR => by_contra fun ne => z ⟨_, mv_polynomial_eval_mem
        (θ := fun x => Sum.elim (θ x) fun _ : Unit => (g ^ k) x) (Sum.rec B.integral_of_derivation_valuation_bounds fun _ => lattice_span_locus_mono) R, ne,
        fun _ ⟨γ, a, t, v, e⟩ => hR _ ⟨_, pow_ne_zero k (K.derivation_criterion_of_generators ⟨γ, a⟩ v.1), t, v,
          e ▸ extended_coordinate_action w f.1 (adic_lifting_conditions_pow l k) a v.1⟩⟩) (B.model.ne q hq) (B.model.exists_bounded_eliminant_of_invariant_family q hq)
    have level_subgroup_of_matrix_and_polynomial : g x ≠ 0 := fun v => pow_ne_zero k g2 ((e (.inr ())).trans (by simp [v, w.1.ne']))
    obtain ⟨γ, a, rfl⟩ := (B.sep x hx.1 q hq).1 ⟨r, tendsto_inv_pow_at_top_zero, funext fun i => by simpa using e (.inl i)⟩
    obtain ⟨ρ, hρ⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.norm_kronecker_eq_mul M)) ⟨γ, a⟩
    have i : ρ.1.1⁻¹ ∈ Λ := Λ.inv_mem ρ.2
    by_contra n
    refine mul_ne_zero (pow_ne_zero j (K.derivation_criterion_of_generators ⟨_, i⟩ hx.1)) level_subgroup_of_matrix_and_polynomial ((l _ i x hx.1).symm.trans (lift_compatibility_of_intertwining _ ⟨⟨(⟨γ, a⟩ : D.norm_kronecker_eq_mul M), ?_⟩,
      fun ⟨δ, d, _, rfl, e⟩ => n ⟨_, mul_mem d i, x, hx, e.trans (matrix_mul_action_eq_comp_apply _ _ x).symm⟩⟩))
    simp only [hρ, _root_.mul_inv_rev, Subgroup.coe_mul, Subgroup.coe_inv, matrix_mul_action_eq_comp_apply, inverse_action_action]
  · have k : ∀ Y, SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Λ) Y → ¬ mem_of_iterate_smul_relation Λ (D.analytic_sequence_of_auxiliary_hypotheses U y) ⊆ Y → ∃ f, D.DifferentiablePointGerm f ∧
        (∃ x ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, f x ≠ 0) ∧ ∀ x ∈ Y, f x = 0 := fun Y a n => by
      obtain ⟨_, ⟨γ, v, x, t, rfl⟩, n⟩ := not_subset.1 n
      obtain ⟨f, ⟨_, f1⟩, f2, map_ring_bifiltration_exp_mul_exp⟩ := (saturation_of_divisor_data.1 a).2 x t.1 fun b => n (saturation_eq_self_iff.1 ((c Y).1 a).2 γ v x b)
      exact ⟨f, f1.1, ⟨x, t, f2⟩, map_ring_bifiltration_exp_mul_exp⟩
    by_contra n
    obtain ⟨f, f1, ⟨x, t, f2⟩, map_ring_bifiltration_exp_mul_exp⟩ := k Y y' fun c => n (.inl c)
    obtain ⟨f', h_le_5460, ⟨x', t', h_le_1653⟩, h_le_390⟩ := k Z z' fun c => n (.inr c)
    exact ((count_le_succ_height_mul_pi D U y N).2.2.2.2.2.2.2.1 f f' f1 h_le_5460 fun x v => mul_eq_zero.2
      ((u (subset_group_saturation _ _ v)).imp (map_ring_bifiltration_exp_mul_exp _) (h_le_390 _))).elim (fun v => f2 (v x t)) fun v => h_le_1653 (v x' t')

theorem mul_vec_mem_of_generators {a b : ℕ} {U : RootCorootAxioms a} {V : Submodule ℝ (complex_coordinate_condition b ℝ)} (A : Matrix (Fin b) (Fin a) ℝ) (h : ∀ x ∈ U, A *ᵥ cartier_operator_of_perfect_field x ∈ V)
    {y} (u : y ∈ derivation_residue_set U) : A *ᵥ y ∈ V :=
  (Submodule.span_le (p := V.comap A.mulVecLin)).2 (forall_mem_image.2 h) u
theorem small_range_sequence_spec {U y} (h : D.SmallRangeSequence U y) : D.lie_subspace_compatible U y ∧ exists_uniform_specialization_bounds D.L D.y₀ U = D.analytic_sequence_of_auxiliary_hypotheses U y :=
  ⟨L.lie_compatible_of_small_range h, Set.ext fun _ => and_congr_right fun _ => ((derivation_residue_set U).sub_mem_iff_left h.2.2).symm⟩
theorem specialization_bounds_eq (lv : F.CanonicalHeights_1) {γ} (g : γ ∈ D.norm_kronecker_eq_mul 1) {U} (h : D.Sub U) :
    ∃ U', D.Sub U' ∧ arithmeticAction_1 γ '' exists_uniform_specialization_bounds D.L D.y₀ U = exists_uniform_specialization_bounds D.L D.y₀ U' := by
  have e : exists_positive_trace_ratio (exists_congruent_lift_of_small_coordinates ℚ γ) = exists_congruent_lift_of_small_coordinates ℝ γ := Matrix.ext fun _ _ => Rat.cast_intCast _
  have k : ∀ x, x ∈ derivation_residue_set (U.map (exists_congruent_lift_of_small_coordinates ℚ γ).mulVecLin) ↔ ∃ y ∈ derivation_residue_set U, arithmeticAction_1 γ y = x := fun x => by
    rw [L.map_mem_of_generators_mem, e]
    rfl
  refine ⟨U.map (exists_congruent_lift_of_small_coordinates ℚ γ).mulVecLin, ?_, Subset.antisymm (forall_mem_image.2 fun y u =>
    ⟨matrix_action_mem_of_maps_le lv g u.1, (k _).2 ⟨y, u.2, rfl⟩⟩) fun x u => ?_⟩
  · rintro _ ⟨x, u, rfl⟩ _ ⟨x', v, rfl⟩
    exact ⟨_, h x u x' v, by simp only [mulVecLin_apply, mulVec_mulVec, mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap lv g)]⟩
  · obtain ⟨y, v, rfl⟩ := (k x).1 u.2
    exact ⟨y, ⟨(congrArg (· ∈ D.X) (inverse_action_action γ y)).mp (matrix_action_mem_of_maps_le lv (inv_mem g) u.1), v⟩, rfl⟩
theorem closure_arithmetic_image {γ} (n : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ) (g : γ ∈ D.norm_kronecker_eq_mul 1) (W : Set (complex_coordinate_condition D.n ℝ)) :
    arithmeticAction_1 γ '' mem_of_iterate_smul_relation Λ W = mem_of_iterate_smul_relation Λ (arithmeticAction_1 γ '' W) := Subset.antisymm (by
  rintro _ ⟨_, ⟨s, u, x, v, rfl⟩, rfl⟩
  exact ⟨_, n γ g s u, _, ⟨x, v, rfl⟩, by rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, inverse_action_action]⟩) (by
  rintro _ ⟨s, u, _, ⟨x, v, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, n _ (inv_mem g) s u, x, v, rfl⟩, by rw [matrix_mul_action_eq_comp_apply, matrix_mul_action_eq_comp_apply, inv_inv]; exact inverse_action_action γ⁻¹ _⟩)
theorem orbit_image_of_sequence_subset (le : Λ ≤ Γ) (S : Set (complex_coordinate_condition D.n ℝ)) : dyadic_derivation_condition D.L D.y₀ Γ S ↔ ∃ S', dyadic_derivation_condition D.L D.y₀ Λ S' ∧ S = mem_of_iterate_smul_relation Γ S' :=
  ⟨fun ⟨U, a, b, e⟩ => ⟨_, ⟨U, a, b, rfl⟩, e.trans (relation_closure_subset le _).symm⟩,
    fun ⟨_, ⟨U, a, b, e⟩, e'⟩ => ⟨U, a, b, (e'.trans (congrArg _ e)).trans (relation_closure_subset le _)⟩⟩

theorem subgroup_image_eq_orbit (G : Subgroup (matrix_transformation_group D.n)) (W : Set (complex_coordinate_condition D.n ℝ)) : SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : G => arithmeticAction_1 γ.1) ⊤ W = mem_of_iterate_smul_relation G W := Set.ext fun _ =>
  ⟨fun ⟨γ, _, u⟩ => ⟨γ.1, γ.2, u⟩, fun ⟨γ, g, u⟩ => ⟨⟨γ, g⟩, trivial, u⟩⟩
structure NormalLevelSubgroup (D : IsHypersurfacePresentation) {κ : Type} (θ : complex_coordinate_condition D.n ℝ → κ → ℂ) (Γ Λ : Subgroup (matrix_transformation_group D.n)) : Prop where
  g1 : Γ ≤ D.norm_kronecker_eq_mul 1
  exi_119 : D.norm_kronecker_eq_mul 3 ≤ D.norm_kronecker_eq_mul 1
  le : Λ ≤ Γ
  iterate_bound_of_small_index : Λ ≤ D.norm_kronecker_eq_mul 3
  nm : ∀ γ ∈ D.norm_kronecker_eq_mul 1, ∀ s ∈ Λ, γ * s * γ⁻¹ ∈ Λ
  c : SeparatingFormFamily (fun γ : D.norm_kronecker_eq_mul 3 => arithmeticAction_1 γ.1) (Λ.subgroupOf _) D.X (finite_closure_of_mul_sub_mul D Λ) (SiegelGeometry.F.exists_valuation_comparison_family θ)
  c' : SeparatingFormFamily (fun γ : Γ => arithmeticAction_1 γ.1) (Λ.subgroupOf _) D.X (finite_closure_of_mul_sub_mul D Λ) (finite_closure_of_mul_sub_mul D Γ)
  n0 : SiegelGeometry.F.NoetherianHeightHypotheses D.X (SiegelGeometry.F.exists_valuation_comparison_family θ)
  n : SiegelGeometry.F.NoetherianHeightHypotheses D.X (finite_closure_of_mul_sub_mul D Λ)
  gen : differential_continuity_condition.ControlledDifferentialFactorization.GeneralPosition_1 D.X (finite_closure_of_mul_sub_mul D Λ)
  sp : ∀ U y, D.lie_subspace_compatible U y → SiegelGeometry.F.matrix_domain_condition D.X (finite_closure_of_mul_sub_mul D Λ) (mem_of_iterate_smul_relation Λ (D.analytic_sequence_of_auxiliary_hypotheses U y))
  e : Closed_1 D.L D.y₀ Γ = SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Γ)
theorem exists_map_of_projective_relations (n1 : SiegelGeometry.F.exists_symplectic_action_with_shift) (exists_bounded_integer_kernel_generators : SiegelGeometry.F.zilber_pink_height_conjecture) (p2 : SiegelGeometry.F.BinaryPolynomial_1) (lv : F.CanonicalHeights_1) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) (reindex_sigma_of_admissible : paired_indices_of_signed_level_realization) (ho : analytic_differential_condition_7) (zero_free_polydisc_iff_ring_bifiltration : analytic_differential_condition_15) (exists_valuation_comparison_family : dehomogenization_coeff_spec_1)
    (sp : valuative_field_condition_2) {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯} (B : D.Base 3 θ 𝒯) (ar : is_arithmetic_subgroup D.L D.y₀ Γ) :
    ∃ Λ, NormalLevelSubgroup D θ Γ Λ := by
  obtain ⟨g1, Λ, le, f1, map_ring_bifiltration_exp_mul_exp, nm⟩ := (reindex_sigma_of_admissible D).2 Γ ar
  have exi_119 := ((reindex_sigma_of_admissible D).1 3 three_pos).1
  have cl := (zero_free_polydisc_iff_ring_bifiltration D Λ f1.1).2.1
  have up : ∀ {G}, Λ ≤ G → ∀ W, SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation G W = W ↔
      SiegelGeometry.F.Closed_1 D.X (finite_closure_of_mul_sub_mul D Λ) W ∧ SiegelGeometry.F.exists_nsmul_mem_lattice_span (fun γ : G => arithmeticAction_1 γ.1) ⊤ W = W := fun {G} l W => by
    rw [subgroup_image_eq_orbit]
    exact and_congr_left fun e => ((cl W).trans (and_iff_left (saturation_eq_self_iff.2 fun γ u => saturation_eq_self_iff.1 e γ (l u)))).symm
  have commuting_span_involution_bound : ∀ {G 𝓕}, G ≤ D.norm_kronecker_eq_mul 1 → Λ ≤ G → (∀ W, SiegelGeometry.F.Closed_1 D.X 𝓕 W ↔ SiegelGeometry.F.Closed_1 D.X D.affine_pullback_mem W ∧ mem_of_iterate_smul_relation G W = W) →
      SeparatingFormFamily (fun γ : G => arithmeticAction_1 γ.1) (Λ.subgroupOf G) D.X (finite_closure_of_mul_sub_mul D Λ) 𝓕 := fun {G 𝓕} a l e =>
    ⟨fun x u => ⟨one_matrix_action x, fun γ _ => ⟨matrix_action_mem_of_maps_le lv (a γ.2) u, fun δ _ => matrix_mul_action_eq_comp_apply _ _ x⟩⟩,
      ⟨fun z => f1.2.index_ne_zero (Subgroup.relIndex_eq_zero_of_le_right a z)⟩,
      saturation_of_divisor_data.2 ⟨empty_subset _, fun _ _ _ => ⟨_, constant_mem_function_closure 1, one_ne_zero, nofun⟩⟩, fun Y Z y z =>
      saturation_of_divisor_data.2 ⟨union_subset (saturation_of_divisor_data.1 y).1 (saturation_of_divisor_data.1 z).1, fun x u n =>
        let ⟨_, evr_100, blm_100, def_100⟩ := (saturation_of_divisor_data.1 y).2 x u fun v => n (.inl v)
        let ⟨_, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := (saturation_of_divisor_data.1 z).2 x u fun v => n (.inr v)
        ⟨_, mul_mem_product_model evr_100 c1, mul_ne_zero blm_100 c2, fun σ v => mul_eq_zero.2 (v.imp (def_100 σ) (curve_point_vanishing_of_fiber_hypotheses σ))⟩⟩, fun W h γ => by
      obtain ⟨h1, h2⟩ := saturation_of_divisor_data.1 ((cl W).1 h).1
      refine (cl _).2 ⟨saturation_of_divisor_data.2 ⟨forall_mem_image.2 fun x u => matrix_action_mem_of_maps_le lv (a γ.2) (h1 u), fun x u n => ?_⟩,
        (closure_arithmetic_image nm (a γ.2) W).symm.trans (congrArg _ ((cl W).1 h).2)⟩
      obtain ⟨f, evr_100, blm_100, def_100⟩ := h2 _ (matrix_action_mem_of_maps_le lv (a γ⁻¹.2) u) fun v => n ⟨_, v, inverse_action_action γ.1⁻¹ x⟩
      exact ⟨_, dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv (a γ⁻¹.2)) evr_100, blm_100, forall_mem_image.2 fun y v =>
        (congrArg f (inverse_action_action γ.1 y)).trans (def_100 y v)⟩,
      fun W h s u => saturation_eq_self_iff.1 ((cl W).1 h).2 s.1 u, fun W => (e W).trans (up l W)⟩
  have c := commuting_span_involution_bound exi_119 map_ring_bifiltration_exp_mul_exp.1 (symplectic_comparison_of_auxiliary_bounds D 3 _ θ 𝒯 three_pos dvd_rfl B)
  have n0 := (exists_bounded_integer_kernel_generators _ _ _ θ 𝒯 B.model).1
  have n := c.algebra_tower_comparison n0.wf n0.bdd
  exact ⟨Λ, g1, exi_119, le, map_ring_bifiltration_exp_mul_exp.1, nm, c, commuting_span_involution_bound g1 le (zero_free_polydisc_iff_ring_bifiltration D Γ g1).2.1, n0, n, c.gen n1 n (differential_continuity_condition.ControlledDifferentialFactorization.projective_image_of_tuple_closure p2 B.model),
    fun U y => sp D 3 _ θ 𝒯 three_pos dvd_rfl B Λ U y map_ring_bifiltration_exp_mul_exp, funext fun W => propext (exists_valuation_comparison_family D Γ g1 W)⟩

theorem optional_place_transition : integral_polynomial_implication_and_descent := fun n1 power_growth_estimate_of_le_pow le_pow_of_exponent_le exists_bounded_integer_kernel_generators p2 lv count_le_succ_height_mul_pi _ al symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp => by
  suffices h : ∀ (D : IsHypersurfacePresentation) r (θ : complex_coordinate_condition D.n ℝ → Fin r → ℂ) 𝒯 Γ, D.Base 3 θ 𝒯 → is_arithmetic_subgroup D.L D.y₀ Γ → search_procedure_spec D.L D.y₀ Γ ∧
      (SiegelGeometry.F.witt_lift_matrix_differential_condition D.X (SiegelGeometry.F.exists_valuation_comparison_family θ) D.is_subalgebra_orbit_image → (∀ V, matrix_domain_condition D.L D.y₀ Γ V → {W | domain_pair_condition D.L D.y₀ Γ V W}.Finite) ∧
        matrix_differential_condition_5 D.L D.y₀ Γ) from
    ⟨fun b n L J Γ m a => let ⟨r, θ, 𝒯, B⟩ := b ⟨n, L, J, m⟩ 3 three_pos dvd_rfl; (h _ r θ 𝒯 Γ B a).1,
      fun b n L J Γ m a => let ⟨r, θ, 𝒯, B, o⟩ := b ⟨n, L, J, m⟩; (h _ r θ 𝒯 Γ B a).imp_right fun u => u o⟩
  intro D r θ 𝒯 Γ B ar
  obtain ⟨Λ, g1, exi_119, le, iterate_bound_of_small_index, nm, c, c', n0, n, gen, sp, e⟩ := exists_map_of_projective_relations n1 exists_bounded_integer_kernel_generators p2 lv symplectic_comparison_of_auxiliary_bounds reindex_sigma_of_admissible ho zero_free_polydisc_iff_ring_bifiltration exists_valuation_comparison_family sp B ar
  have mv : ∀ S, dyadic_derivation_condition D.L D.y₀ Λ S → ∀ γ ∈ D.norm_kronecker_eq_mul 1, dyadic_derivation_condition D.L D.y₀ Λ (arithmeticAction_1 γ '' S) := by
    rintro _ ⟨U, a, b, rfl⟩ γ g
    obtain ⟨U', a', e⟩ := specialization_bounds_eq lv g a
    exact ⟨U', a', e ▸ b.image _, (closure_arithmetic_image nm g _).trans (congrArg _ e)⟩
  have nb : ∀ p ∈ D.X, D.lie_subspace_compatible ⊥ p := fun p u => ⟨u, fun _ _ _ v => by rw [(Submodule.mem_bot ℚ).1 v, mulVec_zero]; rfl,
    fun x v => by
      rw [(Submodule.mem_bot ℚ).1 v, show cartier_operator_of_perfect_field 0 = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]
      exact zero_mem _⟩
  have : Countable (RootCorootAxioms D.n) := Function.Surjective.countable
    (f := fun s : Finset (complex_coordinate_condition D.n ℚ) => Submodule.span ℚ (s : Set (complex_coordinate_condition D.n ℚ))) fun U => IsNoetherian.noetherian U
  have mul_vec_eq_zero_of_det_ne_zero : SiegelGeometry.F.zilber_pink_height_bound_2 D.X (finite_closure_of_mul_sub_mul D Λ) (dyadic_derivation_condition D.L D.y₀ Λ) := differential_continuity_condition.ControlledDifferentialFactorization.exists_local_analytic_factorization gen
    ((countable_range fun U => mem_of_iterate_smul_relation Λ (exists_uniform_specialization_bounds D.L D.y₀ U)).mono fun _ h => h.imp fun _ e => e.2.2.symm) (by
      rintro _ ⟨U, a, ⟨x, b⟩, rfl⟩
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := small_range_sequence_spec ⟨b.1, a, b.2⟩
      rw [mul_106]
      exact sp U x shifted_commutator_sandwich_eq_zero) fun p u => by
      obtain ⟨-, a, b⟩ := (count_le_succ_height_mul_pi D ⊥ p (nb p u)).2.2.2.2.1
      refine ⟨mem_of_iterate_smul_relation Λ (exists_uniform_specialization_bounds D.L D.y₀ (D.subobject_of_weighted_submodule p)), ⟨⟨_, a, ⟨p, u, b⟩, rfl⟩, subset_group_saturation _ _ ⟨u, b⟩⟩, ?_⟩
      rintro _ ⟨⟨U, a, -, rfl⟩, γ, v, x, t, e⟩ _ ⟨δ, v', y, t', rfl⟩
      obtain ⟨U', a', e'⟩ := specialization_bounds_eq lv (g1 (le v)) a
      obtain ⟨z, w, rfl⟩ := e'.ge ⟨t'.1, Submodule.span_mono (image_mono
        (show D.subobject_of_weighted_submodule p ≤ U' from sInf_le ⟨a', (e'.le ⟨x, t, e.symm⟩).2⟩)) t'.2⟩
      exact ⟨δ * γ, mul_mem v' v, z, w, (matrix_mul_action_eq_comp_apply _ _ z).symm⟩
  obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data, normal_level_polynomial_bound⟩ := le_pow_of_exponent_le _ _ (fun γ : Γ => arithmeticAction_1 γ.1) ⊤ D.X (finite_closure_of_mul_sub_mul D Λ) (finite_closure_of_mul_sub_mul D Γ) _ (dyadic_derivation_condition D.L D.y₀ Γ) n c'.act c'.definable_of_prime_presentations
    c'.cl (fun S h γ _ => mv S h _ (g1 γ.2)) (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset le S) mul_vec_eq_zero_of_det_ne_zero
  have op := fun o => normal_level_polynomial_bound (c.opt n1 n (fun S h γ _ => mv S h _ (exi_119 γ.2)) (fun S => by simpa only [subgroup_image_eq_orbit] using orbit_image_of_sequence_subset iterate_bound_of_small_index S) mul_vec_eq_zero_of_det_ne_zero o)
  unfold search_procedure_spec matrix_differential_condition_5 coordinate_triple_condition domain_pair_condition local_derivation_defect dim exists_convex_interpolation_data matrix_domain_condition
  rw [e]
  refine ⟨⟨fun y u => ?_, definable_exists_finite_coefficient_data.1, ?_, definable_exists_finite_coefficient_data.2⟩, fun o => ⟨op o, power_growth_estimate_of_le_pow _ _ _ _ bracket_quadratic_form_le definable_exists_finite_coefficient_data (op o)⟩⟩
  · have := definable_formula_exists_arrays _ (sp ⊥ y (nb y u))
    rw [subgroup_image_eq_orbit, relation_closure_subset le, show mem_of_iterate_smul_relation Γ (D.analytic_sequence_of_auxiliary_hypotheses ⊥ y) = {x | ∃ γ ∈ Γ, x = arithmeticAction_1 γ y} from Set.ext fun _ =>
      ⟨fun ⟨γ, g, x, v, w⟩ => ⟨γ, g, sub_eq_zero.1 ((one_mulVec _).symm.trans (mul_vec_mem_of_generators (V := ⊥) 1 (fun _ t => by
        rw [(Submodule.mem_bot ℚ).1 t, one_mulVec]; exact funext fun _ => Rat.cast_zero) v.2)) ▸ w⟩,
        fun ⟨γ, g, w⟩ => ⟨γ, g, y, mem_analytic_sequence_of_transform (nb y u), w⟩⟩] at this
    exact this
  · have t : derivation_residue_set (⊤ : RootCorootAxioms D.n) = ⊤ := eq_top_iff.2 ((Pi.basisFun ℝ _).span_eq.ge.trans (Submodule.span_mono
      (range_subset_iff.2 fun i => ⟨Pi.single i 1, trivial, funext fun j => by
        simp [cartier_operator_of_perfect_field, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ)]⟩)))
    obtain ⟨a, b⟩ := al D 3 _ θ 𝒯 three_pos dvd_rfl B ⊤ _ ⟨exists_valuation_adapted_coordinates D, fun _ _ _ _ => trivial, fun _ _ => t.ge trivial⟩
    rw [show D.analytic_sequence_of_auxiliary_hypotheses ⊤ D.y₀ = D.X from sep_eq_self_iff_mem_true.2 fun _ _ => t.ge trivial,
      saturation_eq_self_iff.2 fun γ g x => matrix_action_mem_of_maps_le lv g] at a b
    have := ((n1 _ _ _ n0).2.2.2.2 _ a).1
    rw [b, IsHypersurfacePresentation.dyadic_quadratic_valuation_bound, t, top_inf_eq, differential_continuity_condition.ControlledDifferentialFactorization.interpolation_data_congr c.cl n1 n c.act c.definable_of_prime_presentations (differential_continuity_condition.ControlledDifferentialFactorization.orbit_subset_of_invariant c.act subset_rfl), ← eva_104] at this
    exact this

end finite_scale_index.RationalBoxApproximation
