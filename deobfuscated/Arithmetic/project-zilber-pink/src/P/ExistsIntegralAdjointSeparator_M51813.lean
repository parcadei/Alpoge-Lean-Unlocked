import P.ExistsChartForParameterFiber_M30128
import P.IntegralFactorOfCommutingTransform_M74099
import P.BlockMatrixPosDef_M04731
import P.TensorMapOfPureTensorFormula_M63722

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.T
open MvPolynomial Filter Topology Set Function finite_scale_index finite_scale_index.fib_100.BoundedMatrixComparison ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation ArithmeticMatrix.T ArithmeticMatrix.M PolynomialMethods.U
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
open SiegelGeometry.F (Closed_1 exists_valuation_comparison_family SubspaceCorrespondence exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform laurent_series_compatible ThetaMonodromyCriterion)
open ArithmeticMatrix.observable_filtration_of_binary_height_bound (polarization_symm div_eq_of_homogeneous_elimination_1 projective_ratio_map right_coordinate_ne_zero)

variable {g r j M M' : ℕ} {B : PeriodDomainRepresentation g} {B' : PeriodDomainRepresentation (g * j)} {e : Fin j × Fin B.D.n ≃ Fin B'.D.n} {κ κ' : Type} [Fintype κ] [Fintype κ']
  {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {θ' : complex_coordinate_condition B'.D.n ℝ → κ' → ℂ}
abbrev elimination_ideal (B : PeriodDomainRepresentation g) (r j : ℕ) : Set (Fin j → B.P r) := univ.pi fun _ => B.X r
variable (M θ) in
abbrev matrix_tuple_value (p : Fin j → B.P r) (c : Fin j → is_admissible_matrix.is_admissible_complex_matrix g r M × κ) : ℂ := ∏ i, exists_generators_with_coordinate_ratios (co M) θ (p i) (c i)
theorem homogeneous_elimination_of_product_eq {A ι : Type} {φ : A → ι → ℂ} {p q : Fin j → A} {c : Fin j → ι} (n : ∏ i, φ (q i) (c i) ≠ 0)
    (h : HomogeneousEliminationData (fun c : Fin j → ι => ∏ i, φ (p i) (c i)) fun c => ∏ i, φ (q i) (c i)) (i) : HomogeneousEliminationData (φ (p i)) (φ (q i)) :=
  have n' := right_coordinate_ne_zero h n
  projective_ratio_map (Finset.prod_ne_zero_iff.1 n' i (Finset.mem_univ i)) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i)) (funext fun t =>
    (product_frame_update n' i t).symm.trans ((is_admissible_matrix.C.homogeneous_coordinate_ratios h c _).symm.trans (product_frame_update n i t)))
theorem continuous_block_diagonal_adjoint : Continuous (block_diagonal_adjoint (r := r) e) := by
  have u : Continuous fun (p : Fin j → B.P r) i => (p i).1 := continuous_pi fun i => (continuous_apply i).fst
  have v : Continuous fun p : Fin j → B.P r => PolynomialMethods.U.block_diagonal_adjoint e fun i => (p i).2 :=
    continuous_pi fun t => (continuous_apply (e.symm t).2).comp (continuous_apply (e.symm t).1).snd
  exact ((continuous_block_diagonal_adjoint_1 j).comp u).prodMk v
variable (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (exists_uniform_valuation_bound_of_is_algebraic : PolynomialMethods.U.TupleClosureAxioms e) (L : SeparatingLevelCoordinates B r M θ) (L' : SeparatingLevelCoordinates B' (r * j) M' θ') {p q : Fin j → B.P r}
include L in
theorem mem_span_variables_of_constant_coeff_zero : ∃ 𝒯, SiegelGeometry.F.ProjectiveImageCriterion (elimination_ideal B r j) (matrix_tuple_value M θ) 𝒯 :=
  ProjectivePolynomial.lifted_constraint_subspace L.mod.choose_spec (Y := elimination_ideal B r j) (π := id) (fun _ u i => u i trivial) fun p u => ⟨p, fun i _ => u i, rfl⟩
include L in
theorem tuple_relation_iff_coordinate_mem (u : p ∈ elimination_ideal B r j) (v : q ∈ elimination_ideal B r j) : HomogeneousEliminationData (matrix_tuple_value M θ p) (matrix_tuple_value M θ q) ↔ ∀ i, q i ∈ mem_of_iterate_smul_relation M {p i} := by
  refine ⟨fun h i => ?_, fun h => ProjectivePolynomial.exists_bounded_integral_realization (u := fun i => exists_generators_with_coordinate_ratios (co M) θ (p i)) (v := fun i => exists_generators_with_coordinate_ratios (co M) θ (q i)) fun i =>
    (L.sep _ (u i trivial) _ (v i trivial)).2 (h i)⟩
  obtain ⟨c, n⟩ := ne_iff.1 ((mem_span_variables_of_constant_coeff_zero L).choose_spec.ne q v)
  exact (L.sep _ (u i trivial) _ (v i trivial)).1 (homogeneous_elimination_of_product_eq n h i)
include a
include exists_uniform_valuation_bound_of_is_algebraic in
theorem pow_mul_mem_of_span_mul_le : MapsTo (block_diagonal_adjoint e) (elimination_ideal B r j) (B'.X (r * j)) :=
  fun _ u => ⟨is_admissible_matrix.period_block_projection.block_matrix_pos_def j _ fun i => (u i trivial).1, (exists_uniform_valuation_bound_of_is_algebraic.2.1 _).2 fun i => (u i trivial).2⟩
include x
theorem exists_integral_adjoint_separator {p q : B.P r} (u : p ∈ B.X r) : q ∈ mem_of_iterate_smul_relation M {p} → q ∈ B.X r := by
  rintro ⟨γ, v, δ, w, _, rfl, rfl⟩
  exact mul_vec_apply_mem_subring a x (is_admissible_matrix.germ_computable_of_mem a.l v) w u
include L in
theorem e2 (W) : exi_145 e M W = iterated_directional_deriv (elimination_ideal B r j) (matrix_tuple_value M θ) (block_diagonal_adjoint e) W :=
  Set.ext fun q => ⟨fun ⟨p, u, v⟩ => have o : q ∈ elimination_ideal B r j := fun i _ => exists_integral_adjoint_separator a x (u i).1 (u i).2
      ⟨o, p, fun i _ => (u i).1, (tuple_relation_iff_coordinate_mem L (fun i _ => (u i).1) o).2 fun i => (u i).2, v⟩,
    fun ⟨o, p, u, v, w⟩ => ⟨p, fun i => ⟨u i trivial, (tuple_relation_iff_coordinate_mem L u o).1 v i⟩, w⟩⟩
include L in
theorem homogeneous_dehomogenization_bound (u : p ∈ elimination_ideal B r j) {c} (n : matrix_tuple_value M θ p c ≠ 0) : ∃ K ⊆ elimination_ideal B r j, IsCompact K ∧ ∀ᶠ u in 𝓝 (exists_intermediate_field_with_indep_generators (matrix_tuple_value M θ) c p),
    ∀ z ∈ elimination_ideal B r j, matrix_tuple_value M θ z c ≠ 0 → exists_intermediate_field_with_indep_generators (matrix_tuple_value M θ) c z = u → ∃ q ∈ K, HomogeneousEliminationData (matrix_tuple_value M θ q) (matrix_tuple_value M θ z) := by
  obtain ⟨m0, ad_cube_apply_eq_ad_apply, ⟨_, _, g_of_lefschetz_and_symmetric_operators⟩, _, b⟩ := L.norm_kronecker_eq_mul
  have combine_algebra_blocks := a.b.adm_100 g r M _ _ g_of_lefschetz_and_symmetric_operators
  choose K shifted_commutator_sandwich_eq_zero mul_106 ad_mul_vec_eq_inclusion_mul_ad_mul_projection using fun i => ArithmeticMatrix.observable_filtration_of_binary_height_bound.homogeneous_dehomogenization_bound x combine_algebra_blocks b m0 ad_cube_apply_eq_ad_apply (u i trivial) (Finset.prod_ne_zero_iff.1 n i (Finset.mem_univ i))
  refine ⟨univ.pi K, pi_mono fun i _ => shifted_commutator_sandwich_eq_zero i, isCompact_univ_pi mul_106, (eventually_all.2 fun i =>
    ((continuous_pi fun t => continuous_apply (update c i t)).tendsto' _ _ (funext (product_frame_update n i))).eventually (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i)).mono ?_⟩
  rintro _ y z v w rfl
  choose q bracket_quadratic_form_le _ definable_formula_exists_arrays using fun i => exists_mutual_orbit_representative a (shifted_commutator_sandwich_eq_zero i) (y i _ (v i trivial) (Finset.prod_ne_zero_iff.1 w i (Finset.mem_univ i))
    (funext (product_frame_update w i)).symm)
  exact ⟨q, fun i _ => bracket_quadratic_form_le i, (tuple_relation_iff_coordinate_mem L (fun i _ => shifted_commutator_sandwich_eq_zero i (bracket_quadratic_form_le i)) v).2 definable_formula_exists_arrays⟩
include exists_uniform_valuation_bound_of_is_algebraic L'
theorem map_bilinear_expression {Z} (s : Z ⊆ elimination_ideal B r j) : mem_of_iterate_smul_relation M' (block_diagonal_adjoint e '' Z) = up (B'.X _) (exists_generators_with_coordinate_ratios (co M') θ') (block_diagonal_adjoint e) Z :=
  Set.ext fun w => ⟨fun ⟨γ, u, δ, v, _, ⟨p, m, y⟩, z⟩ => have o : w ∈ mem_of_iterate_smul_relation M' {block_diagonal_adjoint e p} := ⟨γ, u, δ, v, _, y.symm, z⟩
      have t := pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic (s m)
      ⟨exists_integral_adjoint_separator a x t o, p, m, (L'.sep _ t _ (exists_integral_adjoint_separator a x t o)).2 o⟩,
    fun ⟨u, p, m, v⟩ => orbit_locus_mono (singleton_subset_iff.2 (mem_image_of_mem _ m)) ((L'.sep _ (pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic (s m)) _ u).1 v)⟩
theorem is_algebraic_of_mem_adjoin_1 (l1 : analytic_regularity_hypothesis_3) (bilinear_operation_bound : mv_polynomial_degree_bound_1) : Closed_1 (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M') θ')) (up (B'.X _) (exists_generators_with_coordinate_ratios (co M') θ') (block_diagonal_adjoint e) (elimination_ideal B r j)) := by
  obtain ⟨-, bounded_rename_monomial_mul_var, ⟨k, hk⟩, -⟩ := bilinear_operation_bound g r j B B' e exists_uniform_valuation_bound_of_is_algebraic
  refine saturation_of_divisor_data.2 ⟨fun _ u => u.1, fun w u n => by_contra fun z => ?_⟩
  obtain ⟨_, -, p, m, -⟩ : (up (B'.X _) (exists_generators_with_coordinate_ratios (co M') θ') (block_diagonal_adjoint e) (elimination_ideal B r j)).Nonempty := by_contra fun y =>
    z ⟨0, 1, isHomogeneous_one _ _, fun q v => (y ⟨q, v⟩).elim, (map_one _).trans_ne one_ne_zero⟩
  obtain ⟨o, v⟩ := ((l1 _ _ B').2 k _).1 ((hk _).2 ⟨pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic m, p, rfl⟩)
  have := (L'.alg k _ o).1.1
  rw [show analytic_sequence_of_auxiliary_hypotheses k (block_diagonal_adjoint e p) = block_diagonal_adjoint e '' elimination_ideal B r j from Set.ext fun t => ((v t).trans (hk t)).trans
    ⟨fun ⟨s, q, y⟩ => ⟨q, fun i _ => (bounded_rename_monomial_mul_var q).1 (y ▸ s) i, y⟩, fun ⟨q, s, y⟩ => ⟨y ▸ pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic s, q, y⟩⟩, map_bilinear_expression a x exists_uniform_valuation_bound_of_is_algebraic L' subset_rfl] at this
  exact z ((saturation_of_divisor_data.1 this).2 w u n)
include L
theorem derivation_frame_base_change (exists_monic_division_degree_bound : M ∣ M') (u : p ∈ elimination_ideal B r j) : ∃ (m : ℕ) (μ : (Fin j → B.P r) → ℂ), μ p ≠ 0 ∧ ∀ i, ∃ Q : MvPolynomial _ ℂ,
    Q.IsHomogeneous m ∧ ∀ q ∈ elimination_ideal B r j, eval (exists_generators_with_coordinate_ratios (co M') θ' (block_diagonal_adjoint e q)) Q = μ q * matrix_tuple_value M θ q i := by
  have map_polynomial_family_comp := is_admissible_matrix.period_block_projection.local_basis_of_reduction a.b.hB1
  obtain ⟨-, ad_cube_apply_eq_ad_apply, -, _, b⟩ := L.norm_kronecker_eq_mul
  obtain ⟨m0', -, ⟨_, _, valuation_derivation_estimate_1⟩, _, b'⟩ := L'.norm_kronecker_eq_mul
  obtain ⟨ι, hι⟩ := (map_polynomial_family_comp g r j M).2 M' m0' exists_monic_division_degree_bound
  choose μ n q hq using block_adjoint_coefficient_formula a map_polynomial_family_comp m0' (dvd_trans (by norm_num) valuation_derivation_estimate_1.field_tower_polynomial_criterion.2.1) j (fun i => (p i).1) fun i => (u i trivial).1
  choose c₀ n₀ using fun i => ne_iff.1 (b.model.ne _ (u i trivial).2)
  obtain ⟨⟨i₁, i₂⟩, n₁⟩ := ne_iff.1 (L'.mod.choose_spec.ne _ (pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic u))
  obtain ⟨l, -, transform_polynomial_pair⟩ := b.full
  obtain ⟨_ | l', analytic_at_of_local_condition, h_loc_5169⟩ := b'.full
  · exact absurd analytic_at_of_local_condition (lt_irrefl _)
  refine ⟨j + l, fun t => θ' (block_diagonal_adjoint e t).2 i₂ ^ j * co M' (block_diagonal_adjoint e t).1 i₁ ^ l * ∏ i, μ i (fun i => (t i).1) * θ (t i).2 (c₀ i) ^ l',
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul n₁)) (pow_ne_zero _ (left_ne_zero_of_mul n₁)))
      (Finset.prod_ne_zero_iff.2 fun i _ => mul_ne_zero (n i) (pow_ne_zero _ (n₀ i))), fun c => ?_⟩
  obtain ⟨F, f1, f2⟩ := (integral_factor_of_commuting_transform x ad_cube_apply_eq_ad_apply j _ e exists_uniform_valuation_bound_of_is_algebraic).1 _ (fun i y => θ y (c₀ i) ^ l' * θ y (c i).2) fun i => (transform_polynomial_pair (l' + 1) _).2
    ⟨_, (isHomogeneous_X_pow (c₀ i) l').mul (isHomogeneous_X ℂ (c i).2), fun _ _ => by simp⟩
  obtain ⟨R, r1, r2⟩ := (h_loc_5169 l F).1 ⟨f1.1, fun γ v => mul_comm l _ ▸ f1.2 γ (generated_le_of_subset x.lv _ exists_monic_division_degree_bound v)⟩
  obtain ⟨G, g1, g2⟩ := generic_point_degree_comparison {()} (fun _ => ∏ i, .X (q i (ι (c i).1))) (fun _ => R) (m := j) (fun _ _ => ⟨by
    simpa using IsHomogeneous.prod Finset.univ (fun i => .X (q i (ι (c i).1))) (fun _ => 1) fun i _ => isHomogeneous_X ℂ _, r1⟩) i₁ i₂
  refine ⟨G, g1, fun t v => (g2 _ _).trans ((congrArg _ ?_).trans (mul_assoc _ _ _).symm)⟩
  rw [Finset.sum_singleton, map_prod, ← r2 _ (pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic v).2, show F (block_diagonal_adjoint e t).2 = _ from f2 fun i => (t i).2, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [eval_X, show co M' (block_diagonal_adjoint e t).1 _ = _ from hq i _ (fun i => (t i).1) fun i => (v i trivial).1, ← hι, PeriodDomainRepresentation.exists_generators_with_coordinate_ratios]; ring
theorem fin {W} (c : Closed_1 (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M') θ')) W) : ∃ 𝒞 : Set (Set (B'.P (r * j))), 𝒞.Finite ∧
    (∀ Y ∈ 𝒞, Closed_1 (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M') θ')) Y ∧ SiegelGeometry.F.dim (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M') θ')) Y = SiegelGeometry.F.dim (B'.X _) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios (co M') θ')) W) ∧
      ∀ q ∈ elimination_ideal B r j, q ∈ iterated_directional_deriv (elimination_ideal B r j) (matrix_tuple_value M θ) (block_diagonal_adjoint e) W ↔ block_diagonal_adjoint e q ∈ ⋃₀ 𝒞 := by
  have map_polynomial_family_comp := is_admissible_matrix.period_block_projection.local_basis_of_reduction a.b.hB1
  have ad_cube_apply_eq_ad_apply := L.norm_kronecker_eq_mul.2.1
  obtain ⟨m0', -, ⟨_, _, valuation_derivation_estimate_1⟩, _, b'⟩ := L'.norm_kronecker_eq_mul
  have mb' := a.b.adm_100 _ (r * j) M' _ _ valuation_derivation_estimate_1
  have s := (saturation_of_divisor_data.1 c).1
  refine ⟨{Y | (∃ γ, laurent_series_compatible γ ∧ ∃ δ ∈ B'.D.norm_kronecker_eq_mul 1, Y = aeval_preserves_congruence γ δ '' W) ∧ ∀ q ∈ elimination_ideal B r j, block_diagonal_adjoint e q ∈ Y → q ∈ iterated_directional_deriv (elimination_ideal B r j) (matrix_tuple_value M θ) (block_diagonal_adjoint e) W},
    (finite_chart_images a m0' x mb' b' c).subset fun _ u => u.1, ?_, fun q u => ⟨fun ⟨_, p, v, w, m⟩ => ?_, fun ⟨Y, y, m⟩ => y.2 q u m⟩⟩
  · rintro _ ⟨⟨γ, u, δ, v, rfl⟩, -⟩
    obtain ⟨t1, -, -, -, t2⟩ := (a.G.f.finite_count_bound_1 _ _ _ _ (place_interpolation_coeff a x mb' b' u v)).2 W c
    rw [show aeval_preserves_congruence γ δ '' W = SiegelGeometry.F.prime_degree_bounds_map_cast_int_matrix (fun p z => p ∈ B'.X _ ∧ z = aeval_preserves_congruence γ δ p) W from Set.ext fun z => exists_congr fun p =>
      and_congr_right fun m => ⟨fun y => ⟨s m, y.symm⟩, fun y => y.2.symm⟩]
    exact ⟨t1, congrArg sSup t2⟩
  · choose γ g1 δ d1 y mixed_anticommutator_eq_scaled_delta y2 using (tuple_relation_iff_coordinate_mem L v u).1 w
    have g2 := fun i => is_admissible_matrix.germ_computable_of_mem a.l (g1 i)
    obtain ⟨β, evr_100, blm_100⟩ := block_adjoint_projection_identity a map_polynomial_family_comp j γ g2
    obtain ⟨η, h1, h2⟩ := (integral_factor_of_commuting_transform x ad_cube_apply_eq_ad_apply j _ e exists_uniform_valuation_bound_of_is_algebraic).2 δ d1
    have matrix_norm_bound_of_entry_bound : ∀ t ∈ elimination_ideal B r j, aeval_preserves_congruence β η (block_diagonal_adjoint e t) = block_diagonal_adjoint e fun i => aeval_preserves_congruence (γ i) (δ i) (t i) := fun t o =>
      Prod.ext (blm_100 _ fun i => (o i trivial).1) (h2 fun i => (t i).2)
    refine ⟨_, ⟨⟨β, evr_100, η, generated_le_of_subset x.lv _ (one_dvd _) h1, rfl⟩, fun t o ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ => ?_⟩, _, m,
      (matrix_norm_bound_of_entry_bound p v).trans (congrArg _ (funext fun i => by rw [y2 i, mixed_anticommutator_eq_scaled_delta i]; rfl))⟩
    have o' : (fun i => aeval_preserves_congruence (γ i)⁻¹ (δ i)⁻¹ (t i)) ∈ elimination_ideal B r j := fun i _ => mul_vec_apply_mem_subring a x (is_admissible_matrix.admissible_inv a.l (g2 i)) (inv_mem (d1 i)) (o i trivial)
    refine ⟨o, _, o', polarization_symm ((tuple_relation_iff_coordinate_mem L o o').2 fun i => ⟨_, inv_mem (g1 i), _, inv_mem (d1 i), _, rfl, rfl⟩), ?_⟩
    rw [← exists_monomial_phase_transform a evr_100 η (pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic o'), matrix_norm_bound_of_entry_bound _ o', show (fun i => aeval_preserves_congruence (γ i) (δ i) _) = t from funext fun i => by
      simpa only [inv_inv] using exists_monomial_phase_transform a (is_admissible_matrix.admissible_inv a.l (g2 i)) (δ i)⁻¹ (o i trivial), ← determinant_product_equations_of_fintype, exists_monomial_phase_transform a evr_100 η (s map_zeta_ratio_inv_action)]
    exact map_zeta_ratio_inv_action
theorem commuting_span_involution_bound (l1 : analytic_regularity_hypothesis_3) (bilinear_operation_bound : mv_polynomial_degree_bound_1) (exists_monic_division_degree_bound : M ∣ M') : IterateGrowthBounds (elimination_ideal B r j) (B'.X _) (matrix_tuple_value M θ) (exists_generators_with_coordinate_ratios (co M') θ') (block_diagonal_adjoint e) :=
  ⟨mem_span_variables_of_constant_coeff_zero L, L'.mod, pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic, is_algebraic_of_mem_adjoin_1 a x exists_uniform_valuation_bound_of_is_algebraic L' l1 bilinear_operation_bound, fun _ => derivation_frame_base_change a x exists_uniform_valuation_bound_of_is_algebraic L L' exists_monic_division_degree_bound, fun _ => fin a x exists_uniform_valuation_bound_of_is_algebraic L L',
    ⟨fun c => continuousOn_finsetProd _ fun i _ => (ArithmeticMatrix.observable_filtration_of_binary_height_bound.continuous_on_coordinate a x L.norm_kronecker_eq_mul.2.2.2.choose_spec (c i)).comp
      (continuous_apply i).continuousOn fun _ u => u i trivial,
    fun c => (ArithmeticMatrix.observable_filtration_of_binary_height_bound.continuous_on_coordinate a x L'.norm_kronecker_eq_mul.2.2.2.choose_spec c).comp continuous_block_diagonal_adjoint.continuousOn (pow_mul_mem_of_span_mul_le a exists_uniform_valuation_bound_of_is_algebraic)⟩, fun _ u _ => homogeneous_dehomogenization_bound a x L u⟩
omit exists_uniform_valuation_bound_of_is_algebraic L L'
theorem finite_indexed_family_property (l1 : analytic_regularity_hypothesis_3) (bilinear_operation_bound : mv_polynomial_degree_bound_1) : level_change_dimension_condition := by
  intro g r j B B' e exists_uniform_valuation_bound_of_is_algebraic M M' κ κ' _ _ θ θ' exists_monic_division_degree_bound L L'
  have h := commuting_span_involution_bound a x exists_uniform_valuation_bound_of_is_algebraic L L' l1 bilinear_operation_bound exists_monic_division_degree_bound
  have exi_145 : subalgebra_compatibility := fun _ _ _ _ => Z.A.denominator_eq_one_of_valuation
  refine ⟨fun Z c => ?_, fun W s o => ?_⟩
  · rw [map_bilinear_expression a x exists_uniform_valuation_bound_of_is_algebraic L' (saturation_of_divisor_data.1 c).1]
    exact h.closed_lifted_family c
  · rw [map_bilinear_expression a x exists_uniform_valuation_bound_of_is_algebraic L' subset_rfl] at s
    rw [e2 a x L]
    exact ⟨h.directional_deriv_dimension_bound a.G exi_145 o s, h.dim_eq_of_directional_deriv a.G exi_145 o s⟩
end ArithmeticAlgebra.T
