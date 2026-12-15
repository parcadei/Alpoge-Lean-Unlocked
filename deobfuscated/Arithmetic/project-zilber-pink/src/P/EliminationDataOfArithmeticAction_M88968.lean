import P.ExistsRationalShiftDiagonal_M94039
import P.ArithmeticFamilyOfBase_M12598
import P.MemOrbitClosureOfMem_M29868
import P.ExistsRightInverseMinorBound_M72383

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem is_admissible_matrix.period_coordinate_list.polynomial_expression_bound_of_block (l : is_admissible_matrix.ComplexMatrixIdentities) {g r R : ℕ} (hB : PolynomialMatrix_4.ContainsSpecialLinear_1 R) (hg : g ≤ R) (hr : r ≤ R) {𝔭 : SiegelGeometry.Lie (g + r)} (h : ∀ A, A ∈ 𝔭 ↔ is_admissible_matrix.rational_block_condition A)
    {N : ℕ} (n : PolynomialMatrix_4.E 9 R ≤ N) : is_admissible_matrix.PolynomialExpressionBound 𝔭 N := by
  obtain ⟨f, pf, hf⟩ := exists_uniform_finite_index_bound l.scalar_field_condition _ (convex_chart_of_exponential_bound hB hg hr le_rfl) (𝔭 := 𝔭.toSubmodule) h
  have := hf ⊤ 0 ⟨∅, fun _ h => h.elim, fun x => ⟨fun _ _ h => h.elim, fun _ => trivial⟩⟩
  rw [top_inf_eq] at this
  exact expression_bound_of_finite_index (finite_index_span_condition_mono this (le_trans (PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 hB (pf.val PolynomialMatrix_4.Le.exists_exponential_counting_parameters).mono)) n))
namespace ArithmeticAlgebra.GradedPolynomialFractions
open finite_scale_index ArithmeticMatrix ArithmeticMatrix.coordinate_algebra_analytic_independence ArithmeticMatrix.PeriodDomainRepresentation Matrix
open SiegelGeometry (HomogeneousEliminationData)
open PolynomialMethods (ContainsSpecialLinear_1 GradedFractionGenerators bounded_automorphy_condition HeightGrowthBounds mem_succ_of_bounded_iteration)
variable {F : ℕ → ℕ} {S : DerivationEmbeddingInvariance}
theorem height_growth_of_le_1 {D : IsHypersurfacePresentation} {R R' : ℕ} (h : HeightGrowthBounds D R) (l : R ≤ R') : HeightGrowthBounds D R' :=
  ⟨h.1.trans l, ⟨h.2.1.1.trans l, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 l)⟩, fun j => PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (h.2.2 j) l⟩
theorem elimination_data_of_arithmetic_action (x : LieHeightHypotheses) {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) {M : ℕ} (m0 : 0 < M) (ad_cube_apply_eq_ad_apply : 3 ∣ M) {y} (u : y ∈ D.X) {γ} (h : γ ∈ D.norm_kronecker_eq_mul M) :
    HomogeneousEliminationData (C.θ M y) (C.θ M (arithmeticAction_1 γ y)) :=
  ((C.base M m0 ad_cube_apply_eq_ad_apply).1.sep y u _ ((((x.lv D M).1 γ).1 h).1.2.le ⟨y, u, rfl⟩)).2 ⟨γ, h, rfl⟩
theorem explicit_bound_of_embedding_weights (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) (fa : ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ i : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S i)) (transfer_invariant_valuation_predicate : GradedFractionGenerators F)
    (nm : PolynomialMethods.ExplicitInequalities_1 F S) (pd : matrix_ring_condition F) (ht : period_growth_number_field_polynomial_condition F S) : multivariate_polynomial_valuation_condition F^[42] S := by
  rintro g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨exists_common_period_mod_ideal, h_loc_14320, complex_transform, affine_product_remainder_le, h_loc_11158⟩
  obtain ⟨b, hg, hr, hM⟩ := differentiable_function_integral_estimate.rep_top_eq_smul.exi_138 lv exists_common_period_mod_ideal.1
  have m0 := lv.1
  have ad_cube_apply_eq_ad_apply := arithmetic_family_of_base lv
  have l1 := (lt_growth_function transfer_invariant_valuation_predicate R).le
  have exists_square_decomposition_of_quartic := (lt_growth_function transfer_invariant_valuation_predicate (F R)).le
  obtain ⟨_, _, go⟩ := g_of_lefschetz_and_symmetric_operators g M lv
  have combine_algebra_blocks := a.b.adm_100 g r M _ _ go
  obtain ⟨E', e', h', h_loc_10849⟩ := pd _ _ R complex_transform affine_product_remainder_le
  obtain ⟨U, u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero⟩ := exists_rational_shift_diagonal B.prod_map_permuted_ratio h'
  obtain ⟨α, a1, a2, a3⟩ := frame_matrix_recovers_point B.prod_map_permuted_ratio
  obtain ⟨𝔭, hp, hp'⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨f'⟩ := fa g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩
  obtain ⟨τ, hτ⟩ := (a.G.f.coefficient_norm_1 g).2.2.2
  obtain ⟨o, m⟩ : ∃ o, o ∈ B.X r := ⟨(_, B.D.y₀), ((a.l.continuous_group_condition g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
  have i0 : ∀ p : B.P r, (B.up h').image_kernel_factorizations (p.1, B.image_kernel_factorizations p) ∈ derivation_residue_set U := fun p => (triple_sub_one_mul_eq_zero _ _ _).2 rfl
  have ist_101 : ∀ p ∈ B.X r, (B.up h').image_kernel_factorizations (p.1, B.image_kernel_factorizations p) ∈ E'.X := fun p u => image_mem_iff_of_transform (B := B.up h') (p := (p.1, B.image_kernel_factorizations p)) ⟨u.1, image_mem_iff_of_transform u⟩
  have W : ∀ z, z ∈ analytic_sequence_of_auxiliary_hypotheses (B := B.up h') (𝔭, U) (o.1, B.image_kernel_factorizations o) ↔ ∃ p ∈ B.X r, z = (p.1, B.image_kernel_factorizations p) := by
    refine fun ⟨T, z⟩ => ⟨fun ⟨shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ => ?_, ?_⟩
    · obtain ⟨c, d, rfl⟩ := fib_100.int_102.exists_frame_coordinates (e := B.e) z
      obtain rfl : B.π (is_admissible_matrix.local_component_lifting T) = c := (triple_sub_one_mul_eq_zero _ _ d).1 ((Submodule.sub_mem_iff_left _ (i0 o)).1 ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
      exact ⟨(T, d), ⟨shifted_commutator_sandwich_eq_zero.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 ((h'.2.1 _ _).1 mul_106).2).2⟩, rfl⟩
    · rintro ⟨p, u, k⟩
      rw [k]
      exact ⟨(hp' _ m.1).2.1.ge u.1, ist_101 p u, sub_mem (i0 p) (i0 o)⟩
  have H := ht g M lv ⟨r, 𝔲, 𝒟, B.up h'⟩ f' (F R) ⟨⟨⟨exists_common_period_mod_ideal.1.1.trans l1, exists_common_period_mod_ideal.1.2.trans l1⟩, exists_common_period_mod_ideal.2.1.trans l1, fun i => (exists_common_period_mod_ideal.2.2.1 i).trans l1,
    is_admissible_matrix.period_coordinate_list.finite_index_span_condition_mono exists_common_period_mod_ideal.2.2.2 l1⟩, height_growth_of_le_1 affine_product_remainder_le l1, height_growth_of_le_1 complex_transform l1, h_loc_10849, fun i j k => PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (h_loc_11158 i j k) l1⟩ (𝔭, U) (o.1, B.image_kernel_factorizations o)
    ⟨(hp' _ m.1).1, ist_101 o m, u1, i0 o⟩ ⟨is_admissible_matrix.period_coordinate_list.polynomial_expression_bound_of_block a.l b hg hr hp (special_linear_of_iterate transfer_invariant_valuation_predicate (m := 0) b le_rfl), 2, le_trans (by decide) (b.trans l1), mem_subfield_of_algebraic_sequence⟩
  have h_loc_22997 : PolynomialMethods.Ari_100 M R := ⟨m0, ad_cube_apply_eq_ad_apply, hM⟩
  have v3 : PolynomialMethods.Ari_100 3 R := ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩
  have z0 : ∀ n, PolynomialMethods.dependent_automorphy_entries ℝ R (0 : complex_coordinate_condition n ℝ) := fun _ _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent (le_trans (by decide) b)
  have G := nm.transfer_invariant_valuation_predicate _ _ α 0 M M R affine_product_remainder_le h_loc_14320 h_loc_22997 h_loc_22997 (a2 R b) (z0 _) a1
  have G' := nm.transfer_invariant_valuation_predicate _ _ 1 0 M 3 R affine_product_remainder_le affine_product_remainder_le h_loc_22997 v3 (fun i j => by rw [one_apply]; exact dependent_indicator b _) (z0 _)
    (algebraic_independent_of_generation (fun x => by simp) fun y u => (exists_dense_bounded_degree_sequence y).symm ▸ u)
  have c : ∀ {D N}, HeightGrowthBounds D R → PolynomialMethods.Ari_100 N R → Fintype.card (Fin ((S.C D).r N)) ≤ F (F R) := fun s v =>
    (Fintype.card_fin _).trans_le ((nm.nm _ _ R s v).r.trans exists_square_decomposition_of_quartic)
  have K := bounded_multiindex_family transfer_invariant_valuation_predicate (b.trans (l1.trans exists_square_decomposition_of_quartic)) ((differentiable_function_integral_estimate.R.card_admissible_matrices_le b hg hr hM).trans ((special_linear_of_iterate transfer_invariant_valuation_predicate (m := 0) b le_rfl).trans exists_square_decomposition_of_quartic))
    ((Fintype.card_fin _).trans_le (exists_common_period_mod_ideal.2.1.trans (l1.trans exists_square_decomposition_of_quartic))) (c h_loc_14320 h_loc_22997) (c affine_product_remainder_le v3) (c affine_product_remainder_le h_loc_22997) 𝒟.α
    (fun i k => (Finsupp.le_degree k _).trans ((exists_common_period_mod_ideal.2.2.1 i).trans (l1.trans exists_square_decomposition_of_quartic))) H (PolynomialMethods.K.P.expression_bound_condition_mono G exists_square_decomposition_of_quartic) (PolynomialMethods.K.P.expression_bound_condition_mono G' exists_square_decomposition_of_quartic)
  refine (congrArg (bounded_automorphy_condition _) (funext fun z => propext ⟨?_, ?_⟩)).mp K
  · rintro ⟨u, v, w, ⟨_, ⟨γ, g1, δ, g2, q, k, rfl⟩, pa⟩, ⟨y₁, m1, s, s', s0, s1, e1⟩, ⟨y₂, dot_product_singleton_words, t, t', t0, t1, e2⟩, e⟩
    obtain ⟨p, n, rfl⟩ := (W q).1 k
    obtain ⟨j, hj⟩ := (combine_algebra_blocks.off p.1 n.1).2 none
    have bs := ((S.C B.E).base M m0 ad_cube_apply_eq_ad_apply).1
    obtain ⟨p1, p2⟩ := exists_nonzero_factor_scalars (x := u) (x' := v) (Function.ne_iff.2 ⟨_, hj⟩) (bs.model.ne _ (image_mem_iff_of_transform n))
      (polarization_symm (div_eq_of_homogeneous_elimination_1 (homogeneous_relation_product (((combine_algebra_blocks.mem γ).1 g1).2 _ n.1) (elimination_data_of_arithmetic_action x (S.C B.E) m0 ad_cube_apply_eq_ad_apply (image_mem_iff_of_transform n) g2)) pa))
    obtain ⟨δ₁, d1, rfl⟩ := (bs.sep _ (image_mem_iff_of_transform n) _ m1).1 (polarization_symm (div_eq_of_homogeneous_elimination_1 ⟨s, s0, congrArg Prod.fst e1⟩ p2))
    obtain ⟨δ₂, d2, rfl⟩ := (bs.sep _ (image_mem_iff_of_transform n) _ dot_product_singleton_words).1 (polarization_symm (div_eq_of_homogeneous_elimination_1 ⟨t, t0, congrArg Prod.fst e2⟩ p2))
    obtain ⟨β, -, β', d3, analytic_complexity_bound⟩ := ((y.lp _ _ _ _ B.prod_map_permuted_ratio).1 M δ₁ ad_cube_apply_eq_ad_apply).1 d1
    obtain ⟨N, hN⟩ := exists_common_degree 𝒟
    replace e1 : w = s' • (S.C B.D).θ M (exists_positive_trace_ratio α *ᵥ arithmeticAction_1 δ₁ (fib_100.thi_100 B.e _ _) + 0) := congrArg Prod.snd e1
    replace e2 : z.2 = t' • (S.C B.E).θ 3 (exists_positive_trace_ratio 1 *ᵥ _ + 0) := congrArg Prod.snd e2
    rw [fib_100.int_102.frame_action_compatibility analytic_complexity_bound, a3] at e1
    rw [exists_dense_bounded_degree_sequence] at e2
    refine ⟨p, n, ?_, div_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action x _ three_pos dvd_rfl (image_mem_iff_of_transform n) (fib_100.generated_le_of_subset ad_cube_apply_eq_ad_apply d2)) ⟨t', t1, e2⟩⟩
    rw [show z.1 = first_factor_relation_of_product (is_admissible_matrix.compare_compatible_matrix_images 𝒟.α u) w from funext e]
    exact homogeneous_relation_product (compatible_images_preserve_relation hN (polarization_symm p1)) (div_eq_of_homogeneous_elimination_1 (elimination_data_of_arithmetic_action x _ m0 ad_cube_apply_eq_ad_apply n.2 d3) ⟨s', s1, e1⟩)
  · rintro ⟨p, n, ⟨s, s0, e1⟩, t, t0, e2⟩
    refine ⟨is_admissible_matrix.co M p.1, (S.C B.E).θ M (B.image_kernel_factorizations p), s • (S.C B.D).θ M p.2, ⟨_, coordinate_algebra_analytic_independence.mem_orbit_closure_of_mem ((W _).2 ⟨p, n, rfl⟩), 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨_, image_mem_iff_of_transform n, 1, s, one_ne_zero, s0, Prod.ext (one_smul _ _).symm (congrArg (s • (S.C B.D).θ M ·) (a3 _ _).symm)⟩,
      ⟨_, image_mem_iff_of_transform n, 1, t, one_ne_zero, t0, Prod.ext (one_smul _ _).symm (e2.trans (congrArg (t • (S.C B.E).θ 3 ·) (exists_dense_bounded_degree_sequence _).symm))⟩,
      fun i => (congrFun e1 i).trans (mul_left_comm _ _ _)⟩
theorem level_correspondence_compatibility_1 (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 8)
    (fa : ∀ S, is_admissible_theta_system S → ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ i : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S i)) :
    point_direction_relation (fun F S => matrix_ring_condition F ∧ period_growth_number_field_polynomial_condition F S) fun F S => multivariate_polynomial_valuation_condition F S ∧ valuation_frame_condition_3 F S := fun F S p h => by
  have transfer_invariant_valuation_predicate := p.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  have L := explicit_bound_of_embedding_weights a x y g_of_lefschetz_and_symmetric_operators (fa S p.pairing_bound_of_geometric_decay) transfer_invariant_valuation_predicate p.nm h.1 h.2
  refine ⟨fun g M lv i f R k => PolynomialMethods.K.P.expression_bound_condition_mono (L g M lv i f R k) (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (n := 99) (by norm_num) R), fun g M lv i => ?_⟩
  replace lv : differentiable_function_integral_estimate.Ari_100 8 g M := lv.mono (Nat.le_succ 8) le_rfl
  obtain ⟨f⟩ := fa S p.pairing_bound_of_geometric_decay g M lv i
  obtain ⟨f, hf⟩ := exists_quasiperiodic_lift transfer_invariant_valuation_predicate p.nm a y y.conj l1 PolynomialMethods.K.box_parametrization_principle.exists_bounded_conjugate_fields g_of_lefschetz_and_symmetric_operators al lv f
  refine ⟨f, fun R k => ?_⟩
  obtain ⟨b, -, -, hM⟩ := differentiable_function_integral_estimate.rep_top_eq_smul.exi_138 lv k.1.1
  have l := (lt_growth_function transfer_invariant_valuation_predicate R).le
  have c : Fintype.card f.map_aeval_eq_zero_of_ker_le.κ ≤ F^[2] R := by
    refine le_trans (le_of_eq ((Fintype.card_prod _ _).trans (by rw [Fintype.card_fin, Fintype.card_fin]))) (le_trans (PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter (j := 0) (b.trans l)
      (k.1.2.1.trans l) (p.nm.nm _ M R k.2.1 ⟨lv.1, arithmetic_family_of_base lv, hM⟩).r) ((stage_bound_mono_1 (by decide) _).trans (transfer_invariant_valuation_predicate.le _)))
  have u := iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 2) (n := 99) (by norm_num) R
  refine ⟨c.trans u, dependent_mono_1 (hf R k) u, fun T _ => T.card_le_univ.trans (c.trans u), PolynomialMethods.K.P.expression_bound_condition_mono ?_ (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 9 + 42) (n := 99) (by norm_num) R)⟩
  rw [Function.iterate_add_apply]
  refine (congrArg (bounded_automorphy_condition _) (funext fun z => propext ⟨fun ⟨_, q, n, e, _⟩ => ⟨q, n, e⟩, fun ⟨q, n, e⟩ => ⟨_, q, n, e, 1, one_ne_zero, rfl⟩⟩)).mp
    (bounded_automorphy_projection transfer_invariant_valuation_predicate (b.trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 0) (by norm_num) R)) (c.trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (by norm_num) R)) ((Fintype.card_fin _).trans_le
      ((p.nm.nm _ 3 R k.2.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) b⟩).r.trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (m := 1) (by norm_num) R))) (L g M lv i f R k))
theorem quasiperiodic_lift_criterion (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (y : FiberAnalyticHypotheses) (l1 : analytic_regularity_hypothesis_3) (g_of_lefschetz_and_symmetric_operators : is_admissible_matrix.arithmetic_level_condition 8) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 8)
    (fa : ∀ S, is_admissible_theta_system S → ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ i : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S i)) (pd : ∀ F, GradedFractionGenerators F → matrix_ring_condition F) : valuation_and_frame_transfer :=
  fun F S p h => level_correspondence_compatibility_1 a x y l1 g_of_lefschetz_and_symmetric_operators al fa F S p ⟨pd F p.transfer_invariant_valuation_predicate.toGradedFractionGenerators, h⟩
end ArithmeticAlgebra.GradedPolynomialFractions
