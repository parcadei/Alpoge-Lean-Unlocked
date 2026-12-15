import P.ArithmeticCompatibility_M13139
import P.IsAlgebraicOfMulLeSpanPow_M97296

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace ArithmeticMatrix.observable_filtration_of_binary_height_bound
open finite_scale_index PeriodDomainRepresentation Filter Topology MvPolynomial Matrix Metric
open SiegelGeometry (WittCoordinateLift HomogeneousEliminationData)
open SiegelGeometry.F (exists_valuation_comparison_family complex_point_set ProjectiveImageCriterion exists_column_choice_for_det_product exists_intermediate_field_with_indep_generators)
open is_admissible_matrix (co theta_coordinate_value_pow_four_transform ThetaMonodromyCriterion)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition B.D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {h_arg_11399 : Finset (Finset (SiegelGeometry.FiniteRelationWitnesses g M))} {l : B.L r} {x z : B.P r}
theorem _root_.AlgebraicPolynomials.arithmetic_weight_reduction {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) (l1 : analytic_regularity_hypothesis_3) (exists_square_decomposition_of_quartic : analytic_hypothesis_2) (q : AlgebraicPolynomials.arithmetic_height_compatibility infinite_place_bounds_1) (complex_of_rooted_direction_system : AlgebraicPolynomials.period_subspace_preimage_closed infinite_place_bounds_1) (transport_cartan_weight : AlgebraicPolynomials.infinite_place_polynomial_bound_1 infinite_place_bounds_1) : AlgebraicPolynomials.infinite_place_height_bound infinite_place_bounds_1 := fun g =>
  differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (q g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (complex_of_rooted_direction_system g) (transport_cartan_weight g))))
  fun M _ ⟨⟨c, h_arg_11399, hg⟩, q, complex_of_rooted_direction_system, transport_cartan_weight⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ _ θ 𝒯 s l x n => by
  have b := a.b.adm_100 g r M c h_arg_11399 hg
  obtain ⟨⟨h_arg_1630, local_congruence_of_intertwining⟩, q, -⟩ := q r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s
  obtain ⟨n', w', -⟩ := ArithmeticMatrix.L.exists_kernel_factorization_preimage a d n
  have hW := (((l1 g r B).2 l x).2 n).2.1
  have : Countable (transform_compatible B.E.n ℤ) := inferInstanceAs (Countable (Fin B.E.n → Fin B.E.n → ℤ))
  have : Countable (matrix_transformation_group B.E.n) := Units.val_injective.countable
  refine algebraic_of_affine_coordinates a.G a.k local_congruence_of_intertwining hW (fun η : B.E.norm_kronecker_eq_mul 3 => {z | z.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations z ∈ arithmeticAction_1 η.1 '' B.E.analytic_sequence_of_auxiliary_hypotheses (ArithmeticMatrix.L.affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x)})
    (fun η => ?_) fun z hz => ?_
  · obtain ⟨t1, t2, matrix_submodule_bound_combined⟩ := finite_scale_index.local_approximation_bound.trdeg_of_independent_coordinate_polynomials y.lv y.lie_compatible_arithmetic_action (((y.lv B.E 3).1 η.1).1 η.2).1 n'
    by_cases ne : ∃ p : B.P r, p.1 ∈ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations p ∈ arithmeticAction_1 η.1 '' B.E.analytic_sequence_of_auxiliary_hypotheses (ArithmeticMatrix.L.affine_lie_morphism_of_torsion_fixed l) (B.image_kernel_factorizations x)
    swap
    · exact ⟨0, Nat.zero_le _, ∅, fun _ => x, fun z h => (ne ⟨z, h⟩).elim, fun _ h => h.elim⟩
    obtain ⟨p, p1, p2⟩ := ne
    replace p2 := t2.le p2
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, -⟩ := (a.l.analytic_continuity_2 g r _ _ n.1).2.1 _ p1
    obtain ⟨v1, v2⟩ := (y.polynomial_continuity_2 _ _ _ t1).1 _ p2
    have valuation_eq_uniformizer_pow_2 : lie_subspace_compatible (B := B) (l.1, (ArithmeticMatrix.L.affine_lie_morphism_of_torsion_fixed l).map (inv_height_bound_iff_mul_mem η.1).mulVecLin) p := ⟨u1, v1⟩
    obtain ⟨⟨Ω, Φ, op, -, -, -, im, ana_103, -⟩, -⟩ := exists_square_decomposition_of_quartic g r B _ p valuation_eq_uniformizer_pow_2
    refine ⟨_, ?_, Ω, Φ, fun z h => im.ge ⟨mem_subfield_of_algebraic_sequence.ge h.1, (finite_scale_index.local_approximation_bound.chart_fiber_eq p2.2).ge (t2.le h.2)⟩, fun w hw => analytic_at_chart_coordinate a y s (ana_103 w hw)
      ((op.eventually_mem hw).mono fun w u => (((l1 g r B).2 _ p).2 valuation_eq_uniformizer_pow_2).2.1 (im.le ⟨w, u, rfl⟩))⟩
    exact (ArithmeticMatrix.L.twice_valuation_bound_eq_lift_add_finrank a valuation_eq_uniformizer_pow_2.1.2.1).le.trans ((add_le_add (ArithmeticMatrix.L.valuation_bound_eq_of_restriction a n.1 p1).le
      ((ArithmeticMatrix.L.dyadic_bound_mono inf_le_left).trans (v2.trans matrix_submodule_bound_combined).le)).trans (ArithmeticMatrix.L.twice_valuation_bound_eq_lift_add_finrank a n.1.2.1).ge)
  obtain ⟨T, hT, e⟩ := transport_cartan_weight r l.1 x.1 n.1
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (s.model.ne _ hz.1.2)
  obtain ⟨γ, u, T', h', e'⟩ := (Set.ext_iff.1 e z.1).2 ⟨hz.1.1, fun f hf => by
    obtain ⟨k, P, p, -, rfl⟩ := hT hf
    have ev : ∀ w : B.P r, eval (exists_generators_with_coordinate_ratios (co M) θ w) (rename (·, i) P) = θ w.2 i ^ k * eval (co M w.1) P := fun w => by
      rw [eval_rename, ← is_admissible_matrix.homogeneous_ideal_vanishes_smul p]
      exact congrArg (eval · P) (funext fun _ => mul_comm _ _)
    have := hz.2 _ ⟨k, rename (·, i) P, p.rename_isHomogeneous, fun _ => trivial, rfl⟩ fun w hw => (ev w).trans
      (mul_eq_zero_of_right _ (((Set.ext_iff.1 e w.1).1 ⟨1, one_mem _, _, hw.1, (is_admissible_matrix.one_matrix_action _).symm⟩).2 _ hf))
    exact (mul_eq_zero.1 ((ev z).symm.trans this)).resolve_left (pow_ne_zero _ hi)⟩
  have dependent_pair_germ_bound : HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) θ ((T', z.2) : B.P r)) (exists_generators_with_coordinate_ratios (co M) θ z) :=
    homogeneous_elimination_prod (by rw [e']; exact ((b.mem γ).1 u).2 _ h'.1) ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  obtain ⟨_, ϑ, 𝒱, s'⟩ := y.base B.E 3 three_pos dvd_rfl
  obtain ⟨-, η, hη, v, wed_100, e⟩ := local_parameter_subset (((q ⊤).1 _).1 (complex_of_rooted_direction_system r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s _ ((y.homogeneous_pullback_vanishing B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _).1
    (y.alg B.E 3 _ ϑ 𝒱 three_pos dvd_rfl s' _ _ n').1.1))).1 (fun w hw => ⟨hW hw, finite_scale_index.local_approximation_bound.subset_group_saturation _ _ (w' w hw)⟩)
    (local_parameter_mem_of_elimination hz (y := (T', z.2)) ⟨h'.1, hz.1.2⟩ (polarization_symm dependent_pair_germ_bound))
  exact ⟨⟨η, hη⟩, _, ⟨h', v, wed_100, e.symm⟩, dependent_pair_germ_bound⟩
theorem _root_.AlgebraicPolynomials.is_algebraic_of_mul_le_span_pow {infinite_place_bounds_1 : ℕ} (lb : AlgebraicPolynomials.ArithmeticCompatibility infinite_place_bounds_1) (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (homogeneous_relation_matrix : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) : AlgebraicPolynomials.valuation_condition_of_polynomial_system infinite_place_bounds_1 := fun t l1 exists_square_decomposition_of_quartic q lc has_deriv_at_linear_exp_action g =>
  differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (lb.good g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (homogeneous_relation_matrix g) (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (q g) (has_deriv_at_linear_exp_action g))))
  fun M m0 ⟨⟨c, h_arg_11399, hg⟩, homogeneous_relation_matrix, q, has_deriv_at_linear_exp_action⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ _ θ 𝒯 s l x n u => by
  have b := a.b.adm_100 g r M c h_arg_11399 hg
  obtain ⟨⟨h_arg_1246, exists_projective_image_data⟩, -⟩ := homogeneous_relation_matrix r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s
  obtain ⟨⟨h_arg_1630, local_congruence_of_intertwining⟩, q, -⟩ := q r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s
  obtain ⟨K₀, c₀, r₀⟩ := has_deriv_at_linear_exp_action r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s l x n
  obtain ⟨⟨Ω, Φ, op, commuting_span_involution_bound, z, -, im, ana_103, inj, -⟩, -⟩ := exists_square_decomposition_of_quartic g r B l x n
  obtain ⟨-, hW, tez_100, -⟩ := ((l1 g r B).2 l x).2 n
  have exists_subst_hom_preserving_constant : Φ '' Ω ⊆ B.X r := im.le.trans hW
  have h_loc_13500 : PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x) ⊆ B.X r := by
    rintro _ ⟨γ, u, δ, v, w, hw, rfl⟩
    obtain ⟨l', n', e, -⟩ := level_three_congruence a y t ad_cube_apply_eq_ad_apply u v n
    exact (((l1 g r B).2 _ _).2 n').2.1 (e.le ⟨w, hw, rfl⟩)
  have F := filtration_polynomial_data a.G a.k local_congruence_of_intertwining hW op commuting_span_involution_bound z im
    (fun w hw => analytic_at_chart_coordinate a y s (ana_103 w hw) ((op.eventually_mem hw).mono fun w u => exists_subst_hom_preserving_constant ⟨w, u, rfl⟩))
    (fun w hw => scalar_eq_zero_of_tangent_relation a y b s op exists_subst_hom_preserving_constant ana_103 hw (inj w hw)) fun p hp c h0 hy => by
      obtain ⟨K, s1, s2, ev⟩ := homogeneous_dehomogenization_bound y b s m0 ad_cube_apply_eq_ad_apply hp h0
      obtain ⟨q, hq, q0, e⟩ := exists_multiple_of_eigenvalue_mem (exists_finite_valuation_cover_2 a y t lc m0 ad_cube_apply_eq_ad_apply n s1 s2) (fun _ h => local_congruence_of_intertwining.ne _ (s1 h.2))
        (fun c => (continuous_on_coordinate a y s c).mono fun _ h => s1 h.2) (ev.mono fun u h z hz z0 e => by
          obtain ⟨p, k, o, o'⟩ := exists_mutual_orbit_representative a s1 (h z (hW hz) z0 e)
          exact ⟨p, ⟨orbit_locus_mono (Set.singleton_subset_iff.2 hz) o, k⟩, (coefficient_property_of_finite_expansion b s (s1 k) (hW hz)).2 o'⟩) hy
      obtain ⟨w, hw, -, o⟩ := exists_mutual_orbit_representative a hW hq.1
      exact ⟨w, hw, div_eq_of_homogeneous_elimination_1 ((coefficient_property_of_finite_expansion b s (hW hw) (s1 hq.2)).2 o) (projective_ratio_map q0 h0 e)⟩
  obtain ⟨sum_mul_map_sub_sum, fl, -⟩ := F K₀ c₀ r₀
  have e : local_parameter (B.X r) (exists_generators_with_coordinate_ratios (co M) θ) (analytic_sequence_of_auxiliary_hypotheses l x) = PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x) := Set.Subset.antisymm
    (fun p hp => by
      obtain ⟨w, hw, o⟩ := fl p hp
      exact orbit_locus_mono (Set.singleton_subset_iff.2 hw) ((coefficient_property_of_finite_expansion b s (hW hw) hp.1).1 o)) fun p hp => by
      obtain ⟨w, hw, -, o⟩ := exists_mutual_orbit_representative a hW hp
      exact local_parameter_mem_of_elimination ⟨hW hw, fun _ _ h => h w hw⟩ (h_loc_13500 hp) ((coefficient_property_of_finite_expansion b s (hW hw) (h_loc_13500 hp)).2 o)
  rw [e] at sum_mul_map_sub_sum
  have un : ∀ (l' : B.L r) p, is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l'.1 → analytic_sequence_of_auxiliary_hypotheses (is_admissible_matrix.bounded_doubled_coordinates g 𝔲, ⊥) p ⊆ analytic_sequence_of_auxiliary_hypotheses l' p := fun _ _ h _ v =>
    ⟨is_admissible_matrix.auxiliary_set_mono h _ v.1, ArithmeticMatrix.L.auxiliary_set_mono bot_le v.2⟩
  have h_loc_16281 : SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x)) := ⟨((q ⊤).1 _).2 ⟨sum_mul_map_sub_sum.1, by
    rintro _ ⟨γ, u', δ, v, w, hw, rfl⟩
    obtain ⟨l', -, e', h⟩ := level_three_congruence a y t ad_cube_apply_eq_ad_apply u' v (tez_100 w hw).1
    refine (un l' _ (h _ u)).trans (e'.ge.trans ?_)
    rintro _ ⟨w', hw', rfl⟩
    exact ⟨γ, u', δ, v, w', (tez_100 w hw).2.1.le hw', rfl⟩⟩, sum_mul_map_sub_sum.2.1,
    fun Y Z h h' => sum_mul_map_sub_sum.2.2 Y Z (((q ⊤).1 _).1 h).1 (((q ⊤).1 _).1 h').1⟩
  refine ⟨h_loc_16281, ?_⟩
  obtain ⟨S, cS, d⟩ := valuation_family_specialization_eq a.G a.k exists_projective_image_data h_loc_16281
  obtain ⟨-, -, p, hp, sub, exists_finite_level_representatives⟩ := F _ (lie_102 (cS.union (Set.countable_coe_iff.1 c₀))) fun z hz =>
    ((a.k.hRK _ _ K₀ _ _ (local_congruence_of_intertwining.ne z (hW hz)) (local_congruence_of_intertwining.ne z (hW hz))).2.2.2 _ fun t h => Subfield.subset_closure (.inr h)).1.trans (r₀ z hz)
  exact (congrArg (· + _) (d _ (fun t h => Subfield.subset_closure (.inl h)) p (mem_orbit_closure_of_mem hp)
    (Set.Subset.trans (e.ge.trans (local_parameter_subset (is_admissible_matrix.closed_mono_coefficients (Set.subset_univ _) (is_admissible_matrix.coordinate_constraint_closed _ _ _ _)) sub))
      (is_admissible_matrix.point_closure_subset_closed (((q _).1 _).1 (is_admissible_matrix.coordinate_constraint_closed _ _ _ _)).1 (is_admissible_matrix.mem_own_fiber _ _ (hW hp)))))).trans
    ((((q _).2 p (hW hp)).2.2 (((un l p u).trans (tez_100 p hp).2.1.le).trans sub)).symm.trans exists_finite_level_representatives)
theorem _root_.AlgebraicPolynomials.infinite_place_of_weight_and_height {infinite_place_bounds_1 : ℕ} (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (homogeneous_relation_matrix : AlgebraicPolynomials.arithmetic_degree_compatibility infinite_place_bounds_1) (al : AlgebraicPolynomials.arithmetic_polynomial_degree_condition_2 infinite_place_bounds_1) : AlgebraicPolynomials.infinite_place_bound_condition_2 infinite_place_bounds_1 := fun g =>
  differentiable_function_integral_estimate.arithmetic_index_condition.mono (differentiable_function_integral_estimate.arithmetic_index_condition.eve_100 (homogeneous_relation_matrix g) (al g)) fun M _ ⟨homogeneous_relation_matrix, al⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ _ θ 𝒯 s => by
  obtain ⟨⟨h_arg_1246, local_congruence_of_intertwining⟩, -⟩ := homogeneous_relation_matrix r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s
  have sum_mul_map_sub_sum : ∀ S, period_function_space_2 M 𝔲 S → SiegelGeometry.F.matrix_domain_condition (B.X r) (exists_valuation_comparison_family (exists_generators_with_coordinate_ratios 𝒟.θ θ)) S := by
    rintro _ ⟨l, x, n, u, rfl⟩
    exact (al r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B κ θ 𝒯 s l x n u).1
  refine ⟨⟨sum_mul_map_sub_sum, fun W w => ?_⟩, fun W 𝒞 w => finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining w⟩
  have differential_lie_comparison_sigma : W ⊆ B.X r := by obtain ⟨⟨T, -, rfl⟩, -⟩ := w; exact fun _ h => h.1
  obtain ⟨x₁, h₁⟩ := w.2.1
  obtain ⟨𝔭, p1, p2⟩ := (a.l.module_condition_1 g r).2.1
  obtain ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_subring⟩, m768693⟩ := (a.G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1.wf {S | period_function_space_2 M 𝔲 S ∧ W ⊆ S}
    ⟨_, ⟨(𝔭, ⊤), x₁, ⟨(p2 _ (differential_lie_comparison_sigma h₁).1).1.exists_spanning_field_generators a.l, ArithmeticMatrix.L.image_mem_iff_of_transform (differential_lie_comparison_sigma h₁), fun _ _ _ _ => trivial, fun _ _ => finite_scale_index.L.mem_derivation_residue_set_top⟩,
      fun A h => (p1 A).2 (((l1 g r B).1 𝔲 𝒟.symm x₁ (differential_lie_comparison_sigma h₁)).2.1.1.2.1 A h), rfl⟩,
      fun v h => mem_orbit_closure_of_mem ⟨(p2 _ (differential_lie_comparison_sigma h₁).1).2.1.ge (differential_lie_comparison_sigma h).1, ArithmeticMatrix.L.image_mem_iff_of_transform (differential_lie_comparison_sigma h), finite_scale_index.L.mem_derivation_residue_set_top⟩⟩ fun S h => (sum_mul_map_sub_sum S h.1).1
  refine ⟨_, ⟨⟨l, x, n, u, rfl⟩, sigma_mem_subring⟩, ?_⟩
  rintro _ ⟨⟨k, z, n', u', rfl⟩, h_arg_12040⟩
  have : Countable (transform_compatible B.D.n ℤ) := inferInstanceAs (Countable (Fin B.D.n → Fin B.D.n → ℤ))
  have : Countable (matrix_transformation_group B.D.n) := Units.val_injective.countable
  have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (SiegelGeometry.power_series_order_ideal (g + r) → SiegelGeometry.power_series_order_ideal (g + r) → ℤ))
  have : Countable (SiegelGeometry.GermExpressionBound (g + r)) := Subtype.countable
  have exists_minor_with_bounded_coordinates_1 := (((l1 g r B).2 l x).2 n).2.1
  have log_product_ratio_le_matrix_bound := (((l1 g r B).2 k z).2 n').2.1
  have key : ∀ p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M, (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z).Nonempty →
      period_function_space_2 M 𝔲 (PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z)) := fun p ⟨v, h, h'⟩ => by
    obtain ⟨k', m, e, eva_110⟩ := level_three_congruence a y t ad_cube_apply_eq_ad_apply p.1.2 p.2.2 n'
    obtain ⟨a1, a2, -⟩ := (((l1 g r B).2 l x).2 n).2.2.1 v h
    obtain ⟨evr_100, blm_100, -⟩ := (((l1 g r B).2 k' _).2 m).2.2.1 v (e.le h')
    obtain ⟨c1, c2⟩ := ArithmeticMatrix.L.analytic_set_eq_inter a a1 evr_100
    exact ⟨_, v, c1, le_inf u (eva_110 _ u'), by rw [c2, a2, blm_100, e]⟩
  obtain ⟨_, ⟨p, hp, rfl⟩, c⟩ := finite_scale_index.local_approximation_bound.projective_image_closed_family a.G.f.binary_polynomial_1 local_congruence_of_intertwining w ((Set.to_countable
    {p : is_admissible_matrix.iterated_ratio_analytic_criterion g r M × B.D.norm_kronecker_eq_mul M | (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z).Nonempty}).image
      fun p => PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence p.1.1 p.2.1 '' analytic_sequence_of_auxiliary_hypotheses k z)) (by rintro _ ⟨p, hp, rfl⟩; exact (sum_mul_map_sub_sum _ (key p hp)).1) fun v wed_100 => by
    obtain ⟨p, hp, o, o'⟩ := exists_mutual_orbit_representative a exists_minor_with_bounded_coordinates_1 (sigma_mem_subring wed_100)
    obtain ⟨γ, h1, δ, h2, q, hq, e⟩ := relation_closure_subset a log_product_ratio_le_matrix_bound (orbit_locus_mono (Set.singleton_subset_iff.2 (h_arg_12040 wed_100)) o)
    have m : p ∈ analytic_sequence_of_auxiliary_hypotheses l x ∩ aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses k z := ⟨hp, q, hq, e.symm⟩
    exact ⟨_, ⟨(⟨γ, h1⟩, ⟨δ, h2⟩), ⟨p, m⟩, rfl⟩, orbit_locus_mono (Set.singleton_subset_iff.2 m) o'⟩
  refine Set.Subset.trans (m768693 ⟨key p hp, c⟩ (orbit_locus_mono Set.inter_subset_left)) ((orbit_locus_mono ?_).trans (relation_closure_subset a log_product_ratio_le_matrix_bound))
  rintro _ ⟨-, q, hq, rfl⟩
  exact ⟨_, p.1.2, _, p.2.2, q, hq, rfl⟩
end ArithmeticMatrix.observable_filtration_of_binary_height_bound
end
