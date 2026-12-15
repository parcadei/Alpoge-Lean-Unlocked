import P.NatFunctionGrowthCondition_M40368
import P.ValuationPolynomialEstimateOfFieldHypo_M50994
import P.LieWordScalarExtension_M47011

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace finite_scale_index.H.E
open Matrix Complex MvPolynomial finite_scale_index.IsHypersurfacePresentation Filter Topology
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial finite_place_sum ClosedProjectiveEmbedding ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1)
open SiegelGeometry.weighted_degree_sequence_condition (Pol_100 complexify_polynomial_1 difference_eq_sum_self_pairings bounded_weighted_family_estimate rename_option_variables complex_neighborhood_condition rational_growth_condition valuation_neighborhood_condition IsFractionFieldImage exists_residue_specialization exi_101 reindex_fin_succ_apply exists_finite_matrix_presentation one_analytic_and_order_zero)
open SiegelGeometry.holds_for_admissible_forms (matrix_point_compatibility)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.holds_after_finite_extension (TranslatedThresholdFamily conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData exists_rational_matrix_polynomials act_on_analytic_coordinates GermExpressionBound invariant_forms_submodule)
attribute [local irreducible] PolynomialMethods.A PolynomialMatrix_4.E
set_option maxHeartbeats 800000 in
theorem uniform_differential_bound_after_extension : holds_after_finite_extension.differential_continuity_condition_36 → holds_after_finite_extension.UniformBounds_1 → SiegelGeometry.holds_for_admissible_forms.uniformized_torsion_subgroup → holds_after_finite_extension.weierstrass_arithmetic_condition_12 → holds_after_finite_extension.automorphic_period_and_dual_lattice_laws → holds_after_finite_extension.differential_extension_condition_2 → SiegelGeometry.scalar_extension_condition_1.scaled_corrections_mem_valuation_subring → SiegelGeometry.scalar_extension_condition_1.binary_cubic_covariant → SiegelGeometry.scalar_extension_condition_1.intermediate_field_matrix_condition_4 → MatrixSubmoduleGeometry.joint_observable_filtration → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_specialization_principle →
    SiegelGeometry.weighted_degree_sequence_condition.embedding_conjugacy_condition → SiegelGeometry.weighted_degree_sequence_condition.intermediate_field_valuation_bound_7 → number_field_valuation_hypothesis_7 → valuative_field_condition_2 → subfield_valuation_hypothesis → paired_orbit_test_and_nontriviality → intermediate_valuation_hypothesis_4 → SiegelGeometry.weighted_degree_sequence_condition.valuation_extension_neighborhood_hypothesis → SiegelGeometry.weighted_degree_sequence_condition.valued_intermediate_field_condition_1 → SiegelGeometry.weighted_degree_sequence_condition.neighborhood_valuation_extension_condition → SiegelGeometry.weighted_degree_sequence_condition.group_image_intersection_density_bound → SiegelGeometry.weighted_degree_sequence_condition.density_bound_on_disjoint_union →
    ArithmeticAlgebra.R.nat_function_growth_condition_3 → ArithmeticAlgebra.R.residue_specialization_mem_principle := by
  intro analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 analytic_continuity_24 p1 h3 matrix_lattice_of_coprime_level f2 re exists_polynomial_relations_of_integral op h_arg_12516 h_arg_407 h_arg_14824 differential_data h_arg_8393 h_arg_4945 h_arg_10668 h_arg_3062 h_loc_3168 h_le_6095 h_arg_12863 D C ζ valuation_filtration_piece m n prime_dvd_of_deriv_eq_zero_of_residue_eq_zero evr_100 blm_100
  classical
  have definable_vector_combination := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.exi_138
  have dou_100 := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.dou_100
  have pairing_bound_of_geometric_decay : graded_analytic_condition C := prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.pairing_bound_of_geometric_decay.imp fun _ h => h.2
  obtain ⟨c1, bracket_quadratic_form_le, h_arg_8865⟩ := lie_word_scalar_extension analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 p1 matrix_lattice_of_coprime_level re exists_polynomial_relations_of_integral op prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m n evr_100 blm_100
  obtain ⟨c2, definable_formula_exists_arrays, h_arg_4838⟩ := exists_bounded_filtration_index p1 h3 f2 prime_dvd_of_deriv_eq_zero_of_residue_eq_zero m n evr_100
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, eva_104, h_arg_12863⟩ := PolynomialMethods.NumberFieldPolynomials_5.image_kernel_factorizations (i := 214) (h_arg_12863 D _ c2 (Fin n) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero.derivation_eq_on_transcendence_basis.up (PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound le_rfl)) definable_formula_exists_arrays)
  obtain ⟨_, h_arg_12516⟩ := h_arg_12516 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_407⟩ := h_arg_407 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_14824⟩ := h_arg_14824 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, differential_data⟩ := differential_data D C ζ dou_100 m n pairing_bound_of_geometric_decay
  obtain ⟨_, h_arg_8393⟩ := h_arg_8393 D C ζ dou_100 m n pairing_bound_of_geometric_decay
  refine ⟨(c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + curve_point_vanishing_of_fiber_hypotheses, by repeat' first | exact PolynomialMethods.NumberFieldPolynomials_5.polynomial_sum_range_bound ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.up ‹_› | exact PolynomialMethods.NumberFieldPolynomials_5.algebraic_relation_of_cofinite_specializations definable_vector_combination (by decide) | with_reducible first | apply PolynomialMethods.NumberFieldPolynomials_5.ad definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_bounded_conjugate_cocharacter definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.exists_uniform_valuation_bound_of_is_algebraic definable_vector_combination | apply PolynomialMethods.NumberFieldPolynomials_5.trace_mul_nilpotent_eq_zero definable_vector_combination, ?_⟩
  clear bracket_quadratic_form_le definable_formula_exists_arrays eva_104 evr_100 blm_100 analytic_condition_of_graded_generators ub c0 coeff_add_2 analytic_map_continuity_4 p1 h3 matrix_lattice_of_coprime_level f2 re exists_polynomial_relations_of_integral op
  intro L _ _ _ I x S X Z T ξ ev N U N₀ v K hD int_109 eventually_det_norm_controls_sum wed_100
  have log_product_ratio_le_matrix_bound := hD.two
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨g, R, LieBracketRetractConditions, 𝒮, Γ, hC, s, hs, s1, rfl, determinant_product_equations_of_pos⟩ := h_arg_8865 L I T ξ x S X Z ev N hD ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans int_109)
  replace hC := auxiliary_polynomial_bounds_mono hC (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right c1 1))
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, eve_101, M, hP, hG⟩ := h_arg_12863 g R (Fin m) (X ^ (c1 + 1) : ℕ) (rename_option_variables LieBracketRetractConditions) 𝒮 Γ (by exact_mod_cast log_product_ratio_le_matrix_bound.trans h_le_4436)
    hC.nd.2.1 ⟨rename (finSuccEquiv n) LieBracketRetractConditions, by simp [rename_option_variables]⟩ hC.local_orbit_comparison.1 hC.local_orbit_comparison.2.1 hC.local_orbit_comparison.2.2.2 hC.local_orbit_comparison.2.2.1
    (h_arg_4838 L I T ξ S X Z ev N _ LieBracketRetractConditions g R 𝒮 Γ hD.mod log_product_ratio_le_matrix_bound h_le_4436 hC)
  have hL := differential_data L I T ξ X _ LieBracketRetractConditions g R 𝒮 Γ r y k β eve_101 M hD.ty hC hP
  have hκ : ∀ i, ∃ κ, (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) → I.t → equivariant_family_compatibility I R (β i) κ := fun i => by
    by_cases h : (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) ∧ I.t
    · exact (((hL i).2 h.1).1 h.2).imp fun _ a _ _ => a
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  obtain ⟨hb, definable_of_reindexed_polynomials⟩ := hC.bas
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_fin_succ_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, SiegelGeometry.scalar_extension_condition_1.residue_congr_mul ev (definable_of_reindexed_polynomials _) (SiegelGeometry.scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ definable_of_reindexed_polynomials Q), hD.mod.eval_eq_quadratic_remainder, e, zero_mul]
    exact (hC.local_orbit_comparison.1.mem s hs).1 (by simp [complexify_polynomial_1, rename_option_variables, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_eq_quadratic_remainder, e, SiegelGeometry.scalar_extension_condition_1.place_val_zero])
  rcases hG s hs U N₀ v K κ eventually_det_norm_controls_sum wed_100 with eval2_smul_of_is_homogeneous | ⟨ScaleDominates, h_arg_3187, h_arg_12344, hl⟩
  · left
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := eval2_smul_of_is_homogeneous
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨LieBracketRetractConditions, ScaleDominates, hC.nd.1, hC.nd.2.2.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), h_arg_3187, (SiegelGeometry.weighted_degree_sequence_condition.scale_le_double_power log_product_ratio_le_matrix_bound h_arg_12344).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun m₀ l Y Λ lp height_one_prime_weight DedekindArithmetic_10 => ?_⟩
  obtain ⟨v, hw, hl⟩ := hl l lp height_one_prime_weight
  refine ⟨v, hw, ?_⟩
  have hF : ∀ i v', (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) →
      IsFractionFieldImage K curve_point_vanishing_of_fiber_hypotheses fun γ : Γ => lam R l (pow_100 l v) v' (κ i) (M i) γ I.t := by
    intro i v' h
    cases t : I.t
    · exact (hl i v').2 (((hL i).2 h).2 (by simp [t]))
    refine (hl i v').1 ((hκ i h t).imp fun _ => And.right) fun e => S0 ?_
    obtain ⟨c, a⟩ := (hD.ty.2.1 t).1
    rw [← hD.mod.eval_eq_quadratic_remainder, a, SiegelGeometry.scalar_extension_condition_1.val_sub_1 ev (definable_of_reindexed_polynomials _) (definable_of_reindexed_polynomials _), hD.mod.eval_eq_quadratic_remainder, hD.mod.eval_eq_quadratic_remainder, (hD.loc.2 _).2.2, (hD.loc.2 _).2.2]
    exact sub_eq_zero.2 (congrFun ((congrArg _ e).trans (theta_ratio_invariant _ (hD.loc.2 false).1 (hD.loc.2 false).2.1).2).symm c)
  obtain ⟨u₀, small_range_measure_transfer, graded_family_principle, hO, h_loc_5865⟩ := h_arg_3062 n r y hP.pos hP.ind
  have uH := h_loc_5865.1
  obtain ⟨q₀, hq₀⟩ := analytic_continuity_24 _ _ _ _ 𝒮 Γ hC.local_orbit_comparison.1 hC.local_orbit_comparison.2.1.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_prime_eq_under_maximal_ideal, hφ, hσ, admissible_group_condition⟩ := h_arg_407 L I T ξ _ LieBracketRetractConditions g R 𝒮 Γ m₀ l Y Λ hC _ hq₀ small_range_measure_transfer
  obtain ⟨eval_sum_eq_zero_map, e1⟩ := hφ s hs
  have eT : (fun j => val eval_sum_eq_zero_map (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_fin_succ_apply (fun j => val eval_sum_eq_zero_map (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_fin_succ_apply])
  haveI := (h_arg_12516 L I T ξ S X Z ev N m₀ l Y Λ G hD.mod log_product_ratio_le_matrix_bound ok).2.1
  have exists_invariant_of_bounded_degree : SiegelGeometry.scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) (graded_family_principle.comap G.j) := fun x => by
    have e : G.j (eval_int_mv_polynomial T x) = eval_int_mv_polynomial (fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_int_mv_polynomial T) = eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_prime_eq_under_maximal_ideal.1 (finSuccEquiv n i)
        rw [reindex_fin_succ_apply] at this
        simpa [eval_int_mv_polynomial] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(height_data_reindex (Λ := Λ) (m := m) G.j graded_family_principle).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (difference_eq_sum_self_pairings r y u₀, exists_rational_matrix_polynomials γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.local_orbit_comparison.1.der_100 _ γ.2 _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH)
  choose σ σa h_arg_5305 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), exists_rational_matrix_polynomials (x * a).1 (β i u₀) = exists_rational_matrix_polynomials x.1 (exists_rational_matrix_polynomials a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((holds_after_finite_extension.analytic_criterion g _).2 a.1 (snd_fst_mem_domain hC ((hP.exists_integral_commutator_expansion i).2 u₀ uH))).2.2.2 x.1).2 rfl
  have eqv : ∀ i i' (a b x : Γ), exists_residue_specialization (G.K T ξ) (σ i a) = exists_residue_specialization (G.K T ξ) (σ i' b) →
      exists_residue_specialization (G.K T ξ) (σ i (x * a)) = exists_residue_specialization (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)] at e ⊢
    rw [mul, mul]
    exact ⟨e.1, fun j => (valuation_refinement_equivariant hC (mem i a) x j).trans ((congrArg _ (e.2 j)).trans (valuation_refinement_equivariant hC (mem i' b) x j).symm)⟩
  let H := (Pi.monoidHom fun j => (Λ.ι.comp (R.ρ j)).comp Γ.subtype).ker
  have h_loc_24484 : ∀ i (a : Γ), ∀ h ∈ H, exists_residue_specialization (G.K T ξ) (σ i (h * a)) = exists_residue_specialization (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)]
    rw [mul]
    exact ⟨rfl, fun j => (valuation_refinement_equivariant hC (mem i a) h j).trans (by rw [show Λ.ι (R.ρ j h) = 1 from congrFun hh j]; rfl)⟩
  obtain ⟨I₀, hI⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
    ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
  have hI' : (⋃ i, Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := admissible_group_condition s' h1
      obtain rfl : difference_eq_sum_self_pairings r y u₀ = w := span_prime_eq_under_maximal_ideal.1.trans (by simpa only [SiegelGeometry.scalar_extension_condition_1.alg_equiv_fix_generator] using up.1.symm)
      obtain ⟨β', evr_100, rfl⟩ := hP.intertwining_operator_comparison u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' evr_100
      exact ⟨i, ⟨γ, hγ⟩, (specialization_eq_of_relations G T ξ (h_arg_5305 _ _) up).2 (by rw [e u₀ uH]; exact ⟨rfl, fun _ => rfl⟩)⟩
  obtain ⟨constraint_indicator_product, joint_observable_filtration⟩ := h_arg_4945 n L T hb (G.K T ξ) _ I₀ exists_invariant_of_bounded_degree hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_arg_5305 i 1).2.1 I.z
    rw [this]; simpa using x0
  have iterate_diff_tendsto_in_measure : ∀ i, graded_family_principle.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s := fun i h => by
    have definable_formula_forall_of_reindex := (hL i).1
    obtain ⟨s, -, h2⟩ := h_arg_10668 _ r y _ definable_formula_forall_of_reindex ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_loc_5865.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 definable_formula_forall_of_reindex (one_analytic_and_order_zero r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have prime_field_condition_of_nondegenerate := fun i (γ : Γ) v' (h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1) =>
    h_arg_8393 L I T ξ _ LieBracketRetractConditions g R 𝒮 Γ r y (β i) (eve_101 i) (M i) γ (κ i) u₀ graded_family_principle m₀ l Y Λ (pow_100 l v) v' hC (hP.exists_integral_commutator_expansion i) h_loc_5865 lp
      (hP.eve_101 i).2.2 (hP.exists_universal_support_polynomial i false) (hκ i (iterate_diff_tendsto_in_measure i h))
  refine ⟨G, eval_sum_eq_zero_map, graded_family_principle.comap G.j, { hD with mod := { hD.mod with
      eval_eq_quadratic_remainder := fun i => by rw [← e1.2.1 i, determinant_product_equations_of_pos]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, e1.2.2,
    h_arg_14824 L I T ξ _ S X Z ev N _ LieBracketRetractConditions g R 𝒮 Γ m₀ l Y Λ G hD hC DedekindArithmetic_10 ok, exists_invariant_of_bounded_degree, fun tendsto_coeff_sum_smul s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := constraint_indicator_product (exists_residue_specialization _ s')
    have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) (exists_residue_specialization _ s') = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuation_coordinate_lt_one_iff I G T ξ (graded_family_principle.comap G.j) s' 1 1
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i γ) 1 1
    rw [e] at a
    exact ((prime_field_condition_of_nondegenerate i γ 1 (b.1.1 (a.1.2 h))).1 tendsto_coeff_sum_smul).imp fun g c => (a.2.1 g).1 ((b.2.1 g).2 c)
  · obtain ⟨B, hB⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
      (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι).valuation (exists_uniform_factorial_threshold G T ξ I.z) < 1 ∧
        int_102 Λ (pow_100 l v) v' (exists_uniform_factorial_threshold G T ξ) (gaussian_twist_jet G T ξ) (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι) I.t
    have sat : IsSaturated_1 (graded_family_principle.comap G.j) B := fun ι h ι' h2 => by
      have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι' := ValuationSubring.ext _ _ h2
      rw [hB] at h ⊢
      rwa [← e]
    refine ⟨B, ?_, sat, fun s' h1 h2 => ?_⟩
    · have u := h_le_6095 _ k K curve_point_vanishing_of_fiber_hypotheses (fun i => Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) B (fun i i' => ?_) fun i => ?_
      · rw [hI', ← Finset.coe_inter, Set.ncard_coe_finset, Set.ncard_coe_finset] at u
        have f := joint_observable_filtration B sat
        have pos : 0 < I₀.card := Finset.card_pos.2 ⟨_, (hI _).2 ⟨1, fun _ _ => rfl, rfl⟩⟩
        refine le_trans (Nat.le_of_mul_le_mul_right ?_ pos) (Nat.mul_le_mul_right _ (by omega : curve_point_vanishing_of_fiber_hypotheses ≤ _))
        calc B.card * K * I₀.card = B.card * I₀.card * K := by ring
          _ = (B ∩ I₀).card * K * Module.finrank (matrix_submodule T) (G.K T ξ) := by rw [f]; ring
          _ ≤ curve_point_vanishing_of_fiber_hypotheses * I₀.card * Module.finrank (matrix_submodule T) (G.K T ξ) := Nat.mul_le_mul_right _ u
          _ = _ := by ring
      · rw [or_iff_not_imp_right, Set.not_disjoint_iff]
        rintro ⟨_, ⟨a, rfl⟩, b, e⟩
        ext ι
        constructor
        · rintro ⟨x, rfl⟩
          exact ⟨x * a⁻¹ * b, by simpa using eqv i' i b a (x * a⁻¹) e⟩
        · rintro ⟨x, rfl⟩
          exact ⟨x * b⁻¹ * a, by simpa using eqv i i' a b (x * b⁻¹) e.symm⟩
      · by_cases h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1
        · exact h_loc_3168 Γ _ (fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) (fun γ => lam R l (pow_100 l v) v' (κ i) (M i) γ I.t) B K curve_point_vanishing_of_fiber_hypotheses H (eqv i i)
            (h_loc_24484 i) (fun a ha => (prime_field_condition_of_nondegenerate i a v' h).2
            ((paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i a) (pow_100 l v) v').2.2.1 ((hB _).1 ha).2)) (hF i v' (iterate_diff_tendsto_in_measure i h))
        · have : ((B : Set _) ∩ Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((paired_derivation_identity G T ξ graded_family_principle (h_arg_5305 i a) (pow_100 l v) v').1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuation_coordinate_lt_one_iff I G T ξ (graded_family_principle.comap G.j) s' (pow_100 l v) v'
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end finite_scale_index.H.E
