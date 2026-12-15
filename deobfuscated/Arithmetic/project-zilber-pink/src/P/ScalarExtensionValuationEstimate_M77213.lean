import P.AnalyticAtMatrixOf_M58825
import P.PolynomialBoundCondition_M68205
import P.PrimeFieldCondition_M82823
import P.IntermediateFieldSpecializationPrincip_M63826
import P.SquareCornerNumberFieldCondition_M40075
import P.NatFunctionGrowthCondition_M72037
import P.PadicComplexValuation_M58583
import P.ExistsQuarticDuplicationMatrix_M36957
import P.ExistsAlgClosedValuationExtension_M51503
import P.ExistsUniformValuationConstant_M11620
import P.EventuallyEqChartTransition_M76948
import P.ExistsBaseCoordinatesOfGaloisStableLin_M84665
set_option autoImplicit false
noncomputable section
attribute [local irreducible] PolynomialMatrix_4.E
section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology
open SiegelGeometry.holds_for_admissible_forms (invariant_forms_submodule sym conjugate_point_condition EquivariantFiltrationFamily InvariantPrincipalOpenData matrix_point_compatibility exists_rational_matrix_polynomials act_on_analytic_coordinates)
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
set_option maxHeartbeats 800000 in
theorem admissible_forms_of_separation : nat_function_growth_condition_3 → arithmetic_family_specialization_finrank_bound → number_field_height_condition_12 → bounded_intermediate_field_generators → valuative_field_condition_2 → stabilizer_index_and_conjugate_bounds → valuation_extension_neighborhood_hypothesis → valued_intermediate_field_condition_1 → neighborhood_valuation_extension_condition → height_bound_condition_3 → subfield_valuation_hypothesis → valuation_extension_neighborhood_principle → paired_orbit_test_and_nontriviality → group_image_intersection_density_bound → density_bound_on_disjoint_union →
    complex_tuple_arithmetic_condition → valuation_conditions_comap_iff → intermediate_valuation_hypothesis_4 → holds_for_admissible_forms.mutual_dependence_and_separation_1 → holds_for_admissible_forms.analytic_coordinate_action_laws → holds_for_admissible_forms.differential_extension_condition_2 → residue_specialization_mem_principle := by
  intro h_arg_12863 h_arg_8865 h_arg_4838 h_arg_9249 h_arg_407 admissible_group_condition h_arg_4945 h_arg_10668 h_arg_3062 finite_index_condition_56 h_arg_14824 h_arg_2905 differential_data h_loc_3168 h_le_6095 h_loc_10865 h_arg_9902 h_arg_8393 hJ2 h_le_5412 analytic_continuity_24 g M m n lv R₀ hR h_lt_952 hm₀ hn₀
  classical
  have M0 : 0 < M := lv.2.1.choose_spec.1.1
  obtain ⟨c1, b₁, h_arg_8865⟩ := h_arg_8865 g M m n lv R₀ hR h_lt_952 hm₀ hn₀
  obtain ⟨c2, b₂, h_arg_4838⟩ := h_arg_4838 g M m n lv R₀ hR h_lt_952 hm₀ hn₀
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, b₃, h_arg_12863⟩ := h_arg_12863 g c2 (Fin n) _ (hR.E 5) (PolynomialMatrix_4.exists_alg_hom_of_relations 5 h_lt_952.1.standard_growth_le) b₂ (PolynomialMatrix_4.exists_alg_hom_of_relations 5 ((Fintype.card_fin n).trans_le hn₀))
  rw [PolynomialMatrix_4.exp_iterate_add] at b₃
  obtain ⟨_, h_arg_9249⟩ := h_arg_9249 g M m n lv.1 M0
  obtain ⟨_, finite_index_condition_56⟩ := finite_index_condition_56 g M m n lv
  refine ⟨(c1 + 1) * curve_point_vanishing_of_fiber_hypotheses + 1 + (c1 + 1) + M + curve_point_vanishing_of_fiber_hypotheses, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 17) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 17) b₃)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 17 h_lt_952.1.le.1)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 17) hR ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), ?_⟩
  intro L _ _ _ I c₀ t τ τ' S X Z T ξ ev N 𝔥 N₀ v K hD int_109 eventually_det_norm_controls_sum wed_100 hN
  have log_product_ratio_le_matrix_bound := hD.two
  have exists_uniform_valuation_bound_of_is_algebraic : ∀ {a b : ℕ}, a ≤ b → X ^ a ≤ X ^ b := fun h => Nat.pow_le_pow_right (by omega) h
  obtain ⟨LieBracketRetractConditions, 𝒮, Γ, ρ, hC, s, hs, s1, s2, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := h_arg_8865 L I c₀ t τ τ' S X Z T ξ ev N hD ((exists_uniform_valuation_bound_of_is_algebraic (by omega)).trans int_109)
  replace hC := hC.mono (exists_uniform_valuation_bound_of_is_algebraic (Nat.le_add_right c1 1))
  have h_le_4436 : X ≤ X ^ (c1 + 1) := Nat.le_self_pow (by omega) X
  obtain ⟨r, y, k, β, eve_101, R, hP, hG⟩ := h_arg_12863 (Fin m) (X ^ (c1 + 1) : ℕ) (rename_option_variables LieBracketRetractConditions) 𝒮 Γ ρ (by exact_mod_cast log_product_ratio_le_matrix_bound.trans h_le_4436)
    hC.size ⟨MvPolynomial.rename (finSuccEquiv n) LieBracketRetractConditions, by simp [rename_option_variables]⟩ hC.local_orbit_comparison hC.hs hC.conn hC.eval_sum_elim_eq_algebra_map_mul hC.four hC.finite_set_condition_6
    (h_arg_4838 L I c₀ S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ hD.mod log_product_ratio_le_matrix_bound h_le_4436 hC)
  have hL := differential_data g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ r y k β eve_101 R hD hC hP
  have hκ : ∀ i, ∃ κ : GermExpressionBound g, (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) → t.isLeft → κ ∈ trace_span_of_paired_scalars g M ∧ congruent_at_prime 32 κ.1 1 ∧
      ∃ b, number_field_evaluation_estimate M (sym b) c₀ ≠ 0 ∧ TwoPointTestFunction (fun u => invariant_form_block false (β i u).1) b ∧
        TwoPointTestFunction (fun u => invariant_form_block true (β i u).1) (act_on_analytic_coordinates κ b) := fun i => by
    by_cases h : (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) ∧ t.isLeft
    · obtain ⟨κ, h1, h2⟩ := (hL i h.1).1 h.2
      exact ⟨κ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨1, fun a b => (h ⟨a, b⟩).elim⟩
  choose κ hκ using hκ
  have hb := hD.mod.basis
  have definable_of_reindexed_polynomials : ∀ i, ξ i ∈ divisor_section_space_1 T := fun i => mem_of_nat_mul_mem hD.mod.pos (hD.mod.hs i).1
  have S0 : S I.z ≠ 0 := fun e => by
    obtain ⟨Q, -, hQ⟩ := hD.div
    have : s.1 none = 0 := by
      have := reindex_fin_succ_apply (fun i => val ev (T i)) 0
      rw [finSuccEquiv_zero, ← s1] at this
      rw [this, hQ, scalar_extension_condition_1.residue_congr_mul ev (definable_of_reindexed_polynomials _) (scalar_extension_condition_1.aeval_mem_of_integral_coeffs _ definable_of_reindexed_polynomials Q), hD.mod.eval_eq_quadratic_remainder, e, zero_mul]
    exact (hC.local_orbit_comparison.mem s hs).1 (by simp [complexify_polynomial_1, rename_option_variables, this])
  have x0 : ξ I.z ≠ 0 := fun e => S0 (by rw [← hD.mod.eval_eq_quadratic_remainder, e, scalar_extension_condition_1.place_val_zero])
  have hN' : (N₀ : ℝ) ≤ Real.exp (X ^ (c1 + 1) : ℕ) := by
    have a : (N₀ : ℝ) ≤ 2 ^ (X ^ (c1 + 1)) := by exact_mod_cast hN.trans (Nat.pow_le_pow_right (by norm_num) h_le_4436)
    rw [← mul_one ((X ^ (c1 + 1) : ℕ) : ℝ), Real.exp_nat_mul]
    exact a.trans (pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _)
  have s2' : sym (invariant_form_block false s.2.1) = τ := s2
  rcases hG s hs 𝔥 N₀ v K κ (s2' ▸ eventually_det_norm_controls_sum) wed_100 hN' with eval2_smul_of_is_homogeneous | ⟨ScaleDominates, h_arg_3187, h_arg_12344, hl⟩
  · left
    rw [s2'] at eval2_smul_of_is_homogeneous
    obtain ⟨𝔫, a, h1, h2, h3, h4, h5⟩ := eval2_smul_of_is_homogeneous
    refine ⟨𝔫, a, h1, h2, h3, h4, h5.trans ?_⟩
    rw [Nat.cast_pow, ← pow_mul]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ X)) (by omega)
  refine Or.inr ⟨LieBracketRetractConditions, ScaleDominates, hC.nd, hC.deg.trans (exists_uniform_valuation_bound_of_is_algebraic (by omega)), h_arg_3187, (scale_le_double_power log_product_ratio_le_matrix_bound h_arg_12344).trans
    (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))), fun l lp height_one_prime_weight prime_level => ?_⟩
  have SplittingSizeWitness : M < l := lt_trans (lt_of_lt_of_le (Nat.lt_pow_self (by omega : 1 < X)) (exists_uniform_valuation_bound_of_is_algebraic (by omega))) prime_level
  have lo : Odd l := lp.odd_of_ne_two (by have := Nat.le_of_dvd M0 lv.1; omega)
  have hF : ∀ i v', (∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s) →
      IsFractionFieldImage K curve_point_vanishing_of_fiber_hypotheses fun γ : Γ => lam ρ l v v' (κ i) (R i) γ t := by
    intro i v' h
    rcases t with ⟨adjoint_relation_of_local_coordinates, c₁⟩ | t
    · obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106, b, -, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := hκ i h rfl
      refine (hl l lp height_one_prime_weight i).1 ⟨b, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ (fun e => S0 ?_) v'
      have h_mem_2425 : invariant_form_block false s.2.1 ∈ holds_for_admissible_forms.weight_submonoid g := (hC.homogeneous_system_of_integral_extension s hs).1.1
      have e2 : τ' = arithmeticAction_1 (κ i).1 τ := by
        rw [← mul_vec_eq_zero_of_det_ne_zero, ← s2', homogeneous_quotient_span_eq_iff, e]
        exact ((h_le_5412 g _).2 _ ((hJ2 g).2.2.2 _ _ h_mem_2425).1).2.1
      obtain ⟨-, _, hk⟩ := h_loc_10865 g M lv c₀ (κ i) shifted_commutator_sandwich_eq_zero fun a b => dvd_trans (by norm_num) (mul_106 a b)
      rw [← hD.mod.eval_eq_quadratic_remainder, hD.ty.2.2.2.1, scalar_extension_condition_1.val_sub_1 ev (definable_of_reindexed_polynomials _) (definable_of_reindexed_polynomials _), hD.mod.eval_eq_quadratic_remainder, hD.mod.eval_eq_quadratic_remainder,
        (hD.loc.2.2.2.2.2 c₁).1, (hD.loc.2.2.2.2.2 c₁).2, e2, (hk τ hD.loc.1 hD.loc.2.2.1).2.1, sub_self]
    · exact (hl l lp height_one_prime_weight i).2 ((hL i h).2 rfl)
  obtain ⟨u₀, small_range_measure_transfer, graded_family_principle, hO, h_loc_5865⟩ := h_arg_3062 n r y hP.pos hP.ind
  have uH := h_loc_5865.1
  obtain ⟨q₀, hq₀⟩ := analytic_continuity_24 _ _ _ _ 𝒮 Γ hC.local_orbit_comparison hC.conn.nonempty _ (hP.ne u₀ uH)
  obtain ⟨G, ok, span_prime_eq_under_maximal_ideal, hφ, hσ⟩ := h_arg_407 g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ l hb definable_of_reindexed_polynomials hC lo _ hq₀ small_range_measure_transfer
  obtain ⟨eval_sum_eq_zero_map, e1, -⟩ := hφ s hs
  have eT : (fun j => val eval_sum_eq_zero_map (T j)) = fun j => val ev (T j) := funext fun j =>
    (reindex_fin_succ_apply (fun j => val eval_sum_eq_zero_map (T j)) j).symm.trans (by rw [← e1.1, s1, reindex_fin_succ_apply])
  haveI := (finite_index_condition_56 L I c₀ S X Z T ξ ev N l G hD.mod log_product_ratio_le_matrix_bound lp.pos ok).1
  have HomogeneousIsogenyWitness : ∀ a, G.U a ∈ divisor_section_space_1 T ∧ G.U' a ∈ divisor_section_space_1 T := fun a => by
    have := (h_arg_9249 L I c₀ S X Z T ξ ev N l G hD.mod log_product_ratio_le_matrix_bound lo ok).2.1 a
    have p0 : 0 < 2 ^ g * N := mul_pos (by positivity) hD.mod.pos
    exact ⟨mem_of_nat_mul_mem p0 (by push_cast; exact this.1), mem_of_nat_mul_mem p0 (by push_cast; exact this.2)⟩
  have exists_invariant_of_bounded_degree : scalar_extension_condition_1.Over (eval_int_mv_polynomial T) (MvPolynomial.X 0) (graded_family_principle.comap G.j) := fun x => by
    have e : G.j (eval_int_mv_polynomial T x) = eval_int_mv_polynomial (fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i)) x := by
      have : G.j.comp (eval_int_mv_polynomial T) = eval_int_mv_polynomial fun i => difference_eq_sum_self_pairings r y u₀ (finSuccEquiv n i) := by
        refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
        have := congrFun span_prime_eq_under_maximal_ideal.1 (finSuccEquiv n i)
        rw [reindex_fin_succ_apply] at this
        simpa [eval_int_mv_polynomial] using this.symm
      exact DFunLike.congr_fun this x
    refine ⟨ValuationSubring.mem_comap.2 (e ▸ (hO x).1), ?_⟩
    rw [(h_arg_9902 g M L ℂ G.j graded_family_principle l v v 0 (eval_int_mv_polynomial T x) G.U G.U' t).1, e]
    exact (hO x).2
  have mem : ∀ i (γ : Γ), (difference_eq_sum_self_pairings r y u₀, exists_rational_matrix_polynomials γ.1 (β i u₀)) ∈ 𝒮 := fun i γ =>
    hC.local_orbit_comparison.der_100 _ γ.2 _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH)
  choose σ σa h_arg_5305 using fun i (γ : Γ) => hσ _ (mem i γ) rfl
  have mul : ∀ i (x a : Γ), exists_rational_matrix_polynomials (x * a).1 (β i u₀) = exists_rational_matrix_polynomials x.1 (exists_rational_matrix_polynomials a.1 (β i u₀)) := fun i x a =>
    Prod.ext (((hJ2 _).2.2.2 a.1 _ (hC.hs _ ((hP.exists_integral_commutator_expansion i).2 u₀ uH))).2.2.2 x.1) rfl
  have eqv : ∀ i i' (a b x : Γ), exists_residue_specialization (G.K T ξ) (σ i a) = exists_residue_specialization (G.K T ξ) (σ i' b) →
      exists_residue_specialization (G.K T ξ) (σ i (x * a)) = exists_residue_specialization (G.K T ξ) (σ i' (x * b)) := fun i i' a b x e => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)] at e ⊢
    have pa := (hC.homogeneous_system_of_integral_extension _ (mem i a)).1
    have pb := (hC.homogeneous_system_of_integral_extension _ (mem i' b)).1
    simp only [addition_formula_derivatives, Prod.mk.injEq] at e ⊢
    rw [mul, mul, (hC.modular_action_equivariance x _ (mem i a)).1, (hC.modular_action_equivariance x _ (mem i a)).2, (hC.modular_action_equivariance x _ (mem i' b)).1,
      (hC.modular_action_equivariance x _ (mem i' b)).2]
    exact ⟨e.1, evaluation_transfer_of_complex_tuple h_loc_10865 lv (hC.st _ _) lp.pos pa.1 pa.2.2.1 pb.1 pb.2.2.1 e.2.1,
      evaluation_transfer_of_complex_tuple h_loc_10865 lv (hC.st _ _) lp.pos pa.2.1 pa.2.2.2.1 pb.2.1 pb.2.2.2.1 e.2.2⟩
  obtain ⟨H, H1, H2, binary_cubic_covariant⟩ := exists_normal_finite_index_congruence_subgroup ρ (32 * l ^ 2 * M ^ 2) (by have := lp.pos; positivity)
  have h_loc_24484 : ∀ i (a : Γ), ∀ h ∈ H, exists_residue_specialization (G.K T ξ) (σ i (h * a)) = exists_residue_specialization (G.K T ξ) (σ i a) := fun i a h hh => by
    rw [specialization_eq_of_relations G T ξ (h_arg_5305 _ _) (h_arg_5305 _ _)]
    have pa := (hC.homogeneous_system_of_integral_extension _ (mem i a)).1
    simp only [addition_formula_derivatives, Prod.mk.injEq]
    rw [mul, (hC.modular_action_equivariance h _ (mem i a)).1, (hC.modular_action_equivariance h _ (mem i a)).2]
    obtain ⟨-, _, a1⟩ := h_loc_10865 g M lv c₀ _ (hC.st false h).1 (hC.st false h).2
    obtain ⟨-, _, a2⟩ := h_loc_10865 g M lv c₀ _ (hC.st true h).1 (hC.st true h).2
    exact ⟨rfl, ((a1 _ pa.1 pa.2.2.1).2.2 l lp.pos).2 (binary_cubic_covariant h hh _), ((a2 _ pa.2.1 pa.2.2.2.1).2.2 l lp.pos).2 (binary_cubic_covariant h hh _)⟩
  obtain ⟨I₀, hI⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
    ∃ σ : L ≃ₐ[matrix_submodule T] L, (∀ a, IsAlgebraic ℚ a → σ a = a) ∧ ι = exists_residue_specialization _ σ
  have hI' : (⋃ i, Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = I₀ := by
    ext ι
    rw [Finset.mem_coe, hI, Set.mem_iUnion]
    constructor
    · rintro ⟨i, γ, rfl⟩; exact ⟨_, σa i γ, rfl⟩
    · rintro ⟨s', h1, rfl⟩
      obtain ⟨⟨w, q⟩, hp, up⟩ := admissible_group_condition g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ l G hb definable_of_reindexed_polynomials HomogeneousIsogenyWitness hC lp.pos ok hφ s' h1
      obtain rfl : difference_eq_sum_self_pairings r y u₀ = w := span_prime_eq_under_maximal_ideal.1.trans (by simpa only [scalar_extension_condition_1.alg_equiv_fix_generator] using up.1.symm)
      obtain ⟨β', evr_100, rfl⟩ := hP.intertwining_operator_comparison u₀ uH q hp
      obtain ⟨i, γ, hγ, e⟩ := hP.all β' evr_100
      exact ⟨i, ⟨γ, hγ⟩, (specialization_eq_of_relations G T ξ (h_arg_5305 _ _) up).2 (by rw [e u₀ uH])⟩
  obtain ⟨constraint_indicator_product, joint_observable_filtration⟩ := h_arg_4945 n L T hb (G.K T ξ) _ I₀ exists_invariant_of_bounded_degree hI
  have z0 : ∀ i, (β i u₀).2 I.z ≠ 0 := fun i => by
    have : (β i u₀).2 I.z = _ := (h_arg_5305 i 1).2.1 I.z
    rw [this]; simpa using x0
  have iterate_diff_tendsto_in_measure : ∀ i, graded_family_principle.valuation ((β i u₀).2 I.z) < 1 → ∃ s, 0 < s ∧ rational_growth_condition (fun u => (β i u).2 I.z) s := fun i h => by
    have definable_formula_forall_of_reindex := (h_arg_2905 g M m n lv L I c₀ T ξ _ LieBracketRetractConditions 𝒮 Γ ρ r y (β i) hb definable_of_reindexed_polynomials hC (hP.exists_integral_commutator_expansion i)).1 I.z
    obtain ⟨s, -, h2⟩ := h_arg_10668 _ r y _ definable_formula_forall_of_reindex ⟨u₀, uH, z0 i⟩
    refine ⟨s, not_le.1 fun h3 => ?_, h2⟩
    have := (h_loc_5865.2.2 _ _ _ _ (one_analytic_and_order_zero r y).1 definable_formula_forall_of_reindex (one_analytic_and_order_zero r y).2 h2).2 h3
    rw [map_one] at this
    exact absurd h (not_lt.2 this)
  have prime_field_condition_of_nondegenerate := fun i (γ : Γ) v' (h : graded_family_principle.valuation ((β i u₀).2 I.z) < 1) =>
    h_arg_8393 g M m n lv L I c₀ t X T ξ _ LieBracketRetractConditions 𝒮 Γ ρ r y (β i) (eve_101 i) l (R i) γ (κ i) u₀ graded_family_principle v v' hb definable_of_reindexed_polynomials hD.ty x0 hC (hP.exists_integral_commutator_expansion i)
      h_loc_5865 (z0 i) lp SplittingSizeWitness (hP.eve_101 i).1 (hP.eve_101 i).2.2 (hP.exists_universal_support_polynomial i false).1 (hP.exists_universal_support_polynomial i false).2 (hκ i (iterate_diff_tendsto_in_measure i h))
  refine ⟨G, eval_sum_eq_zero_map, graded_family_principle.comap G.j, { hD with mod := { hD.mod with
      eval_eq_quadratic_remainder := fun i => by rw [← e1.2.1 i, determinant_product_equations_of_pos]
      indep := by rw [eT]; exact hD.mod.indep } }, ok, by rw [← s2, ← mul_vec_eq_zero_of_det_ne_zero]; exact e1.2.2,
    h_arg_14824 g M m n lv L I c₀ t τ τ' S X Z T ξ ev N _ LieBracketRetractConditions 𝒮 Γ ρ l G hD hC lp lo ok, exists_invariant_of_bounded_degree, fun tendsto_coeff_sum_smul s' h => ?_, fun v' => ?_⟩
  · obtain ⟨ι, h1, h2⟩ := constraint_indicator_product (exists_residue_specialization _ s')
    have e : PadicComplexValuation G T ξ (graded_family_principle.comap G.j) (exists_residue_specialization _ s') = PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι := ValuationSubring.ext _ _ h2
    have a := valuation_coordinate_lt_one_iff G T ξ h_arg_9902 I (graded_family_principle.comap G.j) s' l v v t
    rw [← Finset.mem_coe, ← hI', Set.mem_iUnion] at h1
    obtain ⟨i, γ, rfl⟩ := h1
    have b := paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i γ) v v t
    rw [e] at a
    exact a.2.1.1 (b.2.1.2 ((prime_field_condition_of_nondegenerate i γ v (b.1.1 (a.1.2 h))).1 tendsto_coeff_sum_smul))
  · obtain ⟨B, hB⟩ := exists_finite_matrix_presentation fun ι : G.K T ξ →ₐ[matrix_submodule T] L =>
      (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι).valuation (G.x T ξ I.z) < 1 ∧
        int_102 l v v' (G.x T ξ I.ζ) (G.x T ξ I.z) (G.a T ξ) (G.b T ξ) (PadicComplexValuation G T ξ (graded_family_principle.comap G.j) ι) t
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
        · exact h_loc_3168 Γ _ (fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) (fun γ => lam ρ l v v' (κ i) (R i) γ t) B K curve_point_vanishing_of_fiber_hypotheses H (eqv i i) (h_loc_24484 i) (fun a ha => (prime_field_condition_of_nondegenerate i a v' h).2
            ((paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i a) v v' t).2.2.1 ((hB _).1 ha).2)) (hF i v' (iterate_diff_tendsto_in_measure i h))
        · have : ((B : Set _) ∩ Set.range fun γ => exists_residue_specialization (G.K T ξ) (σ i γ)) = ∅ := by
            rw [Set.eq_empty_iff_forall_notMem]
            rintro _ ⟨h1, a, rfl⟩
            exact h ((paired_derivation_identity G T ξ h_arg_9902 I graded_family_principle (h_arg_5305 i a) v v' t).1.1 ((hB _).1 h1).1)
          rw [this]; simp
    · have a := valuation_coordinate_lt_one_iff G T ξ h_arg_9902 I (graded_family_principle.comap G.j) s' l v v' t
      exact (hB _).2 ⟨a.1.2 h1, a.2.2.2 h2⟩
end SiegelGeometry.weighted_degree_sequence_condition
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex
open SiegelGeometry.scalar_extension_condition_1 (mem_valuation_subring_of_over divisor_section_space_1 matrix_submodule val eval_int_mv_polynomial ProjectiveImageCriterion FilteredValuationUnit IsSaturated_1 finite_place_sum ClosedProjectiveEmbedding)
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
set_option maxHeartbeats 1600000 in
theorem exists_uniform_number_field_constant (n c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (recursive_bound_iff_norm_le : n ≤ R₀) (affine_map_a_two : c2 ≤ R₀) (affine_map_third_coefficient : curve_point_vanishing_of_fiber_hypotheses ≤ R₀) (adic_pushout_of_splitting : integer_ring_criterion_of_saturation ≤ R₀) (h_arg_3023 : curve_point_bound_of_auxiliary_bounds ≤ R₀) (weierstrass_base_change_a_six : valuation_extension_of_approximation ≤ R₀) :
    ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 1 R₀ ∧ ∀ X, 2 ≤ X → ∀ l N, l ≤ valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation → N ≤ (X + l) ^ integer_ring_criterion_of_saturation →
    arithmetic_parameter_bound_3 n c2 curve_point_bound_of_auxiliary_bounds X l ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) N ≤ X ^ c := by
  have hR₁ : PolynomialMatrix_4.period_lattice _ (definable_relation_of_terms n) := ((PolynomialMatrix_4.period_lattice.const _).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have hK : PolynomialMatrix_4.period_lattice _ (complex_function_space n c2) := ((PolynomialMatrix_4.period_lattice.const _).mul (hR₁.mul (((PolynomialMatrix_4.period_lattice.const (n + 4)).add
    (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2).add (PolynomialMatrix_4.period_lattice.const 1)).mul hR₁)).pow n))).add (PolynomialMatrix_4.period_lattice.const 1)
  have hY : PolynomialMatrix_4.period_lattice _ (valuation_cutoff_1 n c2) := (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add hK).pow c2).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2)).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  have hl : PolynomialMatrix_4.period_lattice _ (fun X => valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation) := hY.pow valuation_extension_of_approximation
  have hW := (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add hl).pow curve_point_vanishing_of_fiber_hypotheses
  have hN := (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.add hl).pow integer_ring_criterion_of_saturation
  have hE := ((((hW.add hN).add (hN.mul hW)).add ((hN.mul hW).mul hR₁)).add (PolynomialMatrix_4.period_lattice.const 2)).pow curve_point_bound_of_auxiliary_bounds
  have hD := (PolynomialMatrix_4.period_lattice.const (n + 3)).mul (hN.mul hW)
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| (((hN.mul hD).add (hN.mul (hE.add (PolynomialMatrix_4.period_lattice.const 1)))).add
    (((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul (hE.add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul hD))).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add hl)).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow c2)
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 recursive_bound_iff_norm_le)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 affine_map_a_two)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 affine_map_third_coefficient)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 adic_pushout_of_splitting)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 h_arg_3023)
    have auxiliary_height_bound := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 weierstrass_base_change_a_six)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible exact auxiliary_height_bound _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun X hX l N h1 h2 => le_trans ?_ (hc X hX)⟩
  have h3 : N ≤ (X + valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation) ^ integer_ring_criterion_of_saturation := h2.trans (by gcongr)
  have h4 : (X + l) ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + valuation_cutoff_1 n c2 X ^ valuation_extension_of_approximation) ^ curve_point_vanishing_of_fiber_hypotheses := by gcongr
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at h4
  unfold arithmetic_parameter_bound_3 even_coordinate_form
  beta_reduce
  gcongr
theorem scalar_extension_valuation_estimate (h_le_5470 : scalar_extension_condition_1.polynomial_bound_condition_4) (hST : scalar_extension_condition_1.binary_polynomial_valuation_condition) (h_loc_21044 : residue_specialization_mem_principle) (hH : doubled_coordinate_condition) (hD : intermediate_field_condition_11) (h_loc_13838 : valuation_comparison_of_small_coordinate) (h_arg_2923 : tripotent_valuation_extension_condition) (h_arg_1014 : prime_field_principle)
    (h_arg_3214 : number_field_valuation_hypothesis_10) (hP : prime_field_condition_15) (g M m n : ℕ) (lv : Ari_100 g M) (R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀) (h_lt_952 : PolynomialMatrix_4.uniform_level_bound_1 g M R₀)
    (hm₀ : m ≤ R₀) (hn₀ : n ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 21 R₀ ∧ ∀ (L : Type) [Field L] [CharZero L] [IsAlgClosed L]
    (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M) (τ τ' : WittCoordinateLift g) (k : Equ_100) [NumberField k] (y : Fin m → k) (X Z : ℕ)
    (T : Fin (n + 1) → L) (ξ : Fin m → L) (ev : divisor_section_space_1 T →+* ℂ) (N : ℕ) (𝔥 : Lie g) (N₀ : ℕ) (v : HomogeneousDerivationPolynomial g ℤ)
    (v' : ℕ → HomogeneousDerivationPolynomial g ℤ) (𝒬 : Finset ℕ), ModularDivisibilityData I c₀ t τ τ' (fun i => y i) X Z T ξ ev N → X ^ c ≤ Z → y I.z ≠ 0 →
    root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N₀ v → Module.finrank ℚ k ≤ X → N₀ ≤ 2 ^ X →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → X < l →
        l ≠ p → intertwining_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O t) →
    projective_point_field_condition τ (X ^ c) ∨
      ∑ p ∈ 𝒬, Real.log p ≤ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y) / X + X ^ c := by
  classical
  obtain ⟨c2, b₂, h_loc_21044⟩ := h_loc_21044 g M m n lv R₀ hR h_lt_952 hm₀ hn₀
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, b₃, hH⟩ := hH g M m n lv.1 (arithmetic_family_pos lv) R₀ hR h_lt_952.1.standard_growth_le h_lt_952.1.le.1 hm₀ hn₀
  obtain ⟨integer_ring_criterion_of_saturation, b₄, hD⟩ := hD g M m n lv R₀ hR h_lt_952 hm₀ hn₀
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_loc_19190, h_le_5470⟩ := h_le_5470 n R₀ hR hn₀
  obtain ⟨valuation_extension_of_approximation, b₆, hP⟩ := hP R₀ hR
  obtain ⟨c, h_le_8812, hc⟩ := exists_uniform_number_field_constant n c2 curve_point_vanishing_of_fiber_hypotheses integer_ring_criterion_of_saturation curve_point_bound_of_auxiliary_bounds valuation_extension_of_approximation _ (hR.E 20) (PolynomialMatrix_4.exists_alg_hom_of_relations 20 hn₀) b₂ (PolynomialMatrix_4.up b₃) (PolynomialMatrix_4.up b₄) (PolynomialMatrix_4.up h_loc_19190) (PolynomialMatrix_4.up b₆)
  rw [PolynomialMatrix_4.exp_iterate_add] at h_le_8812
  refine ⟨c, h_le_8812, fun L _ _ _ I c₀ t τ τ' k _ y X Z T ξ ev N 𝔥 N₀ v v' 𝒬 hd int_109 hz eventually_det_norm_controls_sum hpr hk hN₀ hQ => ?_⟩
  clear b₂ b₃ b₄ h_loc_19190 b₆ h_le_8812
  have log_product_ratio_le_matrix_bound := hd.two
  have nor_101 : X ^ c2 ≤ X ^ c := le_trans (Nat.le_add_left _ _) (hc X log_product_ratio_le_matrix_bound 0 0 (Nat.zero_le _) (Nat.zero_le _))
  rcases h_loc_21044 L I c₀ t τ τ' _ X Z T ξ ev N 𝔥 N₀ v (complex_function_space n c2 X) hd (nor_101.trans int_109) eventually_det_norm_controls_sum hpr hN₀ with
    h | ⟨J, ScaleDominates, blo_104, h_loc_12285, h_arg_3187, h_le_2509, hl⟩
  · exact .inl (projective_point_field_condition_mono_1 h (by exact_mod_cast nor_101))
  right
  obtain ⟨l, lp, weierstrass_coordinates, prime_exponent, height_one_prime_weight⟩ := hP (valuation_cutoff_1 n c2 X) ScaleDominates (log_product_ratio_le_matrix_bound.trans (Nat.le_add_left _ _)) h_arg_3187
    (h_le_2509.trans (Nat.pow_le_pow_right two_pos ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have normalization_eq : X < l := lt_of_le_of_lt (Nat.le_add_left _ _) weierstrass_coordinates
  obtain ⟨G, eval_sum_eq_zero_map, O, hd', ok, hto, sep, exists_invariant_of_bounded_degree, hex, hB⟩ := hl l lp height_one_prime_weight
    (lt_of_le_of_lt ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)) weierstrass_coordinates)
  obtain ⟨B, hBc, sat, hB⟩ := hB (v' l)
  have odd : Odd l := lp.odd_of_ne_two (by omega)
  obtain ⟨-, -, κ, _, x, hκ, hK, hx⟩ := hH L I c₀ _ X Z T ξ eval_sum_eq_zero_map N l G hd'.mod log_product_ratio_le_matrix_bound odd ok
  obtain ⟨fd, hN⟩ := hD L I c₀ _ X Z T ξ eval_sum_eq_zero_map N l G hd'.mod log_product_ratio_le_matrix_bound lp.pos ok
  have hF := hc X log_product_ratio_le_matrix_bound l _ prime_exponent hN
  have is_compatible_lie_extension : 0 < Module.finrank (matrix_submodule T) (G.K T ξ) := Module.finrank_pos
  have eventually_zero_of_wronskian_eq_zero : 0 < (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := pow_pos (by omega) _
  have valuation_support_condition : X ^ curve_point_vanishing_of_fiber_hypotheses ≤ (X + l) ^ curve_point_vanishing_of_fiber_hypotheses := Nat.pow_le_pow_left (Nat.le_add_right _ _) _
  obtain ⟨ψ, psi_cast_add, hψ, h_loc_6117⟩ := h_le_5470 L T hd'.mod.basis κ x ((X + l) ^ curve_point_vanishing_of_fiber_hypotheses) (X ^ c2) _ _ _ J O (G.K T ξ) B hK rfl
    (hκ.trans Nat.lt_two_pow_self.le) (fun i => (hx i).mono valuation_support_condition (pow_le_pow_right₀ one_le_two valuation_support_condition)) blo_104 h_loc_12285 sep exists_invariant_of_bounded_degree sat
    (weighted_counting_bound is_compatible_lie_extension eventually_zero_of_wronskian_eq_zero hBc)
  have exists_weighted_homogeneous_monic_relation : scalar_extension_condition_1.finrank_adjoin_le_card_of_galois_labels T (ψ : L) ≤ Module.finrank (matrix_submodule T) (G.K T ξ) := finite_conjugates_of_integral_tuple _ ψ
  generalize Module.finrank (matrix_submodule T) (G.K T ξ) = N₁ at hF is_compatible_lie_extension hψ h_loc_6117 exists_weighted_homogeneous_monic_relation
  generalize (X + l) ^ curve_point_vanishing_of_fiber_hypotheses = W at hF eventually_zero_of_wronskian_eq_zero hψ h_loc_6117
  have lie_derivation_defects : (n + 1) * (N₁ * W) + 2 * N₁ * W = (n + 3) * (N₁ * W) := by ring
  have leibniz_defect_le_1 : N₁ * W * definable_relation_of_terms n X = X * ((n + 3) * (N₁ * W)) * X := by unfold definable_relation_of_terms; ring
  rw [lie_derivation_defects] at hψ
  change finite_place_sum T (ψ : L) _ (2 ^ even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁) at hψ
  rw [leibniz_defect_le_1] at h_loc_6117
  unfold arithmetic_parameter_bound_3 at hF
  have padic_field_derivation : 0 < (n + 3) * (N₁ * W) := by positivity
  generalize (n + 3) * (N₁ * W) = D at hF hψ h_loc_6117 padic_field_derivation
  generalize even_coordinate_form n curve_point_bound_of_auxiliary_bounds X W N₁ = E at hF hψ
  have x0 : val eval_sum_eq_zero_map (ψ : L) ≠ 0 := fun e => psi_cast_add (Subtype.ext
    (hST _ L T hd'.mod.basis ℂ eval_sum_eq_zero_map ψ D E N₁ Z hd'.mod.indep hψ exists_weighted_homogeneous_monic_relation (by omega) (by omega) e))
  have vector_submodule_of_matrix : (1 : ℝ) ≤ 2 ^ E := one_le_pow₀ one_le_two
  obtain ⟨v1, v2, v3⟩ := h_arg_1014 m _ L _ X Z T ξ eval_sum_eq_zero_map N ψ D _ hd'.mod vector_submodule_of_matrix hψ
  obtain ⟨Q, -, hT⟩ := hd'.div
  have hz' : ((y I.z : k) : ℂ) ≠ 0 := fun e => hz (Subtype.ext e)
  have main := h_arg_3214 k (Fin m) y (y I.z) (val eval_sum_eq_zero_map ψ) (X * D) (X * D * X) (2 ^ E * 2 ^ (X * D))
    (𝒬.filter fun p => ¬ p ∣ N * l) x0
    (v1 fun i => (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap (A := ℂ))
    (one_le_mul_of_one_le_of_one_le vector_submodule_of_matrix (one_le_pow₀ one_le_two)) v2 v3 (by
      intro p hp
      obtain ⟨hp, residue_comparison_coordinate_transform⟩ := Finset.mem_filter.1 hp
      obtain ⟨pp, p2, w, wp, coordinate_exponent_2, wz, hM⟩ := hQ p hp
      refine ⟨pp, w, wp, wz, fun O' e => ?_⟩
      subst e
      have vp : O'.valuation (p : ℂ) < 1 := by simpa using (valuation_comap_lt_one_iff_map_lt_one _ O' _).1 wp
      have h_loc_20138 : ¬ p ∣ N := fun h => residue_comparison_coordinate_transform (h.mul_right _)
      have infinite_place_nat_cast_5 := valuation_nat_cast_eq_one_of_not_dvd O' vp pp h_loc_20138
      have h_loc_24906 : O'.valuation (2 * N : ℂ) = 1 := by
        have := valuation_nat_cast_eq_one_of_not_dvd O' vp pp (n := 2 * N) fun h => ((Nat.Prime.dvd_mul pp).1 h).elim
          (fun h => p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).1 h)) h_loc_20138
        simpa using this
      have hM' := hM O' rfl l lp normalization_eq (by rintro rfl; exact residue_comparison_coordinate_transform (Dvd.intro_left _ rfl))
      refine h_arg_2923 m n L _ X Z T ξ eval_sum_eq_zero_map N I.z Q (G.K T ξ) O O' ψ _ hd'.mod hT
        (IntermediateField.subset_adjoin _ _ (.inl (.inl (.inl ⟨_, rfl⟩)))) ψ.2 hψ.1 exists_invariant_of_bounded_degree infinite_place_nat_cast_5 coordinate_exponent_2 fun σ h1 h2 => ?_
      exact h_loc_6117 _ (hB σ h1 (h_loc_13838 g M m n lv L I c₀ t τ τ' _ X Z T ξ eval_sum_eq_zero_map N l G v (v' l) O' (exi_101 O σ) hd' lp odd ok hto
        hz' h_loc_24906 coordinate_exponent_2 hM' (evaluation_preserves_extension exists_invariant_of_bounded_degree σ) ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h1) h2 fun ht => hex ht σ h1)))
  have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have exh_100 : Real.log (2 ^ E * 2 ^ (X * D)) ≤ (E + X * D : ℕ) := by
    rw [← pow_add, Real.log_pow]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) exists_square_decomposition_of_quartic
  have hb : (Module.finrank ℚ k : ℝ) * Real.log (2 ^ E * 2 ^ (X * D)) ≤ (X * (E + X * D) : ℕ) := by
    rw [Nat.cast_mul X]
    exact (mul_le_mul_of_nonneg_left exh_100 (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) (Nat.cast_nonneg _))
  have s1 := le_div_add_of_mul_le (a := (X * D : ℕ)) (X := X) (b := (X * (E + X * D) : ℕ))
    (Nat.one_le_cast.2 (Nat.mul_pos (by omega) padic_field_derivation)) (Nat.one_le_cast.2 (by omega)) (Nat.cast_nonneg _)
    ((Nat.cast_mul (α := ℝ) (X * D) X ▸ main).trans (add_le_add_left hb _))
  have s2 := sum_log_block_bounds_le (𝒬.filter fun p => p ∣ N * l) (Nat.mul_pos hd'.mod.pos lp.pos) fun p hp =>
    ⟨(hQ p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩
  have mul_vec_eq_zero_of_det_ne_zero := log_le_of_le_two_pow (a := X + l) (Nat.mul_pos hd'.mod.pos lp.pos)
    (by rw [pow_add]; exact Nat.mul_le_mul hd'.mod.le Nat.lt_two_pow_self.le)
  have determinant_product_equations_of_pos : ((X * (E + X * D) : ℕ) : ℝ) + (X + l : ℕ) ≤ (X : ℝ) ^ c := by
    have : X * (E + X * D) + (X + l) ≤ X ^ c := by omega
    exact_mod_cast this
  rw [← Finset.sum_filter_add_sum_filter_not 𝒬 fun p => p ∣ N * l]
  linarith
theorem uniform_points_of_valuation_extension_1 : scalar_extension_condition_1.integer_witness_or_projective_image → scalar_extension_condition_1.polynomial_bound_condition_4 → scalar_extension_condition_1.binary_polynomial_valuation_condition → specialization_finrank_bound_1 → residue_specialization_mem_principle → doubled_coordinate_condition → intermediate_field_condition_11 → valuation_comparison_of_small_coordinate → tripotent_valuation_extension_condition → prime_field_principle → number_field_valuation_hypothesis_10 → prime_field_condition_15 → number_field_valuation_condition_22 := by
  intro h2 h_le_5470 hST h_arg_6606 h_loc_21044 hH hD h_loc_13838 h_arg_2923 h_arg_1014 h_arg_3214 hP g M m lv R₀ hR₀ h_lt_952 hm₀
  choose cn recursive_bound_iff_norm_le uniform_point_valuation_bound using fun n => scalar_extension_valuation_estimate h_le_5470 hST h_loc_21044 hH hD h_loc_13838 h_arg_2923 h_arg_1014 h_arg_3214 hP g M m n lv (max R₀ n)
    (hR₀.mono (le_max_left _ _)) (h_lt_952.mono (le_max_left _ _)) (le_max_of_le_left hm₀) (le_max_right _ _)
  obtain ⟨c1, b₁, hR⟩ := h_arg_6606 g M m R₀ hR₀ h_lt_952.1.standard_growth_le h_lt_952.1.le.2 hm₀
  obtain ⟨C, b₂, integral_finset, hC⟩ : ∃ C, C ≤ PolynomialMatrix_4.E 21 R₀ ∧ c1 ≤ C ∧ ∀ n < m, cn n ≤ C := ⟨_, le_rfl, PolynomialMatrix_4.up b₁,
    fun n hn => by have := recursive_bound_iff_norm_le n; rwa [max_eq_left (hn.le.trans hm₀)] at this⟩
  obtain ⟨C', b₃, h2⟩ := h2 m C _ (hR₀.E 21) (PolynomialMatrix_4.exists_alg_hom_of_relations 21 hm₀) b₂
  rw [PolynomialMatrix_4.exp_iterate_add] at b₃
  refine ⟨C' * (C + 1), (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) b₂)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 29) b₃)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 29) hR₀ ?_)
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 hat his hz eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN hQ => ?_⟩
  clear b₁ b₂ b₃ recursive_bound_iff_norm_le
  have h0 := Height.logHeight_nonneg fun o : Option (Fin m) => o.elim 1 y
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  rcases h2 ℂ (fun i => y i) I.z P (fun e => hz (Subtype.ext e)) BinaryPolynomial_1 with ⟨G, Q, period_function_space, hG, e⟩ |
    ⟨n, X, L, _, _, _, T, ξ, ev, N', nm, homogeneous_component_function, MatrixNorm_1, mod, height_ratio_le⟩
  · right
    have e' : (G : k) = y I.z * MvPolynomial.aeval y Q := by
      apply (algebraMap k ℂ).injective
      rw [map_intCast, map_mul, e]
      congr 1
      exact (MvPolynomial.comp_aeval_apply y (algebraMap k ℂ).toIntAlgHom Q).symm
    have extend_with_witnesses : 0 < G.natAbs := Int.natAbs_pos.2 period_function_space
    have s1 := sum_log_block_bounds_le 𝒬 extend_with_witnesses fun p hp => by
      obtain ⟨pp, -, w, wp, coordinate_exponent_2, wz, -⟩ := hQ p hp
      refine ⟨pp, by_contra fun hn => ?_⟩
      have a1 := valuation_nat_cast_eq_one_of_not_dvd w wp pp hn
      have a2 : w.valuation (G : k) < 1 := by
        rw [e', map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' ((w.valuation_le_one_iff _).2 (scalar_extension_condition_1.aeval_mem_of_integral_coeffs w coordinate_exponent_2 Q))) wz
      rcases Int.natAbs_eq G with h | h <;> rw [h] at a2 <;> simp only [Int.cast_neg, Int.cast_natCast,
        Valuation.map_neg, a1, lt_self_iff_false] at a2
    have s2 := log_le_of_le_two_pow (a := P ^ C') extend_with_witnesses (by rw [Int.abs_eq_natAbs] at hG; exact_mod_cast hG)
    have mul_vec_eq_zero_of_det_ne_zero : ((P ^ C' : ℕ) : ℝ) ≤ (P : ℝ) ^ (C' * (C + 1)) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have := div_nonneg h0 P0.le
    linarith
  have log_product_ratio_le_matrix_bound : 2 ≤ X := BinaryPolynomial_1.trans homogeneous_component_function
  have up : ∀ a ≤ C, X ^ a ≤ X ^ C := fun a ha => Nat.pow_le_pow_right (by omega) ha
  have top : (X : ℝ) ^ cn n ≤ (P : ℝ) ^ (C' * (C + 1)) := by
    have : X ^ cn n ≤ P ^ (C' * (C + 1)) := by
      rw [pow_mul]
      exact (Nat.pow_le_pow_right (by omega) ((hC n nm).trans (Nat.le_succ C))).trans (Nat.pow_le_pow_left MatrixNorm_1 _)
    exact_mod_cast this
  rcases uniform_point_valuation_bound n L I c₀ t τ τ' k y X (X ^ C) T ξ ev N' 𝔥 N v v' 𝒬
    ⟨log_product_ratio_le_matrix_bound, mod, height_ratio_le, hat, hR _ L _ X _ T ξ ev N' I t mod log_product_ratio_le_matrix_bound (up _ integral_finset) (realization_map (algebraMap k ℂ) his homogeneous_component_function)⟩
    (up _ (hC n nm)) hz eventually_det_norm_controls_sum hpr (hk.trans homogeneous_component_function) (hN.trans (Nat.pow_le_pow_right two_pos homogeneous_component_function)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, coordinate_exponent_2, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, coordinate_exponent_2, wz, fun O e l lp hl => hM O e l lp (lt_of_le_of_lt homogeneous_component_function hl)⟩) with h | h
  · exact .inl (projective_point_field_condition_mono_1 h top)
  · exact .inr (h.trans (add_le_add (div_le_div_of_nonneg_left h0 P0 (Nat.cast_le.2 homogeneous_component_function)) top))
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex NumberField IsDedekindDomain
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
theorem exists_paired_coordinates (g M : ℕ) : ∃ (m : ℕ) (I : PairedCoordinateIndices g M m), m = 4 * (M ^ (2 * g) + 1) ∧ ∀ (F : Type) (z ζ χ χ' : F) (u u' ρ ρ' : FiniteRelationWitnesses g M → F),
    ∃ ξ : Fin m → F, ξ I.z = z ∧ ξ I.ζ = ζ ∧ ξ I.χ = χ ∧ ξ I.χ' = χ' ∧ (∀ c, ξ (I.u c) = u c) ∧
      (∀ c, ξ (I.u' c) = u' c) ∧ (∀ c, ξ (I.ρ c) = ρ c) ∧ (∀ c, ξ (I.ρ' c) = ρ' c) ∧
      ∀ W : F → Prop, W z → W ζ → W χ → W χ' → (∀ c, W (u c)) → (∀ c, W (u' c)) → (∀ c, W (ρ c)) →
        (∀ c, W (ρ' c)) → ∀ i, W (ξ i) := by
  let e := Fintype.equivFin (Fin 4 × Option (FiniteRelationWitnesses g M))
  refine ⟨_, ⟨e (0, none), e (1, none), e (2, none), e (3, none), fun c => e (0, some c), fun c => e (1, some c),
    fun c => e (2, some c), fun c => e (3, some c)⟩, by simp [two_mul], fun F z ζ χ χ' u u' ρ ρ' =>
    ⟨fun i => (e.symm i).2.elim (![z, ζ, χ, χ'] (e.symm i).1) (![u, u', ρ, ρ'] (e.symm i).1), by simp, by simp, by simp,
      by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
  intro W h1 h2 h3 h4 h5 abv_100 h7 h_loc_9582 i
  obtain ⟨⟨a, o⟩, rfl⟩ := e.surjective i
  simp only [Equiv.symm_apply_apply]
  fin_cases a <;> cases o <;> simp [*]
theorem exists_uniform_relation_bound_1 (hC : number_field_valuation_condition_22) (hH : theta_field_condition) (g M m : ℕ) (lv : Ari_100 g M) (R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (h_lt_952 : PolynomialMatrix_4.uniform_level_bound_1 g M R₀) (hm₀ : m ≤ R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 31 R₀ ∧ ∀ (I : PairedCoordinateIndices g M m) (c₀ : FiniteRelationWitnesses g M) (t : SelfAdjointLieProjection g M)
    (τ τ' : WittCoordinateLift g) (k : Equ_100) [NumberField k] (y : Fin m → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (v' : ℕ → HomogeneousDerivationPolynomial g ℤ)
    (𝒬 : Finset ℕ) (H : ℝ), 0 ≤ H → EtaleSolution I c₀ τ τ' (fun i => y i) → Is I P y t → y I.z ≠ 0 → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v →
    2 ≤ P → Module.finrank ℚ k ≤ P ^ 2 → N ≤ 2 ^ P →
    (∀ i, Height.logHeight₁ (y i) ≤ (4 ^ g + 4) * (P ^ 2 * H) + 2 * P ^ 2) →
    (∀ p ∈ 𝒬, p.Prime ∧ p ≠ 2 ∧ ∃ w : ValuationSubring k, w.valuation (p : k) < 1 ∧ (∀ i, y i ∈ w) ∧
      w.valuation (y I.z) < 1 ∧ ∀ O : ValuationSubring ℂ, O.comap (algebraMap k ℂ) = w → ∀ l : ℕ, l.Prime → P < l →
        M + 2 * g < l → l ≠ p → intertwining_condition l v (v' l) (y I.ζ : ℂ) (y I.z : ℂ) (bounded_doubled_coordinates l c₀ τ) (bounded_doubled_coordinates l c₀ τ') O t) →
    projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨c, b₁, hC⟩ := hC g M m lv R₀ hR h_lt_952 hm₀
  obtain ⟨c', e₁, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| ((((((PolynomialMatrix_4.period_lattice.const (m * (4 ^ g + 4))).mul ((PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow 2).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of)).add (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow 2)).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).add
    (PolynomialMatrix_4.period_lattice.const (M + 2 * g))).pow c).add ((PolynomialMatrix_4.period_lattice.const (m * 2)).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.pow 2))
  refine ⟨c', (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 30) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 30 hm₀)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 30 h_lt_952.1.standard_growth_le)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 30 h_lt_952.1.le.1)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 30) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun I c₀ t τ τ' k _ y 𝔥 N P v v' 𝒬 H H0 hat his hz eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN hy hQ => ?_⟩
  have hc := hc P BinaryPolynomial_1
  beta_reduce at hc
  obtain ⟨Q, hQ'⟩ : ∃ Q, Q = m * (4 ^ g + 4) * (P ^ 2 * P) + P ^ 2 + P + (M + 2 * g) := ⟨_, rfl⟩
  rw [← hQ'] at hc
  have PQ : P ≤ Q := by omega
  have hc' : (Q : ℝ) ^ c + m * 2 * P ^ 2 ≤ P ^ c' := by exact_mod_cast hc
  have n1 : (0 : ℝ) ≤ m * 2 * P ^ 2 := by positivity
  rcases hC I c₀ t τ τ' k y 𝔥 N Q v v' 𝒬 hat (realization_map (RingHom.id k) his PQ) hz eventually_det_norm_controls_sum hpr (BinaryPolynomial_1.trans PQ) (by omega)
    (hN.trans (Nat.pow_le_pow_right two_pos PQ)) (fun p hp => by
      obtain ⟨pp, p2, w, wp, coordinate_exponent_2, wz, hM⟩ := hQ p hp
      exact ⟨pp, p2, w, wp, coordinate_exponent_2, wz, fun O e l lp hl => hM O e l lp (by omega) (by omega)⟩) with h | h
  · exact .inl (projective_point_field_condition_mono_1 h (by linarith))
  refine .inr (h.trans ?_)
  have h1 := ((hH k k _ y).2.2).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => hy i)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have has_maximal_galois_displacement : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 (by omega)
  have h2 : (m : ℝ) * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by
    have : m * (4 ^ g + 4) * (P ^ 2 * P) ≤ Q := by omega
    exact_mod_cast this
  have h3 : (Height.logHeight fun o : Option (Fin m) => o.elim 1 y) / Q ≤ H / P + m * 2 * P ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    refine h1.trans ?_
    have a := mul_le_mul_of_nonneg_left h2 (div_nonneg H0 P0.le)
    have b := mul_le_mul_of_nonneg_left has_maximal_galois_displacement n1
    have e : H / P * (m * (4 ^ g + 4) * (P ^ 2 * P)) = m * ((4 ^ g + 4) * (P ^ 2 * H)) := by field_simp
    rw [e] at a
    nlinarith
  linarith
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex NumberField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
variable {g M : ℕ}
theorem exists_uniform_analytic_matrix_constant (hC : number_field_valuation_condition_22) (hH : theta_field_condition) (h1 : etale_coordinate_intertwining) (blo_104 : polynomial_arithmetic_valuation_condition) (adj_101 : adjoint_relation_of_local_coordinates) (lv : Ari_100 g M) (R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (h_lt_952 : PolynomialMatrix_4.uniform_level_bound_1 g M R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 32 R₀ ∧ ∀ (τ : WittCoordinateLift g) (k : Equ_100)
    [NumberField k] (c₀ : FiniteRelationWitnesses g M) (u : FiniteRelationWitnesses g M → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (T : Finset (FiniteRelationWitnesses g M))
    (φ : k →+* ℂ) (c₁ : FiniteRelationWitnesses g M) (𝒬 : Finset ℕ) (H : ℝ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → 𝒬.Nonempty → (∀ p ∈ 𝒬, maximal_valuation_difference k u T φ c₁ p) →
    projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  obtain ⟨m, I, e₀, hI⟩ := exists_paired_coordinates g M
  obtain ⟨c, b₁, hw⟩ := exists_uniform_relation_bound_1 hC hH g M m lv _ (hR.E 1) (h_lt_952.mono (PolynomialMatrix_4.le_expansion 1 R₀)) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 h_lt_952.1.le.2)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  rw [PolynomialMatrix_4.exp_iterate_add] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v T φ c₁ 𝒬 H combine_arithmetic_bounds n0 hu eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN H0 hh ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := arithmetic_family_pos lv
  obtain ⟨map_zeta_ratio_inv_action, four_tuple_coordinates⟩ := exponential_period_and_fourth_power M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨hT, eva_108, h_arg_2039, h_arg_1687, O₁, σ₁, h_arg_13375, in₁, hφ₁, un₁, -⟩ := hQ p₁ hp₁
  have h_loc_10098 := map_root_of_unity_of_valuation_one in₁ (valuation_nat_cast_eq_one_of_not_dvd O₁ h_arg_13375 h_arg_2039 fun h => ((Nat.Prime.dvd_mul h_arg_2039).1 h).elim
    (fun h => h_arg_1687 (h.trans (Dvd.dvd.trans (by norm_num) lv.1))) fun h => h_arg_1687 (h_arg_2039.dvd_of_dvd_pow h)) map_zeta_ratio_inv_action
  obtain ⟨τ', -, -, -, hτ', s, s0, hs⟩ := (adj_101 g M M0 lv.2.2.1).1 σ₁ (by rw [← four_tuple_coordinates, map_pow, h_loc_10098]) τ combine_arithmetic_bounds.1
  have hs' : ∀ c, number_field_evaluation_estimate M τ' c = s * σ₁ (number_field_evaluation_estimate M τ c) := fun c => congrFun hs c
  have hu' : ∀ c, φ (u c) = tangent_minor_cross_identity M c₀ τ' c := fun c => by
    rw [← hφ₁, hu, tangent_minor_cross_identity, tangent_minor_cross_identity, hs', hs', map_div₀, mul_div_mul_left _ _ s0]
  obtain ⟨k', _, ι, ι', hk', hι, hι'⟩ := exists_common_field_embeddings_1 k φ
  obtain ⟨y, yz, h_arg_13198, h_arg_12210, h_arg_6610, pair_condition_1, h_arg_1321, h_arg_9879, -, szp_100⟩ := hI k' (ι (u c₁) - ι' (u c₁)) (ι ⟨_, combine_arithmetic_bounds.2.2.1⟩)
    (∏ c ∈ T, ι (u c))⁻¹ (∏ c ∈ T, ι' (u c))⁻¹ (fun c => ι (u c)) (fun c => ι' (u c))
    (fun c => (ι (u c) - ι' (u c)) / (ι (u c₁) - ι' (u c₁))) fun _ => 0
  have u0 : ∀ c ∈ T, u c ≠ 0 := fun c hc e => by simpa [e] using un₁ c hc
  have z0 : ι (u c₁) - ι' (u c₁) ≠ 0 := sub_ne_zero.2 fun e => eva_108 (by rw [← hι, ← hι', e])
  have hat : EtaleSolution I c₀ τ τ' fun i => y i :=
    ⟨combine_arithmetic_bounds.1, hτ', n0, by rw [hs']; exact mul_ne_zero s0 ((map_ne_zero σ₁).2 n0), by simp only [h_arg_13198, hι],
      fun c => ⟨by simp only [pair_condition_1, hι, hu], by simp only [h_arg_1321, hι', hu']⟩⟩
  have his : Is I P y (.inl (T, c₁)) := by
    refine ⟨hT, ?_, ?_, ?_, fun c => ?_⟩
    · simp only [h_arg_12210, pair_condition_1]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι).2 (u0 c hc))
    · simp only [h_arg_6610, h_arg_1321]
      exact inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun c hc => (map_ne_zero ι').2 (u0 c hc))
    · rw [yz, pair_condition_1, h_arg_1321]
    · rw [yz, pair_condition_1, h_arg_1321, h_arg_9879, mul_div_cancel₀ _ z0]
  have alg : ∀ x : k', IsAlgebraic ℚ (x : ℂ) := fun x =>
    (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algebraMap (A := ℂ)
  choose! v' hv' using fun l => h1 g M m lv I c₀ (T, c₁) τ τ' _ P 𝔥 N v l hat (realization_map (algebraMap k' ℂ) his le_rfl)
    (fun i => alg _) eventually_det_norm_controls_sum hpr
  have bounded_bilinear_relation_complexity : (Module.finrank ℚ k' : ℝ) ≤ P ^ 2 := by exact_mod_cast hk'.trans (Nat.pow_le_pow_left hk 2)
  have hj : ∀ (j : k →+* k') c, Height.logHeight₁ (j (u c)) ≤ P ^ 2 * H := fun j c => by
    have a := (hH k k' _ ![u c, 1]).1 j
    have e : j ∘ ![u c, 1] = ![j (u c), 1] := by funext i; fin_cases i <;> simp
    rw [e, ← Height.logHeight₁_eq_logHeight, ← Height.logHeight₁_eq_logHeight] at a
    exact a.trans (mul_le_mul bounded_bilinear_relation_complexity (hh c) (Height.zero_le_logHeight₁ _) (by positivity))
  have hd : ∀ c, Height.logHeight₁ (ι (u c) - ι' (u c)) ≤ P ^ 2 + 2 * (P ^ 2 * H) := fun c => by
    have a := Height.logHeight₁_sub_le (ι (u c)) (ι' (u c))
    rw [totalWeight_eq_finrank] at a
    have exists_square_decomposition_of_quartic : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
    have b := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k')) exists_square_decomposition_of_quartic
    linarith [hj ι c, hj ι' c]
  have hp : ∀ j : k →+* k', Height.logHeight₁ (∏ c ∈ T, j (u c))⁻¹ ≤ 4 ^ g * (P ^ 2 * H) := fun j => by
    rw [Height.logHeight₁_inv]
    have := (Height.logHeight₁_prod_le T fun c => j (u c)).trans (Finset.sum_le_card_nsmul _ _ _ fun c _ => hj j c)
    rwa [hT.1, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at this
  have bracket_quadratic_form_le : (0 : ℝ) ≤ P ^ 2 * H := by positivity
  have definable_formula_exists_arrays : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have eva_104 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have h_loc_16452 : ι ⟨_, combine_arithmetic_bounds.2.2.1⟩ ^ (8 * M ^ 2) = 1 := by rw [← map_pow, ← map_one ι]; congr 1; exact Subtype.ext map_zeta_ratio_inv_action
  refine hw I c₀ _ τ τ' k' y 𝔥 N P v v' 𝒬 H H0 hat his (by rwa [yz]) eventually_det_norm_controls_sum hpr BinaryPolynomial_1
    (hk'.trans (Nat.pow_le_pow_left hk 2)) hN (szp_100 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hd c₁]
  · rw [log_height_root_of_unity_1 h_ne_zero_678 h_loc_16452]; linarith
  · linarith [hp ι]
  · linarith [hp ι']
  · intro c; linarith [hj ι c]
  · intro c; linarith [hj ι' c]
  · intro c; linarith [hd c, hd c₁, log_height_div_le_1 (ι (u c) - ι' (u c)) (ι (u c₁) - ι' (u c₁))]
  · intro _; rw [Height.logHeight₁_zero]; linarith
  intro p hp
  obtain ⟨-, -, pp, pM, O, σ, vp, successor_submodule_condition, hφ, un, mem, homogeneous_relation_matrix⟩ := hQ p hp
  have lt : ∀ c, O.valuation ((u c : ℂ) - φ (u c)) < 1 := fun c => by
    rw [Valuation.map_sub_swap, ← hφ]
    exact successor_submodule_condition _ (hι _ ▸ alg (ι (u c))) (mem c)
  have mollify_support_and_fderiv : ∀ c, (u c : ℂ) - φ (u c) ∈ O := fun c => (O.valuation_le_one_iff _).1 (lt c).le
  have exists_period_isogeny_data : ∀ c ∈ T, O.valuation (φ (u c)) = 1 := fun c hc => by
    rw [← sub_sub_cancel (u c : ℂ) (φ (u c)), Valuation.map_sub_eq_of_lt_left _ (by rw [un c hc]; exact lt c), un c hc]
  have coordinate_exponent_2 : ∀ i, (y i : ℂ) ∈ O := by
    refine szp_100 (fun x => (x : ℂ) ∈ O) ?_ ?_ ?_ ?_ (fun c => ?_) (fun c => ?_) (fun c => ?_) fun _ => zero_mem O
    · simpa [hι, hι'] using mollify_support_and_fderiv c₁
    · rw [hι]; exact (O.valuation_le_one_iff _).1 (eval_residue_eq_zero O h_ne_zero_678 map_zeta_ratio_inv_action).le
    · rw [← O.valuation_le_one_iff]; simp [hι, Finset.prod_eq_one un]
    · rw [← O.valuation_le_one_iff]; simp [hι', Finset.prod_eq_one exists_period_isogeny_data]
    · rw [hι]; exact mem c
    · rw [hι']; simpa using sub_mem (mem c) (mollify_support_and_fderiv c)
    · rw [← O.valuation_le_one_iff]
      simpa [hι, hι'] using div_le_one_of_le₀ (homogeneous_relation_matrix c) zero_le
  refine ⟨pp, prime_ne_two_of_not_dvd lv pM, O.comap (algebraMap k' ℂ), (valuation_comap_lt_one_iff_map_lt_one _ O _).2 (by simpa using vp), coordinate_exponent_2,
    (valuation_comap_lt_one_iff_map_lt_one _ O _).2 (by simpa [yz, hι, hι'] using lt c₁), fun O' e l lp Pl _ hl => ?_⟩
  obtain ⟨σ', h_arg_10276, hσ'⟩ := blo_104 k' O O' σ e.symm successor_submodule_condition
  have h_loc_14428 : O'.valuation (p : ℂ) < 1 := by
    have := (valuation_comap_lt_one_iff_map_lt_one (algebraMap k' ℂ) O (p : k')).2 (by simpa using vp)
    rw [← e, valuation_comap_lt_one_iff_map_lt_one] at this
    simpa using this
  refine hv' l lp (lp.odd_of_ne_two (by omega)) O' σ' (valuation_mul_eq_one pp lp pM hl h_loc_14428) (fun i => ?_) h_arg_10276 fun c => ?_
  · have : y i ∈ O.comap (algebraMap k' ℂ) := coordinate_exponent_2 i
    rwa [← e] at this
  · have a : σ (y (I.u c)) = y (I.u' c) := by rw [pair_condition_1, h_arg_1321, hι, hι', hφ]
    exact (hσ' _ (y (I.u c)).2 (a ▸ (y (I.u' c)).2)).trans a
theorem exists_uniform_arithmetic_bound_2 (hC : number_field_valuation_condition_22) (hH : theta_field_condition) (h2 : growth_ideal_transform_congruence) (lv : Ari_100 g M) (R₀ : ℕ) (hR : PolynomialMatrix_4.ContainsSpecialLinear_1 R₀)
    (h_lt_952 : PolynomialMatrix_4.uniform_level_bound_1 g M R₀) : ∃ c : ℕ, c ≤ PolynomialMatrix_4.E 32 R₀ ∧ ∀ (τ : WittCoordinateLift g) (k : Equ_100)
    [NumberField k] (c₀ : FiniteRelationWitnesses g M) (u : FiniteRelationWitnesses g M → k) (𝔥 : Lie g) (N P : ℕ) (v : HomogeneousDerivationPolynomial g ℤ) (a : FiniteRelationWitnesses g M → ℕ)
    (c₁ : FiniteRelationWitnesses g M) (𝒬 : Finset ℕ) (H : ℝ), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 →
    (∀ c, (u c : ℂ) = tangent_minor_cross_identity M c₀ τ c) → root_coordinate_condition 𝔥 τ → HomogeneousMetricData 𝔥 N v → 2 ≤ P → Module.finrank ℚ k ≤ P → N ≤ 2 ^ P →
    0 ≤ H → (∀ c, Height.logHeight₁ (u c) ≤ H) → (∃ T, finite_witness_condition T ∧ ∀ c ∈ T, u c ≠ 0) → (∀ c, a c ≤ P) → 𝒬.Nonempty →
    (∀ p ∈ 𝒬, has_prescribed_valuation_weights_1 k u a c₁ p) → projective_point_field_condition τ (P ^ c) ∨ ∑ p ∈ 𝒬, Real.log p ≤ H / P + P ^ c := by
  classical
  obtain ⟨m, I, e₀, hI⟩ := exists_paired_coordinates g M
  obtain ⟨c, b₁, hw⟩ := exists_uniform_relation_bound_1 hC hH g M m lv _ (hR.E 1) (h_lt_952.mono (PolynomialMatrix_4.le_expansion 1 R₀)) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 0 h_lt_952.1.le.2)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 0) hR ?_)
    rw [e₀]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  rw [PolynomialMatrix_4.exp_iterate_add] at b₁
  refine ⟨c, b₁, fun τ k _ c₀ u 𝔥 N P v a c₁ 𝒬 H combine_arithmetic_bounds n0 hu eventually_det_norm_controls_sum hpr BinaryPolynomial_1 hk hN H0 hh ⟨T, hT, adjoint_relation_of_local_coordinates⟩ ha ⟨p₁, hp₁⟩ hQ => ?_⟩
  have M0 := arithmetic_family_pos lv
  obtain ⟨map_zeta_ratio_inv_action, -⟩ := exponential_period_and_fourth_power M0
  have h_ne_zero_678 : 8 * M ^ 2 ≠ 0 := by positivity
  obtain ⟨z0, a0, ⟨b, hb⟩, -⟩ := hQ p₁ hp₁
  obtain ⟨y, yz, h_arg_13198, -, -, pair_condition_1, h_arg_1321, h_arg_9879, h_arg_2511, szp_100⟩ := hI k (u c₁) ⟨_, combine_arithmetic_bounds.2.2.1⟩ 0 0 u u
    (fun c => u c ^ a c₁ / u c₁ ^ a c) fun c => (u c ^ a c₁ / u c₁ ^ a c)⁻¹
  have hat : EtaleSolution I c₀ τ τ fun i => y i :=
    ⟨combine_arithmetic_bounds.1, combine_arithmetic_bounds.1, n0, n0, by simp only [h_arg_13198], fun c => ⟨by simp only [pair_condition_1, hu], by simp only [h_arg_1321, hu]⟩⟩
  have his : Is I P y (.inr (Finset.univ.filter fun c => u c = 0, a, c₁)) := by
    refine ⟨by simpa using z0, a0, ha, by rw [yz, pair_condition_1], fun c => by rw [pair_condition_1, h_arg_1321], fun c hc => by simpa [pair_condition_1] using hc,
      fun c hc => ⟨?_, ?_⟩, ⟨T, hT, Finset.disjoint_left.2 fun c hc => by simpa using adjoint_relation_of_local_coordinates c hc⟩, b,
      fun c hc => by simpa using hb c hc⟩
    · rw [pair_condition_1, yz, h_arg_9879, mul_div_cancel₀ _ (pow_ne_zero _ z0)]
    · rw [h_arg_9879, h_arg_2511]
      exact mul_inv_cancel₀ (div_ne_zero (pow_ne_zero _ (by simpa using hc)) (pow_ne_zero _ z0))
  have scaled_corrections_mem_valuation_subring : (1 : ℝ) ≤ P := Nat.one_le_cast.2 (by omega)
  have q0 : (P : ℝ) * H ≤ P ^ 2 * H := mul_le_mul_of_nonneg_right (by nlinarith) H0
  have bracket_quadratic_form_le : H ≤ P * H := le_mul_of_one_le_left H0 scaled_corrections_mem_valuation_subring
  have definable_formula_exists_arrays : (0 : ℝ) ≤ 4 ^ g * (P ^ 2 * H) := by positivity
  have eva_104 : (0 : ℝ) ≤ P ^ 2 := by positivity
  have hp : ∀ c c', Height.logHeight₁ (u c ^ a c') ≤ P * H := fun c c' => by
    rw [Height.logHeight₁_pow]
    exact mul_le_mul (Nat.cast_le.2 (ha c')) (hh c) (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  have h_loc_16452 : (⟨_, combine_arithmetic_bounds.2.2.1⟩ : k) ^ (8 * M ^ 2) = 1 := Subtype.ext map_zeta_ratio_inv_action
  refine hw I c₀ _ τ τ k y 𝔥 N P v (fun _ => 0) 𝒬 H H0 hat his (by rwa [yz]) eventually_det_norm_controls_sum hpr BinaryPolynomial_1
    (hk.trans (Nat.le_self_pow two_ne_zero P)) hN (szp_100 (fun x => Height.logHeight₁ x ≤ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_
  · linarith [hh c₁]
  · rw [log_height_root_of_unity_1 h_ne_zero_678 h_loc_16452]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · rw [Height.logHeight₁_zero]; linarith
  · intro c; linarith [hh c]
  · intro c; linarith [hh c]
  · intro c; linarith [hp c c₁, hp c₁ c, log_height_div_le_1 (u c ^ a c₁) (u c₁ ^ a c)]
  · intro c; rw [Height.logHeight₁_inv]; linarith [hp c c₁, hp c₁ c, log_height_div_le_1 (u c ^ a c₁) (u c₁ ^ a c)]
  intro p hp
  obtain ⟨-, -, -, pp, pM, w, π, vp, h_loc_21154, h_loc_14093, homogeneous_relation_matrix, ord⟩ := hQ p hp
  have mem : ∀ c, u c ∈ w := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · rw [e]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, ord c e]; exact pow_le_one' h_loc_14093.le _
  have un : ∀ c, u c ^ a c₁ / u c₁ ^ a c = 0 ∨ w.valuation (u c ^ a c₁ / u c₁ ^ a c) = 1 := fun c => by
    rcases eq_or_ne (u c) 0 with e | e
    · left; rw [e, zero_pow a0.ne', zero_div]
    · right
      rw [map_div₀, map_pow, map_pow, ord c e, ord c₁ z0, ← pow_mul, ← pow_mul, mul_comm]
      exact div_self (pow_ne_zero _ ((map_ne_zero _).2 h_loc_21154))
  refine ⟨pp, prime_ne_two_of_not_dvd lv pM, w, vp, szp_100 (· ∈ w) (mem c₁) ((w.valuation_le_one_iff _).1 (eval_residue_eq_zero w h_ne_zero_678 h_loc_16452).le)
    (zero_mem w) (zero_mem w) mem mem (fun c => ?_) fun c => ?_,
    by rw [yz, ord c₁ z0]; exact pow_lt_one' h_loc_14093 a0.ne', fun O e l lp Pl SplittingSizeWitness hl => ?_⟩
  · rcases un c with e | e
    · rw [e]; exact zero_mem w
    · exact (w.valuation_le_one_iff _).1 e.le
  · rcases un c with e | e
    · rw [e, _root_.inv_zero]; exact zero_mem w
    · rw [← w.valuation_le_one_iff, map_inv₀, e, inv_one]
  subst e
  have e1 := ord c₁ z0
  rw [← map_pow] at e1
  refine h2 g M lv c₀ τ k 𝔥 N v l (a c₁) O _ π combine_arithmetic_bounds n0 eventually_det_norm_controls_sum hpr lp SplittingSizeWitness
    (valuation_mul_eq_one pp lp pM hl (by simpa using (valuation_comap_lt_one_iff_map_lt_one _ O _).1 vp)) π.2 (fun e => h_loc_21154 (Subtype.ext e))
    ((valuation_comap_lt_one_iff_map_lt_one _ O _).1 h_loc_14093) (fun x hx h => (residue_finrank_bound_of_degree _ O ⟨x, hx⟩ π).1 (homogeneous_relation_matrix _ ((valuation_comap_lt_one_iff_map_lt_one _ O _).2 h))) ?_
    fun h => absurd (Nat.le_of_dvd a0 h) (not_le.2 (lt_of_le_of_lt (ha c₁) Pl))
  rw [yz, ← map_pow]
  exact le_antisymm ((residue_finrank_bound_of_degree _ O _ _).1 e1.le) ((residue_finrank_bound_of_degree _ O _ _).1 e1.ge)
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open Matrix Complex NumberField
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
variable {g M : ℕ}
theorem siegel_geometry_of_local_compatibility : number_field_valuation_condition_22 → etale_coordinate_intertwining → growth_ideal_transform_congruence → polynomial_arithmetic_valuation_condition → eventual_linear_change_height_criterion → theta_field_condition → adjoint_relation_of_local_coordinates → lie_trace_nondegeneracy → valuative_matrix_condition_2 → square_corner_number_field_condition := by
  intro hC h1 h2 blo_104 hB hH hT h5 _ g M lv R₀ hR h_lt_952
  classical
  obtain ⟨c1, b₁, exists_uniform_arithmetic_bound_1⟩ := exists_uniform_analytic_matrix_constant hC hH h1 blo_104 hT lv R₀ hR h_lt_952
  obtain ⟨c2, b₂, exists_uniform_valuation_constant_1⟩ := exists_uniform_arithmetic_bound_2 hC hH h2 lv R₀ hR h_lt_952
  obtain ⟨q, hq⟩ : ∃ q, Fintype.card (FiniteRelationWitnesses g M) = q := ⟨_, rfl⟩
  have b₃ : q ≤ R₀ := by rw [← hq]; simpa [two_mul] using h_lt_952.1.le.2
  have is_term_of_coordinate_selection : PolynomialMatrix_4.period_lattice _ (eventually_eq_chart_transition q) := (((PolynomialMatrix_4.period_lattice.const 3).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul (PolynomialMatrix_4.period_lattice.const _)).add (PolynomialMatrix_4.period_lattice.const 1)
  have residue_comparison_coordinate_transform : PolynomialMatrix_4.period_lattice _ (coordinate_bounds_double_dim q) := ((PolynomialMatrix_4.period_lattice.const q).mul ((PolynomialMatrix_4.period_lattice.const _).mul (PolynomialMatrix_4.period_lattice.analytic_at_matrix_of.mul (PolynomialMatrix_4.period_lattice.const q)))).add
    ((PolynomialMatrix_4.period_lattice.const q).mul ((is_term_of_coordinate_selection.pow q).mul (PolynomialMatrix_4.period_lattice.const q)))
  have coordinate_components_invariant_1 : PolynomialMatrix_4.period_lattice _ (stable_under_block_det q) := ((((PolynomialMatrix_4.period_lattice.const 3).mul PolynomialMatrix_4.period_lattice.analytic_at_matrix_of).mul residue_comparison_coordinate_transform).add is_term_of_coordinate_selection).add PolynomialMatrix_4.period_lattice.analytic_at_matrix_of
  obtain ⟨c, e₁, hc⟩ := PolynomialMatrix_4.period_lattice.ex <| (residue_comparison_coordinate_transform.add (PolynomialMatrix_4.period_lattice.const 1)).mul (coordinate_components_invariant_1.pow (c1 + c2))
  refine ⟨c, (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 32) b₁)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 32) b₂)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 32 b₃)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 32) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done)), fun τ k _ c₀ y 𝔥 N A P 𝒬 combine_arithmetic_bounds n0 hy eventually_det_norm_controls_sum hden BinaryPolynomial_1 exists_preimage_of_mem_degree_zero AP hk hN hQ => or_iff_not_imp_left.2 fun exists_bezout_on_zero_locus => ?_⟩
  obtain ⟨v, hpr⟩ := ((h5 g 𝔥 τ (lie_compatible_of_small_range eventually_det_norm_controls_sum.1)).2.2.2.1 N).1 hden
  have hc' : ((coordinate_bounds_double_dim q P : ℝ) + 1) * (stable_under_block_det q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by exact_mod_cast hc P BinaryPolynomial_1
  have PQ : P ≤ stable_under_block_det q P := Nat.le_add_left _ _
  have divisor_section_space_1 : eventually_eq_chart_transition q P ≤ stable_under_block_det q P := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have has_maximal_galois_displacement : (1 : ℝ) ≤ stable_under_block_det q P := Nat.one_le_cast.2 (by omega)
  have A1 : 0 < eventually_eq_chart_transition q P := Nat.succ_pos _
  have h0 := Height.logHeight_nonneg y
  have eventually_zero_of_wronskian_eq_zero : (0 : ℝ) ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := by positivity
  have top : (stable_under_block_det q P : ℝ) ^ (c1 + c2) ≤ P ^ c := by
    have : (0 : ℝ) ≤ coordinate_bounds_double_dim q P * (stable_under_block_det q P : ℝ) ^ (c1 + c2) := by positivity
    linarith
  have t1 : (stable_under_block_det q P : ℝ) ^ c1 ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ has_maximal_galois_displacement (Nat.le_add_right _ _)
  have t2 : (stable_under_block_det q P : ℝ) ^ c2 ≤ (stable_under_block_det q P : ℝ) ^ (c1 + c2) := pow_le_pow_right₀ has_maximal_galois_displacement (Nat.le_add_left _ _)
  have projection_bound_of_split_quotient : ∀ c, y c ≠ 0 ↔ number_field_evaluation_estimate M τ c ≠ 0 := fun c => by
    rw [← (map_ne_zero (algebraMap k ℂ))]
    change (y c : ℂ) ≠ 0 ↔ _
    rw [hy, tangent_minor_cross_identity, div_ne_zero_iff]
    exact and_iff_left n0
  have yr : ∀ c' c, ((y c / y c' : k) : ℂ) = tangent_minor_cross_identity M c' τ c := fun c' c => by
    change (y c : ℂ) / (y c' : ℂ) = _
    rw [hy, hy, tangent_minor_cross_identity, tangent_minor_cross_identity, tangent_minor_cross_identity, div_div_div_cancel_right₀ n0]
  obtain ⟨T₀, hT₀, adjoint_relation_of_local_coordinates⟩ : ∃ T₀, finite_witness_condition T₀ ∧ ∀ c ∈ T₀, y c ≠ 0 := by
    obtain ⟨-, ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, h_arg_3353⟩, -⟩ := lv
    obtain ⟨T, hT, hχ⟩ := hb.exists_bounded_eliminant_of_invariant_family τ combine_arithmetic_bounds.1
    exact ⟨T, (h_arg_3353 T).1 hT, fun c hc => (projection_bound_of_split_quotient c).2 (Finset.prod_ne_zero_iff.1 hχ c hc)⟩
  have hh := (hH k k _ y).2.1
  have key := exists_ring_model_of_galois_rat_func (ι := (FiniteRelationWitnesses g M × Finset (FiniteRelationWitnesses g M) × (k →+* ℂ) × FiniteRelationWitnesses g M) ⊕
      (FiniteRelationWitnesses g M × (FiniteRelationWitnesses g M → Fin (eventually_eq_chart_transition q P)) × FiniteRelationWitnesses g M) ⊕ FiniteRelationWitnesses g M × FiniteRelationWitnesses g M)
    (Sum.elim (fun i p => y i.1 ≠ 0 ∧ maximal_valuation_difference k (fun c => y c / y i.1) i.2.1 i.2.2.1 i.2.2.2 p)
      (Sum.elim (fun i p => y i.1 ≠ 0 ∧ has_prescribed_valuation_weights_1 k (fun c => y c / y i.1) (fun c => i.2.1 c) i.2.2 p)
        fun i p => has_prime_valuation_power_bound k (y i.2 / y i.1) (eventually_eq_chart_transition q P) p))
    (Sum.elim (fun _ => Height.logHeight y / stable_under_block_det q P + (stable_under_block_det q P : ℝ) ^ (c1 + c2))
      (Sum.elim (fun _ => Height.logHeight y / stable_under_block_det q P + (stable_under_block_det q P : ℝ) ^ (c1 + c2))
        fun _ => Height.logHeight y / eventually_eq_chart_transition q P)) 𝒬 (fun p hp => by
      obtain ⟨pp, pM, O, σ, vp, successor_submodule_condition, c₂, mv⟩ := hQ p hp
      obtain ⟨c', frame_residual, ⟨T, φ, c₁, h⟩ | ⟨a, c₁, h⟩ | ⟨c, h⟩⟩ := local_coordinate_bound (arithmetic_family_pos lv) k c₀ y
        (Subtype.ext ((hy c₀).trans (div_self n0))) T₀ hT₀ adjoint_relation_of_local_coordinates _ p A1 pp pM O σ vp successor_submodule_condition c₂ mv
      exacts [⟨.inl (c', T, φ, c₁), frame_residual, h⟩, ⟨.inr (.inl (c', a, c₁)), frame_residual, h⟩, ⟨.inr (.inr (c', c)), h⟩]) (by
      intro i s hs
      rcases s.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
      · rcases i with i | i | i <;> simp only [Finset.sum_empty, Sum.elim_inl, Sum.elim_inr] <;> positivity
      rcases i with ⟨c', T, φ, c₁⟩ | ⟨c', a, c₁⟩ | ⟨c', c₁⟩
      · exact ((exists_uniform_arithmetic_bound_1 τ k c' _ 𝔥 N (stable_under_block_det q P) v T φ c₁ s _ combine_arithmetic_bounds ((projection_bound_of_split_quotient c').1 (hs p hp).1) (yr c') eventually_det_norm_controls_sum hpr (BinaryPolynomial_1.trans PQ)
          (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c') ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => exists_bezout_on_zero_locus (projective_point_field_condition_mono_1 h (t1.trans top))).trans (add_le_add_right t1 _)
      · exact ((exists_uniform_valuation_constant_1 τ k c' _ 𝔥 N (stable_under_block_det q P) v (fun c => a c) c₁ s _ combine_arithmetic_bounds ((projection_bound_of_split_quotient c').1 (hs p hp).1) (yr c') eventually_det_norm_controls_sum hpr
          (BinaryPolynomial_1.trans PQ) (hk.trans PQ) (hN.trans (Nat.pow_le_pow_right two_pos PQ)) h0 (fun c => hh c c')
          ⟨T₀, hT₀, fun c hc => div_ne_zero (adjoint_relation_of_local_coordinates c hc) (hs p hp).1⟩ (fun c => (a c).2.le.trans divisor_section_space_1) ⟨p, hp⟩
          fun p hp => (hs p hp).2).resolve_left fun h => exists_bezout_on_zero_locus (projective_point_field_condition_mono_1 h (t2.trans top))).trans (add_le_add_right t2 _)
      · have := (hB k _ (eventually_eq_chart_transition q P) s (hs p hp).1 fun p hp => (hs p hp).2).trans (hh c₁ c')
        exact (le_div_iff₀' (Nat.cast_pos.2 A1)).2 this)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
    Fintype.card_finset, NumberField.Embeddings.card, hq, nsmul_eq_mul] at key
  rw [Fintype.card_fun, Fintype.card_fin, hq, ← add_assoc, ← add_mul, ← Nat.cast_add] at key
  have P0 : (0 : ℝ) < P := Nat.cast_pos.2 (by omega)
  have evr_100 : ((q * (2 ^ q * (Module.finrank ℚ k * q)) + q * (eventually_eq_chart_transition q P ^ q * q) : ℕ) : ℝ) ≤ coordinate_bounds_double_dim q P :=
    Nat.cast_le.2 (by unfold coordinate_bounds_double_dim; gcongr)
  have blm_100 := mul_le_mul_of_nonneg_right evr_100 (add_nonneg (div_nonneg h0 (zero_le_one.trans has_maximal_galois_displacement)) eventually_zero_of_wronskian_eq_zero)
  have def_100 := analytic_coordinates_of_denominator_ne_zero (n := coordinate_bounds_double_dim q P) h0 P0 (zero_lt_one.trans_le has_maximal_galois_displacement)
    (by exact_mod_cast (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have par_102 := analytic_coordinates_of_denominator_ne_zero (n := (q * q : ℕ)) h0 P0 (Nat.cast_pos.2 A1) (by exact_mod_cast Nat.le_succ _)
  have auxiliary_height_bound : Height.logHeight y / P ≤ Height.logHeight y / A :=
    div_le_div_of_nonneg_left h0 (Nat.cast_pos.2 exists_preimage_of_mem_degree_zero) (Nat.cast_le.2 AP)
  have polynomial_matrix_data_1 := div_nonneg h0 P0.le
  linarith
end SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
end

section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 GeneratedFunctionAlgebra arithmetic_point_condition)
theorem exists_bounded_log_parameter : prime_place_condition_8 → number_field_valuation_property → square_corner_number_field_condition → MatrixSubmoduleGeometry.binary_cubic_value_1 → lie_normalizer_reduction_2 → PolynomialMatrix_4.exponential_parameter_transfer := by
  intro hD h_arg_9639 h_loc_12389 hF hL g M R₀ lv h_lt_952
  have hR := h_lt_952.1.exi_138
  have M0 := h_lt_952.1.localized_indicator_weight_sub_eq
  have h_loc_3011 := lv.1
  have hQ := lv.2.1
  obtain ⟨exists_preimage_of_mem_degree_zero, B, extend_rational_matrix_algebra, add_le_of_power_bounds, hS⟩ : ∃ A B : ℕ, A ≤ R₀ ∧ B ≤ R₀ ∧ ∀ (τ : WittCoordinateLift g) (k : Equ_100) [NumberField k] (c₀ : FiniteRelationWitnesses g M)
      (y : FiniteRelationWitnesses g M → k), GeneratedFunctionAlgebra M k τ → number_field_evaluation_estimate M τ c₀ ≠ 0 → (∀ c, (y c : ℂ) = tangent_minor_cross_identity M c₀ τ c) →
      Height.logHeight y ≤ A * (Module.finrank ℚ k : ℝ) ^ B * (1 + Real.log |(NumberField.discr k : ℝ)|) :=
    ⟨_, _, le_rfl, le_rfl, h_lt_952.1.sz⟩
  obtain ⟨continuous_dbar_norm_sq_sum, b₁, hD⟩ := hD R₀ hR
  obtain ⟨c, b₂, h_loc_12389⟩ := h_loc_12389 g M lv R₀ hR h_lt_952
  obtain ⟨C, e₁, hC⟩ := PolynomialMatrix_4.number_field_log_product_formula_3 M
  refine PolynomialMatrix_4.theta_frame_condition_2.mono (c := 2 * ((exists_preimage_of_mem_degree_zero + 2 + (B + continuous_dbar_norm_sq_sum)) * (c + C + 2))) (fun τ k N combine_arithmetic_bounds ⟨𝔥, eventually_det_norm_controls_sum, hden⟩ => ?_) (by
    have exi_122 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 34 extend_rational_matrix_algebra)
    have evr_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 34 add_le_of_power_bounds)
    have blm_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 34) b₁)
    have def_100 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.up (k := 34) b₂)
    have par_102 := fun j => PolynomialMatrix_4.Le.measure_singleton_eq_zero (j := j) (PolynomialMatrix_4.exists_alg_hom_of_relations 34 h_lt_952.1.le.1)
    refine PolynomialMatrix_4.up (PolynomialMatrix_4.con_101 (k := 34) hR ?_)
    rw [e₁]
    repeat' first
      | with_reducible exact exi_122 _
      | with_reducible exact evr_100 _
      | with_reducible exact blm_100 _
      | with_reducible exact def_100 _
      | with_reducible exact par_102 _
      | with_reducible apply PolynomialMatrix_4.Le.add
      | with_reducible apply PolynomialMatrix_4.Le.mul
      | with_reducible apply PolynomialMatrix_4.Le.pow
      | with_reducible apply PolynomialMatrix_4.Le.norm_group_error_le
      | with_reducible apply PolynomialMatrix_4.Le.max
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.bounded_sum_nat_ceil
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.derivation_valuation_bound_mono
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.add
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.mul
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.pow
      | with_reducible apply PolynomialMatrix_4.abs_le_iterate.max
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_pair
      | with_reducible apply PolynomialMatrix_4.Le.le_card_order_ideal_quad
      | (apply PolynomialMatrix_4.Le.bounded_projection_nat_cast; decide)
      | (apply PolynomialMatrix_4.abs_le_iterate.bounded_projection_nat_cast; norm_num; done))
  clear e₁ b₁ b₂
  obtain ⟨𝒯, ⟨-, -, _, _, _, -, -, -, -, -, hb⟩, -⟩ := hQ
  obtain ⟨T, hT, hχ⟩ := hb.exists_bounded_eliminant_of_invariant_family τ combine_arithmetic_bounds.1
  obtain ⟨c₀, hc₀⟩ : T.Nonempty := Finset.card_pos.1 (by rw [hb.card T hT]; positivity)
  have n0 : number_field_evaluation_estimate M τ c₀ ≠ 0 := Finset.prod_ne_zero_iff.1 hχ c₀ hc₀
  set k₀ : Equ_100 := IntermediateField.adjoin ℚ ({ex (1 / (8 * M ^ 2))} ∪ Set.range (tangent_minor_cross_identity M c₀ τ)) with hk₀
  have le : k₀ ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rintro x (rfl | ⟨i, rfl⟩)
    exacts [combine_arithmetic_bounds.2.2.1, combine_arithmetic_bounds.2.2.2 _ _])
  haveI := combine_arithmetic_bounds.2.1
  haveI fd : FiniteDimensional ℚ k₀ :=
    Module.Finite.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion le).injective
  haveI : NumberField k₀ := {}
  have norm_map_det_le_factorial_mul_pow : Module.finrank ℚ k₀ ≤ Module.finrank ℚ k :=
    LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
      (IntermediateField.inclusion le).injective
  have multiindex_coefficient : ∀ i, tangent_minor_cross_identity M c₀ τ i ∈ k₀ := fun i => IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
  have h_loc_2407 : GeneratedFunctionAlgebra M k₀ τ := ⟨combine_arithmetic_bounds.1, fd, IntermediateField.subset_adjoin _ _ (Or.inl rfl), fun c' i => by
    have : tangent_minor_cross_identity M c' τ i = tangent_minor_cross_identity M c₀ τ i / tangent_minor_cross_identity M c₀ τ c' := by
      simp only [tangent_minor_cross_identity]; rw [div_div_div_cancel_right₀ n0]
    rw [this]; exact div_mem (multiindex_coefficient _) (multiindex_coefficient _)⟩
  set y : FiniteRelationWitnesses g M → k₀ := fun i => ⟨_, multiindex_coefficient i⟩ with hy
  set d := Module.finrank ℚ k₀ with hd
  have d1 : 1 ≤ d := Module.finrank_pos
  set W : ℝ := Module.finrank ℚ k * Real.log (3 * N) + 2 with hW
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ N := by exact_mod_cast hden.1
  have l1 : 1 ≤ Real.log (3 * N) := by
    rw [Real.le_log_iff_exp_le (by positivity)]
    linarith [Real.exp_one_lt_d9]
  have scaled_product_le : (1 : ℝ) ≤ Module.finrank ℚ k := by exact_mod_cast d1.trans norm_map_det_le_factorial_mul_pow
  have singleton_height_bound_iff : (Module.finrank ℚ k : ℝ) + 2 ≤ W := by nlinarith
  have polynomial_differentiation_condition_1 : Real.log (3 * N) ≤ W := by nlinarith
  set n := ⌈W⌉₊ with hn
  have h_loc_20871 : W ≤ n := Nat.le_ceil W
  have h_loc_5899 : (n : ℝ) ≤ W ^ 2 := by nlinarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ W)]
  have power_growth_estimate_of_le_pow : 2 ≤ n := by exact_mod_cast (by linarith : (2 : ℝ) ≤ n)
  have exi_145 : d ≤ n := norm_map_det_le_factorial_mul_pow.trans (by exact_mod_cast (by linarith : (Module.finrank ℚ k : ℝ) ≤ n))
  set P := n ^ (exists_preimage_of_mem_degree_zero + 2 + (B + continuous_dbar_norm_sq_sum)) with hP
  have prime_measure_cutoff : n ^ 2 ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
  have BinaryPolynomial_1 : 2 * n ≤ P := by nlinarith
  have AP : 2 * (exists_preimage_of_mem_degree_zero + 1) * (d ^ B * d ^ continuous_dbar_norm_sq_sum) ≤ P := by
    rw [hP, pow_add n (exists_preimage_of_mem_degree_zero + 2), ← pow_add d]
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_left exi_145 _)
    have := Nat.lt_two_pow_self (n := exists_preimage_of_mem_degree_zero + 1)
    calc 2 * (exists_preimage_of_mem_degree_zero + 1) ≤ 2 ^ (exists_preimage_of_mem_degree_zero + 2) := by rw [pow_succ]; omega
      _ ≤ _ := Nat.pow_le_pow_left power_growth_estimate_of_le_pow _
  have polynomial_ideal_degree_condition : N ≤ 2 ^ P := by
    refine le_trans ?_ (Nat.pow_le_pow_right (by norm_num) BinaryPolynomial_1)
    have a : (3 * N : ℝ) ≤ Real.exp n := by
      rw [← Real.log_le_iff_le_exp (by positivity)]; linarith
    have b : Real.exp n ≤ 4 ^ n := by
      rw [← mul_one (n : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
    have : (N : ℝ) ≤ 2 ^ (2 * n) := by rw [pow_mul]; norm_num; linarith
    exact_mod_cast this
  have analytic_family_algebra : (2 : ℝ) ≤ P := by exact_mod_cast (by omega : 2 ≤ P)
  have top : (P : ℝ) ^ (c + C + 2) ≤ W ^ (2 * ((exists_preimage_of_mem_degree_zero + 2 + (B + continuous_dbar_norm_sq_sum)) * (c + C + 2))) := by
    rw [hP, Nat.cast_pow, ← pow_mul, pow_mul W]
    exact pow_le_pow_left₀ (by positivity) h_loc_5899 _
  classical
  rcases h_loc_12389 τ k₀ c₀ y 𝔥 N _ P ((NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M) h_loc_2407 n0
    (fun _ => rfl) eventually_det_norm_controls_sum hden (by omega) (by positivity) AP (by omega) polynomial_ideal_degree_condition (fun p hp => by
      obtain ⟨hp, h_loc_18412⟩ := Finset.mem_filter.1 hp
      have pp := Nat.prime_of_mem_primeFactors hp
      obtain ⟨O, σ, hO, hI, a, ha, eva_108⟩ := h_arg_9639 k₀ p pp (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
      refine ⟨pp, h_loc_18412, O, σ, hO, hI, ?_⟩
      by_contra hno
      push Not at hno
      have scaled_observable_family : p.Coprime M := (Nat.Prime.coprime_iff_not_dvd pp).2 h_loc_18412
      have polynomial_criterion_of_valuation_bounds : p.Coprime (8 * M ^ 2) :=
        Nat.Coprime.mul_right (scaled_observable_family.coprime_dvd_right (Dvd.dvd.trans (by norm_num) h_loc_3011)) (scaled_observable_family.pow_right 2)
      have hz := hI.exists_base_coordinates_of_galois_stable_line (valuation_coprime_eq_one O hO polynomial_criterion_of_valuation_bounds) (exists_pow_ex_eq_ex (n := 8 * M ^ 2) (by positivity))
      push_cast at hz
      refine eva_108 (IntermediateField.adjoin_induction ℚ (p := fun x _ => σ x = x) ?_ ?_ ?_ ?_ ?_ ha)
      · rintro x (rfl | ⟨i, rfl⟩)
        exacts [hz, hno i]
      · intro q; simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb]
      · intro a _ ha; rw [map_inv₀, ha]
      · intro a b _ _ ha hb; rw [map_mul, ha, hb]) with ⟨𝔫, X, eva_108, ht, hmt, hX, hle⟩ | hsum
  · refine Or.inr ⟨𝔫, X, eva_108, fun A hA => ((hL g 𝔫 τ).2 ht).2.1 A hA, hmt, ht.1, hX, hle.trans (le_trans ?_ top)⟩
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · left
    have split : ∑ p ∈ (NumberField.discr k₀).natAbs.primeFactors, Real.log p ≤ C + ∑ p ∈
        (NumberField.discr k₀).natAbs.primeFactors.filter fun p => ¬ p ∣ M, Real.log p := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun p => p ∣ M)]
      refine add_le_add_left (le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_)
        fun p _ _ => Real.log_natCast_nonneg p) hC) _
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd M0 (Finset.mem_filter.1 hp).2))
    have hypersurface_presentation_inr : (1 : ℝ) ≤ d := by exact_mod_cast d1
    have h1 := (hS τ k₀ c₀ y h_loc_2407 n0 fun _ => rfl).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hD k₀) 1) (by positivity))
    have h2 := height_product_estimate (Height.logHeight_nonneg y) (Nat.cast_nonneg exists_preimage_of_mem_degree_zero) (one_le_pow₀ hypersurface_presentation_inr) (one_le_pow₀ hypersurface_presentation_inr)
      (Nat.cast_nonneg C) (by positivity : (0 : ℝ) ≤ (P : ℝ) ^ c) (by push_cast; rfl) h1 (split.trans (add_le_add_right hsum _))
    have h3 : Height.logHeight y ≤ (P : ℝ) ^ (c + C + 2) := by
      have a : ((2 * (exists_preimage_of_mem_degree_zero + 1) * (d ^ B * d ^ continuous_dbar_norm_sq_sum) : ℕ) : ℝ) ≤ P := by exact_mod_cast AP
      have b : (1 + C : ℝ) ≤ (P : ℝ) ^ C := by
        have := one_add_mul_le_pow (a := (1 : ℝ)) (by norm_num) C
        exact le_trans (by linarith) (pow_le_pow_left₀ (by norm_num) (by linarith : (1 + 1 : ℝ) ≤ P) C)
      have evr_100 : (P : ℝ) ^ C ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have blm_100 : (P : ℝ) ^ c ≤ P ^ (c + C) := pow_le_pow_right₀ (by linarith) (by omega)
      have exi_122 : (0 : ℝ) ≤ P ^ (c + C) := by positivity
      calc _ ≤ _ := h2
        _ ≤ P * (P * (P : ℝ) ^ (c + C)) := mul_le_mul a (by nlinarith) (by positivity) (by positivity)
        _ = _ := by ring
    have frame_residual : y ≠ 0 := fun e => by
      have := congrArg (fun f : FiniteRelationWitnesses g M → k₀ => (f c₀ : ℂ)) e
      simp [hy, tangent_minor_cross_identity, n0] at this
    obtain ⟨s, s0, hs⟩ := hF k₀ _ y frame_residual
    refine ⟨by positivity, s / number_field_evaluation_estimate M τ c₀, div_ne_zero (by exact_mod_cast s0) n0, fun i => ?_⟩
    have e : (s : ℂ) / number_field_evaluation_estimate M τ c₀ * number_field_evaluation_estimate M τ i = ((s * y i : k₀) : ℂ) := by
      simp only [hy, tangent_minor_cross_identity, MulMemClass.coe_mul]; field_simp
    rw [e]
    refine ⟨le (s * y i).2, (hs i).1.map (IsScalarTower.toAlgHom ℤ k₀ ℂ), fun σ => ?_⟩
    exact ((hs i).2 (σ.toRingHom.comp (algebraMap k₀ ℂ))).trans (Real.exp_le_exp.2 (h3.trans top))
end SiegelGeometry.weighted_degree_sequence_condition
end
