import P.ProjCompSmulAdd_M10108
import P.IntermediateFieldSpecializationPrincip_M36625
import P.ExistsNsmulMemLatticeSpan_M14452
import P.ExistsRightInverseMinorBound_M72383
import P.EventuallyAndOfFieldExtensions_M02356

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.T
open Matrix finite_scale_index finite_scale_index.fib_100 finite_scale_index.fib_100.BoundedMatrixComparison PeriodDomainRepresentation ArithmeticAlgebra ArithmeticAlgebra.ArithmeticCoordinates_1
open PolynomialMethods (ContainsSpecialLinear_1 A bounded_automorphy_condition joint_value_condition)
open SiegelGeometry (HomogeneousEliminationData)
open is_admissible_matrix (polynomial_sum_bound co compare_compatible_matrix_images)
open is_admissible_matrix.C (polarization_symm div_eq_of_homogeneous_elimination_1)
variable {g r M : ℕ}

theorem homogeneous_elimination_monomials {𝔲 : is_admissible_matrix.Sub r} (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) {c c'} (h : HomogeneousEliminationData c c') : HomogeneousEliminationData (compare_compatible_matrix_images 𝒟.α c) fun i => ∏ k, c' k ^ 𝒟.α i k := by
  obtain ⟨N, n⟩ : ∃ N, ∀ i, (𝒟.α i).degree = N :=
    (isEmpty_or_nonempty _).elim (fun _ => ⟨0, isEmptyElim⟩) fun ⟨j⟩ => ⟨_, fun i => (𝒟.hom i j).1⟩
  exact (funext fun i => Finsupp.prod_fintype _ _ fun _ => pow_zero _ : compare_compatible_matrix_images 𝒟.α c' = _) ▸ is_admissible_matrix.C.compatible_images_preserve_relation n h
theorem exists_projective_factor {κ ι : Type} {a a' : κ → ℂ} {b : ι → ℂ} {w} (h : HomogeneousEliminationData a a') (p : HomogeneousEliminationData (sum_vanishes_iff_on_uniqueness_sets a b) w) :
    ∃ s : ℂ, s ≠ 0 ∧ ∀ i, w i = a' i.1 * (s • b) i.2 :=
  let ⟨s, u, v⟩ := div_eq_of_homogeneous_elimination_1 (homogeneous_elimination_sum (polarization_symm h) ⟨1, one_ne_zero, (one_smul _ _).symm⟩) p
  ⟨s, u, fun i => (congrFun v i).trans (mul_left_comm _ _ _)⟩

variable {B B' : PeriodDomainRepresentation g} {B₂ : PeriodDomainRepresentation (g + g)} {E₂ : IsHypersurfacePresentation} {e : Fin B.D.n ⊕ Fin B'.D.n ≃ Fin B₂.D.n} {e₂ : Fin B.E.n ⊕ Fin B'.E.n ≃ Fin E₂.n}
theorem weighted_monomial_mem (valuation_bound_polynomial_eval : analytic_polynomial_principle e) {u} (h : u ∈ B₂.D.X) : (fun i => u (e (.inl i))) ∈ B.D.X ∧ (fun i => u (e (.inr i))) ∈ B'.D.X := by
  obtain ⟨_, _, rfl⟩ := exists_split_fin_vector e u
  rwa [transfer_inl, transfer_inr, ← mem_product_domain_iff valuation_bound_polynomial_eval]
theorem relations_vanish_iff_actions_eq (x : LieHeightHypotheses) (valuation_bound_polynomial_eval : analytic_polynomial_principle e) (ad_cube_apply_eq_ad_apply : 3 ∣ M) {𝔲 h_arg_533 : is_admissible_matrix.Sub r} (𝒟 : is_admissible_matrix.dist_le_of_observable_family_close g r M 𝔲) (h_arg_11444 : is_admissible_matrix.dist_le_of_observable_family_close g r M h_arg_533) {𝒮 h_arg_878}
    (combine_algebra_blocks : is_admissible_matrix.ThetaMonodromyCriterion g r M 𝒮) (h_loc_9047 : is_admissible_matrix.ThetaMonodromyCriterion (g + g) (r + r) M h_arg_878) {π₁ π₂ : is_admissible_matrix.is_admissible_complex_matrix (g + g) (r + r) M → is_admissible_matrix.is_admissible_complex_matrix g r M}
    (hπ : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∀ k, co M (polynomial_sum_bound T T') k = co M T (π₁ k) * co M T' (π₂ k))
    (exists_injective_matrix_extension : ∀ k k' : is_admissible_matrix.is_admissible_complex_matrix g r M, k.1 = none ∨ k'.1 = none → ∃ i, π₁ i = k ∧ π₂ i = k') {n n' n₂ : ℕ} {θ : _ → Fin n → ℂ} {θ' : _ → Fin n' → ℂ}
    {Θ : _ → Fin n₂ → ℂ} {𝒯 h_arg_14064 h_arg_1630} (b : B.D.Base M θ 𝒯) (b' : B'.D.Base M θ' h_arg_14064) (b₂ : B₂.D.Base M Θ h_arg_1630) {𝔥 U} {G : RootCorootAxioms E₂.n} {W}
    (exists_ring_maps_with_nilpotent_images : ∀ (z : B.P r) (z' : B'.P r), SmallRangeSequence (B := B₂) (𝔥, U) (polynomial_sum_bound z.1 z'.1, thi_100 e z.2 z'.2) ↔ LieFactorIsomorphism B B' e₂ 𝔥 G z z')
    (w : ∀ z, z ∈ W ↔ SmallRangeSequence (B := B₂) (𝔥, U) z) (h_mem_1809 : ∀ X, is_admissible_matrix.SmallRangeSequence 𝔥 X → ∃ T T', X = polynomial_sum_bound T T')
    (v : (Fin 𝒟.n × Fin n → ℂ) × (Fin h_arg_11444.n × Fin n' → ℂ)) :
    (∃ z z', LieFactorIsomorphism B B' e₂ 𝔥 G z z' ∧ HomogeneousEliminationData (exists_generators_with_coordinate_ratios 𝒟.θ θ z) v.1 ∧ HomogeneousEliminationData (exists_generators_with_coordinate_ratios h_arg_11444.θ θ' z') v.2) ↔ ∃ (c c' : _ → ℂ) (η : _ → ℂ) (t : _ → ℂ) (t' : _ → ℂ),
      (∃ p ∈ mem_of_iterate_smul_relation M W, HomogeneousEliminationData (exists_generators_with_coordinate_ratios (co M) Θ p) fun i => c (π₁ i.1) * c' (π₂ i.1) * η i.2) ∧
      joint_value_condition B₂.D.X Θ (fun y => θ fun i => y (e (.inl i))) (η, t) ∧ joint_value_condition B₂.D.X Θ (fun y => θ' fun i => y (e (.inr i))) (η, t') ∧
      (∀ i, v.1 i = (∏ k, c k ^ 𝒟.α i.1 k) * t i.2) ∧ ∀ i, v.2 i = (∏ k, c' k ^ h_arg_11444.α i.1 k) * t' i.2 := by
  have mm : ∀ (z : B.P r) (z' : B'.P r), LieFactorIsomorphism B B' e₂ 𝔥 G z z' → (z.1 ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r ∧ z'.1 ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) ∧ bound_succ_of_transfer e z.2 z'.2 ∈ B₂.D.X :=
    fun z z' t => ⟨(is_admissible_matrix.LT.ComplexMatrices.block_sum_mem_iff _ _).1 t.1.1, ((B₂.prod_map_permuted_ratio.2.1 _ _).1 ((exists_ring_maps_with_nilpotent_images _ _).2 t).2.1).2⟩
  have cusp_norm_bounds : ∀ {κ : Type} (c : κ → ℂ), HomogeneousEliminationData c c := fun c => ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨z, z', t, q, q'⟩
    obtain ⟨⟨m, m'⟩, m₂⟩ := mm z z' t
    obtain ⟨s, s0, q⟩ := exists_projective_factor (homogeneous_elimination_monomials 𝒟 (cusp_norm_bounds _)) q
    obtain ⟨s', h_loc_22890, q'⟩ := exists_projective_factor (homogeneous_elimination_monomials h_arg_11444 (cusp_norm_bounds _)) q'
    refine ⟨co M z.1, co M z'.1, Θ (bound_succ_of_transfer e z.2 z'.2), s • θ z.2, s' • θ' z'.2, ⟨(polynomial_sum_bound z.1 z'.1, thi_100 e z.2 z'.2), ⟨1, one_mem _, 1, one_mem _, _,
      (w _).2 ((exists_ring_maps_with_nilpotent_images _ _).2 t), Prod.ext (is_admissible_matrix.one_matrix_action _).symm (local_approximation_bound.one_matrix_action _).symm⟩, 1, one_ne_zero, funext fun i => ?_⟩,
      ⟨_, m₂, 1, s, one_ne_zero, s0, ?_⟩, ⟨_, m₂, 1, s', one_ne_zero, h_loc_22890, ?_⟩, q, q'⟩
    · rw [one_smul, ← hπ _ m _ m']; rfl
    all_goals simp only [one_smul, transfer_inl, transfer_inr]
  rintro ⟨c, c', η, t, t', ⟨_, ⟨β, k, δ, l, ⟨T, u⟩, o, rfl⟩, pa⟩, ⟨u₁, n₁, s₁, r₁, i₁, j₁, q₁⟩, ⟨finite_index_system_data, n₂, s₂, r₂, i₂, j₂, q₂⟩, q, q'⟩
  replace o := (w _).1 o
  obtain ⟨T, T', rfl⟩ := h_mem_1809 T o.1
  obtain ⟨u, u', rfl⟩ := exists_split_fin_vector e u
  have tendsto_padic_of_pow_dvd_sub := (exists_ring_maps_with_nilpotent_images (T, u) (T', u')).1 o
  obtain ⟨⟨m, m'⟩, m₂⟩ := mm _ _ tendsto_padic_of_pow_dvd_sub
  replace pa := div_eq_of_homogeneous_elimination_1 (homogeneous_elimination_sum (((h_loc_9047.mem β).1 k).2 _ o.1.1)
    ((b₂.sep _ m₂ _ (local_approximation_bound.aeval_mem_valuation_subring_2 (((x.lv _ M).1 δ).1 l).1 m₂)).2 ⟨δ, l, rfl⟩)) pa
  have n1 := is_admissible_matrix.C.coeff_ne_zero_of_det_transform h_loc_9047 o.1.1
  have power_growth_estimate_of_le_pow := b₂.model.ne _ m₂
  obtain ⟨i, hi⟩ := Function.ne_iff.1 n1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 power_growth_estimate_of_le_pow
  have p1 := exi_101 (a' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(k, j), rfl, rfl⟩) hj pa n1
  have p2 := exi_101 (π₁ := Prod.snd) (π₂ := Prod.fst) (a' := η) (b' := fun k => c (π₁ k) * c' (π₂ k)) (fun k => ⟨(i, k), rfl, rfl⟩) hi
    (pa.imp fun s h => ⟨h.1, funext fun k => (mul_comm _ _).trans ((congrFun h.2 k).trans (congrArg (s * ·) (mul_comm _ _)))⟩) power_growth_estimate_of_le_pow
  rw [show co M (polynomial_sum_bound T T') = _ from funext (hπ _ m _ m')] at p1
  obtain ⟨i, hi⟩ := (combine_algebra_blocks.off _ m).2 none
  obtain ⟨i', hi'⟩ := (combine_algebra_blocks.off _ m').2 none
  have projection_eq_of_bracket_eq_zero := exi_101 (fun k => exists_injective_matrix_extension k (none, i') (.inr rfl)) hi' p1 (is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks m)
  have transpose_mul_form_eq_form_mul := exi_101 (b' := c) (a' := c') (fun k => (exists_injective_matrix_extension (none, i) k (.inl rfl)).imp fun _ => And.symm) hi (by simpa only [mul_comm] using p1)
    (is_admissible_matrix.C.coeff_ne_zero_of_det_transform combine_algebra_blocks m')
  have eventually_residue_span_bound : ∀ v ∈ B₂.D.X, ∀ s : ℂ, s ≠ 0 → η = s • Θ v → HomogeneousEliminationData (θ u) (θ fun i => v (e (.inl i))) ∧
      HomogeneousEliminationData (θ' u') (θ' fun i => v (e (.inr i))) := fun v n s s0 h => by
    obtain ⟨γ, d, rfl⟩ := (b₂.sep _ m₂ _ n).1 (div_eq_of_homogeneous_elimination_1 p2 (polarization_symm ⟨s, s0, h⟩))
    obtain ⟨ε, d1, ε', d2, rfl⟩ := (mem_block_group_iff valuation_bound_polynomial_eval x.lv ad_cube_apply_eq_ad_apply _).1 d
    have := (mem_product_domain_iff valuation_bound_polynomial_eval _ _).1 m₂
    exact ⟨(b.sep _ this.1 _ (weighted_monomial_mem valuation_bound_polynomial_eval n).1).2 ⟨ε, d1, by rw [arithmetic_action_block_sum, transfer_inl]⟩, (b'.sep _ this.2 _ (weighted_monomial_mem valuation_bound_polynomial_eval n).2).2 ⟨ε', d2, by rw [arithmetic_action_block_sum, transfer_inr]⟩⟩
  exact ⟨_, _, tendsto_padic_of_pow_dvd_sub, (funext q).symm.subst (homogeneous_elimination_sum (homogeneous_elimination_monomials 𝒟 projection_eq_of_bracket_eq_zero) (div_eq_of_homogeneous_elimination_1 (eventually_residue_span_bound _ n₁ _ i₁ (congrArg Prod.fst q₁)).1 ⟨_, j₁, congrArg Prod.snd q₁⟩)),
    (funext q').symm.subst (homogeneous_elimination_sum (homogeneous_elimination_monomials h_arg_11444 transpose_mul_form_eq_form_mul) (div_eq_of_homogeneous_elimination_1 (eventually_residue_span_bound _ n₂ _ i₂ (congrArg Prod.fst q₂)).2 ⟨_, j₂, congrArg Prod.snd q₂⟩))⟩

set_option maxHeartbeats 400000 in
theorem positive_coordinate_scaling (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) (l1 : analytic_regularity_hypothesis_3) (go : is_admissible_matrix.arithmetic_level_condition 8) (mu : differentiable_function_integral_estimate.symmetric_family_size_and_degree_bounds) (cont_diff_at_smul_fderiv_apply : PolynomialMethods.PolynomialGrowth.finite_matrix_condition_2)
    (fa : ∀ S, is_admissible_theta_system S → ∀ g M, differentiable_function_integral_estimate.Ari_100 8 g M → ∀ i : FiniteRelationWitnesses g M, Nonempty (IsQuasiperiodicLift S i)) : matrix_ring_condition_3 := by
  rintro F S base_bound_of_witness ⟨pd, ht⟩ g M lv ⟨r, 𝔲, 𝒟, B⟩ f R ⟨exists_common_period_mod_ideal, uniform_bound_self_adjoint_integral_matrix⟩ h_arg_533 h_arg_11444 B' E₂ e₂ 𝔥 G ⟨ft', sa'⟩ p₂ s₂ h_arg_7131 ⟨N, padic_value_prime_zpow, exi_145⟩ h_mem_1809
  dsimp only at *
  have transfer_invariant_valuation_predicate := base_bound_of_witness.transfer_invariant_valuation_predicate.toGradedFractionGenerators
  obtain ⟨definable_vector_combination, directional_data_of_sequence, rR, conjugate_orbit_condition⟩ := differentiable_function_integral_estimate.rep_top_eq_smul.exi_138 lv exists_common_period_mod_ideal.1
  replace definable_vector_combination : ContainsSpecialLinear_1 R := definable_vector_combination
  have ad_cube_apply_eq_ad_apply : 3 ∣ M := (Nat.dvd_factorial three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 9 (g + 65536)))).trans lv.2
  obtain ne | ⟨z₀, h_loc_9621, t₀⟩ := (em (∃ z z' : _ × _, LieFactorIsomorphism (r := r) B B' e₂ 𝔥 G z z')).symm
  · exact fun _ _ _ _ _ ⟨z, z', t, _⟩ => absurd ⟨z, z', t⟩ ne
  have has_prescribed_valuation_weights_1 : R + R ≤ F R := (PolynomialMethods.K.bound_of_contains_special_linear definable_vector_combination _).trans ((ArithmeticAlgebra.stage_bound_mono_1 (by omega) R).trans (transfer_invariant_valuation_predicate.le R))
  have a2 := lt_growth_function transfer_invariant_valuation_predicate (F R)
  have a7 : F (F R) ≤ F^[5] (F (F R)) := iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (Nat.zero_le 5) _
  have h_loc_24564 := exists_common_period_mod_ideal.1.2
  obtain ⟨D₂, e, valuation_bound_polynomial_eval, sd⟩ := pd B.D B'.D R uniform_bound_self_adjoint_integral_matrix.1 sa'.1
  obtain ⟨B₂, rfl, exists_subst_hom_preserving_constant⟩ := base_bound_of_witness.embedding_comparison_of_general_type (g + g) D₂ (F R) (by omega) sd
  obtain ⟨U, matrix_relation_complexity_bound, exists_ring_maps_with_nilpotent_images⟩ := height_comparison_of_valuation_approximations (r := r) a x cont_diff_at_smul_fderiv_apply transfer_invariant_valuation_predicate base_bound_of_witness.red valuation_bound_polynomial_eval p₂ (valuative_approximation_mono uniform_bound_self_adjoint_integral_matrix (by omega)) (valuative_approximation_mono sa' (by omega)) exists_subst_hom_preserving_constant (height_growth_bounds_mono_1 s₂ (by omega)) G
  replace matrix_relation_complexity_bound := matrix_relation_complexity_bound N (by omega) _ (L.lie_compatible_of_small_range t₀.2) exi_145
  replace exists_ring_maps_with_nilpotent_images := exists_ring_maps_with_nilpotent_images 𝔥
  have fin : A 1 (F (F^[5] (F (F R)))) ≤ PolynomialMethods.mem_succ_of_bounded_iteration F R := ((ArithmeticAlgebra.stage_bound_mono_1 (by omega) _).trans (transfer_invariant_valuation_predicate.le _)).trans
    ((map_le_succ_iterate transfer_invariant_valuation_predicate (map_le_succ_iterate transfer_invariant_valuation_predicate (m := 7) le_rfl)).trans (iterate_le_iterate_of_le_1 transfer_invariant_valuation_predicate (by omega) R))
  generalize F^[5] _ = Y at a7 matrix_relation_complexity_bound fin
  have coordinate_local_weight := lt_growth_function transfer_invariant_valuation_predicate Y
  have y : ContainsSpecialLinear_1 Y := le_trans definable_vector_combination (by omega)
  obtain ⟨c, 𝒮, hg⟩ := (go g).up M lv
  obtain ⟨c₂, h_arg_878, hg₂⟩ := (go (g + g)).exists_auxiliary_constant M lv
  have combine_algebra_blocks := a.b.adm_100 g r M c 𝒮 hg
  have h_loc_9047 := a.b.adm_100 _ (r + r) M c₂ h_arg_878 hg₂
  obtain ⟨π₁, π₂, hπ, exists_injective_matrix_extension⟩ := (a.b.hB1 g r).2 g r M
  obtain ⟨h_arg_43, d1, d2⟩ := mu _ M c₂ h_arg_878 hg₂ (r + r) ⊥ (F R) sd.1 (by omega) (by omega) (by omega)
    (fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero) bot_le
  have finite_prime_condition_of_max_valuation_diff := (special_linear_of_iterate transfer_invariant_valuation_predicate (m := 1) (R := R) (k := 4) sd.1 le_rfl).trans a7
  obtain ⟨f₂⟩ := fa S base_bound_of_witness.pairing_bound_of_geometric_decay _ M lv.exists_auxiliary_constant ⟨r + r, ⊥, h_arg_43, B₂⟩
  have H := ht _ M lv.exists_auxiliary_constant _ f₂ Y ⟨⟨⟨exists_common_period_mod_ideal.1.1.trans (by omega), show g + g + (r + r) ≤ Y by omega⟩, d1.trans finite_prime_condition_of_max_valuation_diff, fun i => (d2 i).trans finite_prime_condition_of_max_valuation_diff, bot_le⟩,
    valuative_approximation_mono exists_subst_hom_preserving_constant a7⟩ (𝔥, U) _ ((exists_ring_maps_with_nilpotent_images _ _).2 t₀) ⟨is_admissible_matrix.homogeneous_bound_prod_pow h_arg_7131 (by omega), matrix_relation_complexity_bound⟩
  have w := (((l1 _ (r + r) B₂).2 (𝔥, U) _).1 ((exists_ring_maps_with_nilpotent_images _ _).2 t₀)).2
  have exists_uniform_length_of_degree_growth : PolynomialMethods.Ari_100 M Y := ⟨lv.1, ad_cube_apply_eq_ad_apply, by omega⟩
  have h_loc_14320 := height_growth_bounds_mono_1 uniform_bound_self_adjoint_integral_matrix.1 (show R ≤ Y by omega)
  have h_loc_15413 := height_growth_bounds_mono_1 sa'.1 (show R ≤ Y by omega)
  have affine_product_remainder_le := height_growth_bounds_mono_1 exists_subst_hom_preserving_constant.1 a7
  obtain ⟨α, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection⟩ := proj_comp_smul_add (fun i => e (.inl i)) y (fun u h => (weighted_monomial_mem valuation_bound_polynomial_eval h).1) fun u v => by
    obtain ⟨_, _, rfl⟩ := exists_split_fin_vector e u
    obtain ⟨_, _, rfl⟩ := exists_split_fin_vector e v
    rw [ad_pair_apply valuation_bound_polynomial_eval, transfer_inl, transfer_inl, transfer_inl]
  obtain ⟨α', k1', ad_inclusion_eq, h_arg_11510⟩ := proj_comp_smul_add (fun i => e (.inr i)) y (fun u h => (weighted_monomial_mem valuation_bound_polynomial_eval h).2) fun u v => by
    obtain ⟨_, _, rfl⟩ := exists_split_fin_vector e u
    obtain ⟨_, _, rfl⟩ := exists_split_fin_vector e v
    rw [ad_pair_apply valuation_bound_polynomial_eval, transfer_inr, transfer_inr, transfer_inr]
  have extend_with_witnesses := base_bound_of_witness.nm.transfer_invariant_valuation_predicate _ _ α 0 M M Y affine_product_remainder_le h_loc_14320 exists_uniform_length_of_degree_growth exists_uniform_length_of_degree_growth shifted_commutator_sandwich_eq_zero (fun _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent (le_trans (by decide) y)) mul_106
  have G2 := base_bound_of_witness.nm.transfer_invariant_valuation_predicate _ _ α' 0 M M Y affine_product_remainder_le h_loc_15413 exists_uniform_length_of_degree_growth exists_uniform_length_of_degree_growth k1' (fun _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent (le_trans (by decide) y)) ad_inclusion_eq
  simp only [ad_mul_vec_eq_inclusion_mul_ad_mul_projection, h_arg_11510] at extend_with_witnesses G2
  have u1 := (ArithmeticAlgebra.stage_bound_mono_1 (m := 1) (by omega) Y).trans (transfer_invariant_valuation_predicate.le Y)
  have := bounded_automorphy_of_coordinate_pullback (le_trans y coordinate_local_weight.le) π₁ π₂ (fun i k => 𝒟.α i k) (fun i k => h_arg_11444.α i k) ⟨(admissible_of_bounded_matrix_tests y (by omega) (by omega) exists_uniform_length_of_degree_growth.2.2).trans u1,
    (admissible_of_bounded_matrix_tests y (by omega) (by omega) exists_uniform_length_of_degree_growth.2.2).trans u1, exists_common_period_mod_ideal.2.1.trans (by omega), ft'.2.1.trans (by omega), (base_bound_of_witness.nm.nm _ M Y h_loc_14320 exists_uniform_length_of_degree_growth).r,
    (base_bound_of_witness.nm.nm _ M Y h_loc_15413 exists_uniform_length_of_degree_growth).r, (base_bound_of_witness.nm.nm _ M Y affine_product_remainder_le exists_uniform_length_of_degree_growth).r⟩ (fun i k => (Finsupp.le_degree k _).trans ((exists_common_period_mod_ideal.2.2.1 i).trans (by omega)))
    (fun i k => (Finsupp.le_degree k _).trans ((ft'.2.2.1 i).trans (by omega))) H extend_with_witnesses G2
  exact bounded_automorphy_mono_congr this fin (relations_vanish_iff_actions_eq x valuation_bound_polynomial_eval ad_cube_apply_eq_ad_apply 𝒟 h_arg_11444 combine_algebra_blocks h_loc_9047 hπ exists_injective_matrix_extension ((S.C _).base M lv.1 ad_cube_apply_eq_ad_apply).1 ((S.C _).base M lv.1 ad_cube_apply_eq_ad_apply).1
    ((S.C _).base M lv.1 ad_cube_apply_eq_ad_apply).1 exists_ring_maps_with_nilpotent_images w h_mem_1809)

end ArithmeticMatrix.T
