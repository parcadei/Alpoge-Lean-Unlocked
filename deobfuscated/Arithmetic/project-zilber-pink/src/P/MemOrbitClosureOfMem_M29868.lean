import P.FirstFactorRelationOfProduct_M84396
import P.TrdegOfIndependentCoordinatePolynomial_M99357
import P.AevalPreservesCongruence_M95820

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.coordinate_algebra_analytic_independence
open finite_scale_index PeriodDomainRepresentation Matrix
open SiegelGeometry (HomogeneousEliminationData WittCoordinateLift)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {B : PeriodDomainRepresentation g} {V W : Set (B.P r)} {l l' : B.L r} {p q : B.P r}

theorem paired_matrix_action_mul (a : EmbeddingWeightHypotheses) {γ γ' : SiegelGeometry.GermExpressionBound (g + r)} (h : is_admissible_matrix.laurent_series_compatible γ) (h' : is_admissible_matrix.laurent_series_compatible γ') (δ δ' : matrix_transformation_group B.D.n) (hp : p ∈ B.X r) :
    aeval_preserves_congruence γ' δ' (aeval_preserves_congruence γ δ p) = aeval_preserves_congruence (γ' * γ) (δ' * δ) p := Prod.ext (is_admissible_matrix.matrix_mul_action_eq_comp_apply a.G a.l h h' hp.1).symm (local_approximation_bound.matrix_mul_action_eq_comp_apply _ _ _).symm
theorem mem_orbit_closure_of_mem (h : p ∈ W) : p ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M W :=
  ⟨1, one_mem _, 1, one_mem _, p, h, Prod.ext (is_admissible_matrix.one_matrix_action _).symm (local_approximation_bound.one_matrix_action _).symm⟩
theorem relation_closure_subset (a : EmbeddingWeightHypotheses) (h : W ⊆ B.X r) (s : V ⊆ PeriodDomainRepresentation.mem_of_iterate_smul_relation M W) : PeriodDomainRepresentation.mem_of_iterate_smul_relation M V ⊆ PeriodDomainRepresentation.mem_of_iterate_smul_relation M W := by
  rintro _ ⟨γ, u, δ, v, z, c, rfl⟩
  obtain ⟨γ', u', δ', v', z, d, rfl⟩ := s c
  exact ⟨γ * γ', mul_mem u u', δ * δ', mul_mem v v', z, d, paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l u') (is_admissible_matrix.germ_computable_of_mem a.l u) _ _ (h d)⟩
theorem period_domain_image_eq (a : EmbeddingWeightHypotheses) (h : W ⊆ B.X r) {γ δ} (u : γ ∈ is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (v : δ ∈ B.D.norm_kronecker_eq_mul M) :
    PeriodDomainRepresentation.mem_of_iterate_smul_relation M (aeval_preserves_congruence γ δ '' W) = PeriodDomainRepresentation.mem_of_iterate_smul_relation M W := by
  refine (relation_closure_subset a h ?_).antisymm ?_
  · rintro _ ⟨z, c, rfl⟩
    exact ⟨γ, u, δ, v, z, c, rfl⟩
  · rintro _ ⟨γ', u', δ', v', z, c, rfl⟩
    have w := mul_mem u' (inv_mem u)
    refine ⟨_, w, _, mul_mem v' (inv_mem v), _, ⟨z, c, rfl⟩,
      .symm ((paired_matrix_action_mul a (is_admissible_matrix.germ_computable_of_mem a.l u) (is_admissible_matrix.germ_computable_of_mem a.l w) _ _ (h c)).trans ?_)⟩
    rw [inv_mul_cancel_right, inv_mul_cancel_right]; rfl
theorem auxiliary_set_mono (h : l ≤ l') (p : B.P r) : analytic_sequence_of_auxiliary_hypotheses l p ⊆ analytic_sequence_of_auxiliary_hypotheses l' p := fun _ u => ⟨is_admissible_matrix.auxiliary_set_mono h.1 _ u.1, u.2.1, local_approximation_bound.derivation_residue_set_mono_1 h.2 u.2.2⟩
theorem bounded_double_coordinates (a : EmbeddingWeightHypotheses) (t : hypersurface_action_compatibility) (l1 : analytic_regularity_hypothesis_3) (ad_cube_apply_eq_ad_apply : 3 ∣ M) (h : SmallRangeSequence l q) (u : p ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l q)) :
    ∃ l', (SmallRangeSequence l' p ∧ analytic_sequence_of_auxiliary_hypotheses l' p ⊆ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l q)) ∧ ∀ 𝔲, is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l.1 → is_admissible_matrix.bounded_doubled_coordinates g 𝔲 ≤ l'.1 := by
  obtain ⟨γ, g1, δ, g2, z, hz, rfl⟩ := u
  obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ (is_admissible_matrix.germ_computable_of_mem a.l g1) δ (fib_100.generated_le_of_subset ad_cube_apply_eq_ad_apply g2)
  obtain ⟨l', exists_alg_equiv_of_fixed_values, -, -, matrix_submodule_bound_combined⟩ := t2 l
  obtain ⟨n, k⟩ := ((l1 g r B).2 l q).1 h
  obtain ⟨n', e, -⟩ := (((l1 g r B).2 l q).2 n).2.2.1 z hz
  obtain ⟨-, integral_base_of_positive_level, valuation_of_lie_reduction_1, -⟩ := matrix_submodule_bound_combined z n'
  refine ⟨l', ⟨integral_base_of_positive_level ((k z).1 hz), valuation_of_lie_reduction_1.ge.trans ?_⟩, (is_admissible_matrix.transfer_lie_bounds a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l g1) exists_alg_equiv_of_fixed_values).2.1⟩
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨γ, g1, δ, g2, w, e.le hw, rfl⟩

theorem algebraic_polynomial_of_lie_height (a : EmbeddingWeightHypotheses) (x : LieHeightHypotheses) : even_theta_relations_of_bounds := by
  intro exists_alg_equiv_of_fixed_values t pow_100 l1 _ _ fx _ _ al variable_degree_and_coeff_le cm S mk g
  refine is_admissible_matrix.ThresholdIndexedPath.mono (is_admissible_matrix.ThresholdIndexedPath.eve_100 (a.b.analytic_number_field_condition g) (is_admissible_matrix.ThresholdIndexedPath.eve_100 (al g) (mk g))) ?_
  rintro M M0 ⟨⟨c, 𝒯, hg⟩, al, mk⟩ r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B
  obtain ⟨bounded_aeval_int, az⟩ := (S.C B.D).base M M0 ad_cube_apply_eq_ad_apply
  replace al := al r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ bounded_aeval_int
  obtain ⟨ζ₁, map_zeta_ratio_inv_action, mk⟩ := mk r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B
  obtain ⟨h_loc_4676, z0, pair_eq_code_of_equality⟩ := exists_primitive_residue_multiple (is_admissible_matrix.mem_algebraic_numbers_iff_1.1 (is_admissible_matrix.exp_inv_twice_square_mem_algebraic_numbers M0)) az
  obtain ⟨ζ, z, f⟩ := exists_primitive_residue_multiple z0 map_zeta_ratio_inv_action
  have b := a.b.adm_100 g r M c 𝒯 hg
  obtain ⟨L1, L2⟩ := l1 g r B
  replace L1 := L1 𝔲 𝒟.symm
  have no : ∀ {l : B.L r} {p}, SmallRangeSequence l p → lie_subspace_compatible l p := fun h => ((L2 _ _).1 h).1
  have h_loc_23815 : ∀ {l : B.L r} {p}, SmallRangeSequence l p → analytic_sequence_of_auxiliary_hypotheses l p ⊆ B.X r := fun h => ((L2 _ _).2 (no h)).2.1
  have h_loc_13500 : ∀ {l : B.L r} {p}, SmallRangeSequence l p → PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses l p) ⊆ B.X r := fun h _ u =>
    let ⟨_, k, _⟩ := bounded_double_coordinates a t l1 ad_cube_apply_eq_ad_apply h u
    h_loc_23815 k.1 ((L2 _ _).2 (no k.1)).1
  refine ⟨ζ, z, ?_, ?_, fun p hp => ⟨⟨⟨_, p, (L1 p hp).1, le_sup_right, rfl⟩, mem_orbit_closure_of_mem ((L2 _ _).2 (no (L1 p hp).1)).1⟩, ?_⟩,
    fun σ s p hp => ?_, fun N => ?_⟩
  · obtain ⟨𝔭, hp, h⟩ := (a.l.module_condition_1 g r).2.1
    obtain ⟨τ, hτ⟩ := (a.G.f.coefficient_norm_1 g).2.2.2
    have m : (_, B.D.y₀) ∈ B.X r := ⟨((a.l.continuous_group_condition g r).2.1 τ hτ 0 0 isSymm_zero).1, mem_connectedComponentIn B.D.mem⟩
    have A : ∀ p ∈ B.X r, SmallRangeSequence (𝔭, ⊤) p := fun p u => ⟨(h p.1 u.1).1, image_mem_iff_of_transform u, fun _ _ _ _ => trivial, L.mem_derivation_residue_set_top⟩
    exact ⟨_, _, A _ m, fun Y u => (hp Y).2 ((L1 _ m).2.1.1.2.1 Y u),
      Set.Subset.antisymm (fun p u => mem_orbit_closure_of_mem ((((L2 _ _).1 (A _ m)).2 p).2 (A p u))) (h_loc_13500 (A _ m))⟩
  · rintro _ ⟨l, q, h, u, rfl⟩
    obtain ⟨N, hN⟩ := exists_common_degree 𝒟
    have cc : ∀ k, ContinuousOn (fun T => is_admissible_matrix.co M T k) (is_admissible_matrix.theta_coordinate_value_pow_four_transform g r) := fun k T v =>
      (((a.b.hB1 g r).1 T v).2.2.1 _).continuousAt.continuousWithinAt
    refine ⟨(al l q (no h) u).1, theta_ratio_density_criterion a.G.f.level_subgroup_1 (fun i => ContinuousOn.mul (continuousOn_finset_prod _ fun k _ =>
      ((cc k).comp continuousOn_fst fun p v => (h_loc_13500 h v).1).pow _)
      (((x.analytic_derivative_condition_holds_2 B.D).2.1 _ (bounded_aeval_int.integral_of_derivation_valuation_bounds i.2).1).1.comp continuousOn_snd fun p v => (h_loc_13500 h v).2))
      (fun p v => product_vector_ne_zero (𝒟.eval_ne_zero_iff_eventually (h_loc_13500 h v).1) (bounded_aeval_int.model.ne _ (h_loc_13500 h v).2)) fun p v => ?_⟩
    obtain ⟨l', k, -⟩ := bounded_double_coordinates a t l1 ad_cube_apply_eq_ad_apply h v
    refine closure_mono (fun w m => ?_) (variable_degree_and_coeff_le g r B M c 𝒯 hg l' p k.1)
    refine ⟨k.2 m.1, fun i j => ?_⟩
    obtain ⟨o, ho⟩ := (b.off w.1 m.1.1.1).2 none
    exact (product_coordinate_div (x := 𝒟.θ w.1) (x' := (S.C B.D).θ M w.2) j i).symm ▸
      mul_mem (coordinate_ratio_mem_1 hN (Function.ne_iff.2 ⟨_, ho⟩) m.2.1 _ _) (cm _ _ M _ M0 ad_cube_apply_eq_ad_apply m.2.2 _ _)
  · rintro _ ⟨⟨l, q, h, u, rfl⟩, m⟩
    obtain ⟨l', k, k'⟩ := bounded_double_coordinates a t l1 ad_cube_apply_eq_ad_apply h m
    exact relation_closure_subset a (h_loc_23815 h) ((auxiliary_set_mono (l := witt_lie_lift 𝔲 p) ⟨sup_le (k.1.1.transform_subobject_le_lie a.l) (k' 𝔲 u), sInf_le k.1.2.2⟩ p).trans k.2)
  · obtain ⟨s1, s2⟩ := pair_eq_code_of_equality σ (f σ s).1
    obtain ⟨T, u, m, c1⟩ := a.b.analytic_polynomial_condition_13 g r M M0 hg.exists_independent_descent σ s1 p.1 hp.1
    obtain ⟨e1, e2⟩ := (S.C B.D).ex M σ M0 ad_cube_apply_eq_ad_apply s2
    obtain ⟨q, v, m', c2⟩ := e1 p.2 hp.2
    have c0 := filtered_expansion_of_coordinate_ratios 𝒟 (p := p) (p' := (T, q)) c1 (e2 _ _ _ m' c2)
    obtain ⟨w, n⟩ := (mk σ (f σ s).2 p hp).2 _ c0
    have shifted_commutator_sandwich_eq_zero := (L1 p hp).2.2.2
    have mul_106 := (L1 _ c0.2.1).2.2.2
    rw [(a.b.admissible_submodule_condition_2 g r σ _ _ u 𝔲 m 𝒟.symm).1, (a.G.conj g σ _ _ _ m.pure).1, (exists_alg_equiv_of_fixed_values S B.E σ _ _ w n).1, ← shifted_commutator_sandwich_eq_zero] at mul_106
    exact ⟨_, c0, Nat.add_right_cancel ((al _ _ (no (L1 _ c0.2.1).1) le_sup_right).2.trans ((Nat.add_right_cancel mul_106).trans
      (al _ p (no (L1 p hp).1) le_sup_right).2.symm))⟩
  · obtain ⟨c', F, c0, arithmetic_parameter_bound_3, pow_100⟩ := pow_100 g r B
    choose 𝒩 h_arg_534 h_arg_9084 using fun p : matrix_transformation_group B.E.n × B.D.CompactDomainData => (fx g r B).2 p.1 p.2 c' N c0
    obtain ⟨s, hs⟩ := b.fin
    have group_action_of_lie_data := ((x.idx B.D).1 M M0).2
    refine ((s.finite_toSet.prod ((Set.finite_range fun k : _ ⧸ (B.D.norm_kronecker_eq_mul M).subgroupOf (B.D.norm_kronecker_eq_mul 1) => k.out.1).prod
      (arithmetic_parameter_bound_3.biUnion fun p _ => h_arg_534 p))).image fun k => PeriodDomainRepresentation.mem_of_iterate_smul_relation M (aeval_preserves_congruence k.1⁻¹ k.2.1⁻¹ '' {z | SmallRangeSequence k.2.2 z})).subset ?_
    rintro _ ⟨-, l, q, h, sz, rfl⟩
    obtain ⟨γ, g1, δ, g2, k, shifted_commutator_sandwich_eq_zero, mul_106⟩ := pow_100 q (h_loc_23815 h ((L2 _ _).2 (no h)).1)
    obtain ⟨η, -, -, -, t2⟩ := (t g r B).1 γ g1 δ g2
    obtain ⟨l', -, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := t2 l
    obtain ⟨-, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, -⟩ := integral_base_of_positive_level q (no h)
    obtain ⟨γ', lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration⟩ := (hs γ g1).2
    have determinant_bounds_of_local_subgroups := QuotientGroup.eq.1 (QuotientGroup.out_eq' (s := (B.D.norm_kronecker_eq_mul M).subgroupOf (B.D.norm_kronecker_eq_mul 1))
      (QuotientGroup.mk ⟨δ, fib_100.generated_le_of_subset (one_dvd 3) g2⟩))
    refine ⟨(γ', _, l'), ⟨lift_compatibility_of_intertwining, ⟨QuotientGroup.mk ⟨δ, fib_100.generated_le_of_subset (one_dvd 3) g2⟩, rfl⟩, Set.mem_biUnion shifted_commutator_sandwich_eq_zero ((h_arg_9084 k l' _ mul_106 (matrix_submodule_bound_combined N sz)).1 (valuation_of_lie_reduction_1 h))⟩,
      .trans (congrArg _ ?_) (period_domain_image_eq a (h_loc_23815 h) polynomial_bound_of_joint_filtration determinant_bounds_of_local_subgroups)⟩
    rw [show {z | SmallRangeSequence l' z} = aeval_preserves_congruence γ δ '' analytic_sequence_of_auxiliary_hypotheses l q from polynomial_criterion_of_valuation_reduction ▸ Set.ext fun z => (((L2 _ _).1 (valuation_of_lie_reduction_1 h)).2 z).symm, Set.image_image]
    exact Set.image_congr fun z u => paired_matrix_action_mul a g1 (is_admissible_matrix.admissible_inv a.l level_subgroup_of_matrix_and_polynomial) _ _ (h_loc_23815 h u)
end ArithmeticMatrix.coordinate_algebra_analytic_independence
