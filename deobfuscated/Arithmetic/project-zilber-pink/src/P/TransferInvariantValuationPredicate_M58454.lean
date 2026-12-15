import P.GeneralTypeFiniteSupCondition_M36181
import P.GeneratedLeOfSubset_M15673
import P.SemilinearDegreeTransfer_M63646
import P.HomogeneousTripleComparison_M17705
import P.NormKroneckerEqMul_M18682
import P.ContDiffAndPolynomialOfLinearGenerator_M90223
import P.ExistsMonicDivisionDegreeBound_M25418

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.H.MatrixPolynomialMethods
open Matrix finite_scale_index PolynomialMethods.K PolynomialMethods.K.P
open PolynomialMethods (ContainsSpecialLinear_1 A GradedFractionGenerators mem_succ_of_bounded_iteration bounded_automorphy_condition HeightGrowthBounds ExplicitInequalities_1 joint_value_condition period_point_functional WeightedAutomorphyFactor)
open SiegelGeometry (HomogeneousEliminationData number_field_evaluation_estimate)
open SiegelGeometry.F (exists_valuation_comparison_family dim)

theorem tendsto_of_flat_valuation_transfer {P κ ι : Type} [Fintype κ] [Countable ι] {X W : Set P} {θ : P → κ → ℂ} {𝒯} (p2 : SiegelGeometry.F.BinaryPolynomial_1) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : SiegelGeometry.F.prime_level_subgroup_1)
    (m : SiegelGeometry.F.ProjectiveImageCriterion X θ 𝒯) (w : SiegelGeometry.F.matrix_domain_condition X (exists_valuation_comparison_family θ) W) (C : ι → Set P) {d : ℕ}
    (h : ∀ p ∈ W, ∃ i, p ∈ C i ∧ SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) (C i) ∧ dim X (exists_valuation_comparison_family θ) (C i) ≤ d) : ∃ i, W ⊆ C i ∧ dim X (exists_valuation_comparison_family θ) (C i) ≤ d := by
  choose! s hs using fun i (c : SiegelGeometry.F.Closed_1 X (exists_valuation_comparison_family θ) (C i)) => ((ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ X θ).1 _ c).1
  obtain ⟨p, a, b⟩ := (p2 _ _ X θ 𝒯 m).1 W (⋃ i, (Subfield.closure (s i : Set ℂ) : Set ℂ)) w (Set.countable_iUnion fun i =>
    Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 ((Subfield.cardinalMk_closure_le_max _).trans (max_le Cardinal.mk_le_aleph0 le_rfl))))
  obtain ⟨i, c, d, e⟩ := h p a
  obtain ⟨T, t, o⟩ := hs i d
  refine ⟨i, fun z y => o.ge ⟨(b y).1, fun f u => (b y).2 f ?_ ((o.le c).2 f u)⟩, e⟩
  obtain ⟨k, Q, h1, h2, h3⟩ := t u
  exact ⟨k, Q, h1, fun m => Set.mem_iUnion.2 ⟨i, h2 m⟩, h3⟩
theorem transfer_invariant_valuation_predicate {F S} (N : ExplicitInequalities_1 F S) {D E : IsHypersurfacePresentation} {M R : ℕ} (d : HeightGrowthBounds D R) (d' : HeightGrowthBounds E R) (l : PolynomialMethods.Ari_100 M R) (c : Fin D.n → Fin E.n)
    (h : ∀ x y : complex_coordinate_condition E.n ℚ, (fun a => (ad E.L ℚ x *ᵥ y) (c a)) = ad D.L ℚ (fun a => x (c a)) *ᵥ fun a => y (c a))
    (m : ∀ z ∈ E.X, (fun a => z (c a)) ∈ D.X) : bounded_automorphy_condition (F R) (joint_value_condition E.X ((S.C E).θ 3) fun z => (S.C D).θ M fun a => z (c a)) := by
  obtain ⟨α, e⟩ : ∃ α : Matrix (Fin D.n) (Fin E.n) ℚ, ∀ a k, α a k = if c a = k then 1 else 0 := ⟨of _, fun _ _ => rfl⟩
  have k : ∀ z, α *ᵥ z = fun a => z (c a) := fun z => funext fun a => by simp [e, mulVec, dotProduct]
  have k' : ∀ z, exists_positive_trace_ratio α *ᵥ z + 0 = fun a => z (c a) := fun z => funext fun a => by
    simp [e, exists_positive_trace_ratio, mulVec, dotProduct, apply_ite (Rat.cast : ℚ → ℝ)]
  have p : 1 ≤ R := le_trans (by decide) d.1
  have := N.transfer_invariant_valuation_predicate E D α 0 3 M R d' d ⟨three_pos, dvd_rfl, le_trans (by decide) d.1⟩ l (fun a k => by
      rw [e]; split_ifs
      exacts [PolynomialMethods.AckermannBounds_1.exists_int_eq_coordinate (c := 1) (Int.ofNat_le.2 p) p, PolynomialMethods.AckermannBounds_1.zero_is_dependent p]) (fun _ => PolynomialMethods.AckermannBounds_1.zero_is_dependent p)
    ⟨fun x => ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, ← mulVec_mulVec, k, k, k, h], ⟨by simp [ad],
      Submodule.span_eq_bot.2 fun _ ⟨_, _, x, u, o⟩ => by
        rw [o, (Submodule.mem_bot ℚ).1 ((sInf_le ⟨fun _ _ _ z => by rw [(Submodule.mem_bot ℚ).1 z, mulVec_zero]; exact zero_mem _,
          zero_mem _⟩ : D.subobject_of_weighted_submodule 0 ≤ ⊥) u), mulVec_zero]⟩, fun z u => k' z ▸ m z u⟩
  simpa only [k'] using this
theorem lift {s : PolynomialMethods.K.Sc} {β : Type} [WeightedAutomorphyFactor ℂ β] {C : β → Prop} (h : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) C) (c : PolynomialMethods.smooth_transition_chain_rule ℂ β ≤ s.arithmetic_function_family_of_intertwining 9) (α : Type) [WeightedAutomorphyFactor ℂ α] (f : α → β)
    (j : ℕ) [MapComplexityBound ℂ s f j] : HasBoundedRelationComplexity period_point_functional s (fun _ a => C (f a)) (max 9 j + 1) := HasBoundedRelationComplexity.comp (S := fun _ => C) ⟨c, expression_bound_condition_mono h s.up⟩ α f j
set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem con_100 {s : PolynomialMethods.K.Sc} [ProductCoordinateModel period_point_functional s] {κ infinite_place_bounds_1 μ ν ν' : Type} [Fintype κ] [Fintype infinite_place_bounds_1] [Fintype μ] [Fintype ν] [Fintype ν']
    [ScaleDominates s (Fintype.card κ) 4] [ScaleDominates s (Fintype.card infinite_place_bounds_1) 4] [ScaleDominates s (Fintype.card μ) 4] [ScaleDominates s (Fintype.card ν) 4] [ScaleDominates s (Fintype.card ν') 4]
    {C : (κ → ℂ) → Prop} {Q : (ν → ℂ) → Prop} {G₁ : (ν → ℂ) × (ν' → ℂ) → Prop} {G₂ : (ν → ℂ) × (μ → ℂ) → Prop}
    {G : (infinite_place_bounds_1 → ℂ) × (ν' → ℂ) → Prop} (ι : infinite_place_bounds_1 → κ) (c : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) C) (q : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) Q) (g₁ : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) G₁) (g₂ : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) G₂)
    (g : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 4) G) : bounded_automorphy_condition (s.arithmetic_function_family_of_intertwining 40) fun z : κ × μ → ℂ =>
      ∃ u v w b, C u ∧ Q w ∧ G₁ (w, b) ∧ G₂ (w, v) ∧ G (u ∘ ι, b) ∧ ∀ i, z i = u i.1 * v i.2 := by
  have c := lift c (o097893 s _ _)
  have q := lift q (o097893 s _ _)
  have g₁ := lift g₁ (o097893 s _ _)
  have g₂ := lift g₂ (o097893 s _ _)
  have g := lift g (o097893 s _ _)
  exact quotient_mem_of_not_exceptional s 40

open ArithmeticMatrix ArithmeticMatrix.PeriodDomainRepresentation finite_scale_index.fib_100.int_102
theorem matrix_condition_of_lie_height (a : EmbeddingWeightHypotheses) (xs : LieHeightHypotheses) (lp : fib_100.analytic_polynomial_condition_17) : matrix_index_compatibility := by
  rintro cmp con finite_condition_of_embedding_weight integral_specialization_of_prime_condition arithmetic_height_condition_of_compatibility F S symmetric_shear_conjugation N iterate_bound_of_admissible_growth analytic_condition_of_finset tgt g M lv ⟨r, 𝔲, 𝒟, B⟩ - R ⟨⟨exists_common_period_mod_ideal, -⟩, uniform_bound_self_adjoint_integral_matrix⟩ l x ad sz
  dsimp only at exists_common_period_mod_ideal uniform_bound_self_adjoint_integral_matrix l x ad sz ⊢
  have ad_cube_apply_eq_ad_apply : 3 ∣ M := lv.dvd_of_eval_norm_le three_pos (le_trans (by omega) (PolynomialMatrix_4.le_expansion 8 _))
  have mem_theta_addition_law_iff : M ≤ R := (PolynomialMatrix_4.le_expansion 95 M).trans exists_common_period_mod_ideal.1
  have directional_data_of_sequence : g ≤ R := le_self_add.trans exists_common_period_mod_ideal.2
  have theta_matrix_compatibility : PolynomialMethods.Ari_100 M R := ⟨lv.1, ad_cube_apply_eq_ad_apply, mem_theta_addition_law_iff⟩
  have exi_122 := ((S.C B.D).base M lv.1 ad_cube_apply_eq_ad_apply).1
  have def_100 := ((S.C B.E).base 3 three_pos dvd_rfl).1
  have lm := finite_condition_of_embedding_weight g M (lv.mono (by omega) le_rfl) r B _ _ _ exi_122
  obtain ⟨U, generator_u_ne_zero, differential_height_of_truncation, exi_145, H⟩ := tgt g r B R l x uniform_bound_self_adjoint_integral_matrix exists_common_period_mod_ideal.2 ad sz
  obtain ⟨G, bounded_relation_complexity_comp, hG⟩ := analytic_condition_of_finset g B.LieDirectSumDecomposition B.ρ B.π B.real_bound_of_theta_relations M R lv exists_common_period_mod_ideal.1 directional_data_of_sequence uniform_bound_self_adjoint_integral_matrix.2.1 uniform_bound_self_adjoint_integral_matrix.2.2.2
  obtain ⟨𝒯, local_congruence_of_intertwining⟩ := lm.mod
  have n1 := a.G.f.symplectic_shift _ _ _ (a.G.f.siegel_finiteness _ _ _ _ _ local_congruence_of_intertwining).1
  have galois_valuation_estimate : ∀ {k}, SmallRangeSequence k x → lie_subspace_compatible k x := fun h => ⟨(((a.l.module_condition_1 g r).2.2 _ h.1.1).2.2.1 _ h.1).1, finite_scale_index.L.lie_compatible_of_small_range h.2⟩
  have bounded_projection_weight : fib_100.SubspaceDivisorData B.E 3 (finite_scale_index.mem_of_iterate_smul_relation (B.E.norm_kronecker_eq_mul 3) (B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations x))) := (xs.homogeneous_pullback_vanishing _ _ _ _ _ three_pos dvd_rfl def_100 _).1
    (xs.alg _ _ _ _ _ three_pos dvd_rfl def_100 U _ (finite_scale_index.L.lie_compatible_of_small_range generator_u_ne_zero.2)).1.1
  have product_mem_shifted_level : ∀ {P : Type} {X W : Set P} {𝓕}, SiegelGeometry.F.Closed_1 X 𝓕 W → W ⊆ X := fun ⟨_, _, e⟩ => e ▸ Set.sep_subset _ _
  have πX : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, B.π (is_admissible_matrix.local_component_lifting T) ∈ B.LieDirectSumDecomposition.X := fun T h => B.real_bound_of_theta_relations.2.2.2.2.1.1 h.2
  have variable_mem_family : ∀ z ∈ B.X r, B.image_kernel_factorizations z ∈ B.E.X := fun z h => (B.prod_map_permuted_ratio.2.1 _ _).2 ⟨πX _ h.1, h.2⟩
  have h_loc_23815 : analytic_sequence_of_auxiliary_hypotheses l x ⊆ B.X r := fun z h => ⟨h.1.1, ((B.prod_map_permuted_ratio.2.1 _ _).1 h.2.1).2⟩
  have ist_101 : ∀ z ∈ B.X r, z ∈ PeriodDomainRepresentation.mem_of_iterate_smul_relation M (analytic_sequence_of_auxiliary_hypotheses (l.1, ⊤) x) ↔ z.1 ∈ SiegelGeometry.mem_of_iterate_smul_relation (is_admissible_matrix.iterated_ratio_analytic_criterion g r M) (is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1) := fun z h =>
    ⟨fun ⟨γ, u, _, _, w, v, e⟩ => ⟨γ, u, w.1, v.1, congrArg Prod.fst e⟩, fun ⟨γ, u, T, v, e⟩ =>
      ⟨γ, u, 1, one_mem _, (T, z.2), ⟨v, variable_mem_family (T, z.2) ⟨v.1, h.2⟩, finite_scale_index.L.mem_derivation_residue_set_top⟩, Prod.ext e (arithmetic_action_one_2 _).symm⟩⟩
  have weierstrass_coordinate_data := n1.1 _ _ (lm.alg (l.1, ⊤) x (galois_valuation_estimate ⟨ad.1, ad.2.1, fun _ _ _ _ => trivial, finite_scale_index.L.mem_derivation_residue_set_top⟩)).1.1
    ((((arithmetic_height_condition_of_compatibility g M lv r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ exi_122).2.1 ⊤).1 _).1 (integral_specialization_of_prime_condition g M lv r 𝔲 𝒟 ad_cube_apply_eq_ad_apply B _ _ _ exi_122 _ bounded_projection_weight)).1
  have level_integer_value := lm.alg l x (galois_valuation_estimate ad)
  have cn : ∀ T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r, ∀ t : ℂ, t ≠ 0 → HomogeneousEliminationData (number_field_evaluation_estimate M (is_admissible_matrix.local_component_lifting T)) ((t • is_admissible_matrix.co M T) ∘ fun c => (none, c)) := fun T h t t0 =>
    ⟨t, t0, funext fun c => congrArg (t * ·) (((a.b.hB1 g r).1 T h).2.2.2 M (none, c)).2⟩
  let s := product_coordinate_model_of_automorphic_norm symmetric_shear_conjugation uniform_bound_self_adjoint_integral_matrix.1.1
  have u0 : R ≤ F R := s.up (i := 0) (j := 1)
  have u1 : F R ≤ s.arithmetic_function_family_of_intertwining 4 := s.up (i := 1)
  have := box_parametrization_principle.number_field_valuation_condition_holds_6.product_coordinate_model_of_automorphic_norm symmetric_shear_conjugation uniform_bound_self_adjoint_integral_matrix.1.1
  have : PolynomialMethods.K.ScaleDominates s g 0 := ⟨directional_data_of_sequence⟩
  have : PolynomialMethods.K.ScaleDominates s r 0 := ⟨le_add_self.trans exists_common_period_mod_ideal.2⟩
  have : PolynomialMethods.K.ScaleDominates s M 0 := ⟨mem_theta_addition_law_iff⟩
  have shifted_commutator_sandwich_eq_zero : PolynomialMethods.K.ScaleDominates s (Fintype.card (is_admissible_matrix.is_admissible_complex_matrix g r M)) 4 := ⟨o097893 s _ _⟩
  have mul_106 : PolynomialMethods.K.ScaleDominates s (Fintype.card (SiegelGeometry.FiniteRelationWitnesses g M)) 4 := ⟨o097893 s _ _⟩
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection := fun D M' (d : HeightGrowthBounds D R) (v : PolynomialMethods.Ari_100 M' R) =>
    (⟨(Fintype.card_fin _).trans_le ((N.nm D M' R d v).r.trans u1)⟩ : PolynomialMethods.K.ScaleDominates s (Fintype.card (Fin ((S.C D).r M'))) 4)
  have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ uniform_bound_self_adjoint_integral_matrix.1 theta_matrix_compatibility
  have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ _ uniform_bound_self_adjoint_integral_matrix.2.1 theta_matrix_compatibility
  have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection _ 3 uniform_bound_self_adjoint_integral_matrix.2.2.1 ⟨three_pos, dvd_rfl, le_trans (by decide) uniform_bound_self_adjoint_integral_matrix.1.1⟩
  have g1 := transfer_invariant_valuation_predicate N uniform_bound_self_adjoint_integral_matrix.2.1 uniform_bound_self_adjoint_integral_matrix.2.2.1 theta_matrix_compatibility (fun i => B.e (.inl i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := exists_frame_coordinates B.e x
    obtain ⟨y, y', rfl⟩ := exists_frame_coordinates B.e y
    simp only [B.prod_map_permuted_ratio.1, block_diagonal_mul_vec_1, frame_matrix_inl]) fun z m => by
      obtain ⟨x, x', rfl⟩ := exists_frame_coordinates B.e z
      simpa only [frame_matrix_inl] using ((B.prod_map_permuted_ratio.2.1 _ _).1 m).1
  have g2 := transfer_invariant_valuation_predicate N uniform_bound_self_adjoint_integral_matrix.1 uniform_bound_self_adjoint_integral_matrix.2.2.1 theta_matrix_compatibility (fun i => B.e (.inr i)) (fun x y => by
    obtain ⟨x, x', rfl⟩ := exists_frame_coordinates B.e x
    obtain ⟨y, y', rfl⟩ := exists_frame_coordinates B.e y
    simp only [B.prod_map_permuted_ratio.1, block_diagonal_mul_vec_1, frame_right_apply]) fun z m => by
      obtain ⟨x, x', rfl⟩ := exists_frame_coordinates B.e z
      simpa only [frame_right_apply] using ((B.prod_map_permuted_ratio.2.1 _ _).1 m).2
  have lift_radius := con_100 (s := s) (fun c => (none, c)) (expression_bound_condition_mono (con g M lv r R exists_common_period_mod_ideal _ _ ad.1 sz.1) (generated_subring_le symmetric_shear_conjugation (n := 4) (by omega) R))
    (expression_bound_condition_mono (iterate_bound_of_admissible_growth B.E (F R) ⟨s.definable_vector_combination 1, ⟨uniform_bound_self_adjoint_integral_matrix.2.2.1.2.1.1.trans u0, fun i j k => (uniform_bound_self_adjoint_integral_matrix.2.2.1.2.1.2 i j k).trans (Int.ofNat_le.2 u0)⟩,
      fun j => PolynomialMethods.AckermannBounds_1.is_dependent_over_set_mono_1 (uniform_bound_self_adjoint_integral_matrix.2.2.1.2.2 j) u0⟩ U _ generator_u_ne_zero.2 exi_145) (s.up (i := 2))) (expression_bound_condition_mono g1 u1) (expression_bound_condition_mono g2 u1) (expression_bound_condition_mono bounded_relation_complexity_comp u1)
  refine expression_bound_condition_mono (cmp _ _ _ _ 𝒯 (s.arithmetic_function_family_of_intertwining 40) _ _ local_congruence_of_intertwining (s.definable_vector_combination 40) (o097893 s _ _) weierstrass_coordinate_data ⟨⟨level_integer_value.1, fun z h => ?_⟩, fun W ⟨w, h_loc_11377⟩ mixed_monomial_reconstruction => ?_⟩
    ((congrArg (bounded_automorphy_condition _) (funext fun z => propext ⟨?_, ?_⟩)).mpr lift_radius)) ((symmetric_shear_conjugation.le _).trans ((s.resolution_step_of_smooth 40).ge.trans (s.up (j := 99))))
  · have prime_parameter_2 := product_mem_shifted_level level_integer_value.1.1 h
    obtain ⟨γ, u, δ, v, w, m, e⟩ := h
    exact is_admissible_matrix.N.mem_of_closed_of_elimination weierstrass_coordinate_data ⟨mem_orbit_closure_of_mem ⟨m.1, m.2.1, finite_scale_index.L.mem_derivation_residue_set_top⟩, h_loc_23815 m, 1, one_mem _, _, (differential_height_of_truncation.ge m).2, (arithmetic_action_one_2 _).symm⟩ prime_parameter_2
      ((lm.sep w (h_loc_23815 m) z prime_parameter_2).2 ⟨γ, u, δ, v, w, rfl, e⟩)
  · have : Countable (SiegelGeometry.upper_half_plane_relation (g + r) ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (SiegelGeometry.GermExpressionBound (g + r)) := Subtype.countable
    have : Countable (transform_compatible B.E.n ℤ) := inferInstanceAs (Countable (_ → _ → ℤ))
    have : Countable (matrix_transformation_group B.E.n) := Units.val_injective.countable
    obtain ⟨i, exists_bounded_analytic_order, le⟩ := tendsto_of_flat_valuation_transfer a.G.f.binary_polynomial_1 a.G.f.level_subgroup_1 local_congruence_of_intertwining w (fun i : SiegelGeometry.GermExpressionBound (g + r) × matrix_transformation_group B.E.n => PeriodDomainRepresentation.mem_of_iterate_smul_relation M {w ∈ B.X r |
        w.1 ∈ SiegelGeometry.arithmeticAction_1 i.1.1 '' is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses l.1 x.1 ∧ B.image_kernel_factorizations w ∈ arithmeticAction_1 i.2 '' B.E.analytic_sequence_of_auxiliary_hypotheses U (B.image_kernel_factorizations x)}) (d := dyadic_quadratic_valuation_bound l x) fun p h => by
      obtain ⟨mixed_anticommutator_eq_scaled_delta, elimination_ideal, η, hη, y, hy, e⟩ := h_loc_11377 h
      obtain ⟨γ, hγ, T, hT, e'⟩ := (ist_101 p elimination_ideal).1 mixed_anticommutator_eq_scaled_delta
      obtain ⟨k, local_test_mul_left, le, exists_nonarchimedean_approximation⟩ := H γ (is_admissible_matrix.germ_computable_of_mem a.l hγ) η hη p elimination_ideal ⟨T, hT, e'.symm⟩ ⟨y, hy, e.symm⟩
      have := lm.alg k p local_test_mul_left
      rw [exists_nonarchimedean_approximation] at this
      exact ⟨(γ, η), mem_orbit_closure_of_mem ⟨elimination_ideal, ⟨T, hT, e'.symm⟩, y, hy, e.symm⟩, this.1.1, this.2.trans_le le⟩
    by_contra nn
    exact ((n1.2.2.2.2 _ level_integer_value.1).2 W w ⟨mixed_monomial_reconstruction, nn⟩).not_ge ((n1.2.2.2.1 _ _ exists_bounded_analytic_order).trans (le.trans level_integer_value.2.ge))
  · rintro ⟨p, ⟨mixed_anticommutator_eq_scaled_delta, elimination_ideal, projection_option_family⟩, t, t0, rfl⟩
    exact ⟨t • is_admissible_matrix.co M p.1, (S.C B.D).θ M p.2, (S.C B.E).θ 3 (B.image_kernel_factorizations p), (S.C B.LieDirectSumDecomposition).θ M (B.π (is_admissible_matrix.local_component_lifting p.1)),
      ⟨p.1, (ist_101 p elimination_ideal).1 mixed_anticommutator_eq_scaled_delta, t, t0, rfl⟩, ⟨_, projection_option_family, 1, one_ne_zero, (one_smul _ _).symm⟩,
      ⟨B.image_kernel_factorizations p, variable_mem_family p elimination_ideal, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, image_kernel_factorizations, frame_matrix_inl]⟩,
      ⟨B.image_kernel_factorizations p, variable_mem_family p elimination_ideal, 1, 1, one_ne_zero, one_ne_zero, by simp only [one_smul, image_kernel_factorizations, frame_right_apply]⟩,
      (hG _ elimination_ideal.1.2 _ (πX _ elimination_ideal.1) _ _ (cn _ elimination_ideal.1 t t0) ⟨1, one_ne_zero, (one_smul _ _).symm⟩).2 ⟨1, one_mem _, _, rfl, (arithmetic_action_one_2 _).symm⟩,
      fun i => (mul_assoc _ _ _).symm⟩
  rintro ⟨_, v, w, b, ⟨T, hT, t, t0, rfl⟩, ⟨y, projection_option_family, t', t1, p0⟩, ⟨mixed_anticommutator_eq_scaled_delta, m1, s1, s1', n1, h_loc_8981, e1⟩, ⟨y2, dot_product_singleton_words, s2, s2', power_growth_estimate_of_le_pow, h_loc_19741, e2⟩, hg, hz⟩
  have h_mem_2403 : T ∈ is_admissible_matrix.theta_coordinate_value_pow_four_transform g r := let ⟨_, u, _, v, e⟩ := hT; e ▸ is_admissible_matrix.matrix_action_mem_of_maps_le a.G a.l (is_admissible_matrix.germ_computable_of_mem a.l u) v.1
  obtain ⟨y, y', rfl⟩ := exists_frame_coordinates B.e y
  obtain ⟨l1, exists_square_decomposition_of_quartic, -⟩ := lp _ _ _ _ B.prod_map_permuted_ratio
  have k : ∀ z ∈ B.E.X, ∀ c : ℂ, c ≠ 0 → w = c • (S.C B.E).θ 3 z →
      ∃ α ∈ B.LieDirectSumDecomposition.norm_kronecker_eq_mul 3, ∃ β ∈ B.D.norm_kronecker_eq_mul 3, z = fib_100.thi_100 B.e (arithmeticAction_1 α y) (arithmeticAction_1 β y') := fun z m c c0 e => by
    obtain ⟨η, u, rfl⟩ := (def_100.sep _ (product_mem_shifted_level bounded_projection_weight.1 projection_option_family) z m).1 ⟨c⁻¹ * t', mul_ne_zero (inv_ne_zero c0) t1, by
      rw [mul_smul, eq_inv_smul_iff₀ c0, ← e, p0]⟩
    obtain ⟨α, u1, β, mem_subfield_of_algebraic_sequence, e⟩ := (l1 3 η dvd_rfl).1 u
    exact ⟨α, u1, β, mem_subfield_of_algebraic_sequence, frame_action_compatibility e⟩
  obtain ⟨α, a1, _, -, rfl⟩ := k mixed_anticommutator_eq_scaled_delta m1 s1 n1 (congrArg Prod.fst e1 :)
  obtain ⟨_, -, β, a2, rfl⟩ := k y2 dot_product_singleton_words s2 power_growth_estimate_of_le_pow (congrArg Prod.fst e2 :)
  simp only [frame_matrix_inl, frame_right_apply, Prod.mk.injEq] at e1 e2
  obtain ⟨c, a3, _, rfl, spe_100⟩ := (hG _ h_mem_2403.2 _ ((B.prod_map_permuted_ratio.2.1 _ _).1 m1).1 _ _ (cn T h_mem_2403 t t0) ⟨s1', h_loc_8981, e1.2⟩).1 hg
  obtain ⟨η, finite_prime_condition_of_max_valuation_diff⟩ := exists_square_decomposition_of_quartic (c⁻¹ * α) β
  have elimination_ideal : (T, arithmeticAction_1 β y') ∈ B.X r := ⟨h_mem_2403, ((B.prod_map_permuted_ratio.2.1 _ _).1 dot_product_singleton_words).2⟩
  refine ⟨_, ⟨(ist_101 _ elimination_ideal).2 hT, elimination_ideal, bounded_projection_weight.2.le ⟨η, (l1 3 η dvd_rfl).2 ⟨_, mul_mem (inv_mem (generated_le_of_subset xs.lv _ ad_cube_apply_eq_ad_apply a3)) a1, β, a2, finite_prime_condition_of_max_valuation_diff⟩, _, projection_option_family, ?_⟩⟩,
    t * s2', mul_ne_zero t0 h_loc_19741, funext fun i => ?_⟩
  · rw [frame_action_compatibility finite_prime_condition_of_max_valuation_diff, arithmetic_action_mul_apply, spe_100, ← arithmetic_action_mul_apply, inv_mul_cancel, arithmetic_action_one_2]; rfl
  · simp only [hz, e2.2, exists_generators_with_coordinate_ratios, Pi.smul_apply, smul_eq_mul]; ring

end ArithmeticAlgebra.H.MatrixPolynomialMethods
