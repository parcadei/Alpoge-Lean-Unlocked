import P.ExistsUniformLocalOscillationBound_M03690
import P.ExistsBoundedAnnihilatorOfAeval_M13361

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.observable_filtration_of_binary_height_bound
open finite_scale_index PeriodDomainRepresentation Filter Topology Matrix ArithmeticMatrix.L
open SiegelGeometry (WittCoordinateLift)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
theorem analytic_matrix_comp {D E : IsHypersurfacePresentation} {f : Fin D.n → Fin E.n} (h : ArithmeticMatrix.L.FiniteRelationWitnesses E D f) {u : complex_coordinate_condition E.n ℝ} (hy : u ∘ f ∈ D.X) (m : E.SmallRangeSequence (E.subobject_of_weighted_submodule u) u)
    (cm : E.complex_matrix_function_condition u) : D.complex_matrix_function_condition (u ∘ f) := by
  have norm_bound_operator_action : ∀ a ∈ (E.subobject_of_weighted_submodule u).map (LinearMap.funLeft ℚ ℚ f), ∀ b ∈ (E.subobject_of_weighted_submodule u).map (LinearMap.funLeft ℚ ℚ f), ad D.L ℚ a *ᵥ b = 0 := by
    rintro _ ⟨a, p, rfl⟩ _ ⟨b, q, rfl⟩
    have : ad E.L ℚ a *ᵥ b = 0 := (Submodule.mem_bot ℚ).1 (cm.2.le (Submodule.subset_span ⟨a, p, b, q, rfl⟩))
    exact (h ℚ a b).symm.trans (by rw [this]; rfl)
  have le : D.subobject_of_weighted_submodule (u ∘ f) ≤ (E.subobject_of_weighted_submodule u).map (LinearMap.funLeft ℚ ℚ f) := sInf_le ⟨fun a p b q => by rw [norm_bound_operator_action a p b q]; exact zero_mem _,
    mem_pullback_iff_comp.1 (finite_scale_index.L.derivation_residue_set_le_iff.2 (Submodule.le_comap_map _ _) m.2.2)⟩
  exact ⟨hy, le_bot_iff.1 (Submodule.span_le.2 (by rintro _ ⟨a, p, b, q, rfl⟩; exact norm_bound_operator_action a (le p) b (le q)))⟩
theorem exists_continuous_local_section (B : PeriodDomainRepresentation g) : ∃ ψ : complex_coordinate_condition B.LieDirectSumDecomposition.n ℝ → WittCoordinateLift g, ∀ τ ∈ SiegelGeometry.exi_130 g, ψ (B.π τ) = τ ∧ ContinuousAt ψ (B.π τ) := by
  obtain ⟨C, c, e⟩ : ∃ C : complex_coordinate_condition B.LieDirectSumDecomposition.n ℝ → SiegelGeometry.upper_half_plane_relation g ℝ, Continuous C ∧ ∀ τ ∈ SiegelGeometry.exi_130 g, C (B.π τ) = SiegelGeometry.complex_of_rooted_direction_system τ :=
    ⟨fun y => (2 : ℝ) • ∑ i, y i • SiegelGeometry.toR (B.ρ (Pi.single i 1)), by fun_prop, fun τ h => (B.real_bound_of_theta_relations.2.2.2.2.2 τ h).symm⟩
  refine ⟨fun y => ((C y).toBlocks₁₁ * (C y).toBlocks₂₁⁻¹).map Complex.ofReal + Complex.I • ((C y).toBlocks₂₁⁻¹).map Complex.ofReal,
    fun τ h => ?_⟩
  have d : IsUnit (τ.map Complex.im).det := (isUnit_iff_isUnit_det _).1 h.2.isUnit
  constructor
  · simp only [e τ h, SiegelGeometry.complex_of_rooted_direction_system, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁, nonsing_inv_nonsing_inv _ d,
      nonsing_inv_mul_cancel_right _ _ d]
    ext i j
    exact (congrArg (_ + ·) (mul_comm _ _)).trans (Complex.re_add_im (τ i j))
  have c1 : Continuous fun y => (C y).toBlocks₁₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have c2 : Continuous fun y => (C y).toBlocks₂₁ := continuous_matrix fun i j => c.matrix_elem _ _
  have curve_point_vanishing_of_fiber_hypotheses : ContinuousAt (fun y => (C y).toBlocks₂₁⁻¹) (B.π τ) := (continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv', e τ h, SiegelGeometry.complex_of_rooted_direction_system, toBlocks_fromBlocks₂₁]
    exact continuousAt_inv₀ (isUnit_nonsing_inv_det _ d).ne_zero)).comp (f := fun y => (C y).toBlocks₂₁) c2.continuousAt
  have k : Continuous fun A : Matrix (Fin g) (Fin g) ℝ => A.map Complex.ofReal := continuous_id.matrix_map Complex.continuous_ofReal
  have := (k.continuousAt.comp (c1.continuousAt.mul curve_point_vanishing_of_fiber_hypotheses)).add ((k.continuousAt.comp curve_point_vanishing_of_fiber_hypotheses).const_smul Complex.I)
  exact this
section
open SiegelGeometry is_admissible_matrix is_admissible_matrix.C
theorem witt_lift_growth_estimate (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    ∃ V S, T = field_range_le_of_ratios_generate (local_component_lifting T) V S ∧ ∀ τ, SiegelGeometry.SmallRangeSequence (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) τ → is_admissible_matrix.SmallRangeSequence (is_admissible_matrix.subobject_of_weighted_submodule T) (field_range_le_of_ratios_generate τ V S) := by
  obtain ⟨v₀, s₀, auxiliary_polynomial_substitution_1, hw⟩ := (l.analytic_continuity_19 g r T h).1
  obtain ⟨m₁, -, mul⟩ := (l.analytic_matrix_condition_20 g r T h).2.2.2 _ (group_condition_of_symmetric l v₀ auxiliary_polynomial_substitution_1)
  have pβ := group_condition_of_symmetric l (-v₀) auxiliary_polynomial_substitution_1.neg
  have e := mul _ pβ
  rw [(((l.group_field_condition g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show rel_index_bound_and_finite_cover (1 * 1) _ _ = rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) 0 by simp [is_admissible_matrix.bilinear_operation_bound],
    ((l.group_field_condition g r).1 ℚ).2.1, ((G.f.matrix_nondegenerate _).2.2.1 T).1] at e
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.module_condition_1 g r).2.2 T₁ m₁).1
  obtain ⟨exi_200, -, eq, -⟩ := (l.analytic_continuity_19 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨-, a1, a2⟩ := ((l.analytic_continuity_19 g r T₁ m₁).2.1 _ _ _ exi_200).1.1 (eq hw ▸ am)
  have up := (small_range_action l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, orthogonal_splitting_id, -⟩ := (l.continuous_group_condition g r).1 T₁ m₁
  rw [← e1, symmetric_period_translation G l _ auxiliary_polynomial_substitution_1.neg (τ := local_component_lifting T₁) m₁.2 _ orthogonal_splitting_id] at e
  have exists_unique_adic_variable_lift : local_component_lifting T = local_component_lifting T₁ := (congrArg local_component_lifting e).trans (local_component_lifting_recover _ _ _)
  rw [exists_unique_adic_variable_lift]
  refine ⟨_, _, e, fun τ hτ => ?_⟩
  obtain ⟨m₂, -, e2, spe_100, -⟩ := (l.continuous_group_condition g r).2.1 τ hτ.1 (elliptic_quotient_parameter T₁) _ orthogonal_splitting_id
  rw [← symmetric_period_translation G l _ auxiliary_polynomial_substitution_1.neg hτ.1 _ orthogonal_splitting_id]
  refine up _ (eq hw ▸ ((l.analytic_continuity_19 g r _ m₂).2.1 _ _ _ exi_200).1.2 ?_)
  rw [local_component_lifting_recover, e2, spe_100, (l.analytic_continuity_19 g r T₁ m₁).2.2.2 hw]
  exact ⟨hτ, a1, a2⟩
end
theorem analytic_relation_of_height (a : EmbeddingWeightHypotheses) (y : LieHeightHypotheses) (d : form_zero_locus_characterization) : closure_of_points_with_constrained_ratios := fun g r B M c 𝒯 hg l x h => by
  obtain ⟨ψ, hψ⟩ := exists_continuous_local_section B
  obtain ⟨V, S, e, li⟩ := witt_lift_growth_estimate a.G a.l h.1.1
  have am : ∀ D : IsHypersurfacePresentation, ∀ u ∈ D.X, D.SmallRangeSequence (D.subobject_of_weighted_submodule u) u := fun D u m => (y.count_le_succ_height_mul_pi D ⊥ u (bot_lie_subspace_properties m)).2.2.2.2.1
  have t0 : is_admissible_matrix.local_component_lifting x.1 ∈ SiegelGeometry.exi_130 g := h.1.1.2
  let f : complex_coordinate_condition B.E.n ℝ → B.P r := fun u => (is_admissible_matrix.field_range_le_of_ratios_generate (ψ (u ∘ (B.e ∘ .inl))) V S, u ∘ (B.e ∘ .inr))
  have fx : x = f (B.image_kernel_factorizations x) := Prod.ext (by simp only [f]; rwa [lie_filtration_coordinate, (hψ _ t0).1]) (project_tail_blocks _ _).symm
  have cf : ContinuousAt f (B.image_kernel_factorizations x) := ((a.l.continuous_group_condition g r).2.2.2.2.2.1.continuousAt.comp
    (f := fun u : complex_coordinate_condition B.E.n ℝ => (ψ (u ∘ (B.e ∘ .inl)), V, S)) (((hψ _ t0).2.comp_of_eq (f := fun u : complex_coordinate_condition B.E.n ℝ => u ∘ (B.e ∘ .inl))
      (continuous_pi fun _ => continuous_apply _).continuousAt lie_filtration_coordinate).prodMk continuousAt_const)).prodMk
    (continuous_pi fun _ => continuous_apply _).continuousAt
  refine closure_closure.le (Set.mem_of_eq_of_mem fx
    (cf.continuousWithinAt.mem_closure ((y.polynomial_continuity_condition_holds_1 B.E).2.2 _ _ (am _ _ h.2.1)) ?_))
  rintro u ⟨hu, cm⟩
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, rfl⟩ := exists_frame_coordinates B.e u
  obtain ⟨m1, dot_product_singleton_words⟩ := (B.prod_map_permuted_ratio.2.1 _ _).1 hu.1
  have c1 := analytic_matrix_comp (finite_witnesses_inl B.prod_map_permuted_ratio) (by rwa [block_projection_1]) (am _ _ hu.1) cm
  have c2 := analytic_matrix_comp (finite_witnesses_comp_inr B.prod_map_permuted_ratio) (by rwa [project_tail_blocks]) (am _ _ hu.1) cm
  rw [block_projection_1] at c1
  rw [project_tail_blocks] at c2
  have a0 := ((a.G.f.exponential_coordinates_2 g).2.2.2.2 _ t0).1
  obtain ⟨d1, d2⟩ := (d g _ _ _ B.real_bound_of_theta_relations).2 _ t0
  have w := mem_pullback_iff_comp.1 (finite_scale_index.L.derivation_residue_set_le_iff.2 ((finite_witnesses_inl B.prod_map_permuted_ratio).subobject_of_weighted_submodule (y := B.image_kernel_factorizations x) (lie_filtration_coordinate (x := x) ▸ indexed_comap_inf_mem h.1.1)) hu.2)
  rw [Pi.sub_comp, lie_filtration_coordinate, block_projection_1, d1] at w
  obtain ⟨τ, w', rfl⟩ := (Set.ext_iff.1 (d2 _ a0.2.1).2.1 u1).2 ⟨m1, w⟩
  have ana_103 := (li τ ⟨w'.1, a0.2.1, by simpa using add_mem w'.2 a0.2.2⟩).up (h.1.transform_subobject_le_lie a.l) h.1.2.1
  have am' := ((a.l.module_condition_1 g r).2.2 _ ana_103.1).1
  have auxiliary_polynomial_substitution_1 : is_admissible_matrix.galois_equivariant_correspondence_growth.OrthogonalMatrixSplitting (⊥ : is_admissible_matrix.Sub r) := fun S u => by rw [(Submodule.mem_bot ℚ).1 u]; exact isSymm_zero
  have nm := lie_compatibility_and_bound_decomposition (B := B) a d ((witt_lift_sequence a auxiliary_polynomial_substitution_1 ana_103.1).exists_spanning_field_generators a.l)
  rw [orthogonal_splitting_projection_mem a d auxiliary_polynomial_substitution_1 ana_103.1, is_admissible_matrix.C.local_component_lifting_recover] at nm
  have q := ((y.polynomial_continuity_2 _ ⊥ _ (bot_lie_subspace_properties m1)).2.1 _ nm.1 (auxiliary_set_mono bot_le)).2 ((((y.polynomial_continuity_condition_holds_1 _).2.1 _ m1).1 c1).le.trans (Nat.zero_le _))
  simp only [f, block_projection_1, project_tail_blocks, (hψ τ w'.1).1]
  refine map_mem_closure (f := fun T => ((T, mem_subfield_of_algebraic_sequence) : B.P r)) (continuous_id.prodMk continuous_const) (a.b.admissible_polynomial_analyticity g r M c 𝒯 hg _ _ am')
    fun T hT => ⟨⟨h.1.mem_auxiliary_sequence_of_small_range.2 ((am'.mem_auxiliary_sequence_of_small_range.1 hT.1).up (ana_103.transform_subobject_le_lie a.l) h.1.2.1), ?_⟩, hT.2, c2⟩
  have k := (q.ge (nm.2.2 T (is_admissible_matrix.auxiliary_set_mono le_sup_left _ hT.1))).2
  rw [eq_zero_of_mem_bot_residue, Submodule.mem_bot, sub_eq_zero] at k
  show fib_100.thi_100 B.e (B.π (is_admissible_matrix.local_component_lifting T)) mem_subfield_of_algebraic_sequence ∈ _
  rw [k]
  exact auxiliary_set_mono (show B.E.subobject_of_weighted_submodule (B.image_kernel_factorizations x) ≤ l.2 from sInf_le ⟨h.2.2.1, h.2.2.2⟩) hu
end ArithmeticMatrix.observable_filtration_of_binary_height_bound
