import P.ExistsUniformBoundOfSmallSqIntegral_M83250
import P.ExistsBoundedAnnihilatorOfAeval_M83881
set_option autoImplicit false

open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData Matrix CanonicalHeights_1 CanonicalHeights_1.P.compatible_level_coordinates in
theorem CanonicalHeights_1.P.algebraic_independent_of_adjoin_eq_top (analytic_estimate_of_local_identity : CanonicalHeights_1.infinite_place_condition) (alg : CanonicalHeights_1.alg_of_size_of_invariant_siegel_quot) (canonical_height_estimate : CanonicalHeights_1.even_theta_number_field_differential_condition) (binary_quadratic_form : CanonicalHeights_1.linear_lift_of_pushforward) : CanonicalHeights_1.analytic_differentiability_condition_3 := by
  intro K _ A m c s T _ x τ ρ homogeneous_system_of_integral_extension
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have h_loc_10991 := s.dyadic_quadratic_valuation_bound.sg
  have hπ : ∀ a, (eve_101 s.X.Ω (chain_of_injective_reindexing a), s.π a) ∈ s.u := fun a => (s.emb.transfer_invariant_valuation_predicate.2 _ _).2 (s.ana_103 a).symm
  have hΛ : ∀ a, eve_101 s.X.Ω a ∈ s.Λ → a ∈ BranchedFiberData A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.transfer_invariant_valuation_predicate.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := s.emb.exists_rational_intertwiner_of_weight_vanishing
  obtain ⟨P', hP'⟩ := exi_101 h_loc_10991
  have lie_bracket_intertwining : ∀ z, ∃ b, eve_101 s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : SeparatingLevelCoordinates A.dim (8 * A.dim), ∃ F : TranslatedThresholdFamily A →+ T, ψ ∈ s.Hom → CanonicalHeights_1.compatible_level_coordinates s ρ ψ F ∧ EquivariantDomainMap s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := exists_quartic_duplication_matrix analytic_estimate_of_local_identity alg canonical_height_estimate B sg h_loc_10991 homogeneous_system_of_integral_extension hπ hΛ t0 t1 t2 matrix_submodule_bound_combined integral_base_of_positive_level hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (paired_splitting_comparison sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => homogeneous_system_of_integral_extension.inj ((u _ _ _ (hπ a) (hN a)).trans (homogeneous_system_of_integral_extension.tor _).symm), fun k => inj B sg h_loc_10991 hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => homogeneous_system_of_integral_extension.inj ?_, fun f a matrix_coordinate_polynomial_of_nondegenerate ha hf p => homogeneous_system_of_integral_extension.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, eve_101 s.W (chain_of_injective_reindexing ((ψ - ψ') a)) = (N - N') *ᵥ eve_101 s.X.Ω (chain_of_injective_reindexing a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((partial_derivative_relations _).map_sub _ _)
    obtain ⟨z, w⟩ := B.exists_theta_mem_mul_with_smul_identity p
    obtain ⟨b, hb⟩ := lie_bracket_intertwining (N *ᵥ z)
    obtain ⟨b', hb'⟩ := lie_bracket_intertwining (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (binary_quadratic_form K A m c s f matrix_coordinate_polynomial_of_nondegenerate).2.2.2
    have e := exists_rescaled_parameter_bounds B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.exists_theta_mem_mul_with_smul_identity p
    obtain ⟨b, hb⟩ := lie_bracket_intertwining (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
