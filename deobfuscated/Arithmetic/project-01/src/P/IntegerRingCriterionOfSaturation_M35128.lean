import P.PowerBasisDifferentBound_M94213

set_option autoImplicit false
noncomputable section
namespace SiegelGeometry
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace scaled_corrections_mem_valuation_subring

theorem integer_ring_criterion_of_saturation (h2 : nondegenerate_matrix_conditions) (h12 : continuous_polynomial_condition_36) (coordinate_bound_of_growth : mv_polynomial_elimination_property) (a2 : binary_lie_comparison_property) (h4 : height_condition) (t0 : mv_polynomial_growth_condition_1) (alg : multivariate_polynomial_system_condition) (c1 : exists_dvd_of_box_dimension)
    (tr : F.monomial_parameter_count_condition) : exists_small_kernel_vector_3 := by
  intro g M ρ x' x u 𝔩 τ₀ B ⟨hM, exists_ring_maps_with_nilpotent_images⟩ mk hn hx' minimal_relation_of_independent_eval hB
  have hX := analytic_sequence_subset_cone 𝔩 τ₀
  have hBs : B ⊆ exi_130 g := fun τ' h => let ⟨_, _, _, m, _⟩ := hB τ' h; m.src
  obtain ⟨𝒯, l⟩ := exists_ring_maps_with_nilpotent_images M hM dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by positivity
  have local_pair_relation := tr _ _ _ _ (tr _ _ _ _ (c1 g ρ x' x u M _ mk p0 dvd_rfl)).1
  have ScaledDerivationConditions := (local_pair_relation.2 _ ((alg g M 𝒯 l).1 𝔩 τ₀ hn).1.1).2.1
  have reduce_to_relatively_closed_field : ∀ n, 0 < n → ∃ Y ∈ {Y | ∃ γ ∈ trace_span_of_paired_scalars g M, Y = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ x ∈ Y},
      ∀ τ' ∈ B, ∃ τ ∈ Y, conjugate_orbit_condition ρ u n τ' τ := by
    intro n form_nonneg_of_mem
    have hM' : 0 < M * n := Nat.mul_pos hM form_nonneg_of_mem
    obtain ⟨h_arg_14064, l'⟩ := exists_ring_maps_with_nilpotent_images (M * n) hM' (Dvd.intro n rfl)
    have p1 : 0 < 2 * (M * n) ^ 2 := by positivity
    have co := c1 g ρ x' x u (M * n) _ mk p1 dvd_rfl
    have maximal_valuation_difference := tr _ _ _ _ (tr _ _ _ _ co).1
    have cl : ∀ γ : GermExpressionBound g, Closed_1 (level_function_space (M * n)) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g (M * n)) (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)) := fun γ => by
      obtain ⟨h_arg_6425, -, -, h⟩ := move h2 h12 γ 𝔩
      rw [(h τ₀ hn.1).2.2.1]
      exact ((alg g _ h_arg_14064 l').1 h_arg_6425 _ ((h τ₀ hn.1).1 hn)).1.1
    have fin : {Z | ∃ γ ∈ trace_span_of_paired_scalars g M, Z = mem_of_iterate_smul_relation (trace_span_of_paired_scalars g (M * n)) (arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀)}.Finite :=
      (finite_arithmetic_orbit_images h2 _ (a2 g _ h_arg_14064 l').2.2.1 hX).subset fun Z ⟨γ, _, e⟩ => ⟨γ, e⟩
    obtain ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, hsub⟩ := finite_family_vanishing_dichotomy hBs ⟨x', hx'⟩ (minimal_relation_of_independent_eval _ hM' (Dvd.intro n rfl))
      (fin.image (F.prime_degree_bounds_map_cast_int_matrix (flip (conjugate_orbit_condition ρ u (2 * (M * n) ^ 2)))))
      (by rintro _ ⟨_, ⟨γ, -, rfl⟩, rfl⟩; exact (maximal_valuation_difference.2 _ (cl γ)).1)
      (by
        intro τ' hτ'
        obtain ⟨τ, hτ, r⟩ := hB τ' hτ'
        obtain ⟨τ₂, r₂⟩ := co.left τ' (hBs hτ')
        have r₃ : conjugate_orbit_condition ρ u (2 * M ^ 2) τ' τ₂ := conjugate_orbit_of_dvd mk p1 ⟨n ^ 2, by ring⟩ r₂
        obtain ⟨γ, hγ, y, hy, e⟩ := (ScaledDerivationConditions τ₂ τ' r₃).2 ((ScaledDerivationConditions τ τ' r).1 hτ)
        exact ⟨_, ⟨_, ⟨γ, hγ, rfl⟩, rfl⟩, τ₂, subset_group_saturation h2 _ _ ⟨y, hy, e.symm⟩, r₂⟩)
    obtain ⟨δ, hδ, y, hy, e⟩ := ((maximal_valuation_difference.2 _ (cl γ)).2.1 x x' (conjugate_orbit_of_galois_compatibility mk _)).2 (hsub hx')
    have le := ((t0 g).2 M (M * n) hM' (Dvd.intro n rfl)).2
    refine ⟨_, ⟨δ * γ, Subgroup.mul_mem _ (le hδ) hγ, rfl, ?_⟩, fun τ' hτ' => ?_⟩
    · rw [arithmetic_action_mul_image h2 _ _ hX]; exact ⟨y, hy, e.symm⟩
    · obtain ⟨τ₂, h₂, finite_index_system_data, m₂, c₂⟩ := hsub hτ'
      rw [← period_domain_image_eq h2 hδ (iterate_scalar_relation h2 γ hX), ← arithmetic_action_mul_image h2 _ _ hX] at h₂
      obtain ⟨δ₂, hδ₂, τ, hτ, rfl⟩ := h₂
      obtain ⟨ε, e1, e2⟩ := exists_equivalent_action h2 δ₂⁻¹ (congruent_one_or_neg_one l' (Subgroup.inv_mem _ hδ₂))
      have m₃ := galois_level_compatibility_translate h4 m₂ ε (Or.inl (congruent_of_dvd (l'.2.1.mul_left 2) e1))
      rw [e2 _ m₂.tgt, inverse_arithmetic_action_cancel h2 _ (iterate_scalar_relation h2 _ hX hτ)] at m₃
      obtain ⟨_, -, c₃⟩ : ∃ v, v = finite_index_system_data ∧ congruent_at_prime n (finite_index_system_data n) (u n) :=
        ⟨_, rfl, congruent_at_prime_trans (m₂.cyclotomic_exponents_compatible n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)
          (congruent_at_prime_trans (congruent_of_dvd ⟨2 * M ^ 2 * n, by ring⟩ c₂) (congruent_at_prime_symm (mk.cyclotomic_exponents_compatible n _ p1 ⟨2 * M ^ 2 * n, by ring⟩)))⟩
      refine ⟨τ, hτ, _, m₃, ?_⟩
      have := congruent_intertwiner_mul (congruent_of_dvd (N := n) ⟨2 * M, by ring⟩ e1) c₃
      rwa [one_mul] at this
  have fin : {Y | ∃ γ ∈ trace_span_of_paired_scalars g M, Y = arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ ∧ x ∈ Y}.Finite :=
    ((coordinate_bound_of_growth g 𝔩 τ₀ hn).1 {x} (Set.singleton_subset_iff.2 mk.tgt) isCompact_singleton).subset
      fun Y ⟨γ, _, e, h⟩ => ⟨⟨γ, e⟩, x, h, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl, hx⟩, h⟩ := exists_small_relation_of_card_bound fin (fun Y n => ∀ τ' ∈ B, ∃ τ ∈ Y, conjugate_orbit_condition ρ u n τ' τ)
    (fun Y n n' a b c τ' hτ' => let ⟨τ, d, e⟩ := c τ' hτ'; ⟨τ, d, conjugate_orbit_of_dvd mk a b e⟩) reduce_to_relatively_closed_field
  exact ⟨γ, hγ, hx, h⟩

theorem valuation_extension_of_approximation (h2 : nondegenerate_matrix_conditions) (h_loc_102 : polynomial_continuity_condition_17) (hlo_156 : lie_normalizer_reduction_2) (definable_of_prime_presentations : exists_general_position_point_in_open) (a2 : binary_lie_comparison_property) (h4 : height_condition) (alg : multivariate_polynomial_system_condition) (c1 : exists_dvd_of_box_dimension)
    (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) (curve_point_bound_of_auxiliary_bounds : curve_point_bound_3) (tr : F.monomial_parameter_count_condition) : degree_bound_of_mem_box_1 := by
  intro g M ρ y' y u₀ 𝔩 τ₀ exists_ring_maps_with_nilpotent_images sum_range_mul_projector mk ht
  have hX := analytic_sequence_subset_cone 𝔩 τ₀
  obtain ⟨𝒯, l⟩ := exists_ring_maps_with_nilpotent_images.2 M exists_ring_maps_with_nilpotent_images.1 dvd_rfl
  have p0 : 0 < 2 * M ^ 2 := by have := exists_ring_maps_with_nilpotent_images.1; positivity
  have co := c1 g ρ y' y u₀ M _ mk p0 dvd_rfl
  have int_109 := ((alg g M 𝒯 l).1 𝔩 τ₀ ht.1).1
  obtain ⟨complex_parameter_condition_1, AffineLieDomainMap, -, PositiveCartanMatrix, -⟩ := (tr _ _ _ _ (tr _ _ _ _ co).1).2 _ int_109.1
  obtain ⟨B, h, h_arg_6425, h_mem_1894, hh, ⟨w, hw, hw0⟩, local_orbit_comparison, minimal_relation_of_independent_eval, eq_zero_of_mem_kernel, mono⟩ := sum_range_mul_projector _ (PositiveCartanMatrix int_109)
  obtain ⟨f, hf, e⟩ := co.fwd h hh
  have st := (a2 g M 𝒯 l).2.2.2.2.2.1
  obtain ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩ := hw
  have finite_of_separating_valuations : f z ≠ 0 := fun h0 => hw0 ((e _ _ r).2 (by
    have : arithmeticAction_1 γ.1 z ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) {τ ∈ exi_130 g | f τ = 0} := ⟨γ, hγ, z, ⟨hX hz, h0⟩, rfl⟩
    rw [st _ (closed_zero_locus hf)] at this
    exact this.2))
  have trace_mul_nilpotent_eq_zero : ContinuousOn f (exi_130 g) := by
    obtain ⟨k, P, hP, -, rfl⟩ := hf
    exact ((a2 g M 𝒯 l).2.2.2.2.2.2.2 k P hP).integral_of_derivation_valuation_bounds.continuousOn
  obtain ⟨O, hO, eva_101⟩ := continuousOn_iff'.1 trace_mul_nilpotent_eq_zero {0}ᶜ isOpen_compl_singleton
  have h_iff_61 : ∀ τ ∈ exi_130 g, (f τ ≠ 0 ↔ τ ∈ O) := fun τ hτ =>
    ⟨fun a => (eva_101.subset ⟨a, hτ⟩).1, fun a => (eva_101.symm.subset ⟨a, hτ⟩).1⟩
  obtain ⟨O', h_loc_12522, -, ⟨x, hx⟩, gen⟩ := definable_of_prime_presentations g 𝔩 τ₀ O ht.1 hO ⟨z, (h_iff_61 z (hX hz)).1 finite_of_separating_valuations, hz⟩
  have hg : GeneralPosition_1 (analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀) x := ⟨hx.2, gen x hx⟩
  obtain ⟨x'', r''⟩ := co.right x (hX hx.2)
  obtain ⟨ε, hε, x', hx', rfl⟩ := local_orbit_comparison x'' ((AffineLieDomainMap x x'' r'').1 (subset_group_saturation h2 _ _ hx.2))
    fun h0 => (h_iff_61 x (hX hx.2)).2 (h_loc_12522 hx.1) ((e _ _ r'').1 h0)
  obtain ⟨u₁, m₁, c₁⟩ := r''
  have hBs : B ⊆ exi_130 g := h_mem_1894.trans (closed_subset_domain_1 complex_parameter_condition_1)
  have m := galois_level_compatibility_mul_right h4 (hBs hx') ε (trace_span_congruent_one_or_neg_one l hε) m₁
  obtain ⟨δ, -, hδ, lie_comparison_of_sequence_inclusion⟩ := integer_ring_criterion_of_saturation g M ρ x' x _ 𝔩 τ₀ B exists_ring_maps_with_nilpotent_images m ht.1 hx' (fun M' _ _ => minimal_relation_of_independent_eval M') fun τ' hτ' => by
    have : arithmeticAction_1 ε.1 τ' ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) _ := ⟨ε, hε, τ', h_mem_1894 hτ', rfl⟩
    rw [st _ complex_parameter_condition_1] at this
    obtain ⟨τ, hτ, finite_index_system_data, m₂, c₂⟩ := this
    exact ⟨τ, hτ, _, galois_level_compatibility_mul_right h4 (hBs hτ') ε (trace_span_congruent_one_or_neg_one l hε) m₂,
      congruent_intertwiner_mul (congruent_at_prime_trans c₂ (congruent_at_prime_symm c₁)) (congruent_at_prime_refl _ _)⟩
  have h_loc_8447 : arithmeticAction_1 δ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := by
    obtain ⟨t, ht', exists_unique_adic_variable_lift⟩ := hδ
    have := inverse_action_image_eq h2 hX (hg.2 δ⁻¹ (by rw [← exists_unique_adic_variable_lift, inverse_arithmetic_action_cancel h2 _ (hX ht')]; exact ht'))
    rwa [inv_inv] at this
  have ex : analytic_sequence_of_auxiliary_hypotheses 𝔩 x = analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ := ((h_loc_102 g 𝔩 τ₀ ht.1).2.1 x hx.2).2.1
  refine ⟨h_arg_6425, x', x, _, (eq_zero_of_mem_kernel x' hx').1, hg, m, ?_, ?_⟩
  · exact curve_point_bound_of_auxiliary_bounds g M 𝒯 ρ x' x _ 𝔩 h_arg_6425 B l m (((hlo_156 g 𝔩 τ₀).2 ht).1 x hx.2) (ex ▸ hg) hx' (by rw [ex, ← h_loc_8447]; exact lie_comparison_of_sequence_inclusion)
      (eq_zero_of_mem_kernel x' hx').1 mono
  · refine ((PositiveCartanMatrix int_109).2.2 _ _ ((alg g M 𝒯 l).1 h_arg_6425 x' (eq_zero_of_mem_kernel x' hx').1.1).1.1 (closed_zero_locus hh) fun τ hτ => ?_).resolve_right
      fun hs => hw0 (hs ⟨_, ⟨γ, hγ, z, hz, rfl⟩, r⟩).2
    by_cases h0 : h τ = 0
    · exact Or.inr ⟨closed_subset_domain_1 complex_parameter_condition_1 hτ, h0⟩
    · exact Or.inl (orbit_locus_mono _ (eq_zero_of_mem_kernel x' hx').2 (local_orbit_comparison τ hτ h0))

end scaled_corrections_mem_valuation_subring
end SiegelGeometry
