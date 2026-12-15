import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.DifferentialMatrices

variable {g : ℕ}

private theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  simpa [exists_derivation_over_algebraic_extension] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem arithmetic_action_one_eq_id (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  rw [(hL2 g).1, show exists_derivation_over_algebraic_extension ((1 : GermExpressionBound g) : upper_half_plane_relation g ℤ) = 1 by simp [exists_derivation_over_algebraic_extension]]
  exact ((hL2 g).2.2.1 τ).1

private theorem matrix_action_mem_of_maps_le (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1

private theorem arithmetic_action_mul_1 (hL2 : nondegenerate_matrix_conditions) (δ γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (δ * γ).1 τ = arithmeticAction_1 δ.1 (arithmeticAction_1 γ.1 τ) := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, germ_value_mul]
  exact ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation δ).1

private theorem arithmetic_action_neg (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (-γ.1) τ = arithmeticAction_1 γ.1 τ := by
  obtain ⟨hq, commuting_matrix_polynomial_relation, h1, hα⟩ := hL2 g
  have hm : (-1 : upper_half_plane_relation g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : exists_derivation_over_algebraic_extension (-γ.1) = -1 * exists_derivation_over_algebraic_extension γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem iterate_relation_of_nondegenerate (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hl : Sig_100 g M 𝒯)
    {Γ : Subgroup (GermExpressionBound g)} (hΓ : Over Γ M) {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) :
    mem_of_iterate_smul_relation Γ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) D) = mem_of_iterate_smul_relation Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.symplectic_phase_eq s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (arithmetic_action_mul_1 hL2 γ s (hD hτ')).symm
    · let t : GermExpressionBound g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [arithmetic_action_mul_1 hL2 γ t (hD hτ')]
      exact congrArg (arithmeticAction_1 γ.1) (arithmetic_action_neg hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (trace_span_of_paired_scalars g M).one_mem, τ', hτ', (arithmetic_action_one_eq_id hL2 τ').symm⟩, rfl⟩

private theorem orbit_of_closed_set (hL2 : nondegenerate_matrix_conditions) {M : ℕ} (hst : (trace_span_of_paired_scalars g M).FiniteIndex)
    (hinv : ∀ W, Closed_1 (level_function_space M) W → mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) W = W) (Γ : Subgroup (GermExpressionBound g))
    {W : Set (WittCoordinateLift g)} (hW : Closed_1 (level_function_space M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => arithmeticAction_1 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ exi_130 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ trace_span_of_paired_scalars g M, (fun τ => arithmeticAction_1 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨arithmeticAction_1 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show arithmeticAction_1 s.1 (arithmeticAction_1 (s⁻¹).1 τ) = τ
    rw [← arithmetic_action_mul_1 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, arithmetic_action_one_eq_id hL2]
  have := hst
  refine (Set.finite_range fun q : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M => (fun τ => arithmeticAction_1 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (trace_span_of_paired_scalars g M) γ
  refine ⟨(γ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => arithmetic_action_mul_1 hL2 γ s (hWs hτ)

private theorem exists_trace_span_transform (hL2 : nondegenerate_matrix_conditions) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hl : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} (hΓ : Over Γ M) (S' : Set (WittCoordinateLift g)) :
    dyadic_derivation_condition Γ S' ↔ ∃ S, dyadic_derivation_condition (trace_span_of_paired_scalars g M) S ∧ S' = F.exists_nsmul_mem_lattice_span (fun (γ : GermExpressionBound g) τ => arithmeticAction_1 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, exists_uniform_specialization_bounds 𝔥 ⊆ exi_130 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, eva_108, rfl⟩
    exact ⟨mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥), ⟨𝔥, eva_108, rfl⟩, (iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, eva_108, rfl⟩, rfl⟩
    exact ⟨𝔥, eva_108, iterate_relation_of_nondegenerate hL2 hl hΓ (hdom 𝔥)⟩

end SiegelGeometry.DifferentialMatrices

theorem SiegelGeometry.DifferentialMatrices.siegel_reduction_of_polynomial_atlas : SiegelGeometry.coefficientNorm_1 → SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.uniform_valuative_condition → SiegelGeometry.multivariate_polynomial_system_condition → SiegelGeometry.F.zilber_pink_height_conjecture → SiegelGeometry.F.exists_symplectic_action_with_shift → SiegelGeometry.F.complex_binary_matrix → SiegelGeometry.F.zilber_pink_height_bound_8 → SiegelGeometry.extension_polynomial_atlas_condition → SiegelGeometry.filtered_matrix_differential_conditions → SiegelGeometry.polynomial_expansion_hypothesis := by
  intro coefficient_norm_4 hL2 polynomial_matrix_data_4 hA2 finite_index_condition_24 h_loc_17036 h_loc_5254 hN1 hN2 hQ h_loc_3925 h_loc_5798 g M 𝒯 hl Γ hΓ hS0 h_arg_10670
  obtain ⟨-, -, hfin, -, nonvanishing_on_closed_ball_of_frequently, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have h_loc_20993 : F.NoetherianHeightHypotheses (exi_130 g) (level_function_space M : Set (WittCoordinateLift g → ℂ)) :=
    (h_loc_5254 _ _ _ _ _ (finite_index_condition_24 g M 𝒯 hl)).1
  obtain ⟨h_arg_7818, hsub, h_arg_6940, h_loc_8459, h_arg_2109⟩ :=
    hQ (WittCoordinateLift g) (GermExpressionBound g) (fun γ τ => arithmeticAction_1 γ.1 τ) Γ (exi_130 g) (level_function_space M) (filtered_piece_le_homogeneous_image Γ)
      (dyadic_derivation_condition (trace_span_of_paired_scalars g M)) (dyadic_derivation_condition Γ) h_loc_20993
      (fun τ hτ => ⟨arithmetic_action_one_eq_id hL2 τ, fun γ _ => ⟨matrix_action_mem_of_maps_le hL2 γ hτ, fun δ _ => arithmetic_action_mul_1 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨orbit_of_closed_set hL2 hfin hinv Γ hW, fun γ _ => nonvanishing_on_closed_ball_of_frequently γ W hW⟩)
      (fun W => h_loc_5798 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (h_loc_3925 g M 𝒯 hl).2.1 S hS γ)
      (exists_trace_span_transform hL2 hl hΓ) hS0
  have h_loc_21621 := (h_loc_17036 g M 𝒯 hl).1
  refine ⟨⟨?_, h_loc_8459.1, ?_, h_loc_8459.2⟩, h_arg_2109 h_arg_10670,
    hN2 (WittCoordinateLift g) (exi_130 g) (filtered_piece_le_homogeneous_image Γ) (dyadic_derivation_condition Γ) h_arg_7818 h_loc_8459 (h_arg_2109 h_arg_10670)⟩
  · intro τ hτ
    obtain ⟨h_loc_12790, hws, -⟩ := (polynomial_matrix_data_4 g τ).2.2.2 hτ
    have h := hsub _ (h_loc_21621 ⊥ τ h_loc_12790).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = arithmeticAction_1 γ.1 τ} = mem_of_iterate_smul_relation Γ (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) {τ}) := by
      rw [iterate_relation_of_nondegenerate hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [mem_of_iterate_smul_relation]
    rw [e]
    exact h
  · obtain ⟨τ₀, h_loc_6163⟩ := (coefficient_norm_4 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, h_le_3771⟩ := (polynomial_matrix_data_4 g τ₀).2.2.2 h_loc_6163
    obtain ⟨h_loc_12790, h_arg_8676, -⟩ := (polynomial_matrix_data_4 g τ₀).2.1 𝔰 hadm
    obtain ⟨intermediate_field_valuation_condition_holds_3, hdim⟩ := h_loc_21621 𝔰 τ₀ h_loc_12790
    have szp_100 : mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (analytic_sequence_of_auxiliary_hypotheses 𝔰 τ₀) = exi_130 g := by
      rw [← h_arg_8676, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact matrix_action_mem_of_maps_le hL2 γ hτ'
      · intro hτ
        exact ⟨1, (trace_span_of_paired_scalars g M).one_mem, τ, hτ, (arithmetic_action_one_eq_id hL2 τ).symm⟩
    rw [szp_100] at intermediate_field_valuation_condition_holds_3 hdim
    have h_le_52 : F.dim (exi_130 g) (level_function_space M) (exi_130 g) = g * (g + 1) / 2 := hdim.trans h_le_3771
    have hg := ((hN1 _ _ _ h_loc_20993).2.2.2.2 _ intermediate_field_valuation_condition_holds_3).1
    rw [h_le_52] at hg
    show IsGreatest (F.exists_convex_interpolation_data (exi_130 g) (filtered_piece_le_homogeneous_image Γ) (exi_130 g)) _
    rw [h_arg_6940]
    exact hg
