import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace SiegelGeometry.DifferentialMatrices
variable {g : ℕ}

private theorem arithmetic_action_mem_cone (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 γ.1 τ ∈ exi_130 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem arithmetic_action_mul_and_mem (hL2 : nondegenerate_matrix_conditions) (a b : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (a * b).1 τ = arithmeticAction_1 a.1 (arithmeticAction_1 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : exists_derivation_over_algebraic_extension (a * b).1 = exists_derivation_over_algebraic_extension a.1 * exists_derivation_over_algebraic_extension b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem arithmetic_action_one_1 (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem arithmetic_action_image_invariant (hL2 : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} {δ : GermExpressionBound g} (hδ : δ ∈ Γ)
    {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) : arithmeticAction_1 δ.1 '' mem_of_iterate_smul_relation Γ D = mem_of_iterate_smul_relation Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (arithmetic_action_mul_and_mem hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticAction_1 (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← arithmetic_action_mul_and_mem hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem inverse_action_image_relation (hL2 : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} (hΓ : Γ.Normal) (γ : GermExpressionBound g)
    {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) : mem_of_iterate_smul_relation Γ D = arithmeticAction_1 γ⁻¹.1 '' mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨arithmeticAction_1 (γ * η * γ⁻¹).1 (arithmeticAction_1 γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, arithmeticAction_1 γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← arithmetic_action_mul_and_mem hL2 _ _ (hD hy), ← arithmetic_action_mul_and_mem hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← arithmetic_action_mul_and_mem hL2 _ _ (hD hy), ← arithmetic_action_mul_and_mem hL2 _ _ (hD hy), mul_assoc]

private theorem arithmetic_action_image_eq_1 (hL2 : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} {ρ ρ' : GermExpressionBound g}
    (h : (QuotientGroup.mk ρ : GermExpressionBound g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (WittCoordinateLift g)} (hD : D ⊆ exi_130 g) :
    arithmeticAction_1 ρ.1 '' mem_of_iterate_smul_relation Γ D = arithmeticAction_1 ρ'.1 '' mem_of_iterate_smul_relation Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : mem_of_iterate_smul_relation Γ D ⊆ exi_130 g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact arithmetic_action_mem_cone hL2 η (hD hy)
  calc arithmeticAction_1 ρ.1 '' mem_of_iterate_smul_relation Γ D = arithmeticAction_1 ρ.1 '' (arithmeticAction_1 (ρ⁻¹ * ρ').1 '' mem_of_iterate_smul_relation Γ D) := by
        rw [arithmetic_action_image_invariant hL2 hδ hD]
    _ = arithmeticAction_1 (ρ * (ρ⁻¹ * ρ')).1 '' mem_of_iterate_smul_relation Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (arithmetic_action_mul_and_mem hL2 _ _ (hO hx)).symm
    _ = arithmeticAction_1 ρ'.1 '' mem_of_iterate_smul_relation Γ D := by rw [mul_inv_cancel_left]

private theorem cone_polynomial_evaluation_estimate {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (FiniteRelationWitnesses g M) ℂ) :
    ContinuousOn (fun τ : WittCoordinateLift g => eval (number_field_evaluation_estimate M τ) P) (exi_130 g) := by
  have h : ContinuousOn (fun τ : WittCoordinateLift g => number_field_evaluation_estimate M τ) (exi_130 g) :=
    continuousOn_pi.2 fun i => (hB.integral_of_derivation_valuation_bounds i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end SiegelGeometry.DifferentialMatrices

open SiegelGeometry SiegelGeometry.DifferentialMatrices

theorem SiegelGeometry.DifferentialMatrices.consequence_of_local_adjoint_relation : SiegelGeometry.coefficientNorm_1 → SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.polynomial_continuity_condition_17 → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.continuous_polynomial_condition_36 → SiegelGeometry.polynomial_continuity_condition_4 → SiegelGeometry.multivariate_polynomial_hypothesis_2 → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.multivariate_polynomial_system_condition → SiegelGeometry.F.prime_level_subgroup_1 → SiegelGeometry.unlikely_intersection_height_bound_3 → SiegelGeometry.adjoint_relation_of_local_coordinates → SiegelGeometry.extension_polynomial_atlas_condition → SiegelGeometry.PadicIsometricAction := by
  intro coefficient_norm_4 hL2 _ polynomial_matrix_data_4 group_module_condition_3 h_loc_25021 h_arg_9377 hA2 h_loc_17036 h_loc_1336 module_condition_2 adj_101 h_loc_3925 g M 𝒯 hl h_loc_19729
  obtain ⟨hM, -, c, c', -, hc', hcc, -, h_loc_10644, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, h_inj_35, eva_108, -, h_mem_439, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have h_loc_13734 : ∀ 𝔥 : Lie g, exists_uniform_specialization_bounds 𝔥 ⊆ exi_130 g := fun _ _ hx => hx.1
  have h_loc_20176 : ∀ 𝔥 : Lie g, F.ideal_locus_condition (number_field_evaluation_estimate M) F.Alg_100 (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)) := by
    intro 𝔥
    refine (h_loc_1336 (WittCoordinateLift g) (FiniteRelationWitnesses g M) (exi_130 g) (number_field_evaluation_estimate M)).2 F.Alg_100 _ {x ∈ mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥) | complex_matrix_function_condition x}
      (fun x hx => hx.1) (fun x hx => ⟨eva_108 x hx.2.1, fun c₀ c => (adj_101 g M hM h_loc_19729).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨h_arg_6905, h_loc_5708, hdom⟩ := (polynomial_matrix_data_4 g τ').1 𝔥 hτ'
    have h_mem_1736 := h_loc_25021 g h_arg_6905 τ' h_loc_5708
    rw [hdom] at h_mem_1736
    have hact : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 x)) P) (exi_130 g) := by
      rw [hact]
      exact (SiegelGeometry.DifferentialMatrices.cone_polynomial_evaluation_estimate hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have int_109 : {x ∈ exists_uniform_specialization_bounds 𝔥 | complex_matrix_function_condition x} ⊆ exi_130 g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (h_loc_13734 𝔥 hτ')).mono int_109) h_mem_1736
    have hsub : (fun x => eval (number_field_evaluation_estimate M (arithmeticAction_1 γ.1 x)) P) '' {x ∈ exists_uniform_specialization_bounds 𝔥 | complex_matrix_function_condition x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, h_arg_5275⟩, rfl⟩
      refine hf (arithmeticAction_1 γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((group_module_condition_3 g _ (h2 γ).1).2.1 x hx.1).2.2 h_arg_5275
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, h_loc_6163⟩ := ((coefficient_norm_4 g).2.2.2 : (exi_130 g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((polynomial_matrix_data_4 g τ₀).2.2.2 h_loc_6163).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, h_loc_6163⟩, ?_⟩
    rw [hdom]
    exact (h_mem_439 _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, h_loc_6163⟩, rfl⟩
    refine ⟨?_, h_loc_20176 𝔥⟩
    obtain ⟨h_arg_9587, h_loc_5708, hdom⟩ := (polynomial_matrix_data_4 g τ₀).1 𝔥 h_loc_6163
    obtain ⟨h_arg_13564, hws, -⟩ := (polynomial_matrix_data_4 g τ₀).2.1 h_arg_9587 h_loc_5708
    have h := ((h_loc_17036 g M 𝒯 hl).1 h_arg_9587 τ₀ h_arg_13564).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((h_loc_3925 g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, h_mem_44, hconj⟩ := (adj_101 g M hM h_loc_19729).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (level_function_space M) (witt_lift_neighborhood M p') = dim (level_function_space M) (witt_lift_neighborhood M p)
    rw [((h_loc_3925 g M 𝒯 hl).2.2 p' h_mem_44.tgt).2.1, ((h_loc_3925 g M 𝒯 hl).2.2 p hp).2.1]
    exact (module_condition_2 g σ p p' u h_mem_44).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := h_inj_35
    let T : Lie g → GermExpressionBound g ⧸ trace_span_of_paired_scalars g M → Set (Set (WittCoordinateLift g)) := fun 𝔩 q =>
      {S | ∃ ρ : GermExpressionBound g, (QuotientGroup.mk ρ : GermExpressionBound g ⧸ trace_span_of_paired_scalars g M) = q ∧ S = arithmeticAction_1 ρ.1 '' mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', h_loc_17569, rfl⟩
      exact SiegelGeometry.DifferentialMatrices.arithmetic_action_image_eq_1 hL2 (hρ.trans h_loc_17569.symm) (h_loc_13734 𝔩)
    refine ((h_arg_9377 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, h_loc_5708, h_loc_2886, rfl⟩
    obtain ⟨γ, hγ⟩ := h_loc_10644 τ h_loc_5708.1
    have hα := (h2 γ).1
    obtain ⟨h_arg_9587, h_mem_803⟩ := (group_module_condition_3 g _ hα).1 𝔥
    obtain ⟨-, h_arg_8337, hτ⟩ := (group_module_condition_3 g _ hα).2.2 𝔥 h_arg_9587 h_mem_803
    obtain ⟨-, -, h_loc_21404, h_loc_5635, -⟩ := hτ τ h_loc_5708.1
    have h_loc_21404 := h_loc_21404 h_loc_5708
    obtain ⟨h_arg_7746, h_loc_573, -⟩ := (polynomial_matrix_data_4 g _).2.1 h_arg_9587 h_loc_21404
    have hws := ((polynomial_matrix_data_4 g τ).2.1 𝔥 h_loc_5708).2.1
    have hact : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext (h1 γ.1)
    have h_loc_17313 : exists_uniform_specialization_bounds h_arg_9587 = arithmeticAction_1 γ.1 '' exists_uniform_specialization_bounds 𝔥 := by rw [h_loc_573, ← h_loc_5635, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨h_arg_9587, ⟨h_arg_8337 γ rfl N h_loc_2886, _, by rw [← h1]; exact hγ, h_arg_7746⟩, _, γ⁻¹, rfl, ?_⟩
    rw [h_loc_17313]
    exact SiegelGeometry.DifferentialMatrices.inverse_action_image_relation hL2 hnormal γ (h_loc_13734 𝔥)
