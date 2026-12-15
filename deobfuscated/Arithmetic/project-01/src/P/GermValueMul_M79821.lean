import Mathlib
import P.EventuallyAndOfFieldExtensions_M17692
import P.SignedLevelActionGrowthBounds_M80857
set_option autoImplicit false

noncomputable section
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem arithmetic_action_mul_apply_1 (hL2 : nondegenerate_matrix_conditions) (γ δ : GermExpressionBound g) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) :
    arithmeticAction_1 (γ * δ).1 τ = arithmeticAction_1 γ.1 (arithmeticAction_1 δ.1 τ) := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, germ_value_mul]
  exact ((hQ _ (commuting_matrix_polynomial_relation δ).1).2 τ hτ).2.2 _ (commuting_matrix_polynomial_relation γ).1

private theorem arithmetic_action_one_eq_id (hL2 : nondegenerate_matrix_conditions) (τ : WittCoordinateLift g) : arithmeticAction_1 (1 : GermExpressionBound g).1 τ = τ := by
  obtain ⟨hact, -, bounded_field_representation_one, -⟩ := hL2 g
  rw [hact, show (1 : GermExpressionBound g).1 = 1 from rfl, extension_map_one]
  exact (bounded_field_representation_one τ).1

private theorem orbit_locus_mono {Γ : Subgroup (GermExpressionBound g)} {X Y : Set (WittCoordinateLift g)} (h : X ⊆ Y) : mem_of_iterate_smul_relation Γ X ⊆ mem_of_iterate_smul_relation Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem orbit_eq_image_orbit (hL2 : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} (hΓ : Γ.Normal) (γ : GermExpressionBound g)
    {X : Set (WittCoordinateLift g)} (hX : X ⊆ exi_130 g) : arithmeticAction_1 γ.1 '' mem_of_iterate_smul_relation Γ X = mem_of_iterate_smul_relation Γ (arithmeticAction_1 γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, arithmeticAction_1 γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmetic_action_mul_apply_1 hL2 γ s (hX hx), ← arithmetic_action_mul_apply_1 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨arithmeticAction_1 (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← arithmetic_action_mul_apply_1 hL2 γ _ (hX hx), ← arithmetic_action_mul_apply_1 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem orbit_image_eq (hL2 : nondegenerate_matrix_conditions) {Γ : Subgroup (GermExpressionBound g)} {s : GermExpressionBound g} (hs : s ∈ Γ)
    {X : Set (WittCoordinateLift g)} (hX : X ⊆ exi_130 g) : mem_of_iterate_smul_relation Γ (arithmeticAction_1 s.1 '' X) = mem_of_iterate_smul_relation Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (arithmetic_action_mul_apply_1 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), arithmeticAction_1 s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← arithmetic_action_mul_apply_1 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem lie_bounds_subset_cone (𝔥 : Lie g) : exists_uniform_specialization_bounds 𝔥 ⊆ exi_130 g := fun _ hx => hx.1

private theorem derivation_residue_set_mono {𝔥 h_arg_9587 : Lie g} (h : 𝔥 ≤ h_arg_9587) : derivation_residue_set 𝔥 ≤ derivation_residue_set h_arg_9587 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem specialization_subset {𝔥 h_arg_9587 : Lie g} (h : 𝔥 ≤ h_arg_9587) : exists_uniform_specialization_bounds 𝔥 ⊆ exists_uniform_specialization_bounds h_arg_9587 :=
  fun _ ⟨hτ, J, blo_104, hc⟩ => ⟨hτ, J, derivation_residue_set_mono h blo_104, hc⟩

private theorem exists_nonempty_specialization {Γ : Subgroup (GermExpressionBound g)} {S : Set (WittCoordinateLift g)} :
    dyadic_derivation_condition Γ S ↔ ∃ 𝔥 : Lie g, (exists_uniform_specialization_bounds 𝔥).Nonempty ∧ S = mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds 𝔥) :=
  Iff.rfl

private theorem action_image_lie_locus (hL2 : nondegenerate_matrix_conditions) (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (group_module_condition_3 : continuous_polynomial_condition_36) (γ : GermExpressionBound g) {𝔥 : Lie g}
    {τ : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ) : ∃ h_arg_9587 : Lie g, SmallRangeSequence h_arg_9587 (arithmeticAction_1 γ.1 τ) ∧ arithmeticAction_1 γ.1 '' exists_uniform_specialization_bounds 𝔥 = exists_uniform_specialization_bounds h_arg_9587 ∧
      ∀ N, subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := group_module_condition_3 g _ (commuting_matrix_polynomial_relation γ).1
  obtain ⟨h_arg_9587, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 h_arg_9587 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : arithmeticAction_1 γ.1 = upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨h_arg_9587, hadm h, ?_, hden γ rfl⟩
  rw [((polynomial_matrix_data_4 g τ).2.1 𝔥 h).2.1, ((polynomial_matrix_data_4 g _).2.1 h_arg_9587 (hadm h)).2.1, hws]

private theorem exists_small_range_lie (hL2 : nondegenerate_matrix_conditions) (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (group_module_condition_3 : continuous_polynomial_condition_36) {Γ : Subgroup (GermExpressionBound g)}
    {𝔥 : Lie g} {τ₀ p : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ₀) (hp : p ∈ mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds 𝔥)) :
    ∃ h_arg_9587 : Lie g, SmallRangeSequence h_arg_9587 p ∧ mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds 𝔥) = mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds h_arg_9587) ∧
      ∀ N, subalgebra_compatibility (𝔥 : Set (upper_half_plane_relation g ℚ)) N → subalgebra_compatibility (h_arg_9587 : Set (upper_half_plane_relation g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_arg_9587, h', h_loc_2541, hden⟩ :=
    action_image_lie_locus hL2 polynomial_matrix_data_4 group_module_condition_3 s ((((polynomial_matrix_data_4 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨h_arg_9587, h', ?_, hden⟩
  rw [← h_loc_2541, orbit_image_eq hL2 hs (lie_bounds_subset_cone 𝔥)]

private theorem exists_orbit_presentation (hL2 : nondegenerate_matrix_conditions) (polynomial_matrix_data_4 : small_range_lie_subspace_laws) (group_module_condition_3 : continuous_polynomial_condition_36) {Γ : Subgroup (GermExpressionBound g)}
    {S : Set (WittCoordinateLift g)} (hS : dyadic_derivation_condition Γ S) {p : WittCoordinateLift g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, SmallRangeSequence 𝔥 p ∧ S = mem_of_iterate_smul_relation Γ (exists_uniform_specialization_bounds 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := exists_nonempty_specialization.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨h_arg_3013, h₁, e⟩ := (polynomial_matrix_data_4 g τ).1 𝔥 hτ
  obtain ⟨h_arg_9587, h', he, -⟩ := exists_small_range_lie hL2 polynomial_matrix_data_4 group_module_condition_3 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨h_arg_9587, h', by rw [← he, e]⟩

end SiegelGeometry

open SiegelGeometry in
theorem SiegelGeometry.DifferentialMatrices.polynomial_atlas_of_system : SiegelGeometry.nondegenerate_matrix_conditions → SiegelGeometry.exponential_coordinate_list → SiegelGeometry.polynomial_continuity_condition_17 → SiegelGeometry.small_range_lie_subspace_laws → SiegelGeometry.continuous_polynomial_condition_36 → SiegelGeometry.binary_lie_comparison_property → SiegelGeometry.multivariate_polynomial_system_condition → SiegelGeometry.extension_polynomial_atlas_condition := by
  intro hL2 exponential_coordinates polynomial_continuity_10 polynomial_matrix_data_4 group_module_condition_3 hA2 h_loc_24443 g M 𝒯 hl
  have hΓ : (trace_span_of_paired_scalars g M).Normal := (hA2 g M 𝒯 hl).2.1
  have h_loc_17036 : bounded_polynomial_growth g M := (h_loc_24443 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : WittCoordinateLift g}, SmallRangeSequence 𝔥 τ → exists_uniform_specialization_bounds 𝔥 = analytic_sequence_of_auxiliary_hypotheses 𝔥 τ :=
    fun h => ((polynomial_matrix_data_4 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : WittCoordinateLift g}, SmallRangeSequence 𝔥 τ → τ ∈ exists_uniform_specialization_bounds 𝔥 :=
    fun h => (((polynomial_matrix_data_4 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : WittCoordinateLift g}, SmallRangeSequence 𝔥 τ →
      dim (level_function_space M) (mem_of_iterate_smul_relation (trace_span_of_paired_scalars g M) (exists_uniform_specialization_bounds 𝔥)) = dyadic_quadratic_valuation_bound 𝔥 τ := fun h => by
    rw [hdom h]
    exact (h_loc_17036 _ _ ((polynomial_matrix_data_4 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := exists_nonempty_specialization.1 hS
    obtain ⟨h_arg_3013, h₁, e⟩ := (polynomial_matrix_data_4 g τ).1 𝔥 hτ
    exact ⟨h_arg_3013, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact exists_nonempty_specialization.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := exists_nonempty_specialization.1 hS
    obtain ⟨h_arg_3013, h₁, e⟩ := (polynomial_matrix_data_4 g τ).1 𝔥 hτ
    obtain ⟨h_arg_9682, h₂, h_loc_2541, -⟩ := action_image_lie_locus hL2 polynomial_matrix_data_4 group_module_condition_3 γ h₁
    refine exists_nonempty_specialization.2 ⟨h_arg_9682, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, orbit_eq_image_orbit hL2 hΓ γ (lie_bounds_subset_cone h_arg_3013), h_loc_2541]
  · have hmt : SmallRangeSequence (subobject_of_weighted_submodule p) p := ((exponential_coordinates g).2.2.2.2 p hp).1
    have h_loc_11777 : ∀ 𝔥 : Lie g, SmallRangeSequence 𝔥 p → subobject_of_weighted_submodule p ≤ 𝔥 := fun 𝔥 h => ((exponential_coordinates g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ witt_lift_neighborhood M p := ⟨1, (trace_span_of_paired_scalars g M).one_mem, p, hmem hmt, (arithmetic_action_one_eq_id hL2 p).symm⟩
    have h_loc_13833 : dim (level_function_space M) (witt_lift_neighborhood M p) = sd p := hdim hmt
    refine ⟨⟨⟨exists_nonempty_specialization.2 ⟨subobject_of_weighted_submodule p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, h_loc_13833, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, h_arg_3565⟩
      obtain ⟨𝔥, h, rfl⟩ := exists_orbit_presentation hL2 polynomial_matrix_data_4 group_module_condition_3 hS h_arg_3565
      exact orbit_locus_mono (specialization_subset (h_loc_11777 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨h_arg_9587, h', he, hden⟩ := exists_small_range_lie hL2 polynomial_matrix_data_4 group_module_condition_3 h hpS
      refine ⟨h_arg_9587, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, h_loc_13833]
    · rintro ⟨𝔥, h, h_le_3771, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : analytic_sequence_of_auxiliary_hypotheses (subobject_of_weighted_submodule p) p = analytic_sequence_of_auxiliary_hypotheses 𝔥 p :=
        (((polynomial_continuity_10 g (subobject_of_weighted_submodule p) p ((polynomial_matrix_data_4 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((polynomial_matrix_data_4 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, derivation_residue_set_mono (h_loc_11777 𝔥 h) hτ.2⟩)).2 h_le_3771.le
      show mem_of_iterate_smul_relation _ (exists_uniform_specialization_bounds (subobject_of_weighted_submodule p)) = _
      rw [hdom hmt, hws, ← hdom h]
