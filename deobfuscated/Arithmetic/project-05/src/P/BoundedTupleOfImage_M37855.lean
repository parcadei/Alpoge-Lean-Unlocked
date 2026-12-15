module
public import P.FractionalLinearDifference_M62941

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open Complex IntegralPolynomialModules

private def plane_complex_isometry : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := orthonormalBasisOneI.repr.symm

private theorem metric_condition_preimage {Γ : Set ℂ} (h : complex_lattice_condition Γ) :
    planar_set_condition (plane_complex_isometry ⁻¹' Γ) := by
  rcases h with ⟨a, b, c, hab, rfl⟩ | ⟨c, r, hr, rfl⟩
  · refine Or.inl ⟨a, b, c, hab, ?_⟩
    ext p
    simp [planar_region, complex_region_1, plane_complex_isometry]
  · refine Or.inr ⟨plane_complex_isometry.symm c, r, hr, ?_⟩
    ext p
    rw [Set.mem_preimage, Metric.mem_sphere, Metric.mem_sphere, ← plane_complex_isometry.dist_map,
      plane_complex_isometry.apply_symm_apply]

private theorem bounded_tuple_of_image {b : ℕ} {T : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)}
    (h : bounded_tuple_condition b (plane_complex_isometry '' T) (plane_complex_isometry ∘ p)) : bounded_tuple_condition b T p := by
  intro z hz i
  obtain ⟨t, ht, hd⟩ := h _ (Set.mem_image_of_mem _ hz) i
  exact ⟨t, ht, by rwa [Function.comp_apply, plane_complex_isometry.dist_map] at hd⟩

private theorem collinear_linear_image {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] (f : E →ₗ[ℝ] F) {s : Set E} (hs : Collinear ℝ s) : Collinear ℝ (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using collinear_empty ℝ F
  obtain ⟨v, wed_100⟩ := (collinear_iff_of_mem hp₀).1 hs
  refine (collinear_iff_of_mem (Set.mem_image_of_mem f hp₀)).2 ⟨f v, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨r, rfl⟩ := wed_100 p hp
  exact ⟨r, by simp⟩

private theorem map_noncollinear_configuration {g : ℕ} {S : Set (EuclideanSpace ℝ (Fin 2))}
    {p : Fin 20 → EuclideanSpace ℝ (Fin 2)} (h : planar_configuration_condition g S p) :
    complex_set_condition_1 (plane_complex_isometry '' S) ∧
      bounded_polynomial_configuration g (plane_complex_isometry '' S) (plane_complex_isometry ∘ p) ∧
      ¬ Collinear ℝ {(plane_complex_isometry ∘ p) 0, (plane_complex_isometry ∘ p) 1, (plane_complex_isometry ∘ p) 2} := by
  obtain ⟨hRS, ⟨hinj, hmem, hdist⟩, hcol⟩ := h
  refine ⟨?_, ⟨plane_complex_isometry.injective.comp hinj, fun i ↦ Set.mem_image_of_mem _ (hmem i),
    fun i j ↦ ?_⟩, fun hc ↦ hcol ?_⟩
  · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht⟩ := hRS z hz w hw
    exact ⟨t, by rw [← map_sub, LinearIsometryEquiv.norm_map, ← dist_eq_norm, ht]⟩
  · obtain ⟨t, ht, hd⟩ := hdist i j
    exact ⟨t, ht, by rw [Function.comp_apply, Function.comp_apply, plane_complex_isometry.dist_map, hd]⟩
  · have := collinear_linear_image plane_complex_isometry.symm.toLinearEquiv.toLinearMap hc
    simpa [Set.image_insert_eq] using this

theorem complex_metric_bound : field_global_condition := by
  intro G
  constructor
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := map_noncollinear_configuration h
    rcases hC g _ _ hR hB hcol with hN | ⟨Γ, hΓ, ⟨e, he⟩, hN⟩
    · exact Or.inl (bounded_tuple_of_image hN)
    · refine Or.inr ⟨_, metric_condition_preimage hΓ, ⟨e, fun k ↦ he k⟩, bounded_tuple_of_image ?_⟩
      intro z hz i
      refine hN z ?_ i
      obtain ⟨w, ⟨hw, h_arg_9681⟩, rfl⟩ := hz
      exact ⟨Set.mem_image_of_mem _ hw, h_arg_9681⟩
  · intro hC g S p h
    obtain ⟨hR, hB, hcol⟩ := map_noncollinear_configuration h
    rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard⟩ | hN
    · refine Or.inl ⟨_, metric_condition_preimage hΓ, ?_⟩
      rw [← plane_complex_isometry.injective.injOn.encard_image]
      refine le_trans (Set.encard_le_encard ?_) hcard
      rintro _ ⟨w, ⟨hw, h_arg_9681⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_arg_9681⟩
    · exact Or.inr (bounded_tuple_of_image hN)

theorem complex_distance_arithmetic_criterion : rational_pairing_obstruction := by
  intro G hC g S p h
  obtain ⟨hR, hB, hcol⟩ := map_noncollinear_configuration h
  rcases hC g _ _ hR hB hcol with ⟨Γ, hΓ, hcard, hN⟩ | hN
  · have hsub : plane_complex_isometry '' (S \ plane_complex_isometry ⁻¹' Γ) ⊆ plane_complex_isometry '' S \ Γ := by
      rintro _ ⟨w, ⟨hw, h_arg_9681⟩, rfl⟩
      exact ⟨Set.mem_image_of_mem _ hw, h_arg_9681⟩
    refine Or.inl ⟨_, metric_condition_preimage hΓ, ?_, bounded_tuple_of_image fun z hz i =>
      hN z (hsub hz) i⟩
    rw [← plane_complex_isometry.injective.injOn.encard_image]
    exact le_trans (Set.encard_le_encard hsub) hcard
  · exact Or.inr (bounded_tuple_of_image hN)

end Corollaries_1.NumberFieldPolynomials_4
