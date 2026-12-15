module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

theorem half_plane_mass_eq_lintegral_sq (g : ℍ → ℂ) (s : Set ℍ) :
    upper_half_plane_mass g s = ∫⁻ τ in s, ‖g τ‖ₑ ^ 2 ∂(volume.comap UpperHalfPlane.coe) := by
  have hμ : (volume : Measure ℂ).restrict (((↑) : ℍ → ℂ) '' s) =
      ((volume.comap UpperHalfPlane.coe).restrict s).map UpperHalfPlane.coe := by
    rw [← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
      ← measurableEmbedding_coe.map_comap, measurableEmbedding_coe.restrict_map,
      Set.preimage_image_eq _ measurableEmbedding_coe.injective]
  rw [upper_half_plane_mass, hμ, measurableEmbedding_coe.lintegral_map]
  simp only [ofComplex_apply]

private lemma measurable_translation_zpow (n : ℤ) : Measurable fun τ : ℍ => T ^ n • τ := by
  rw [← measurableEmbedding_coe.measurable_comp_iff]
  have h : (UpperHalfPlane.coe ∘ fun τ : ℍ => T ^ n • τ) = fun τ : ℍ => (τ : ℂ) + n :=
    funext fun τ => coe_T_zpow_smul_eq τ
  rw [h]
  exact measurable_coe.add_const _

private lemma measurable_embedding_translation_zpow (n : ℤ) :
    MeasurableEmbedding fun τ : ℍ => T ^ n • τ := by
  refine MeasurableEmbedding.of_measurable_inverse (g := fun τ : ℍ => T ^ (-n) • τ)
    (measurable_translation_zpow n) ?_ (measurable_translation_zpow (-n)) ?_
  · have : Set.range (fun τ : ℍ => T ^ n • τ) = Set.univ :=
      Set.range_eq_univ.2 fun σ => ⟨T ^ (-n) • σ, by simp [smul_smul]⟩
    rw [this]
    exact MeasurableSet.univ
  · intro τ
    simp [smul_smul]

private lemma measure_preserving_translation_zpow (n : ℤ) :
    MeasurePreserving (fun τ : ℍ => T ^ n • τ) (volume.comap UpperHalfPlane.coe)
      (volume.comap UpperHalfPlane.coe) := by
  refine ⟨measurable_translation_zpow n, ?_⟩
  ext A hA
  rw [Measure.map_apply (measurable_translation_zpow n) hA, measurableEmbedding_coe.comap_apply,
    measurableEmbedding_coe.comap_apply]
  have h_loc_4613 : ((↑) : ℍ → ℂ) '' ((fun τ : ℍ => T ^ n • τ) ⁻¹' A) =
      (fun z : ℂ => z + n) ⁻¹' (((↑) : ℍ → ℂ) '' A) := by
    ext z
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      exact ⟨T ^ n • τ, hτ, coe_T_zpow_smul_eq τ⟩
    · rintro ⟨σ, hσ, hz⟩
      have has_fderiv_at_im_of_has_deriv_at : 0 < z.im := by
        have := σ.im_pos
        rw [← coe_im, hz] at this
        simpa using this
      refine ⟨⟨z, has_fderiv_at_im_of_has_deriv_at⟩, ?_, rfl⟩
      show T ^ n • (⟨z, has_fderiv_at_im_of_has_deriv_at⟩ : ℍ) ∈ A
      have heq : T ^ n • (⟨z, has_fderiv_at_im_of_has_deriv_at⟩ : ℍ) = σ := by
        apply UpperHalfPlane.ext
        rw [coe_T_zpow_smul_eq, hz]
      rw [heq]
      exact hσ
  rw [h_loc_4613, measure_preimage_add_right]

private lemma invariant_translation_zpow (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (τ : ℍ) :
    g (T ^ n • τ) = g τ := by
  induction n using Int.induction_on generalizing τ with
  | zero => simp
  | succ k ih => rw [zpow_add_one, mul_smul, ih, hg]
  | pred k ih =>
    rw [zpow_sub_one, mul_smul, ih, ← hg (T⁻¹ • τ), smul_inv_smul]

theorem upper_half_plane_mass_translation (g : ℍ → ℂ) (hg : ∀ τ : ℍ, g (T • τ) = g τ) (n : ℤ) (s : Set ℍ) :
    upper_half_plane_mass g ((fun τ => T ^ n • τ) '' s) = upper_half_plane_mass g s := by
  rw [half_plane_mass_eq_lintegral_sq, half_plane_mass_eq_lintegral_sq,
    ← (measure_preserving_translation_zpow n).setLIntegral_comp_emb (measurable_embedding_translation_zpow n)]
  simp only [invariant_translation_zpow g hg n]

end Corollaries_1
