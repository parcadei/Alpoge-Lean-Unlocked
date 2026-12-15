module
public import P.ExistsAnnihilatorModPrincipal_M62182

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma coe_image_upper_half_plane (p : ℂ → Prop) :
    ((↑) : ℍ → ℂ) '' {τ : ℍ | p τ} = {z : ℂ | 0 < z.im ∧ p z} := by
  ext z
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    exact ⟨τ.im_pos, hτ⟩
  · rintro ⟨hz, hp⟩
    exact ⟨⟨z, hz⟩, hp, rfl⟩

theorem measurable_image_cusp_region (h Y : ℝ) :
    MeasurableSet (((↑) : ℍ → ℂ) '' exists_annihilator_mod_principal h Y) := by
  have e := coe_image_upper_half_plane (fun z : ℂ ↦ 0 ≤ z.re ∧ z.re < h ∧ Y ≤ z.im)
  simp only [UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at e
  rw [exists_annihilator_mod_principal, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_lt Complex.continuous_re.measurable measurable_const).inter
        (measurableSet_le measurable_const Complex.continuous_im.measurable)))

theorem measurable_complex_fundamental_domain : MeasurableSet (((↑) : ℍ → ℂ) '' ModularGroup.fd) := by
  have e := coe_image_upper_half_plane (fun z : ℂ ↦ 1 ≤ Complex.normSq z ∧ |z.re| ≤ 1 / 2)
  simp only [UpperHalfPlane.coe_re] at e
  rw [ModularGroup.fd, e]
  refine (measurableSet_lt measurable_const Complex.continuous_im.measurable).inter
    ((measurableSet_le measurable_const Complex.continuous_normSq.measurable).inter
      (measurableSet_le (continuous_abs.comp Complex.continuous_re).measurable measurable_const))

theorem upper_half_plane_mass_mono_1 (g : ℍ → ℂ) {s t : Set ℍ} (hst : s ⊆ t) : upper_half_plane_mass g s ≤ upper_half_plane_mass g t :=
  lintegral_mono_set (Set.image_mono hst)

theorem mass_union_le (g : ℍ → ℂ) (s t : Set ℍ) :
    upper_half_plane_mass g (s ∪ t) ≤ upper_half_plane_mass g s + upper_half_plane_mass g t := by
  unfold upper_half_plane_mass
  rw [Set.image_union]
  exact lintegral_union_le _ _ _

theorem truncated_domain_subset_adjacent_strips (Y : ℝ) :
    ModularGroup.fd ∩ {τ | Y ≤ τ.im} ⊆
      exists_annihilator_mod_principal 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' exists_annihilator_mod_principal 1 Y := by
  rintro τ ⟨⟨-, twisted_real_part_cosine_bound⟩, (hY : Y ≤ τ.im)⟩
  rw [abs_le] at twisted_real_part_cosine_bound
  rcases le_or_gt 0 τ.re with h0 | h0
  · exact Or.inl ⟨h0, by linarith, hY⟩
  · refine Or.inr ⟨ModularGroup.T • τ, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩ <;>
        simp only [ModularGroup.re_T_smul, ModularGroup.im_T_smul] <;> linarith
    · simp only [inv_smul_smul]

theorem fundamental_domain_im_ge_half : ModularGroup.fd ⊆ {τ | 1 / 2 ≤ τ.im} := by
  intro τ hτ
  have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
  have hpos := τ.im_pos
  show 1 / 2 ≤ τ.im
  nlinarith

theorem unit_strip_subset_adjacent_domains : exists_annihilator_mod_principal 1 1 ⊆ ModularGroup.fd ∪ (fun τ ↦ ModularGroup.T • τ) '' ModularGroup.fd := by
  rintro τ ⟨h0, h1, has_fderiv_at_im_of_has_deriv_at⟩
  rcases le_or_gt τ.re (1 / 2) with hh | hh
  · refine Or.inl ⟨?_, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
      nlinarith
    · rw [abs_le]
      constructor <;> linarith
  · refine Or.inr ⟨ModularGroup.T⁻¹ • τ, ⟨?_, ?_⟩, ?_⟩
    · rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
        ModularGroup.re_T_inv_smul, ModularGroup.im_T_inv_smul]
      nlinarith
    · rw [ModularGroup.re_T_inv_smul, abs_le]
      constructor <;> linarith
    · simp only [smul_inv_smul]

end Corollaries_1
