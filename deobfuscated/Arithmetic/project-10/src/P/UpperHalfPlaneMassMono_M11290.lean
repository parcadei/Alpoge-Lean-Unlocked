module
public import P.HalfPlaneMassEqLintegralSq_M46126
public import P.VolumeIunionFdBoundaryEqZero_M45665
public import P.EncardFdTranslatesLe_M19119
public import P.MeasureCoverMultiplicityBound_M04425

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma continuous_modular_action (δ : SL(2, ℤ)) : Continuous fun τ : ℍ => δ • τ := by
  simp_rw [ModularGroup.sl_moeb]
  exact continuous_const_smul _

private lemma measurable_set_smul_fd (δ : SL(2, ℤ)) :
    MeasurableSet ((fun τ : ℍ => δ • τ) '' fd) := by
  have : (fun τ : ℍ => δ • τ) '' fd = (fun τ : ℍ => δ⁻¹ • τ) ⁻¹' fd := by
    ext τ
    constructor
    · rintro ⟨w, hw, rfl⟩
      simpa [smul_smul] using hw
    · intro hτ
      exact ⟨δ⁻¹ • τ, hτ, by simp [smul_smul]⟩
  rw [this]
  exact (continuous_modular_action δ⁻¹).measurable isClosed_fd.measurableSet

private lemma measurable_cusp_region (h Y : ℝ) : MeasurableSet (exists_annihilator_mod_principal h Y) := by
  have twisted_real_part_cosine_bound : Measurable fun τ : ℍ => τ.re := UpperHalfPlane.continuous_re.measurable
  have has_fderiv_at_im_of_has_deriv_at : Measurable fun τ : ℍ => τ.im := UpperHalfPlane.continuous_im.measurable
  exact (measurableSet_le measurable_const twisted_real_part_cosine_bound).inter
    ((measurableSet_lt twisted_real_part_cosine_bound measurable_const).inter (measurableSet_le measurable_const has_fderiv_at_im_of_has_deriv_at))

private instance inst_countable_integral_special_linear : Countable SL(2, ℤ) :=
  have : Countable (Matrix (Fin 2) (Fin 2) ℤ) := inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))
  Subtype.countable

private lemma upper_half_plane_mass_mono_1 (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : upper_half_plane_mass g s ≤ upper_half_plane_mass g t :=
  lintegral_mono_set (Set.image_mono h)

private lemma upper_half_plane_mass_iunion_le (g : ℍ → ℂ) (A : ℤ → Set ℍ) :
    upper_half_plane_mass g (⋃ n, A n) ≤ ∑' n, upper_half_plane_mass g (A n) := by
  unfold upper_half_plane_mass
  rw [Set.image_iUnion]
  exact lintegral_iUnion_le _ _

private lemma translate_slice_subset_cusp_strip (γ : SL(2, ℤ)) (Y : ℝ) (n : ℤ) :
    (fun τ : ℍ => T ^ (-n) • τ) ''
        ((fun τ : ℍ => γ • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩ {τ | ⌊τ.re⌋ = n}) ⊆
      (fun τ : ℍ => (T ^ (-n) * γ) • τ) '' fd ∩ exists_annihilator_mod_principal 1 Y := by
  rintro _ ⟨_, ⟨⟨⟨w, hw, rfl⟩, hY⟩, hn⟩, rfl⟩
  replace hY : Y ≤ (γ • w).im := hY
  replace hn : ⌊(γ • w).re⌋ = n := hn
  refine ⟨⟨w, hw, by simp [mul_smul]⟩, ?_, ?_, ?_⟩
  · rw [re_T_zpow_smul]
    have := Int.floor_le (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [re_T_zpow_smul]
    have := Int.lt_floor_add_one (γ • w).re
    rw [hn] at this
    push_cast
    linarith
  · rw [im_T_zpow_smul]
    exact hY

theorem derivative_condition_of_continuous_measure : continuous_derivative_bound_2 := by
  intro submodule_integrality g Y s hg hT hs
  set C : s × ℤ → Set ℍ := fun p =>
    (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd ∩ exists_annihilator_mod_principal 1 Y with h_loc_13171
  have h_loc_5629 : ∀ γ : s, upper_half_plane_mass (g ∣[(2 : ℤ)] (γ : SL(2, ℤ)))
      (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ≤ ∑' n : ℤ, upper_half_plane_mass g (C (γ, n)) := by
    intro γ
    have hclosed : IsClosed (fd ∩ {τ : ℍ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) :=
      isClosed_fd.inter (isClosed_le continuous_const
        (UpperHalfPlane.continuous_im.comp (continuous_modular_action _)))
    rw [submodule_integrality g γ _ (measurableEmbedding_coe.measurableSet_image.mpr hclosed.measurableSet)]
    have hcover : (fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im}) ⊆
        ⋃ n : ℤ, ((fun τ : ℍ => (γ : SL(2, ℤ)) • τ) '' fd ∩ {τ | Y ≤ τ.im} ∩
          {τ | ⌊τ.re⌋ = n}) := by
      rintro _ ⟨w, ⟨hw, hY⟩, rfl⟩
      exact Set.mem_iUnion.mpr ⟨⌊((γ : SL(2, ℤ)) • w).re⌋, ⟨⟨w, hw, rfl⟩, hY⟩, rfl⟩
    refine (upper_half_plane_mass_mono_1 g hcover).trans ((upper_half_plane_mass_iunion_le g _).trans (ENNReal.tsum_le_tsum ?_))
    intro n
    rw [← upper_half_plane_mass_translation g hT (-n)]
    exact upper_half_plane_mass_mono_1 g (translate_slice_subset_cusp_strip _ Y n)
  set ν : Measure ℍ := volume.comap UpperHalfPlane.coe
  have hf : AEMeasurable (fun τ : ℍ => ‖g τ‖ₑ ^ 2) ν :=
    (hg.measurable.enorm.pow_const 2).aemeasurable
  have mem_of_coeff_mem : ∀ p, MeasurableSet (C p) := fun p =>
    (measurable_set_smul_fd _).inter (measurable_cusp_region 1 Y)
  have hCS : ∀ p, C p ⊆ exists_annihilator_mod_principal 1 Y := fun p => Set.inter_subset_right
  have hae : ∀ᵐ τ ∂ν, {p | τ ∈ C p}.encard ≤ (2 : ℕ) := by
    have h0 := volume_iunion_fd_boundary_eq_zero
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with τ hτ
    refine (Set.encard_le_encard fun p hp => hp.1).trans ?_
    exact_mod_cast encard_fd_translates_le s hs τ hτ
  have over_object := measure_cover_multiplicity_bound hf (measurable_cusp_region 1 Y) mem_of_coeff_mem hCS 2 hae
  calc ∑' γ : s, upper_half_plane_mass (g ∣[(2 : ℤ)] (γ : SL(2, ℤ))) (fd ∩ {τ | Y ≤ ((γ : SL(2, ℤ)) • τ).im})
      ≤ ∑' γ : s, ∑' n : ℤ, upper_half_plane_mass g (C (γ, n)) := ENNReal.tsum_le_tsum h_loc_5629
    _ = ∑' p : s × ℤ, upper_half_plane_mass g (C p) := ENNReal.tsum_prod.symm
    _ ≤ 2 * upper_half_plane_mass g (exists_annihilator_mod_principal 1 Y) := by
      simp only [half_plane_mass_eq_lintegral_sq]
      exact_mod_cast over_object

end Corollaries_1
