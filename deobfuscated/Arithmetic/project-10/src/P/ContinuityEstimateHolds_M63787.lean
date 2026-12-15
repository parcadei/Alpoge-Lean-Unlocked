module
public import P.ExistsAnnihilatorModPrincipal_M62182
public import P.TsumSlashEqTsumQuotient_M56671
public import P.HasSumSlashCuspForm_M93213
public import P.FourierMassTailBound_M62692
public import P.UpperHalfPlaneMassMono_M92595
public import P.StripMassEqSumTranslatedMasses_M58462
public import P.CuspFormSizeEqCosetMassSum_M76690

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma exp_neg_four_pi_le_eighth : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma four_mul_of_real_exp_le_half : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [exp_neg_four_pi_le_eighth])

private lemma ennreal_absorb_half {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem continuity_estimate_holds : continuous_derivative_of_chart_conditions := by
  intro h_arg_14630 h_arg_12520 M f hM
  have first_period_eq : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_loc_15594 : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (exists_annihilator_mod_principal M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := has_sum_slash_cusp_form hM f γ
    exact (h_arg_14630 _ M Y b first_period_eq hY analytic_polynomial_condition_of_special_linear hb).2
  have h_loc_6021 : ∀ Y : ℝ, exists_annihilator_mod_principal 1 Y ⊆ exists_annihilator_mod_principal M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      upper_half_plane_mass h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        upper_half_plane_mass h (exists_annihilator_mod_principal 1 Y) + upper_half_plane_mass (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (exists_annihilator_mod_principal 1 Y) := by
    intro h Y
    calc upper_half_plane_mass h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ upper_half_plane_mass h (exists_annihilator_mod_principal 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' exists_annihilator_mod_principal 1 Y) :=
          upper_half_plane_mass_mono_1 _ (truncated_domain_subset_adjacent_strips Y)
      _ ≤ _ := mass_union_le _ _ _
      _ = _ := by rw [h_arg_12520 h ModularGroup.T⁻¹ _ (measurable_image_cusp_region 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, fundamental_domain_im_ge_half hτ⟩
    refine ne_top_of_le_ne_top ?_ ((upper_half_plane_mass_mono_1 _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (h_loc_15594 _ _ hY) (upper_half_plane_mass_mono_1 _ (h_loc_6021 _)),
        ne_top_of_le_ne_top (h_loc_15594 _ _ hY) (upper_half_plane_mass_mono_1 _ (h_loc_6021 _))⟩
  have hP := cusp_form_size_eq_coset_mass_sum hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with h_loc_20177
  have h_ne_181 : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have h_loc_20834 : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal 1 Y) := by
    intro Y
    simp_rw [strip_mass_eq_sum_translated_masses _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ h_arg_12520 g γ _ (measurable_image_cusp_region 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [tsum_slash_eq_tsum_quotient f _ (fun h ↦ upper_half_plane_mass h (exists_annihilator_mod_principal 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have bounded_field_representation_one : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            upper_half_plane_mass (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (upper_half_plane_mass_mono_1 _ unit_strip_subset_adjacent_domains).trans ((mass_union_le _ _ _).trans ?_)
          rw [h_arg_12520 _ ModularGroup.T _ measurable_complex_fundamental_domain]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, tsum_slash_eq_tsum_quotient f _ (fun h ↦ upper_half_plane_mass h ModularGroup.fd)]
          exact (two_mul P).symm
  have h_loc_21773 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, analytic_polynomial_condition_of_special_linear, hb⟩ := has_sum_slash_cusp_form hM f (σ.out)⁻¹
    rw [(h_arg_14630 _ M (2 * M) b first_period_eq (by positivity) analytic_polynomial_condition_of_special_linear hb).1, (h_arg_14630 _ M 1 b first_period_eq one_pos analytic_polynomial_condition_of_special_linear hb).1]
    exact fourier_mass_tail_bound M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal 1 (2 * M)) with hX
  have h_le_8419 : X ≤ 2 * E * P := by
    have h_le_7479 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (h_loc_20834 _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal M 1) := h_loc_21773
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal 1 1)) := by
            rw [h_loc_20834 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right h_le_7479 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (exists_annihilator_mod_principal 1 (2 * M)) +
            upper_half_plane_mass (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (exists_annihilator_mod_principal 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            tsum_slash_eq_tsum_quotient f _ (fun h ↦ upper_half_plane_mass h (exists_annihilator_mod_principal 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (upper_half_plane_mass_mono_1 _ ?_).trans (mass_union_le _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact ennreal_absorb_half h_ne_181 four_mul_of_real_exp_le_half hsplit

end Corollaries_1
