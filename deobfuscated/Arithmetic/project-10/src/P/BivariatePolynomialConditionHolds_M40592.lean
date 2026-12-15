module
public import P.MeasurableSetFundamentalDomain_M27272
public import P.ModularCosetMassEstimate_M84243

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private theorem exists_primitive_bottom_row_section :
    ∃ S : Set SL(2, ℤ), (∀ γ ∈ S, ∀ γ' ∈ S, γ 1 = γ' 1 → γ = γ') ∧
      ∀ c d : ℤ, IsCoprime c d → ∃ γ ∈ S, γ 1 0 = c ∧ γ 1 1 = d := by
  classical
  let pick : (Fin 2 → ℤ) → SL(2, ℤ) := fun r =>
    if h : ∃ γ : SL(2, ℤ), γ 1 = r then h.choose else 1
  have h_mem_2091 : ∀ γ : SL(2, ℤ), pick (γ 1) 1 = γ 1 := by
    intro γ
    have h : ∃ γ' : SL(2, ℤ), γ' 1 = γ 1 := ⟨γ, rfl⟩
    simp only [pick, dite_eq_left_of_eq_true (eq_true h)]
    exact h.choose_spec
  refine ⟨{γ | pick (γ 1) = γ}, fun γ hγ γ' hγ' h => ?_, fun c d hcd => ?_⟩
  · calc γ = pick (γ 1) := hγ.symm
      _ = pick (γ' 1) := by rw [h]
      _ = γ' := hγ'
  · obtain ⟨γ₀, -, h_loc_18427⟩ := ModularGroup.bottom_row_surj (R := ℤ)
      (show ![c, d] ∈ {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} by simpa using hcd)
    refine ⟨pick (γ₀ 1), ?_, ?_, ?_⟩
    · show pick (pick (γ₀ 1) 1) = pick (γ₀ 1)
      rw [h_mem_2091]
    · rw [h_mem_2091]
      simpa using congrFun h_loc_18427 0
    · rw [h_mem_2091]
      simpa using congrFun h_loc_18427 1

private theorem upper_half_plane_mass_mono (g : ℍ → ℂ) {s t : Set ℍ} (h : s ⊆ t) : upper_half_plane_mass g s ≤ upper_half_plane_mass g t :=
  lintegral_mono_set (Set.image_mono h)

private theorem half_le_im_of_mem_fd {τ : ℍ} (hτ : τ ∈ ModularGroup.fd) : 1 / 2 ≤ τ.im := by
  obtain ⟨h1, h2⟩ := hτ
  have has_fderiv_at_im_of_has_deriv_at := τ.im_pos
  simp only [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im] at h1
  have twisted_real_part_cosine_bound : τ.re * τ.re ≤ 1 / 4 := by
    rw [← abs_mul_abs_self]
    nlinarith [abs_nonneg τ.re]
  nlinarith

theorem bivariate_polynomial_condition_holds : field_approximation_error_of_effective_vojta := by
  classical
  intro h_loc_12429 h_arg_11905 M f hM
  obtain ⟨S, hS₁, hS₂⟩ := exists_primitive_bottom_row_section
  have : Countable SL(2, ℤ) := @Subtype.countable _ (inferInstanceAs (Countable (Fin 2 → Fin 2 → ℤ))) _
  have hf : ∀ γ ∈ Gamma0 M, (f : ℍ → ℂ) ∣[(2 : ℤ)] γ = f := by
    intro γ hγ
    ext τ
    rw [ModularForm.SL_slash_apply, SlashInvariantForm.slash_action_eqn_SL'' f hγ, zpow_neg, mul_comm,
      ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ (denom_ne_zero _ _)), one_mul]
  have hcont : ∀ γ : SL(2, ℤ), Continuous ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) := fun γ =>
    ((CuspFormClass.holo f).slash 2 (γ : GL (Fin 2) ℝ)).continuous
  have hT : ∀ τ : ℍ, f (ModularGroup.T • τ) = f τ := by
    intro τ
    have h_loc_11827 : ModularGroup.T ∈ Gamma0 M := Gamma0_mem.2 (by simp [ModularGroup.T])
    rw [SlashInvariantForm.slash_action_eqn_SL'' f h_loc_11827]
    simp [denom, ModularGroup.coe_T]
  let A : Set ℍ := ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}
  let B : SL(2, ℤ) ⧸ Gamma0 M → ℕ × S → Set ℍ := fun σ p =>
    {τ' | (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ ∧
      ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ').im}
  let m : ℕ × S → ℝ≥0∞ := fun p => upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (p.2 : SL(2, ℤ)))
    (ModularGroup.fd ∩ {τ | ((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3) ≤ ((p.2 : SL(2, ℤ)) • τ).im})
  have h_measurable_4 : MeasurableSet A :=
    measurable_set_fundamental_domain_1.inter (measurableSet_le continuous_im.measurable measurable_const)
  have h_measurable_59 : ∀ σ p, MeasurableSet (B σ p) := by
    intro σ p
    by_cases h : (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) = σ
    · simpa [B, h] using measurable_set_im_smul_ge (((p.1 : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) p.2
    · simp [B, h]
  have hσ : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M, (M.totient * (2 * M) : ℝ≥0∞) *
      upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) A ≤
      ∑' p : ℕ × S, if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M)
        then m p else 0 := by
    intro σ
    refine (mass_le_tsum_of_indicator_bound _ _ (fun p : ℕ × S => (f : ℍ → ℂ) ∣[(2 : ℤ)] (p.2 : SL(2, ℤ)))
      (fun p => hcont _) A (B σ) h_measurable_4 (h_measurable_59 σ) fun τ hτ => ?_).trans
      (ENNReal.tsum_le_tsum fun p => ?_)
    · exact modular_coset_mass_estimate hM f hf S hS₂ σ τ
        (fun c d => h_loc_12429 M τ c d hM (half_le_im_of_mem_fd hτ.1) hτ.2)
    · by_cases h : σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M)
      · simp only [h, ↓reduceIte]
        exact upper_half_plane_mass_mono _ fun τ hτ => ⟨hτ.1.1, hτ.2.2⟩
      · simp only [h, ↓reduceIte]
        have hempty : A ∩ B σ p = ∅ := by
          ext τ
          simp [B, Ne.symm h]
        rw [hempty]
        simp [upper_half_plane_mass]
  calc (M.totient * (2 * M) : ℝ≥0∞) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
        upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M})
      = ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, (M.totient * (2 * M) : ℝ≥0∞) *
        upper_half_plane_mass ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) A := ENNReal.tsum_mul_left.symm
    _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, ∑' p : ℕ × S,
        if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) then m p else 0 :=
      ENNReal.tsum_le_tsum hσ
    _ = ∑' p : ℕ × S, ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
        if σ = (QuotientGroup.mk (p.2 : SL(2, ℤ))⁻¹ : SL(2, ℤ) ⧸ Gamma0 M) then m p else 0 :=
      ENNReal.tsum_comm
    _ = ∑' p : ℕ × S, m p := by
      congr 1
      ext p
      exact tsum_ite_eq _ _
    _ = ∑' (k : ℕ) (γ : S), m (k, γ) := ENNReal.tsum_prod'
    _ ≤ ∑' k : ℕ, 2 * upper_half_plane_mass f (exists_annihilator_mod_principal 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) :=
      ENNReal.tsum_le_tsum fun k =>
        h_arg_11905 f (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3)) S
          (CuspFormClass.holo f).continuous hT hS₁
    _ = 2 * ∑' k : ℕ, upper_half_plane_mass f (exists_annihilator_mod_principal 1 (((k : ℝ) + 1) ^ 2 / (8 * (M : ℝ) ^ 3))) :=
      ENNReal.tsum_mul_left

end Corollaries_1
