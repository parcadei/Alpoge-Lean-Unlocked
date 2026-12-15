module

public import P.CharacterOrder_M51632
public import P.ExistsLipschitzRemainder_M18163
public import P.RankPreservingEvaluationBound_M62316
public import P.ExpGaloisSeriesEqIdealSeries_M78464
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField

private theorem exists_intermediate_field_of_subgroup {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]
    (H : Subgroup Gal(M/ℚ)) : ∃ F : IntermediateField ℚ M, distinguished_galois_subgroup F M = H := by
  refine ⟨IntermediateField.fixedField H, ?_⟩
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField H]
  ext σ
  change (∀ x : IntermediateField.fixedField H,
      σ (algebraMap (IntermediateField.fixedField H) M x) =
        algebraMap (IntermediateField.fixedField H) M x) ↔
    σ ∈ _root_.fixingSubgroup Gal(M/ℚ) ((IntermediateField.fixedField H : IntermediateField ℚ M) : Set M)
  rw [mem_fixingSubgroup_iff]
  constructor
  · intro h y hy
    exact h ⟨y, hy⟩
  · intro h x
    exact h x x.2

private theorem ideal_series_zero_at_one {K : Type} [Field K] [NumberField K] (c : IdealCharacterData K) {ξ f : ℂ → ℂ}
    (h_diff_10 : Differentiable ℂ ξ)
    (h_loc_10689 : ∀ s : ℂ, 1 < s.re → ξ s = s * (s - 1) * c.ideal_character_series s * c.ideal_character_series_1 s)
    (h_loc_13027 : ξ 1 = 0) (hfd : Differentiable ℂ f)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * c.ideal_character_series_1 s) :
    f 1 = 0 := by
  have h_loc_1853 : Differentiable ℂ fun s => (c.ideal_character_series s)⁻¹ := by
    have h : (fun s => (c.ideal_character_series s)⁻¹) = fun s =>
        ((Complex.Gammaℝ s)⁻¹) ^ (NumberField.InfinitePlace.nrRealPlaces K - c.real_places.card) *
          ((Complex.Gammaℝ (s + 1))⁻¹) ^ c.real_places.card *
          ((Complex.Gammaℂ s)⁻¹) ^ NumberField.InfinitePlace.nrComplexPlaces K := by
      funext s
      simp only [IdealCharacterData.ideal_character_series, mul_inv, inv_pow]
    rw [h]
    have h1 : Differentiable ℂ fun s : ℂ => (Complex.Gammaℝ (s + 1))⁻¹ :=
      Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const 1)
    exact ((Complex.differentiable_Gammaℝ_inv.pow _).mul (h1.pow _)).mul
      (Complex.differentiable_Gammaℂ_inv.pow _)
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  set g : ℂ → ℂ := fun s => ξ s * (s⁻¹ * (c.ideal_character_series s)⁻¹) with hg
  have hgd : DifferentiableOn ℂ g U := by
    intro z hz
    have h_loc_8439 : z ≠ 0 := by
      rintro rfl
      simp [hU] at hz
    exact ((h_diff_10 z).mul ((differentiableAt_id.inv h_loc_8439).mul (h_loc_1853 z))).differentiableWithinAt
  have hV : {s : ℂ | 1 < s.re} ∈ nhds (2 : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
  have hfg : Set.EqOn f g U := by
    refine (hfd.differentiableOn.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      (hgd.analyticOnNhd hUo) (convex_halfSpace_re_gt 0).isPreconnected
      (show (2 : ℂ) ∈ U by simp [hU]) ?_
    filter_upwards [hV] with s hs
    have hs' : 1 < s.re := hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      norm_num at hs'
    have hΓ : c.ideal_character_series s ≠ 0 := by
      simp only [IdealCharacterData.ideal_character_series]
      refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)
      · exact Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
      · rw [← Complex.Gammaℝ_mul_Gammaℝ_add_one]
        exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith))
          (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
    rw [hfeq s hs']
    show (s - 1) * c.ideal_character_series_1 s = ξ s * (s⁻¹ * (c.ideal_character_series s)⁻¹)
    rw [h_loc_10689 s hs', show s * (s - 1) * c.ideal_character_series s * c.ideal_character_series_1 s * (s⁻¹ * (c.ideal_character_series s)⁻¹)
      = (s * s⁻¹) * (c.ideal_character_series s * (c.ideal_character_series s)⁻¹) * ((s - 1) * c.ideal_character_series_1 s) by ring,
      mul_inv_cancel₀ hs0, mul_inv_cancel₀ hΓ, one_mul, one_mul]
  rw [hfg (show (1 : ℂ) ∈ U by simp [hU])]
  simp only [hg, h_loc_13027, zero_mul]

private theorem exists_entire_extension_of_growth {f L : ℂ → ℂ} (hfd : Differentiable ℂ f) (hf1 : f 1 = 0)
    (hfeq : ∀ s : ℂ, 1 < s.re → f s = (s - 1) * L s) {C B : ℝ}
    (hfb : ∀ s : ℂ, -1 / 2 ≤ s.re → ‖f s‖ ≤ C * (1 + ‖s‖) ^ B) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ s : ℂ, 1 < s.re → F s = L s) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  have h_diff_80 : Differentiable ℂ (dslope f 1) :=
    differentiableOn_univ.mp
      ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hfd.differentiableOn)
  have com_102 : ∀ s : ℂ, s ≠ 1 → dslope f 1 s = f s / (s - 1) := by
    intro s hs
    rw [dslope_of_ne f hs, slope_def_field, hf1, sub_zero]
  obtain ⟨M0, first_period_eq⟩ :=
    (isCompact_closedBall (1 : ℂ) 1).exists_bound_of_continuousOn h_diff_80.continuous.continuousOn
  refine ⟨dslope f 1, h_diff_80, fun s hs => ?_, max C 0 + max M0 0, max B 0, fun s hs => ?_⟩
  · have hs1 : s ≠ 1 := by
      rintro rfl
      simp at hs
    rw [com_102 s hs1, hfeq s hs]
    exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs1)
  · have hx1 : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg s)
    have hX : (1 : ℝ) ≤ (1 + ‖s‖) ^ max B 0 := Real.one_le_rpow hx1 (le_max_right B 0)
    have hXB : (1 + ‖s‖) ^ B ≤ (1 + ‖s‖) ^ max B 0 :=
      Real.rpow_le_rpow_of_exponent_le hx1 (le_max_left B 0)
    have hpos : 0 ≤ (1 + ‖s‖) ^ B := Real.rpow_nonneg (by linarith) B
    have analytic_geometry := le_max_right C 0
    have hM := le_max_right M0 0
    by_cases hd : ‖s - 1‖ ≤ 1
    · have hb := first_period_eq s (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hd)
      nlinarith [le_max_left M0 0, mul_nonneg hM (sub_nonneg.mpr hX),
        mul_nonneg analytic_geometry (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]
    · push_neg at hd
      have hs1 : s ≠ 1 := by
        rintro rfl
        norm_num at hd
      have hb : ‖dslope f 1 s‖ ≤ ‖f s‖ := by
        rw [com_102 s hs1, norm_div]
        exact div_le_self (norm_nonneg _) hd.le
      have hf := hfb s hs
      nlinarith [mul_le_mul_of_nonneg_right (le_max_left C 0) hpos,
        mul_le_mul_of_nonneg_left hXB analytic_geometry,
        mul_nonneg hM (by linarith : (0 : ℝ) ≤ (1 + ‖s‖) ^ max B 0)]

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem exists_galois_series_extension (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (H : Subgroup Gal(M/ℚ))
    (ψ : H →* ℂˣ) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
      (∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) s)) ∧
      ∃ C B : ℝ, ∀ s : ℂ, -1 / 2 ≤ s.re → ‖F s‖ ≤ C * (1 + ‖s‖) ^ B := by
  classical
  obtain ⟨fixed_subfield, rfl⟩ := exists_intermediate_field_of_subgroup H
  let e : Gal(M/fixed_subfield) →* distinguished_galois_subgroup fixed_subfield M :=
    { toFun := fun σ => ⟨σ.restrictScalars ℚ, fun x => σ.commutes x⟩
      map_one' := Subtype.ext (AlgEquiv.ext fun _ => rfl)
      map_mul' := fun _ _ => Subtype.ext (AlgEquiv.ext fun _ => rfl) }
  set ψ' : Gal(M/fixed_subfield) →* ℂˣ := ψ.comp e
  have he : ∀ h : distinguished_galois_subgroup fixed_subfield M, e (distinguished_automorphism h) = h :=
    fun h => Subtype.ext (AlgEquiv.ext fun _ => rfl)
  have hind : subgroup_character_value_1 (distinguished_galois_subgroup fixed_subfield M) ψ = induced_function_condition (distinguished_galois_subgroup fixed_subfield M) (subgroup_character_sum fun g => (ψ' g : ℂ)) := by
    funext g
    unfold subgroup_character_value_1
    congr 1
  obtain ⟨c, hc, -⟩ := hR fixed_subfield M ψ'
  have hrc : is_compatible_ideal_character ψ' c := hc
  have hL : ∀ s : ℂ, 1 < s.re →
      Complex.exp (galois_series (subgroup_character_value_1 (distinguished_galois_subgroup fixed_subfield M) ψ) s) = c.ideal_character_series_1 s := by
    intro s hs
    rw [hind, FiniteModularConfigurations.galois_series_of_one_lt_re (fun g => (ψ' g : ℂ)) hs]
    exact FiniteModularConfigurations.exp_galois_series_eq_ideal_series ψ' c hrc hs
  obtain ⟨⟨ξ, h_diff_10, h_loc_10689, h_ne_zero_246⟩, f, hfd, hfeq, C, B, hfb⟩ := hH fixed_subfield c
  by_cases hψ : ψ = 1
  · refine ⟨f, hfd, fun s hs => ?_, C, B, hfb⟩
    rw [hfeq s hs, hL s hs, character_order, if_pos hψ, pow_one]
  · have hnp : ¬ c.ideal_character_condition := by
      intro hP
      apply hψ
      have h1 := character_eq_one_of_principal ψ' c hrc hP
      refine MonoidHom.ext fun h => ?_
      have h2 : ψ' (distinguished_automorphism h) = 1 := by rw [h1]; rfl
      rw [MonoidHom.one_apply, ← he h]
      exact h2
    have hf1 := ideal_series_zero_at_one c h_diff_10 h_loc_10689 (h_ne_zero_246 hnp).1 hfd hfeq
    obtain ⟨F, h_diff_80, h_lt_1145, C', B', h_ne_zero_193⟩ := exists_entire_extension_of_growth hfd hf1 hfeq hfb
    refine ⟨F, h_diff_80, fun s hs => ?_, C', B', h_ne_zero_193⟩
    rw [h_lt_1145 s hs, hL s hs, character_order, if_neg hψ, pow_zero, one_mul]

end ExtendedRiemannHypothesis_1.ideal_growth_bound
