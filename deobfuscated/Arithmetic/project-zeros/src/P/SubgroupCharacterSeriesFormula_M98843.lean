module

public import P.CharacterOrder_M51632
public import P.ExistsLipschitzRemainder_M18163
public import P.GaloisSubgroupFixedField_M56011
public import P.RankPreservingEvaluationBound_M62316
public import P.ExpGaloisSeriesEqIdealSeries_M78464
public import P.GaloisEmbeddingApply_M18694
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

namespace ExtendedRiemannHypothesis_1.ideal_growth_bound

open NumberField NumberField.InfinitePlace Complex IntermediateField

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem eq_on_half_plane_of_eq_on_smaller {Ξ R : ℂ → ℂ} (h_loc_23822 : Differentiable ℂ Ξ)
    (hR : DifferentiableOn ℂ R {s : ℂ | 0 < s.re}) (h : ∀ s : ℂ, 1 < s.re → Ξ s = R s) :
    ∀ s : ℂ, 0 < s.re → Ξ s = R s := by
  have hU : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hA := h_loc_23822.differentiableOn.analyticOnNhd hU
  have hB := hR.analyticOnNhd hU
  have hconv : IsPreconnected {s : ℂ | 0 < s.re} := (convex_halfSpace_re_gt (r := 0)).isPreconnected
  have h2 : (2:ℂ) ∈ {s : ℂ | 0 < s.re} := by
    show (0:ℝ) < (2:ℂ).re
    norm_num
  have hO : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have exi_115 : Ξ =ᶠ[nhds (2:ℂ)] R := by
    filter_upwards [hO.mem_nhds (show (1:ℝ) < (2:ℂ).re by norm_num)] with s hs using h s hs
  intro s hs
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconv h2 exi_115 hs

theorem differentiable_gamma_completion (F : ℂ → ℂ) (hF : Differentiable ℂ F) (e a b : ℕ) :
    DifferentiableOn ℂ (fun s => s ^ e * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s)
      {s : ℂ | 0 < s.re} := by
  have hG : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ Gammaℝ z := by
    intro z hz
    have h : DifferentiableAt ℂ (fun s => ((Gammaℝ s)⁻¹)⁻¹) z :=
      (differentiable_Gammaℝ_inv z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))
    simpa only [inv_inv] using h
  intro s hs
  have hs' : 0 < s.re := hs
  have h1 : 0 < (s + 1).re := by
    rw [Complex.add_re, Complex.one_re]
    linarith
  have continuous_matrix_eq : DifferentiableAt ℂ (fun z => Gammaℝ (z + 1)) s :=
    (hG _ h1).comp s (differentiableAt_id.add_const 1)
  refine DifferentiableAt.differentiableWithinAt ?_
  exact (((differentiableAt_id.pow e).mul ((hG s hs').pow a)).mul (continuous_matrix_eq.pow b)).mul (hF s)

theorem subgroup_character_series_formula (hH : ideal_character_series_continuation) (hR : dirichlet_series_condition_1) (H : Subgroup Gal(M/ℚ)) (ψ : H →* ℂˣ) (F : ℂ → ℂ) (hF : Differentiable ℂ F)
    (h_monic_44 : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * Complex.exp (galois_series (subgroup_character_value_1 H ψ) s))
    (φ : M →+* ℂ) (τ : Gal(M/ℚ)) (hτ : ComplexEmbedding.IsConj φ τ) :
    ∃ a b : ℕ, (a : ℂ) = (subgroup_character_value_1 H ψ 1 + subgroup_character_value_1 H ψ τ) / 2 ∧
      (b : ℂ) = (subgroup_character_value_1 H ψ 1 - subgroup_character_value_1 H ψ τ) / 2 ∧
      ∃ Ξ : ℂ → ℂ, Differentiable ℂ Ξ ∧ ∀ s : ℂ, 0 < s.re →
        Ξ s = s ^ character_order ψ * Gammaℝ s ^ a * Gammaℝ (s + 1) ^ b * F s := by
  classical
  obtain ⟨c, h_loc_24499, hcR⟩ := hR (fixedField H) M (FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ)
  have hind : subgroup_character_value_1 H ψ =
      subgroup_character_value_1 (distinguished_galois_subgroup (fixedField H) M) (restrict_galois_character_1 (FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ)) := by
    rw [FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character_induction]
    rfl
  obtain ⟨ha, hb⟩ := FiniteModularConfigurations.archimedean_place_count (FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ) c hcR φ τ hτ
  refine ⟨nrRealPlaces (fixedField H) - c.real_places.card + nrComplexPlaces (fixedField H),
    c.real_places.card + nrComplexPlaces (fixedField H), by rw [hind]; exact ha,
    by rw [hind]; exact hb, ?_⟩
  have local_measure_eq : ∀ s : ℂ, 1 < s.re → F s = (s - 1) ^ character_order ψ * c.ideal_character_series_1 s := by
    intro s hs
    rw [h_monic_44 s hs, FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character_induction,
      FiniteModularConfigurations.galois_series_of_one_lt_re (K := fixedField H) (fun g => (FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ g : ℂ)) hs,
      FiniteModularConfigurations.exp_galois_series_eq_ideal_series (FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ) c h_loc_24499 hs]
  have hG : ∀ s : ℂ, c.ideal_character_series s =
      Gammaℝ s ^ (nrRealPlaces (fixedField H) - c.real_places.card + nrComplexPlaces (fixedField H)) *
        Gammaℝ (s + 1) ^ (c.real_places.card + nrComplexPlaces (fixedField H)) := by
    intro s
    unfold IdealCharacterData.ideal_character_series
    rw [← Gammaℝ_mul_Gammaℝ_add_one, mul_pow, pow_add, pow_add]
    ring
  obtain ⟨⟨ξ, h_diff_10, h_loc_22751, h_ne_zero_246⟩, -⟩ := hH (fixedField H) c
  refine ⟨if ψ = 1 then ξ else dslope (dslope ξ 0) 1, ?_, ?_⟩
  · split_ifs
    · exact h_diff_10
    · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
        Filter.univ_mem).mpr h_diff_10.differentiableOn
      have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
        Filter.univ_mem).mpr h0
      exact differentiableOn_univ.mp h1
  · refine eq_on_half_plane_of_eq_on_smaller ?_ (differentiable_gamma_completion F hF _ _ _) ?_
    · split_ifs
      · exact h_diff_10
      · have h0 := (Complex.differentiableOn_dslope (f := ξ) (c := 0) (s := Set.univ)
          Filter.univ_mem).mpr h_diff_10.differentiableOn
        have h1 := (Complex.differentiableOn_dslope (f := dslope ξ 0) (c := 1) (s := Set.univ)
          Filter.univ_mem).mpr h0
        exact differentiableOn_univ.mp h1
    intro s hs
    have hs0 : s ≠ 0 := by
      intro h; rw [h, Complex.zero_re] at hs; linarith
    have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hs; linarith
    have h_ne_zero_630 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    by_cases hψ : ψ = 1
    · have he : character_order ψ = 1 := by simp [character_order, hψ]
      rw [if_pos hψ, h_loc_22751 s hs, local_measure_eq s hs, hG s, he]
      ring
    · have he : character_order ψ = 0 := by simp [character_order, hψ]
      have hψ' : FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character H ψ ≠ 1 := by
        intro h'
        apply hψ
        refine MonoidHom.ext fun x => ?_
        have := DFunLike.congr_fun h' ((FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_galois_equiv_subgroup H).symm x)
        simpa [FiniteModularConfigurations.padic_abelian_variety_condition.fixed_field_character] using this
      have hP : ¬ c.ideal_character_condition := fun   hP => hψ' (character_eq_one_of_principal _ c h_loc_24499 hP)
      obtain ⟨h_loc_13027, h_arg_3673⟩ := h_ne_zero_246 hP
      rw [if_neg hψ, dslope_of_ne _ hs1, slope_def_field, dslope_of_ne _ hs0, dslope_of_ne _ one_ne_zero,
        slope_def_field, slope_def_field, h_loc_13027, h_arg_3673, h_loc_22751 s hs, local_measure_eq s hs, hG s, he]
      field_simp
      ring

end ExtendedRiemannHypothesis_1.ideal_growth_bound
