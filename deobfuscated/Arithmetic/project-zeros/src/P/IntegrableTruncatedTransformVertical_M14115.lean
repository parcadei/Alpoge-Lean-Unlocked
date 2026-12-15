module

public import P.ExistsUniformTruncatedTransformDecay_M24973
public import P.DifferentiableTruncatedTransform_M09522
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteProductMeasure

open Complex MeasureTheory ExtendedRiemannHypothesis_1.DifferentiableMeasure_1

theorem integrable_truncated_transform_vertical {G : Type*} [Group G] [Fintype G] {T : ℝ} (hT : 0 < T)
    {F : G → ℝ → ℝ} (hF : analytic_on_domain_1 T F) (σ : G) (c : ℝ) :
    Integrable fun t : ℝ => truncated_complex_transform T F σ (c + t * I) := by
  have hbound : ∀ τ, ∃ M, ∀ u ∈ Set.Icc 0 T, |F τ u| ≤ M := fun τ => by
    obtain ⟨_, hbv, _⟩ := hF τ
    refine ⟨|F τ 0| + (eVariationOn (F τ) (Set.Icc 0 T)).toReal, fun u hu => ?_⟩
    have h := hbv.dist_le hu ⟨le_rfl, hT.le⟩
    rw [Real.dist_eq] at h
    have h' := abs_sub_abs_le_abs_sub (F τ u) (F τ 0)
    linarith
  have h_loc_5629 : ∀ τ, Integrable fun t : ℝ =>
      truncated_transform T (F (σ * τ)) (c + t * I) * truncated_transform T (F τ) (-(c + t * I)) := by
    intro τ
    obtain ⟨hm1, h_arg_12839, _⟩ := hF (σ * τ)
    obtain ⟨par_101, h_arg_7855, _⟩ := hF τ
    obtain ⟨FreeGradedGenerators, hM1⟩ := hbound (σ * τ)
    obtain ⟨M2, hM2⟩ := hbound τ
    have exists_normalized_moment_derivative := (differentiable_truncated_transform hT.le hm1 hM1).continuous
    have has_deriv_at_linear_mul_difference := (differentiable_truncated_transform hT.le par_101 hM2).continuous
    obtain ⟨C1, integral_finset⟩ := exists_uniform_truncated_transform_decay hT hm1 h_arg_12839 c c
    obtain ⟨card_common_zeros_le_of_not_dvd, finite_group_eq⟩ := exists_uniform_truncated_transform_decay hT par_101 h_arg_7855 (-c) (-c)
    have hcont : Continuous fun t : ℝ =>
        truncated_transform T (F (σ * τ)) (c + t * I) * truncated_transform T (F τ) (-(c + t * I)) := by
      fun_prop
    refine ((integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2)
      (by norm_num [Module.finrank_self])).const_mul (C1 * card_common_zeros_le_of_not_dvd)).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t => ?_)
    have h1 := integral_finset c t le_rfl le_rfl
    have h2 := finite_group_eq (-c) (-t) le_rfl le_rfl
    have hneg : -((c : ℂ) + t * I) = ((-c : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [abs_neg] at h2
    rw [norm_mul, Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, hneg]
    have hpos : 0 < 1 + |t| := by positivity
    calc ‖truncated_transform T (F (σ * τ)) (c + t * I)‖ * ‖truncated_transform T (F τ) (↑(-c) + ↑(-t) * I)‖
        ≤ C1 / (1 + |t|) * (card_common_zeros_le_of_not_dvd / (1 + |t|)) :=
          mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      _ = C1 * card_common_zeros_le_of_not_dvd * ((1 + |t|) ^ 2)⁻¹ := by field_simp
  simp only [truncated_complex_transform]
  exact integrable_finset_sum _ fun τ _ => h_loc_5629 τ

end ExtendedRiemannHypothesis_1.FiniteProductMeasure
