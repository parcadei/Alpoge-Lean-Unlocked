module

public import P.PrimeResidueTransform_M13618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.complex_period_condition.ResidueAverage

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition ExtendedRiemannHypothesis_1.complex_period_condition.PrimeMeasure_17

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q Q' : Φ × Fin (r + 1) → ℕ}
  [∀ α, NeZero (Q α)] [∀ α, NeZero (Q' α)]

theorem uniformization_disjoint_indices (v : marked_geometric_fiber) (ρ₀ : ℝ≥0) (Y : Inv_100 w (∀ α, ZMod (Q α))) (X : characteristic_locus → ∀ α, ZMod (Q' α))
    (A₁ A₂ : characteristic_locus → ∀ α, ZMod (Q α)) (h₁ : siegel_uniformization_1 (exi_114 X A₁)) (h₂ : siegel_uniformization_1 (exi_114 X A₂)) {I I₁ : Finset prime_measure_index}
    (hd : Disjoint I I₁) (hI : DependsOn (exi_114 X A₁) (I : Set prime_measure_index)) (hI₁ : DependsOn A₂ (I₁ : Set prime_measure_index)) :
    dist (siegel_family_statistic v ρ₀ Y (exi_114 X A₁)) ((eval2_pderiv_sum_smul_map Q' v ρ₀ Y).Y X) ^ 2 ≤
      dist (siegel_family_statistic v ρ₀ Y (exi_114 X A₁)) (siegel_family_statistic v ρ₀ Y (exi_114 X A₂)) ^ 2 / 2 := by
  have hX : DependsOn X (I : Set prime_measure_index) := fun x y h => congrArg Prod.fst (hI h)
  set y₁ := siegel_family_statistic v ρ₀ Y (exi_114 X A₁) with hy₁
  set y₂ := siegel_family_statistic v ρ₀ Y (exi_114 X A₂) with hy₂
  have hz₁ : (eval2_pderiv_sum_smul_map Q' v ρ₀ Y).Y X = filtration_level_condition_bounded_filtration_map X y₁ := push_family_apply_1 (invariant_siegel_product v ρ₀ Y) X A₁ h₁
  have hz₂ : (eval2_pderiv_sum_smul_map Q' v ρ₀ Y).Y X = filtration_level_condition_bounded_filtration_map X y₂ := push_family_apply_1 (invariant_siegel_product v ρ₀ Y) X A₂ h₂
  set z := (eval2_pderiv_sum_smul_map Q' v ρ₀ Y).Y X with hz
  have hb : prime_block_transform I y₂ = z := by
    rw [hz₂]; exact prime_block_transform_compatibility hd hX hI₁ (siegel_statistic_bounded v ρ₀ Y (exi_114 X A₂) h₂)
  have hL : supported_on_variables I y₁ := bou_100.supported_on_of_depends_on (siegel_statistic_bounded v ρ₀ Y (exi_114 X A₁) h₁) hI
  have hK₁ := closed_cone_projection_spec (supported_box_cone_and_closed (X := w.A.M.F) I).1 (supported_box_cone_and_closed (X := w.A.M.F) I).2 y₂
  have hK := closed_cone_projection_spec (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X).1 (box_cone_and_is_closed_of_bounded_parameters (X := w.A.M.F) X).2 y₁
  have e1 : matrix_family_bilinear_form y₂ y₁ ≤ matrix_family_bilinear_form z y₁ := by
    have : matrix_family_bilinear_form y₂ y₁ ≤ matrix_family_bilinear_form (prime_block_transform I y₂) y₁ := hK₁.2.2.1 y₁ hL
    rwa [hb] at this
  have e2 : matrix_family_bilinear_form y₁ z = isi_100 z ^ 2 := by
    have : matrix_family_bilinear_form y₁ (filtration_level_condition_bounded_filtration_map X y₁) = isi_100 (filtration_level_condition_bounded_filtration_map X y₁) ^ 2 := hK.2.1
    rwa [← hz₁] at this
  have hn : isi_100 y₁ = isi_100 y₂ := int_108 (invariant_siegel_product v ρ₀ Y) (exi_114 X A₁) (exi_114 X A₂) h₁ h₂
  have hs : ∀ a b : w.A.M.F, matrix_family_bilinear_form a b = matrix_family_bilinear_form b a := by
    intro a b; unfold matrix_family_bilinear_form; rw [dist_comm]; ring
  have d1 : dist y₁ z ^ 2 = isi_100 y₁ ^ 2 + isi_100 z ^ 2 - 2 * matrix_family_bilinear_form y₁ z := by unfold matrix_family_bilinear_form; ring
  have d2 : dist y₁ y₂ ^ 2 = isi_100 y₁ ^ 2 + isi_100 y₂ ^ 2 - 2 * matrix_family_bilinear_form y₁ y₂ := by unfold matrix_family_bilinear_form; ring
  rw [d1, d2, e2, ← hn]
  have := hs y₁ y₂
  have := hs z y₁
  nlinarith [e1, e2]

end ExtendedRiemannHypothesis_1.complex_period_condition.ResidueAverage
