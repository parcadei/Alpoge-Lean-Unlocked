module
public import P.ProjectiveVectorCompatible_M81003
public import P.ProfileTruncationLe_M29985
public import P.ExistsJointModularModel_M32126

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMass
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] (D : CommonMeasureFamily W)

theorem indicator_transforms_orthogonal {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂)) (c : ZMod p)
    {γ γ' : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') :
    matrix_family_bilinear_form (D.indicator_transform_at_six γ fun ω => e₁ ω + c * e₂ ω) (D.indicator_transform_at_six γ' e₂) = 0 := by
  obtain ⟨B, -, hl⟩ := MeasuredLinearIndependence.indicator_transform_linear_change D he
  have h := ContinuousMeasureTheory_1.bilinear_generators_eq_integral B hγ hγ' (c : OnePoint (ZMod p)) OnePoint.infty
  rw [(hl γ hγ).1, (hl γ' hγ').2] at h
  rw [h]
  simp

theorem uniformization_projective_transform {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂)) (c : ZMod p) :
    siegel_uniformization_1 (exi_114 (fun ω => e₁ ω + c * e₂ ω) e₂) :=
  he.siegel_uniformization_add_right_function fun x => c * x

theorem indicator_shear_pairing {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂)) (c : ZMod p)
    {γ γ' h_arg_8510 : ℝ → ℝ≥0} (hγ : measurable_bounded_on_fundamental_interval p γ) (hγ' : measurable_bounded_on_fundamental_interval p γ') (h_arg_9387 : measurable_bounded_on_fundamental_interval p h_arg_8510) :
    matrix_family_bilinear_form (D.indicator_transform_at_six γ fun ω => e₁ ω + c * e₂ ω)
             ((D.indicator_transform_at_six γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.indicator_transform_at_six h_arg_8510 e₂) =
      ∫ μ, (γ μ * γ' μ : ℝ) ∂D.m := by
  have hu := uniformization_projective_transform he c
  obtain ⟨K, hK, hmem, -, -⟩ := D.flat hu.uniform_pair_to_vector
  have h1 := hmem γ 0 hγ
  have h2 := hmem γ' 0 hγ'
  have h3 := hmem h_arg_8510 1 h_arg_9387
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h1 h2 h3
  rw [hK.add _ h2 _ h3 _ h1, D.independent_sum_matrix_estimate hγ hγ' hu.exists_level_three_translate, indicator_transforms_orthogonal D he c hγ h_arg_9387, add_zero]

theorem indicator_shear_add {e₁ e₂ : characteristic_locus → ZMod p} (he : siegel_uniformization_1 (exi_114 e₁ e₂)) (c : ZMod p)
    {γ' h_arg_8510 : ℝ → ℝ≥0} (hγ' : measurable_bounded_on_fundamental_interval p γ') (h_arg_9387 : measurable_bounded_on_fundamental_interval p h_arg_8510) :
    isi_100 ((D.indicator_transform_at_six γ' fun ω => e₁ ω + c * e₂ ω) ⊞₂ D.indicator_transform_at_six h_arg_8510 e₂) ^ 2 =
      ∫ μ, (γ' μ : ℝ) ^ 2 ∂D.m + ∫ μ, (h_arg_8510 μ : ℝ) ^ 2 ∂D.m := by
  have hu := uniformization_projective_transform he c
  rw [norm_add_sq_1, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, D.independent_sum_matrix_estimate hγ' hγ' hu.exists_level_three_translate, D.independent_sum_matrix_estimate h_arg_9387 h_arg_9387 hu.snd,
    indicator_transforms_orthogonal D he c hγ' h_arg_9387]
  simp only [sq, mul_zero, add_zero]

end com_125.PrimeMass
