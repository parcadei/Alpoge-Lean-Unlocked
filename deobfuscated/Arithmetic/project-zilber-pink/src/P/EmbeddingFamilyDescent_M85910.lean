module
public import P.IndependentDescentMono_M39298

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem descent_top (σ : L ≃ₐ[ℚ] L) : h.exists_independent_descent σ Unit ⊤ = ⊤ := by
  refine le_antisymm le_top ?_
  calc (⊤ : h.W.M.Sub Unit) = h.exists_independent_descent (σ * σ⁻¹) Unit ⊤ := by rw [mul_inv_cancel, h.descent_one]
    _ = h.exists_independent_descent σ Unit (h.exists_independent_descent σ⁻¹ Unit ⊤) := h.descent_mul _ _ _
    _ ≤ h.exists_independent_descent σ Unit ⊤ := h.independent_descent_mono σ le_top

def embedding_family_descent (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : h.W.M.F :=
  Mri_100.ultraproduct_order_hom_transfer ⟨h.exists_independent_descent σ Unit, fun _ _ hS => h.independent_descent_mono σ hS⟩ (fun S => h.descent_preserves_finite_rank σ S) (h.descent_top σ) y

theorem descent_step (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) (a : ℝ) : (h.embedding_family_descent σ y).step a = h.exists_independent_descent σ Unit (y.step a) :=
  Mri_100.map_filtration_step _ _ _ y a

theorem dist_embedding_family_descent (σ : L ≃ₐ[ℚ] L) (y z : h.W.M.F) : dist (h.embedding_family_descent σ y) (h.embedding_family_descent σ z) = dist y z :=
  (Mri_100.isometry_ultraproduct_transfer (L := h.W.M.Sub Unit) ⟨h.exists_independent_descent σ Unit, fun _ _ hS => h.independent_descent_mono σ hS⟩
    (fun S => h.descent_preserves_finite_rank σ S) (h.descent_top σ) (fun a b => h.descent_inf σ a b)).dist_eq y z

theorem embedding_descent_preserves_weight_and_zero (σ : L ≃ₐ[ℚ] L) (y : h.W.M.F) : (h.embedding_family_descent σ y).mul_volume_ball_le_lintegral_of_circle_average = y.mul_volume_ball_le_lintegral_of_circle_average ∧ h.embedding_family_descent σ 0 = 0 := by
  refine ⟨?_, Mri_100.order_transfer_zero _ _ _⟩
  have hip := Mri_100.bilinear_form_transfer (L := h.W.M.Sub Unit) ⟨h.exists_independent_descent σ Unit, fun _ _ hS => h.independent_descent_mono σ hS⟩
    (fun S => h.descent_preserves_finite_rank σ S) (h.descent_top σ) (fun a b => h.descent_inf σ a b) (Mri_100.algebraic_independent_of_adjoin_eq_top ⊤) y
  rw [Mri_100.residual_map_apply] at hip
  have ht : ((⟨h.exists_independent_descent σ Unit, fun _ _ hS => h.independent_descent_mono σ hS⟩ : h.W.M.Sub Unit →o h.W.M.Sub Unit) ⊤) = ⊤ :=
    h.descent_top σ
  rw [ht] at hip
  rw [← Mri_100.pairing_top_eq, ← Mri_100.pairing_top_eq]
  exact hip

theorem embedding_descent_mul_and_one (σ τ : L ≃ₐ[ℚ] L) (y : h.W.M.F) :
    h.embedding_family_descent (σ * τ) y = h.embedding_family_descent σ (h.embedding_family_descent τ y) ∧ h.embedding_family_descent 1 y = y := by
  refine ⟨Mri_100.ext ?_, Mri_100.ext ?_⟩ <;> funext a
  · rw [h.descent_step, h.descent_step, h.descent_step, h.descent_mul]
  · rw [h.descent_step, h.descent_one]

theorem embedding_descent_smul (σ : L ≃ₐ[ℚ] L) (g : configuration_permutation_subgroup prime_measure_index) (y : h.W.M.F) : h.embedding_family_descent σ (g • y) = g • h.embedding_family_descent σ y := by
  refine Mri_100.ext ?_
  funext a
  rw [NormalizedMeasureAction.smul_eq_left_mul_matrix, NormalizedMeasureAction.smul_eq_left_mul_matrix, h.descent_step, NormalizedMeasureAction.action_step, NormalizedMeasureAction.action_step,
    h.descent_step, h.descent_commutes_with_action]

end Ext

end com_125.Field
