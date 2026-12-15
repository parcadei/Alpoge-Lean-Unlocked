module
public import P.ExistsMaximalIdealOfValuation_M25131
import P.ExistsComputableGrowthExponent_M88990
import P.AlgebraicIndependentOfAdjoinEqTop_M96917
import P.IndependentSumMatrixEstimate_M99878

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

namespace GaloisSubobject
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_supported_height_approximation {y : h.W.M.F} {R R' δ : ℝ} {I : Finset prime_measure_index} (hδ : 0 < δ) (hy : h.type_a_weight_parity_condition y)
    (hR : filtration_level_condition y R) (hR' : R + 2 * δ ≤ R') (hI : supported_on_variables I y) :
    ∃ w : h.W.M.F, h.type_a_weight_parity_condition w ∧ scale_radius_condition_1 w δ R' ∧ supported_on_variables I w ∧ h.height_1 w ≤ h.height_1 y ∧ dist w y ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := h.exists_agreeing_functional hy hδ
  have hm : paired_integrals_eq_diagonal (h.W.M.Sub Unit) = 1 := by rw [Fin_101.weight_integral_eq_double_sum]; exact h.W.mass
  have hW : y.BoundedFiltration R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hR.1] at e
    exact top_unique e, hR.2⟩
  have hM := Mri_100.scale_radius_translate hδ hW hθ
  have hfin : h.type_a_weight_parity_condition ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) := by
    simpa using h.weight_parity_smul 1 (-θ) (h.parity_modular_transition hδ hy)
  refine ⟨(y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ), hfin, hM.scale_radius_mono hR', ?_, ?_, ?_⟩
  · intro g I' hg hd
    have e := hI g I' hg hd
    rw [h.W.smul_eq_left_mul_matrix] at e ⊢
    rw [h.W.permutation_scalar_action]
    congr 1
    ext1
    funext a
    rw [h.W.action_step, Mri_100.rounded_filtration_step, ← h.W.action_step, e]
  · have e := h.height_smul_translate 1 (-θ) (y.modular_transition δ θ hδ)
    simp only [one_smul, NNReal.coe_one, one_mul] at e
    rw [e]
    exact hle
  · have d1 := ContinuousIntegration_3.dist_scalar_action_le (y.modular_transition δ θ hδ) (-θ) 0
    have d2 := Mri_100.dist_discretization_le hδ y (θ := θ)
    rw [Mri_100.scalar_action_zero, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle ((y.modular_transition δ θ hδ).represents_ultralimit_scalar_action (-θ)) (y.modular_transition δ θ hδ) y
    rw [dist_comm (y.modular_transition δ θ hδ) y] at this
    have h_loc_10794 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith

end GaloisSubobject

end com_125.Field
