module
public import P.FixedSubspaceFamily_M16644
public import P.PairingTopEq_M03773

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace ExtensionMeasure
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem coordinate_action_eq {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.FixedSubspaceFamily k A) (x : h.W.M.F) :
    ∑ j, matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) = x.mul_volume_ball_le_lintegral_of_circle_average := by
  have hj : ∀ j, matrix_family_bilinear_form x (Mri_100.algebraic_independent_of_adjoin_eq_top (A j)) =
      ∫ a, (Ari_102.Con_101.val (A j ⊓ x.step a) - if a ≤ 0 then Ari_102.Con_101.val (A j) else 0) := by
    intro j
    rw [MetricCone.matrix_family_pairing_comm]
    exact Ari_102.Mri_100.IntegrableFunctions_2.step_pairing_eq_integral (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => Ari_102.Mri_100.IntegrableFunctions_2.integrable_meet_step_sub (A j) x)]
  rw [← Ari_102.Mri_100.IntegrableFunctions_2.pairing_top_eq x, Ari_102.Mri_100.IntegrableFunctions_2.step_pairing_eq_integral]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, Ari_102.Con_101.val (A j ⊓ x.step a) = Ari_102.Con_101.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [Fin_101.val_eq_ratio_multiplier, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, Ari_102.Con_101.val (A j) = Ari_102.Con_101.val (⊤ : h.W.M.Sub Unit) := by
    simp only [Fin_101.val_eq_ratio_multiplier]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end ExtensionMeasure

end com_125.Field
