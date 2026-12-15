module
public import P.FixedSubspaceFamily_M16644
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace HaarVolume
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem height_le_twice_radius (y : h.W.M.F) (hy : h.type_a_weight_parity_condition y) {R c : ℝ} (hR : 0 ≤ R) (hc : 0 ≤ c)
    (hyR : filtration_level_condition y R) (exists_weighted_homogeneous_monic_relation : ∀ a, -h.finite_model_statistic (y.step a) ≤ c) : h.height_1 y ≤ 2 * R * c := by
  have hf : MeasureTheory.Integrable fun a => h.finite_model_statistic (y.step a) := h.integrable_step_statistic hy
  have key : ∀ a, -h.finite_model_statistic (y.step a) ≤ (Set.Icc (-R) R).indicator (fun _ => c) a := by
    intro a
    by_cases ha : a ∈ Set.Icc (-R) R
    · rw [Set.indicator_of_mem ha]
      exact exists_weighted_homogeneous_monic_relation a
    · rw [Set.indicator_of_notMem ha]
      rcases not_and_or.mp ha with h1 | h1
      · push_neg at h1
        have htop : y.step a = ⊤ := top_unique (by rw [← hyR.1]; exact y.anti h1.le)
        rw [htop, h.sublattice_weight_top]
        simp
      · push_neg at h1
        rw [hyR.2 a h1, h.submodule_measure_bot]
        simp
  have hint : MeasureTheory.Integrable ((Set.Icc (-R) R).indicator (fun _ => c)) :=
    (MeasureTheory.integrable_indicator_iff measurableSet_Icc).2
      (MeasureTheory.integrableOn_const (by simp))
  unfold height_1
  rw [← MeasureTheory.integral_neg]
  calc ∫ a, -h.finite_model_statistic (y.step a) ≤ ∫ a, (Set.Icc (-R) R).indicator (fun _ => c) a :=
        MeasureTheory.integral_mono hf.neg hint key
    _ = 2 * R * c := by
        rw [MeasureTheory.integral_indicator_const _ measurableSet_Icc]
        simp only [Real.volume_real_Icc_of_le (by linarith : -R ≤ R), smul_eq_mul]
        ring

end HaarVolume

end com_125.Field
