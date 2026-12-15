module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.SublatticeWeightTop_M83406
public import P.LocalizedIndicatorWeightSubEq_M07097

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem step_valuation_comparison {k : ℕ} (E : h.IntegralUnimodularLifts k) {p : L × L} (hp : p ≠ 0) :
    h.height_1 (E.exi_107.exi_113 p) = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -h.finite_model_statistic ((E.exi_107.exi_113 p).step (E.arithmetic_compatibility_of_three_comparisons - j)) := by
  classical
  haveI : Infinite L := inferInstance
  obtain ⟨hc, htop, hbot⟩ := weighted_atlas_transform.Data_1.integral_filtration_at_infty E.toData_1 hp
  set y := E.exi_107.exi_113 p with hy
  set R := E.arithmetic_compatibility_of_three_comparisons with hR
  have h0 : h.finite_model_statistic (⊤ : h.W.M.Sub Unit) = 0 := Ext.sublattice_weight_top h.toExt
  have h1 : h.finite_model_statistic (⊥ : h.W.M.Sub Unit) = 0 := Ext.submodule_measure_bot h.toExt
  have h_loc_2541 : (Finset.range (2 * R)).image (fun j : ℕ => (R : ℤ) - j) = Finset.Ioc (-(R : ℤ)) R := by
    ext n
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    constructor
    · rintro ⟨j, hj, rfl⟩
      omega
    · intro hn
      exact ⟨(R - n).toNat, by omega, by omega⟩
  have hsum : ∑ j ∈ Finset.range (2 * R), -h.finite_model_statistic (y.step (R - j)) =
      ∑ n ∈ Finset.Ioc (-(R : ℤ)) R, -h.finite_model_statistic (y.step n) := by
    rw [← h_loc_2541, Finset.sum_image (fun i _ j _ hij => by simpa using hij)]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    rfl
  rw [hsum]
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ a : ℝ, h.finite_model_statistic (y.step a) = ∑ n ∈ Finset.Ioc (-(R : ℤ)) R,
      (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.finite_model_statistic (y.step n)) a := by
    intro a
    have hind : ∀ n : ℤ, (Set.Ioc ((n : ℝ) - 1) n).indicator (fun _ => h.finite_model_statistic (y.step n)) a =
        if ⌈a⌉ = n then h.finite_model_statistic (y.step a) else 0 := by
      intro n
      by_cases hn : ⌈a⌉ = n
      · have hmem : a ∈ Set.Ioc ((n : ℝ) - 1) n := by
          rw [← hn]
          exact ⟨by linarith [Int.ceil_lt_add_one a], Int.le_ceil a⟩
        rw [Set.indicator_of_mem hmem, if_pos hn, hc a, hn]
      · have hmem : a ∉ Set.Ioc ((n : ℝ) - 1) n := by
          rintro ⟨h_loc_21736, h2'⟩
          exact hn ((Int.ceil_eq_iff).2 ⟨by linarith, h2'⟩)
        rw [Set.indicator_of_notMem hmem, if_neg hn]
    rw [Finset.sum_congr rfl (fun n _ => hind n),
      Finset.sum_ite_eq (Finset.Ioc (-(R : ℤ)) R) ⌈a⌉ (fun _ => h.finite_model_statistic (y.step a))]
    by_cases combine_arithmetic_bounds : ⌈a⌉ ∈ Finset.Ioc (-(R : ℤ)) R
    · rw [if_pos combine_arithmetic_bounds]
    · rw [if_neg combine_arithmetic_bounds]
      rw [Finset.mem_Ioc] at combine_arithmetic_bounds
      rcases not_and_or.1 combine_arithmetic_bounds with hlo | hhi
      · have hle : a ≤ -(R : ℝ) := by
          have : ⌈a⌉ ≤ -(R : ℤ) := not_lt.1 hlo
          have : (⌈a⌉ : ℝ) ≤ -(R : ℝ) := by exact_mod_cast this
          linarith [Int.le_ceil a]
        have : y.step a = ⊤ := top_unique (htop ▸ y.anti hle)
        rw [this, h0]
      · have has_independent_restrictions : (R : ℝ) + 1 ≤ (⌈a⌉ : ℝ) := by
          have : (R : ℤ) + 1 ≤ ⌈a⌉ := by omega
          exact_mod_cast this
        have : y.step a = ⊥ := by
          rw [hc a]
          exact bot_unique (hbot ▸ y.anti has_independent_restrictions)
        rw [this, h1]
  rw [show h.height_1 y = -∫ a, h.finite_model_statistic (y.step a) from rfl]
  rw [MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)]
  rw [MeasureTheory.integral_finset_sum _ (fun n _ =>
    (MeasureTheory.integrable_indicator_iff measurableSet_Ioc).2
      (MeasureTheory.integrableOn_const (by simp)))]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [MeasureTheory.integral_indicator_const _ measurableSet_Ioc]
  simp

end com_125.Field.AdelicMeasure_6
