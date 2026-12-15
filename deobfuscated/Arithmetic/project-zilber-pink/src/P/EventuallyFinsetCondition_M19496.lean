module
public import P.ParityOfProjectiveImage_M44490
public import P.StepValuationComparison_M28129
public import P.IntegralControlledProductStep_M25204
public import P.ExistsLocalErrorFamily_M57035

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis

namespace MaskedCoefficientBounds
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem eventually_finset_condition : ∃ c : ℝ, ∀ extension_set_of_finset ≥ c, h.extension_bound_condition extension_set_of_finset := by
  obtain ⟨c1, hc1, h_loc_9611⟩ := AdelicMeasure_6.exists_local_error_family h
  refine ⟨2 * c1, fun extension_set_of_finset extension_size_le => ?_⟩
  intro k E p Hp hp hHp h1 h2
  obtain ⟨ε, hε⟩ := h_loc_9611 E p Hp hp hHp h1 h2
  have hH : (1 : ℝ) ≤ E.H := by exact_mod_cast E.one_le
  have hlo_118 : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
  have h_loc_24386 : 0 ≤ ∑ v, h.height_1 (E.z v) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) +
      ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp := by
    have a : 0 ≤ ∑ v, h.height_1 (E.z v) := Finset.sum_nonneg fun v _ => h.lie_word_height_nonneg (E.fin v)
    have b : 0 ≤ Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := Real.log_nonneg (by nlinarith)
    have c : 0 ≤ Real.log Hp := Real.log_nonneg (by exact_mod_cast hHp)
    have : 0 ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) := mul_nonneg (by positivity) b
    have : 0 ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp := mul_nonneg (by positivity) c
    linarith
  have hlo_102 : ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * AdelicMeasure_6.unimodular_lift_bound_2 h c1 E Hp ≤ h.unimodular_lift_bound_1 extension_set_of_finset E Hp := by
    unfold AdelicMeasure_6.unimodular_lift_bound_2 MaskedCoefficientBounds.unimodular_lift_bound_1
    set X := ∑ v, h.height_1 (E.z v) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) +
      ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp
    have hc : 2 * c1 ≤ extension_set_of_finset := extension_size_le
    have hn : (0 : ℝ) ≤ ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * X := mul_nonneg (by positivity) h_loc_24386
    have hcast : ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) = 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) := by push_cast; ring
    rw [hcast]
    have h3 : 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (c1 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * X) ≤ 2 * c1 * (((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * X) := by
      have := mul_nonneg (mul_nonneg hc1 (by positivity : (0 : ℝ) ≤ (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) h_loc_24386
      nlinarith
    calc 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) * (c1 * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * X) ≤ 2 * c1 * (((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * X) := h3
      _ ≤ extension_set_of_finset * (((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * X) := mul_le_mul_of_nonneg_right hc hn
      _ = extension_set_of_finset * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * X := by ring
  have hP : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have e1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have e2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    exact Prod.ext (by exact_mod_cast e1) (by exact_mod_cast e2)
  refine ⟨AdelicMeasure_6.parity_of_projective_image h E p hp, ?_, ?_⟩
  · rw [AdelicMeasure_6.step_valuation_comparison h E hP]
    refine le_trans ?_ hlo_102
    calc ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), -h.finite_model_statistic ((E.exi_107.exi_113 ((p.1 : L), (p.2 : L))).step (E.arithmetic_compatibility_of_three_comparisons - j))
        ≤ ∑ _j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), AdelicMeasure_6.unimodular_lift_bound_2 h c1 E Hp :=
          Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.1
      _ = ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * AdelicMeasure_6.unimodular_lift_bound_2 h c1 E Hp := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · refine ⟨fun q => ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ε j q,
      fun q => Finset.sum_nonneg fun j hj => (hε j (Finset.mem_range.1 hj)).1 q, fun s => ?_,
      fun q E' hE hq => ?_⟩
    · refine le_trans ?_ hlo_102
      calc ∑ q ∈ s, (∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ε j q) * h.log_place_weight q
          = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∑ q ∈ s, ε j q * h.log_place_weight q := by
            simp_rw [Finset.sum_mul]
            exact Finset.sum_comm
        _ ≤ ∑ _j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), AdelicMeasure_6.unimodular_lift_bound_2 h c1 E Hp :=
            Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.1 s
        _ = ((2 * E.arithmetic_compatibility_of_three_comparisons : ℕ) : ℝ) * AdelicMeasure_6.unimodular_lift_bound_2 h c1 E Hp := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · refine le_trans (AdelicMeasure_6.residue_image_distance_bound h E p q E' hE hq) ?_
      have h_le_7490 : (0 : ℝ) ≤ 4 * E.arithmetic_compatibility_of_three_comparisons := by positivity
      refine mul_le_mul_of_nonneg_left ?_ h_le_7490
      exact Finset.sum_le_sum fun j hj => (hε j (Finset.mem_range.1 hj)).2.2.2 q E' hE hq

end MaskedCoefficientBounds

end com_125.Field
