module
public import P.MeasureComplFundamentalInterval_M70446

@[expose] public section

open MeasureTheory
noncomputable section
namespace com_125.polynomial_map_family_condition
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {p : ℕ} [Fact p.Prime]

theorem real_measure_univ_prime : rea_101 p Set.univ = ENNReal.ofReal (Real.log p) := by
  have h := congrArg (fun m : Measure ℝ => m Set.univ) (Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6.map_log_real_line_measure (p := p))
  simp only [Measure.map_apply Real.measurable_log MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ico, zero_add, sub_zero] at h
  exact h

theorem real_line_measure_finite : IsFiniteMeasure (rea_101 p) :=
  ⟨by rw [real_measure_univ_prime]; exact ENNReal.ofReal_lt_top⟩

theorem real_line_measure_univ_1 : (rea_101 p).real Set.univ = Real.log p := by
  rw [Measure.real, real_measure_univ_prime, ENNReal.toReal_ofReal
    (Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))]

end com_125.polynomial_map_family_condition
