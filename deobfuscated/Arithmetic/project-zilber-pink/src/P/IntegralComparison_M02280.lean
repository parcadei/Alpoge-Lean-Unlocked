module
public import P.DenMulMatrixEqOne_M29024
public import P.RealLineMeasureFinite_M84783
public import P.SuccessiveMeasureBounds_M36440
public import P.EventuallyNormSubFderivLeSecondVariabl_M32731

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.PrimeMeasureComparison
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime]

theorem int_112 {f g : ℝ → ℝ≥0} {B : ℝ} (hB0 : 0 ≤ B) (hB : ∀ μ ∈ ima_100 p, (f μ : ℝ) * g μ ≤ B) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) ≤ B * Real.log p := by
  haveI := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  unfold pri_101
  calc ∫ μ, ((com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ) ∂rea_101 p ≤ ∫ _μ, B ∂rea_101 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity) (integrable_const B)
          (Filter.Eventually.of_forall fun μ => ?_)
        simp only [com_125.mat_100]
        by_cases h : μ ∈ ima_100 p
        · simpa [Set.indicator_of_mem h] using hB μ h
        · simp [Set.indicator_of_notMem h, hB0]
    _ = B * Real.log p := by rw [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1, mul_comm]

theorem mean_square_limit_compatible {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ ima_100 p, f μ * g μ = f' μ * g' μ) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) = pri_101 p (com_125.mat_100 p f') (com_125.mat_100 p g') := by
  unfold pri_101
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [com_125.mat_100]
  by_cases hμ : μ ∈ ima_100 p
  · simp only [Set.indicator_of_mem hμ]; exact_mod_cast h μ hμ
  · simp [Set.indicator_of_notMem hμ]

theorem profile_pairing_add {f g h : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hg : Measurable g) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hh : Measurable h) (h_loc_13043 : ∃ B : ℝ≥0, ∀ μ, h μ ≤ B) :
    pri_101 p (com_125.mat_100 p (f + g)) (com_125.mat_100 p h) = pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p h) + pri_101 p (com_125.mat_100 p g) (com_125.mat_100 p h) := by
  unfold pri_101
  rw [← integral_add (com_125.Cone.den_mul_matrix_eq_one (Cone.residue_comparison_of_measurable_bounded hf hfb).1 (Cone.residue_comparison_of_measurable_bounded hh h_loc_13043).1)
    (com_125.Cone.den_mul_matrix_eq_one (Cone.residue_comparison_of_measurable_bounded hg hgb).1 (Cone.residue_comparison_of_measurable_bounded hh h_loc_13043).1)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [com_125.mat_100]
  by_cases hμ : μ ∈ ima_100 p
  · simp [Set.indicator_of_mem hμ]; ring
  · simp [Set.indicator_of_notMem hμ]

end com_125.PrimeMeasureComparison
