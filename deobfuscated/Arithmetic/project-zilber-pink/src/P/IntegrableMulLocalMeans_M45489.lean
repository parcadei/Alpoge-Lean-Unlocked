module
public import P.PairedIntegralsEqDiagonal_M44762
public import P.FlatUltrafilterModel_M04735
public import P.RealLineMeasureFinite_M84783
public import P.OneLtAndLtPrimeOfMem_M51629
public import P.LieRepresentationOfAdjointGeneration_M49111

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.IntegrableFunctions_10
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101

variable {p : ℕ} [Fact p.Prime]

private theorem measurable_set_prime_domain : MeasurableSet (ima_100 p) :=
  (measurable_indicator_const_iff (1 : ℝ≥0)).1 (inseparable_residue_comparison (p := p)).1.1

theorem int_112 {f g : ℝ → ℝ≥0} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ μ ∈ ima_100 p, (f μ : ℝ) ≤ B)
    (hg : ∀ μ ∈ ima_100 p, (g μ : ℝ) ≤ 1) : pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) ≤ B * Real.log p := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hc : ∫ _μ, B ∂rea_101 p = B * Real.log p := by
    simp only [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1]
    ring
  unfold pri_101
  rw [← hc]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
    (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    have h1 := hf μ hμ
    have h2 := hg μ hμ
    have h3 := NNReal.coe_nonneg (f μ)
    have h4 := NNReal.coe_nonneg (g μ)
    nlinarith
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ, hB]

theorem local_mean_square_pairing_comparison {f g f' g' : ℝ → ℝ≥0} (h : ∀ μ ∈ ima_100 p, (f μ : ℝ) * g μ = f' μ * g' μ) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) = pri_101 p (com_125.mat_100 p f') (com_125.mat_100 p g') := by
  unfold pri_101
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ]
    exact h μ hμ
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

private theorem integrable_mul_local_means {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    Integrable (fun μ => ((com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ)) (rea_101 p) := by
  have := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  obtain ⟨ProductCoordinateModel, hBf⟩ := hfb
  obtain ⟨TorsionUniformization_1, hBg⟩ := hgb
  have hm : Measurable fun μ => ((com_125.mat_100 p f μ : ℝ) * com_125.mat_100 p g μ) :=
    ((hf.indicator measurable_set_prime_domain).coe_nnreal_real).mul
      ((hg.indicator measurable_set_prime_domain).coe_nnreal_real)
  refine Integrable.of_bound hm.aestronglyMeasurable ((ProductCoordinateModel : ℝ) * TorsionUniformization_1) (Filter.Eventually.of_forall fun μ => ?_)
  have h1 : (com_125.mat_100 p f μ : ℝ) ≤ ProductCoordinateModel := by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact_mod_cast hBf μ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  have h2 : (com_125.mat_100 p g μ : ℝ) ≤ TorsionUniformization_1 := by
    by_cases hμ : μ ∈ ima_100 p
    · simp only [com_125.mat_100, Set.indicator_of_mem hμ]; exact_mod_cast hBg μ
    · simp [com_125.mat_100, Set.indicator_of_notMem hμ]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul h1 h2 (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

private theorem local_profile_add {f f' g : ℝ → ℝ≥0} (hf : Measurable f) (hf' : Measurable f') (hg : Measurable g)
    (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (h_arg_11853 : ∃ B : ℝ≥0, ∀ μ, f' μ ≤ B) (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) :
    pri_101 p (com_125.mat_100 p (f + f')) (com_125.mat_100 p g) =
      pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) + pri_101 p (com_125.mat_100 p f') (com_125.mat_100 p g) := by
  unfold pri_101
  rw [← integral_add (integrable_mul_local_means hf hg hfb hgb) (integrable_mul_local_means hf' hg h_arg_11853 hgb)]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.add_apply, NNReal.coe_add]
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

private theorem local_mean_pairing_smul_left (c : ℝ≥0) (f g : ℝ → ℝ≥0) :
    pri_101 p (com_125.mat_100 p (c • f)) (com_125.mat_100 p g) = c * pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p g) := by
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ ima_100 p
  · simp only [com_125.mat_100, Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    ring
  · simp [com_125.mat_100, Set.indicator_of_notMem hμ]

end com_125.IntegrableFunctions_10
