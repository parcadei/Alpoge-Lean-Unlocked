module
public import P.ConeOfNonnegativeFamily_M90789
public import P.RealLineMeasureFinite_M84783

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 com_125.Cone

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (OrthogonalMatrixSplitting : DerivationEmbeddingInvariance D)

theorem self_pairing_le_log {B : ℝ} (hB : 0 ≤ B) {f : ℝ → ℝ≥0} (hf : ∀ μ, (f μ : ℝ) ≤ B) :
    pri_101 p (com_125.mat_100 p f) (com_125.mat_100 p f) ≤ B ^ 2 * Real.log p := by
  haveI := com_125.polynomial_map_family_condition.real_line_measure_finite (p := p)
  have hle : ∀ μ, ((com_125.mat_100 p f μ : ℝ≥0) : ℝ) ≤ B := fun μ =>
    (NNReal.coe_le_coe.2 (Set.indicator_le_self _ f μ)).trans (hf μ)
  unfold pri_101
  calc ∫ μ, ((com_125.mat_100 p f μ : ℝ) * (com_125.mat_100 p f μ : ℝ)) ∂rea_101 p ≤ ∫ _μ, B ^ 2 ∂rea_101 p := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => by positivity)
          (integrable_const _) (Filter.Eventually.of_forall fun μ => ?_)
        rw [sq]
        exact mul_le_mul (hle μ) (hle μ) (NNReal.coe_nonneg _) hB
    _ = B ^ 2 * Real.log p := by
        rw [integral_const, smul_eq_mul, com_125.polynomial_map_family_condition.real_line_measure_univ_1, mul_comm]

theorem self_inner_le_log {n : ℕ} {B : ℝ} (hB : 0 ≤ B) {a : ℕ → ℝ → ℝ≥0} (ha : ∀ i μ, (a i μ : ℝ) ≤ B) :
    sum_100 p n a a ≤ n * (B ^ 2 * Real.log p) := by
  unfold sum_100
  calc ∑ i ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i)) (com_125.mat_100 p (a i))
      ≤ ∑ _i ∈ Finset.range n, B ^ 2 * Real.log p :=
        Finset.sum_le_sum fun i _ => self_pairing_le_log hB (ha i)
    _ = n * (B ^ 2 * Real.log p) := by simp

theorem filtration_sum_norm_sq_le {n : ℕ} {M : ℝ} (hM : 0 ≤ M) {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a)
    (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 L) :
    isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n a L) ^ 2 ≤ 16 * M ^ 2 * (n * Real.log p) := by
  rw [← pairing_self_eq_norm_sq, bilinear_sum_filtration_increments OrthogonalMatrixSplitting ha ha hL]
  calc sum_100 p n a a ≤ n * ((4 * M) ^ 2 * Real.log p) := self_inner_le_log (by linarith) ha4
    _ = 16 * M ^ 2 * (n * Real.log p) := by ring

theorem filtration_sum_bounded {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) {L : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 L) :
    bou_100 L (sum_filtration_increments OrthogonalMatrixSplitting n a L) := by
  refine bou_100.mono (filtration_sum_descends OrthogonalMatrixSplitting ha le_rfl hL).1 ?_
  intro ω ω' hω
  simp only [Function.comp_apply, hω]

theorem bounded_profile_estimate (hw : pri_102) {n : ℕ} {M : ℝ} (hM : 1 ≤ M) (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M)
    {a c : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (hc : nonnegative_function_family_bound n c) (ha4 : ∀ i μ, (a i μ : ℝ) ≤ 4 * M)
    (hlo_110 : ∀ i μ, (c i μ : ℝ) ≤ 4 * M) {L L' : characteristic_locus → ZMod (p ^ n)} (hL : siegel_uniformization_1 (exi_114 L L')) :
    isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n a L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c L') ≤ 6 * M ^ 2 := by
  obtain ⟨hL₁, hL₂, hI⟩ := uniform_pair_iff.1 hL
  have first_period_eq : 0 ≤ M := by linarith
  have h0 : matrix_family_bilinear_form (sum_filtration_increments OrthogonalMatrixSplitting n a L) (sum_filtration_increments OrthogonalMatrixSplitting n c L') = 0 :=
    bilinear_form_eq_zero_of_indep hI ((equivariant_sum_filtration_increments OrthogonalMatrixSplitting ha).preserved_under_nonneg_shift L hL₁) (filtration_sum_bounded OrthogonalMatrixSplitting ha hL₁) (filtration_sum_bounded OrthogonalMatrixSplitting hc hL₂)
  have hx := filtration_sum_norm_sq_le OrthogonalMatrixSplitting first_period_eq ha ha4 hL₁
  have hy := filtration_sum_norm_sq_le OrthogonalMatrixSplitting first_period_eq hc hlo_110 hL₂
  have hb : 16 * M ^ 2 * (n * Real.log p) ≤ 16 * M ^ 2 * M := by gcongr
  have h3 : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by norm_num)
  have h2 : isi_100 (sum_filtration_increments OrthogonalMatrixSplitting n a L ⊞₂ sum_filtration_increments OrthogonalMatrixSplitting n c L') ^ 2 ≤ (6 * M ^ 2) ^ 2 := by
    rw [norm_add_sq_1, h0]
    nlinarith
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) (by positivity) two_ne_zero).1 h2

end com_125
