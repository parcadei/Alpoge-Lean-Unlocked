module

public import P.PairedIntegralsEqDiagonal_M44762
public import P.DistLeOfObservableFamilyClose_M80661
import P.UniformizationRowSum_M01645
import P.ConeOfNonnegativeFamily_M90789
import P.PowMulMemOfSpanMulLe_M99325
import P.BoundedAndZeroSmul_M89384

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.IsSaturated_1
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

theorem equivariant_prime_weight_bound (hW : com_125.pri_102) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, com_125.nonnegative_function_family_bound n (b α))
    {K : ℝ≥0} (h_le_7069 : ∀ α i, ∀ μ ∈ ima_100 p, b α i μ ≤ K) {h : (characteristic_locus → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : observable_family_close δ (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b) h) (hl₂ : observable_family_close δ h fun E => K • witt_lift_matrix_condition W E)
    (h₀ : ∀ E : characteristic_locus → σ → ZMod (p ^ n), siegel_uniformization_1 E → isi_100 (exi_148 (h E)) ≤ δ)
    {E : characteristic_locus → σ → ZMod (p ^ n)} (hE : siegel_uniformization_1 E) :
    dist (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (h E) ^ 2 ≤
      K * (matrix_family_bilinear_form (h E) (witt_lift_matrix_condition W E) - matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (witt_lift_matrix_condition W E)) +
        10 * δ * (K * isi_100 (witt_lift_matrix_condition W E) + isi_100 (h E) + isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) + δ) := by
  have hfix : bou_100 E (h E) := fun g hg => by rw [hh g E hE, hg]
  have h_le_2504 : isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) ^ 2 - δ * isi_100 (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) ≤
      matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E) (h E) :=
    equivariant_filtration_local_estimate (com_125.Cone.equivariant_of_nonnegative_bounds S hb) (com_125.Cone.family_le_scaled_matrix S hb fun α μ hμ => h_le_7069 α 0 μ hμ) hE.1
      (f := id) hE hfix ((comparison_iff_forall_uniformizations.mp hl₁) E hE)
  have hUp := PolynomialQuotientPresentation.equivariant_prime_weight_comparison S hW hb h_le_7069 hh hδ hl₁ hl₂ h₀ hE
  have h1 := matrix_norm_nonneg (com_125.Cone.homogeneous_mem_span_of_degree_gt S n b E)
  have h2 := matrix_norm_nonneg (h E)
  have h3 := matrix_norm_nonneg (witt_lift_matrix_condition W E)
  have hK : (0 : ℝ) ≤ K := K.2
  rw [MetricCone.dist_sq_eq_symm_integral]
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end ExtendedRiemannHypothesis_1.IsSaturated_1
