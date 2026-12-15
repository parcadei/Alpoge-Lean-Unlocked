module
public import P.WeightedIrreducibilityBounds_M30832
public import P.IntegrableCharacterSum_M63145
import P.ExistsFlatMeasureOfEvenPrimePower_M95866

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
noncomputable section
namespace Ari_102.Pri_101
open PrimeLocalAnalysis MetricCone
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense]

private theorem related_images_of_gaussian {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {c : ℝ≥0} (h : y.exists_computable_theta_level = gaussianReal 0 c) :
    RelatedMatrixImages y := by
  have var : ∫ a, a ^ 2 ∂gaussianReal 0 c = c := by
    simpa [variance_eq_integral measurable_id.aemeasurable] using variance_id_gaussianReal (μ := 0) (v := c)
  rw [RelatedMatrixImages, Mri_100.norm_sq_eq_integral_sq, h, var, Real.toNNReal_coe]

theorem related_matrix_images_sum (D : CommonMeasureFamily W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → characteristic_locus → ZMod p}
    (hE : siegel_uniformization_1 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0) (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) :
    RelatedMatrixImages (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)) := by
  have analytic_component_size : IsProbabilityMeasure (D.polynomial_sum_bound γ E).exists_computable_theta_level :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Mri_100.measure_real_univ _).trans W.mass)⟩
  exact related_images_of_gaussian (y := D.polynomial_sum_bound γ E) (eq_gaussian_of_stein_identity
    (c := ⟨∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2, Finset.sum_nonneg fun _ _ => sq_nonneg _⟩)
    ((Mri_100.mem_lp_two_id _).integrable one_le_two) fun _ _ _ h => integral_derivative_bound_1 D hγ hE hp h)

end Ari_102.Pri_101
