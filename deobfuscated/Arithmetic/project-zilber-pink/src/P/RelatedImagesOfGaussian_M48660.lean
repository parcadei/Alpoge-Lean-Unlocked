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

private theorem related_images_of_gaussian {L : Type} [CompleteValuedLattice L] {y : Mri_100 L} {c : ℝ≥0}
    (h : y.exists_computable_theta_level = gaussianReal 0 c) : RelatedMatrixImages y := by
  have sq : isi_100 y ^ 2 = c := by
    rw [Mri_100.norm_sq_eq_integral_sq, h, ← variance_fun_id_gaussianReal (μ := 0) (v := c),
      variance_eq_integral measurable_id'.aemeasurable]
    simp [integral_id_gaussianReal]
  rw [RelatedMatrixImages, h, sq, Real.toNNReal_coe]

theorem related_matrix_images_sum (D : CommonMeasureFamily W) (hp : 3 ≤ p) {σ : Type} [Fintype σ] [DecidableEq σ]
    {E : σ → characteristic_locus → ZMod p} (hE : siegel_uniformization_1 fun ω α => E α ω) (γ : σ → ℝ → ℝ≥0)
    (hγ : ∀ α, measurable_bounded_on_fundamental_interval p (γ α)) :
    RelatedMatrixImages (prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)) := by
  set y := prime_power_fiber_scaling_finset_sum Finset.univ fun α => D.indicator_transform_at_six (γ α) (E α)
  have : IsProbabilityMeasure y.exists_computable_theta_level :=
    ⟨(ENNReal.toReal_eq_one_iff _).1 ((Mri_100.measure_real_univ y).trans W.mass)⟩
  refine related_images_of_gaussian (eq_gaussian_of_stein_identity (c := ⟨∑ α, isi_100 (D.indicator_transform_at_six (γ α) (E α)) ^ 2,
    by positivity⟩) (MemLp.integrable one_le_two ((memLp_two_iff_integrable_sq
    aestronglyMeasurable_id).2 (by simpa using (D.integrable_character_sum hp hE γ hγ 1).1))) fun f f' L h => ?_)
  exact integral_derivative_bound_1 D hγ hE hp h

end Ari_102.Pri_101
