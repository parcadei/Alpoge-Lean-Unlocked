module

public import P.ExistsResidueFamilyRefinement_M26283
public import P.ValuationSequenceOfPositiveDepth_M53224
import P.ExistsSiegelCombinationMatrix_M13140
import P.ThetaSeriesSpecialization_M96906

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

namespace ValuedEquivariantCone
variable {R : UltrafilterScale} {a b c : ℕ → ℕ} (W : ValuedEquivariantCone R a b c) {σ : Type} [Fintype σ]

theorem exists_small_bilinear_error {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.hom_100 (z α))
    {ε : ℝ} (hε : 0 < ε) : ∃ τ : W.toEquivariantCone.LocalDivisorSpaces, τ.bound ≤ ε ∧
      ∀ x, matrix_family_bilinear_form x (W.K Z (indexed_coordinate_pair_weight o t)) - ε * isi_100 x ≤ τ.local_exponent_sum_sub_correction x := by
  set M := isi_100 (W.K Z (indexed_coordinate_pair_weight o t))
  have hM : 0 ≤ M := dist_nonneg
  obtain ⟨v, wed_100, hv₁, hv₂⟩ := ModularMeasure_4.exists_small_positive_scale M (5 * (M + 2 * (ε / 4))) (half_pos hε)
  obtain ⟨τ, count, depth_mul_dist_le, local_exponent_sum_sub_correction⟩ := ModularMeasure_4.theta_series_specialization W h o ht (e := ε / 4) (by positivity) wed_100
  refine ⟨τ, ?_, fun x => le_trans ?_ (local_exponent_sum_sub_correction x)⟩
  · calc τ.bound = 5 * (M + 2 * (ε / 4)) * ((τ.m : ℝ) ^ (3 / 4 : ℝ) * v) := by
          rw [EquivariantCone.LocalDivisorSpaces.bound, depth_mul_dist_le]
          ring
      _ ≤ 5 * (M + 2 * (ε / 4)) * v ^ (1 / 4 : ℝ) := by
          gcongr 5 * _ * ?_
          exact ModularMeasure_4.three_quarters_power_bound τ.m.cast_nonneg wed_100 count
      _ ≤ ε := by linarith
  · gcongr
    linarith

theorem bilinear_form_le_diagonal {Z : σ → prime_residue_family} {z} (h : R.prime_residue_bounds Z z) (o : σ → Fin R.n) {t : σ → ℝ≥0} (ht : ∀ α, 0 < t α ∧ t α ≤ R.hom_100 (z α))
    (x : W.X) : matrix_family_bilinear_form x (W.K Z (indexed_coordinate_pair_weight o t)) ≤ W.D x := by
  have hx : 0 ≤ isi_100 x := dist_nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨τ, bound, local_exponent_sum_sub_correction⟩ := W.exists_small_bilinear_error h o ht (ε := δ / (2 * isi_100 x + 1)) (by positivity)
  have small : δ / (2 * isi_100 x + 1) * (2 * isi_100 x) ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    linarith
  linarith [W.weighted_sub_le τ x, local_exponent_sum_sub_correction x, mul_le_mul_of_nonneg_right bound hx]

end ValuedEquivariantCone
end Ari_102.number_field_zeta_condition
