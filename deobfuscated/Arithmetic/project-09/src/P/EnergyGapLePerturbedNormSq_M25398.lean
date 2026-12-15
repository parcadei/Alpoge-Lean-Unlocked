module

public import P.EventuallyPlaneIntegralEstimate_M17400
public import P.CompareLocalMeasureProfiles_M71121
public import P.IterateEqOfFiltrationAgreement_M18613
public import P.FiniteFiberMapEqModification_M81457
import P.ApplyProjectiveRepresentative_M99356
import P.FrobeniusScalingAction_M62790

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform
variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

theorem GaloisEquivariantPlaneData.projection_weight_expansion (P : GaloisEquivariantPlaneData p M) : P.reindexed_weighted_element.mul_volume_ball_le_lintegral_of_circle_average = P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ j, ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average :=
  matrix_polynomial_condition.projection_weight_expansion P P.bounded_projective_filtration
theorem GaloisEquivariantPlaneData.projection_weight_sum_bound (P : GaloisEquivariantPlaneData p M) : ∑ j, (P.projective_coordinate j).mul_volume_ball_le_lintegral_of_circle_average + ∑ a, ∑ b, (P.residue_pair_value_1 a b).mul_volume_ball_le_lintegral_of_circle_average =
    (p + 1) * (P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ j, ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average) := matrix_polynomial_condition.projection_weight_sum_bound P
theorem GaloisEquivariantPlaneData.count_1 (P : GaloisEquivariantPlaneData p M) : ∑ j, isi_100 (P.projective_coordinate j) ^ 2 + ∑ a, ∑ b, isi_100 (P.residue_pair_value_1 a b) ^ 2 -
    p * (isi_100 P.c.z ^ 2 + ∑ j, ∑ a, isi_100 (P.z j a) ^ 2) ≤ isi_100 P.reindexed_weighted_element ^ 2 := by
  obtain ⟨n, h₁, h₂⟩ := (P.eventually_plane_integral_estimate.and P.compare_local_measure_profiles).exists
  have h := h₁.trans h₂
  have hc : (Fintype.card (OnePoint (ZMod p)) : ℝ) = p + 1 := by
    have : Fintype.card (OnePoint (ZMod p)) = Fintype.card (Option (ZMod p)) := Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_option, ZMod.card]; push_cast; ring
  have hT := P.projection_weight_expansion
  have hP := P.projection_weight_sum_bound
  simp only [exists_separating_dot_product, sum_prod_dot_product, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, hc, hT] at h
  have e : ∑ a, ∑ b, (P.residue_pair_value_1 a b).mul_volume_ball_le_lintegral_of_circle_average =
      (p + 1) * (P.c.z.mul_volume_ball_le_lintegral_of_circle_average + ∑ j, ∑ a, (P.z j a).mul_volume_ball_le_lintegral_of_circle_average) - ∑ j, (P.projective_coordinate j).mul_volume_ball_le_lintegral_of_circle_average := by linarith
  rw [e] at h
  nlinarith [h]
variable [CharP K p] [PerfectRing K p]
theorem energy_gap_le_perturbed_norm_sq (f : ℕ) (c : CoreHypotheses M) (z : OnePoint (ZMod p) → ZMod p → M.F) (s : OnePoint K) :
    let z₀ : M.F := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z
    let h_loc_9621 : M.F := ((ThresholdIndexedPath.frobenius_scaling_of_pow_mem_subring K p).Q f)⁻¹ • c.z'
    ∑ j, isi_100 (linear_relation_space p (prime_field_projective_points p K) (projective_residue_function z₀ z j)) ^ 2 + ∑ a, ∑ b, isi_100 (linear_relation_space p (prime_field_projective_points p K) (residue_point_family z a b)) ^ 2 -
        p * (isi_100 z₀ ^ 2 + ∑ j, ∑ a, isi_100 (z j a) ^ 2) ≤
      isi_100 (finite_point_modification p (prime_field_projective_points p K) (lift_projective_values p fun j => (linear_relation_space p (prime_field_projective_points p K) (projective_residue_function z₀ z j)).matrix_action_value f OnePoint.infty c) s ⊞₂
        (p : ℝ≥0) • h_loc_9621) ^ 2 := matrix_polynomial_condition.galois_plane_filtration_bound GaloisEquivariantPlaneData.count_1 GaloisEquivariantPlaneData.bounded_projective_filtration f c z s
end Ari_102.PrimeLocalAnalysis
