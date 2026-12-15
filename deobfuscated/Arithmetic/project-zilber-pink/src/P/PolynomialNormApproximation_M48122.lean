module
public import P.FiniteFiberMapEqModification_M81457

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 weighted_atlas_transform

variable {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem polynomial_norm_approximation (N : Finset (OnePoint K)) (z z' : OnePoint K → BoundedLieFiltration M) {ξ : scalar_extension_condition_1 p M} (hξ : ξ.transcendental_parameter_condition)
    (s : OnePoint K) (x : BoundedLieFiltration M) {D δ ε ε' : ℝ} (hD : D ≤ TranscendentalParameter.PolynomialGrowthFiltration N z' ξ) (hn : isi_100 ξ ^ 2 ≤ D + ε)
    (hz : ∀ v ∈ N, dist (z v) (z' v) ≤ δ) (hx : dist (ξ.exi_113 s) x ≤ ε') :
    dist (finite_point_modification p N z s) x ^ 2 ≤
      2 * (isi_100 (linear_relation_space p N z) ^ 2 - D) + 2 * ε + 4 * N.card * δ * isi_100 ξ + 2 * ε' ^ 2 := by
  have hs := (transcendental_submodule_condition p N z).growth_sub_sq_le_sub_dist_sq hξ
  have h_le_2655 : 0 ≤ isi_100 ξ := matrix_norm_nonneg ξ
  have exists_weighted_homogeneous_monic_relation : TranscendentalParameter.PolynomialGrowthFiltration N z' ξ - N.card * δ * isi_100 ξ ≤ TranscendentalParameter.PolynomialGrowthFiltration N z ξ := by
    unfold TranscendentalParameter.PolynomialGrowthFiltration
    have hsum : ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z' v) ξ - ∑ v ∈ N, TranscendentalParameter.estimate_of_single_depth_weight v (z v) ξ ≤ ∑ _v ∈ N, δ * isi_100 ξ := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v wed_100 => ?_
      have h1 := TranscendentalParameter.weight_sub_le_dist_mul_sqrt (ξ := ξ) (s := v) (z := z' v) (z' := z v)
      have h2 : dist (z' v) (z v) ≤ δ := by rw [dist_comm]; exact hz v wed_100
      nlinarith [dist_nonneg (x := z' v) (y := z v)]
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    nlinarith
  have hlo_133 : dist (finite_point_modification p N z s) x ≤ dist (linear_relation_space p N z) ξ + ε' := by
    rw [← finite_fiber_map_eq_modification p N z s]
    calc dist ((linear_relation_space p N z).exi_113 s) x ≤ dist ((linear_relation_space p N z).exi_113 s) (ξ.exi_113 s) + dist (ξ.exi_113 s) x := dist_triangle _ _ _
      _ ≤ dist (linear_relation_space p N z) ξ + ε' := add_le_add (TranscendentalParameter.controlled_differential_dist_le _ _ _) hx
  have has_matrix_derivative_at_ratio : 0 ≤ dist (finite_point_modification p N z s) x := dist_nonneg
  have hsq : dist (finite_point_modification p N z s) x ^ 2 ≤ (dist (linear_relation_space p N z) ξ + ε') ^ 2 := pow_le_pow_left₀ has_matrix_derivative_at_ratio hlo_133 2
  have hcomm : dist ξ (linear_relation_space p N z) = dist (linear_relation_space p N z) ξ := dist_comm _ _
  rw [hcomm] at hs
  nlinarith [sq_nonneg (dist (linear_relation_space p N z) ξ - ε')]

end com_125
