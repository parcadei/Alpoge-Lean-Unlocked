module

public import P.MatrixReductionOfAuxiliaryBounds_M99299

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions.LocalPeriodChart

open Ari_102 Ari_102.weighted_atlas_transform MetricCone

theorem matrix_coordinate_sqrt_bound {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} (hM : M.paired_integrals_eq_diagonal = 1) {k' : ℕ} (D' : weighted_atlas_transform.Data_1 M k')
    (hk' : 2 ≤ k') {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D'.uniform_polynomial_criterion (matrix_coordinate_pair g)) :
    √(isi_100 (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair g)) ^ 2 + D'.exi_107.polynomial_measure_constant D'.exi_107 / (k' : ℝ) ^ 2 -
        2 * D'.exi_107.estimate_of_single_depth_weight g (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair g)) / (k' : ℝ)) = 0 := by
  have matrix_comparison_of_local_data : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hp : matrix_coordinate_pair g ≠ 0 := by
    intro h
    apply hg
    simp only [matrix_coordinate_pair, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2]
    ring
  have h1 := weighted_atlas_transform.estimate_single_depth_ge D' hk' hg hoff (k' : NNReal) (by simp) (by positivity) D'.exi_107
  have h3 : D'.exi_107.polynomial_measure_constant D'.exi_107 = isi_100 (D'.exi_107.exi_113 (matrix_coordinate_pair g)) ^ 2 := FixedPairDecomposition.invariant_eq_square D'.exi_107 hp
  have h2 : isi_100 (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair g)) =
      (k' : ℝ)⁻¹ * isi_100 (D'.exi_107.exi_113 (matrix_coordinate_pair g)) := by
    rw [gauss_valuation_smul]
    simp
  rw [Real.sqrt_eq_zero']
  rw [h2]
  rw [h3] at h1 ⊢
  simp only [NNReal.coe_natCast] at h1
  set N := isi_100 (D'.exi_107.exi_113 (matrix_coordinate_pair g))
  set C := D'.exi_107.estimate_of_single_depth_weight g (((k' : NNReal))⁻¹ • D'.exi_107.exi_113 (matrix_coordinate_pair g))
  have h4 : N ^ 2 / (k' : ℝ) ^ 2 ≤ C / k' := by
    rw [show N ^ 2 / (k' : ℝ) ^ 2 = N ^ 2 / k' / k' by ring]
    exact div_le_div_of_nonneg_right h1 matrix_comparison_of_local_data.le
  have h5 : ((k' : ℝ)⁻¹ * N) ^ 2 = N ^ 2 / (k' : ℝ) ^ 2 := by
    field_simp
  rw [h5]
  have : 2 * C / k' = 2 * (C / k') := by ring
  rw [this]
  linarith

end ExtendedRiemannHypothesis_1.AdicLiftingConditions.LocalPeriodChart
