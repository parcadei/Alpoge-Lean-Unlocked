module
public import P.PreservedUnderNonnegShift_M98724
public import P.LocalDefectBound_M63302
public import P.ScaledDistanceComparison_M31661
public import P.MulVolumeBallLeLintegralOfCircleAverag_M17602

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125.Field.Quantitative_1
open Ari_102 MetricCone Ari_102.PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

theorem local_derivation_defect_eq_zero_1 (p : PadicComplexValuation L) {u x : h.W.M.F} (hu : satisfies_masked_bounds h u) (hx : satisfies_masked_bounds h x) :
    local_derivation_defect (h.exists_alg_closed_valuation_extension p) u x = 0 := by
  have hu0 := hu.projection_eq_zero_of_galois
  have hx0 := hx.projection_eq_zero_of_galois
  have hiso := hu.symplectic_similitude_product_transport (masked_coefficient_condition_of_bounds h) p hx
  have hb := ((h.exists_alg_closed_valuation_extension p).pairing_le_and_dist_sq_le u x).2 ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties x x).2.1
  rw [(h.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value, normalize_eq_self_of_zero hu0, normalize_eq_self_of_zero hx0, dist_comm, hiso, MetricCone.dist_sq_eq_symm_integral] at hb
  have hnn := local_derivation_defect_nonneg (h.exists_alg_closed_valuation_extension p) hu0 hx0
  unfold local_derivation_defect at hnn ⊢
  linarith

theorem weighted_matrix_of_add_eq (p : PadicComplexValuation L) {x x' T T' Λ : h.W.M.F} (hx : satisfies_masked_bounds h x) (hx' : satisfies_masked_bounds h x')
    (hT : satisfies_masked_bounds h T) (hT' : satisfies_masked_bounds h T') (h_loc_8599 : Mri_100.compatible_ring_filtrations T T') (he : x ⊞₂ T = x' ⊞₂ T)
    (hkx : Mri_100.weighted_witt_matrix_condition T T' x') (h_le_4016 : Mri_100.weighted_witt_matrix_condition T T' Λ) (hΛ : Λ.mul_volume_ball_le_lintegral_of_circle_average = 0) :
    (h.exists_alg_closed_valuation_extension p).b Λ ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x) ≤ (h.exists_alg_closed_valuation_extension p).b Λ ((h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent x') := by
  have hx0 := hx.projection_eq_zero_of_galois
  have h_le_2045 := hx'.projection_eq_zero_of_galois
  have adj_101 := hT.projection_eq_zero_of_galois
  have hlo_132 := hT'.projection_eq_zero_of_galois
  have hd := local_derivation_defect_eq_zero_1 p hT hx
  have h1 := local_defect_bound (h.exists_alg_closed_valuation_extension p) hΛ hx0 adj_101
  rw [hd, mul_zero, Real.sqrt_zero, mul_zero, sub_zero, he] at h1
  have hk : Mri_100.weighted_witt_matrix_condition T T' (x' ⊞₂ T) := h_loc_8599.weighted_matrix_condition_add_2 hkx h_loc_8599.weighted_matrix_condition_self
  have hip : matrix_family_bilinear_form (x' ⊞₂ T) T' + matrix_family_bilinear_form (x' ⊞₂ T) T = 0 := by
    have := (h_loc_8599.filtration_split_iff (x' ⊞₂ T)).1 hk
    linarith
  have hm : (x' ⊞₂ T).mul_volume_ball_le_lintegral_of_circle_average = 0 := by rw [Mri_100.filtration_sum_projection, h_le_2045, adj_101, add_zero]
  have hsum : T' ⊞₂ T = 0 := h_loc_8599.symm
  have h2 := scaled_distance_comparison (h.exists_alg_closed_valuation_extension p) hm hlo_132 adj_101 hΛ hsum (hT'.dist_smul_image (masked_coefficient_condition_of_bounds h) p hT) hip
  rw [h_loc_8599.double_translate_eq_self hkx] at h2
  have h_loc_11652 := (h_loc_8599.filtration_split_iff Λ).1 h_le_4016
  linarith

end com_125.Field.Quantitative_1
