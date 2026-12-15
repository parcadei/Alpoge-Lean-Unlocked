module

public import P.ValuationPowDegreeLeOfTotalDegreeLe_M47837
public import P.MeasureMapDifferenceBound_M60017

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 MetricCone weighted_atlas_transform

variable {A : DenseRationalPlaceSystem} (P : Nat.Primes)

theorem finite_fiber_matrix_bound {𝔟 : SaturatedSiegelFamilyData A.M} (h : 𝔟.polynomial_measure_principle) (u : ℤ) {x : A.M.F} {R : ℕ} (hx : is_bounded_integral_filtration x R) {q : ℕ}
    (hq : 2 * R ≤ q) :
    𝔟.matrix_action_weight (gal_200 u) x R ≤
      matrix_family_bilinear_form (Mri_100.algebraic_independent_of_adjoin_eq_top ((restrict_model P 𝔟).exi_113 (kronecker_mul_vec_apply_1 P (u : ZMod P), 1))) (A.map_105 P x) + valuation_pow_degree_le_of_total_degree_le P 𝔟 (u : ZMod P) q := by
  set v : ZMod P := (u : ZMod P) with wed_100
  have dif_105 : (gal_200 u).det ≠ 0 := by simp [gal_200, Matrix.det_fin_two]
  have hdet' : (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)).det ≠ 0 := by rw [det_projective_point_matrix]; exact one_ne_zero
  obtain ⟨hfin, hrk, -, -⟩ := model_transform_bounds P h
  have hL : A.red P (exists_common_integral_basis x R) = exists_common_integral_basis (A.map_105 P x) R := by
    unfold exists_common_integral_basis
    rw [DenseRationalPlaceSystem.derivative_sum_reduction]
    congr 1
  have key : ∀ e, Fin_101.eta_100 (𝔟.exists_glued_residue_data (gal_200 u) (2 * R) ⊓ exists_common_integral_basis x R) ≤
      Fin_101.eta_100 (𝔟.exists_glued_residue_data (gal_200 u) (2 * R)) + Fin_101.eta_100 ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) ⊓
        exists_common_integral_basis (A.map_105 P x) R) - Fin_101.eta_100 ((restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e)) := by
    intro e
    have hj := row_update_matrix_eq_rat_cast u (2 * R) e
    have h_loc_6251 := row_update_matrix_eq_residue_cast P u (2 * R) e
    have e1 := measure_map_difference_bound (induced_rectangular_matrix (gal_200 u) (2 * R) e) (𝔟.b e) (exists_common_integral_basis x R)
    have h_loc_10644 : A.red P (𝔟.b e ⊓ (exists_common_integral_basis x R).exi_108 (induced_rectangular_matrix (gal_200 u) (2 * R) e)) ≤
        A.red P (𝔟.b e) ⊓ (exists_common_integral_basis (A.map_105 P x) R).exi_108 (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e) := by
      rw [hj, h_loc_6251, ← hL]
      exact DenseRationalPlaceSystem.bound_after_specialization P _ _ _
    have e2 : Fin_101.eta_100 (𝔟.b e ⊓ (exists_common_integral_basis x R).exi_108 (induced_rectangular_matrix (gal_200 u) (2 * R) e)) ≤
        Fin_101.eta_100 (A.red P (𝔟.b e) ⊓ (exists_common_integral_basis (A.map_105 P x) R).exi_108 (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e)) := by
      rw [← A.eventually_exists_bounded_ratio_multiplier_1 P (𝔟.b e ⊓ (exists_common_integral_basis x R).exi_108 (induced_rectangular_matrix (gal_200 u) (2 * R) e))]
      exact Fin_101.ratio_multiplier_mono h_loc_10644
    have spe_100 := measure_map_difference_bound (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e) (A.red P (𝔟.b e)) (exists_common_integral_basis (A.map_105 P x) R)
    have hsub : (A.red P (𝔟.b e)).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e) ≤
        (restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) :=
      (le_iSup (fun e => (restrict_siegel_family P 𝔟 e).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e)) e).trans
        (model_fiber_le_restricted_space P h v (2 * R))
    have finite_prime_condition_of_max_valuation_diff : Fin_101.eta_100 ((A.red P (𝔟.b e)).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e) ⊓ exists_common_integral_basis (A.map_105 P x) R) ≤
        Fin_101.eta_100 ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) ⊓ exists_common_integral_basis (A.map_105 P x) R) :=
      Fin_101.ratio_multiplier_mono (inf_le_inf_right _ hsub)
    have integral_polynomial_hypothesis_of_aux_conditions := A.eventually_exists_bounded_ratio_multiplier_1 P (𝔟.b e)
    have hX := map_le_glued_residue 𝔟 dif_105 (2 * R) e
    have hm := Fin_101.weight_sup_add_weight_inf ((𝔟.b e).map (induced_rectangular_matrix (gal_200 u) (2 * R) e)) (𝔟.exists_glued_residue_data (gal_200 u) (2 * R) ⊓ exists_common_integral_basis x R)
    have h7 : (𝔟.b e).map (induced_rectangular_matrix (gal_200 u) (2 * R) e) ⊓ (𝔟.exists_glued_residue_data (gal_200 u) (2 * R) ⊓ exists_common_integral_basis x R) =
        (𝔟.b e).map (induced_rectangular_matrix (gal_200 u) (2 * R) e) ⊓ exists_common_integral_basis x R := by
      rw [← inf_assoc, inf_eq_left.2 hX]
    have h_loc_9582 : Fin_101.eta_100 ((𝔟.b e).map (induced_rectangular_matrix (gal_200 u) (2 * R) e) ⊔ (𝔟.exists_glued_residue_data (gal_200 u) (2 * R) ⊓ exists_common_integral_basis x R)) ≤
        Fin_101.eta_100 (𝔟.exists_glued_residue_data (gal_200 u) (2 * R)) := Fin_101.ratio_multiplier_mono (sup_le hX inf_le_left)
    rw [h7] at hm
    show _ ≤ _ - Fin_101.eta_100 ((A.red P (𝔟.b e)).map (induced_rectangular_matrix (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) e))
    linarith
  have hlim := (tendsto_finite_rank_measure_2 P 𝔟 v (2 * R)).const_sub
    (Fin_101.eta_100 (𝔟.exists_glued_residue_data (gal_200 u) (2 * R)) + Fin_101.eta_100 ((restrict_model P 𝔟).exists_glued_residue_data (projective_point_matrix (exists_complex_point_of_maximal_ideal P v)) (2 * R) ⊓
      exists_common_integral_basis (A.map_105 P x) R))
  have blo_104 := ge_of_tendsto' hlim key
  have h_loc_11173 := SaturatedSiegelFamilyData.rank_glued_eq_mul 𝔟 dif_105 (2 * R)
  have hb := ideal_filtration_pairing hfin hdet' (DenseRationalPlaceSystem.bounded_filtration_map_residue P hx)
  have hz := complex_point_matrix_coordinates P v
  simp only [matrix_coordinate_pair] at hz
  rw [hz] at hb
  have hom : valuation_pow_degree_le_of_total_degree_le P 𝔟 v (2 * R) ≤ valuation_pow_degree_le_of_total_degree_le P 𝔟 v q := valuation_exponent_mono P h v hq
  unfold SaturatedSiegelFamilyData.matrix_action_weight at hb ⊢
  unfold valuation_pow_degree_le_of_total_degree_le at hom
  rw [hrk] at hb
  push_cast at h_loc_11173 hom ⊢
  unfold valuation_pow_degree_le_of_total_degree_le
  linarith

end com_125
