module

public import P.FiniteResidueFamilyBound_M07498
public import P.ExistsBoxApproximation_M21169
public import P.SiegelUniformizationCompEquiv_M36267
public import P.EntropyLeOfObservable_M67268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem exists_parity_approximation (w : FlatUltrafilterModel) {T pair_indexed_matrix lo : ℝ} (hT : 100 ≤ T) (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (hlo : 1 ≤ lo)
    (h_arg_6019 : lo ≤ pair_indexed_matrix) {Γ : Type} {Z : characteristic_locus → Γ} (int_109 : Loc Z) (hH : H Z ≤ 4 * T) :
    ∃ x' : w.A.M.F, w.A.type_a_weight_parity_condition x' ∧ is_bounded_integral_filtration x' (ceil_sq_mul_sq pair_indexed_matrix T) ∧ w.d.D x' ≤ 2000 * (lo * T + lo + 1) ∧
      dist x' (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ 3 ∧
      (∀ P : Nat.Primes, dist (w.A.map_105 P x') (lo.toNNReal • witt_lift_matrix_condition (w.A.res P) Z) ≤ 3) ∧
      isi_100 x' ^ 2 ≤ 10 * pair_indexed_matrix ^ 2 * T := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have h_le_7456 : H Z ≤ T ^ 2 := by nlinarith
  have h_loc_3903 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have h_le_5574 : Real.log lo ≤ pair_indexed_matrix := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have exh_100 : Real.log (T * lo) ≤ T + pair_indexed_matrix := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : lo * 20 * T * (1 + Real.log (T * lo)) + 3 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := by
    have h1 : lo * 20 * T * (1 + Real.log (T * lo)) ≤ pair_indexed_matrix * 20 * T * (1 + T + pair_indexed_matrix) := by
      have hlo_200 : 0 ≤ 1 + Real.log (T * lo) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * lo); linarith
      calc lo * 20 * T * (1 + Real.log (T * lo)) ≤ pair_indexed_matrix * 20 * T * (1 + Real.log (T * lo)) := by
            apply mul_le_mul_of_nonneg_right _ hlo_200
            nlinarith
        _ ≤ pair_indexed_matrix * 20 * T * (1 + T + pair_indexed_matrix) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
    have h2 : pair_indexed_matrix * 20 * T * (1 + T + pair_indexed_matrix) + 3 ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have a1 : 20 * pair_indexed_matrix * T ^ 2 ≤ pair_indexed_matrix ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hundred_le_matrix_index (by positivity : (0:ℝ) ≤ pair_indexed_matrix * T ^ 2)
        nlinarith [this]
      have a2 : 20 * pair_indexed_matrix ^ 2 * T ≤ pair_indexed_matrix ^ 2 * T ^ 2 / 5 := by
        have := mul_le_mul_of_nonneg_right hT (by positivity : (0:ℝ) ≤ pair_indexed_matrix ^ 2 * T)
        nlinarith [this]
      have a3 : 20 * pair_indexed_matrix * T + 3 ≤ pair_indexed_matrix ^ 2 * T ^ 2 / 5 := by
        have hbt : 10000 ≤ pair_indexed_matrix * T := by nlinarith
        have := mul_le_mul_of_nonneg_right hbt (by positivity : (0:ℝ) ≤ pair_indexed_matrix * T)
        nlinarith [this]
      nlinarith
    have h3 : pair_indexed_matrix ^ 2 * T ^ 2 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := Nat.le_ceil _
    linarith
  obtain ⟨y, hf, hint, hD, hd, hP⟩ := exists_box_approximation w.exists_bihomogeneous_coordinates int_109 pol_110 h_le_7456 hlo hR₀
  refine ⟨y, hf, hint, hD, hd, hP, ?_⟩
  have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ^ 2 = H Z := local_value_sq_eq int_109
  have h_loc_860 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ 2 * √T := by
    have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) := dist_nonneg
    have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
    nlinarith [Real.sqrt_nonneg T]
  have hny : isi_100 y ≤ 3 + lo * (2 * √T) := by
    have h1 : isi_100 y ≤ dist y (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) + isi_100 (lo.toNNReal • witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) :=
      dist_triangle _ _ _
    rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ (by linarith)] at h1
    have : lo * isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction Z) ≤ lo * (2 * √T) := mul_le_mul_of_nonneg_left h_loc_860 (by linarith)
    linarith
  have hy0 : 0 ≤ isi_100 y := dist_nonneg
  have h_loc_23778 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
  have hb : lo * (2 * √T) ≤ pair_indexed_matrix * (2 * √T) := mul_le_mul_of_nonneg_right h_arg_6019 (by positivity)
  have hsq : (3 + pair_indexed_matrix * (2 * √T)) ^ 2 ≤ 10 * pair_indexed_matrix ^ 2 * T := by
    nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - pair_indexed_matrix * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
  nlinarith

end com_125
