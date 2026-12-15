module
public import P.GaloisScaleData_M64671
public import P.ExistsBoxApproximation_M60992
public import P.EntropyLeOfObservable_M67268

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace com_125.Field.Quantitative_1.GaloisInvariance
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem uniform_observable_scale_bound (w : FlatUltrafilterModel L) {T pair_indexed_matrix t : ℝ} (hT : 100 ≤ T) (hundred_le_matrix_index : 100 ≤ pair_indexed_matrix) (extension_size_le : w.extension_set_of_finset ≤ T)
    (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : t ≤ pair_indexed_matrix) {Θ : Type} [Fintype Θ] (Z : characteristic_locus → Θ) (int_109 : siegel_uniformization_1 Z)
    (hΘ : (Fintype.card Θ : ℝ) ≤ Real.exp (2 * T)) :
    ∃ y : w.W.M.F, w.type_a_weight_parity_condition y ∧ is_bounded_integral_filtration y (ceil_sq_mul_sq pair_indexed_matrix T) ∧ w.height_1 y ≤ pair_indexed_matrix ^ 2 * T ^ 2 ∧
      dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) ≤ 3 ∧
      (∀ P ∈ w.GermExpressionBound, dist (w.dist_le_of_rare_residue_error P y) (t.toNNReal • witt_lift_matrix_condition (w.A.res P) Z) ≤ 3) ∧
      isi_100 y ^ 2 ≤ 10 * pair_indexed_matrix ^ 2 * T := by
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_loc_20694 : Loc Z := int_109.1
  have h_mem_1333 : Ari_102.PrimeLocalAnalysis.H Z ≤ 2 * T := by
    rw [siegel_uniformization_1.H int_109]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Θ)).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; linarith
    · exact (Real.log_le_iff_le_exp h0).mpr hΘ
  have h_le_7456 : Ari_102.PrimeLocalAnalysis.H Z ≤ T ^ 2 := by nlinarith
  have h_loc_3903 : Real.log T ≤ T := (Real.log_le_sub_one_of_pos adj_101).trans (by linarith)
  have h_loc_6864 : Real.log t ≤ pair_indexed_matrix := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have exh_100 : Real.log (T * t) ≤ T + pair_indexed_matrix := by
    rw [Real.log_mul (by linarith) (by linarith)]; linarith
  have hR₀ : t * 20 * T * (1 + Real.log (T * t)) + 3 ≤ (ceil_sq_mul_sq pair_indexed_matrix T : ℝ) := by
    have h1 : t * 20 * T * (1 + Real.log (T * t)) ≤ pair_indexed_matrix * 20 * T * (1 + T + pair_indexed_matrix) := by
      have hlo_200 : 0 ≤ 1 + Real.log (T * t) := by
        have := Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ T * t); linarith
      calc t * 20 * T * (1 + Real.log (T * t)) ≤ pair_indexed_matrix * 20 * T * (1 + Real.log (T * t)) := by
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
  obtain ⟨y, hf, hint, hD, hd, -, hP⟩ := exists_box_approximation w h_loc_20694 pol_110 h_le_7456 mem_base_of_mem_dvr_localizations hR₀
  refine ⟨y, hf, hint, ?_, hd, hP, ?_⟩
  · have hX : 0 ≤ t * T + t + 1 := by positivity
    have e1 : w.extension_set_of_finset * (t * T + t + 1) ≤ T * (t * T + t + 1) := mul_le_mul_of_nonneg_right extension_size_le hX
    have e2 : T * (t * T + t + 1) ≤ pair_indexed_matrix ^ 2 * T ^ 2 := by
      have evr_100 : t * T ≤ pair_indexed_matrix * T := mul_le_mul_of_nonneg_right ht adj_101.le
      have blm_100 : pair_indexed_matrix * T + pair_indexed_matrix + 1 ≤ pair_indexed_matrix ^ 2 * T := by nlinarith
      nlinarith
    linarith
  · have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.W Z) ^ 2 = Ari_102.PrimeLocalAnalysis.H Z := local_value_sq_eq h_loc_20694
    have h_loc_860 : isi_100 (witt_lift_matrix_condition w.W Z) ≤ 2 * √T := by
      have h0 : 0 ≤ isi_100 (witt_lift_matrix_condition w.W Z) := dist_nonneg
      have hs : (2 * √T) ^ 2 = 4 * T := by rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
      nlinarith [Real.sqrt_nonneg T]
    have hny : isi_100 y ≤ 3 + t * (2 * √T) := by
      have h1 : isi_100 y ≤ dist y (t.toNNReal • witt_lift_matrix_condition w.W Z) + isi_100 (t.toNNReal • witt_lift_matrix_condition w.W Z) :=
        dist_triangle _ _ _
      rw [MetricCone.gauss_valuation_smul, Real.coe_toNNReal _ (by linarith)] at h1
      have : t * isi_100 (witt_lift_matrix_condition w.W Z) ≤ t * (2 * √T) := mul_le_mul_of_nonneg_left h_loc_860 (by linarith)
      linarith
    have hy0 : 0 ≤ isi_100 y := dist_nonneg
    have h_loc_23778 : √T ^ 2 = T := Real.sq_sqrt (by linarith)
    have hb : t * (2 * √T) ≤ pair_indexed_matrix * (2 * √T) := mul_le_mul_of_nonneg_right ht (by positivity)
    have hsq : (3 + pair_indexed_matrix * (2 * √T)) ^ 2 ≤ 10 * pair_indexed_matrix ^ 2 * T := by
      nlinarith [Real.sqrt_nonneg T, sq_nonneg (3 - pair_indexed_matrix * (2 * √T)), Real.sqrt_le_sqrt (show (100:ℝ) ≤ T from hT)]
    nlinarith

end com_125.Field.Quantitative_1.GaloisInvariance
