module
public import P.ScaledThetaLineNormBound_M19696
public import P.ExistsExponentialCountingParameters_M52070

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125.Cone
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime]

theorem is_open_prime_domain (hW : pri_102) : IsOpen (ima_100 p) := by
  rw [hW.1 p]
  exact isOpen_Ioo

theorem exists_open_superset_small_diff (hW : pri_102) {U : Set ℝ} (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) {ρ : ℝ}
    (hρ : 0 < ρ) : ∃ V, IsOpen V ∧ U ⊆ V ∧ V ⊆ ima_100 p ∧ (rea_101 p).real (V \ U) < ρ := by
  haveI := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  obtain ⟨V₀, h_arg_9304, h_ne_zero_1096, -, hlt⟩ :=
    hU.exists_isOpen_diff_lt (μ := rea_101 p) (measure_ne_top _ _) (ENNReal.ofReal_pos.mpr hρ).ne'
  refine ⟨V₀ ∩ ima_100 p, h_ne_zero_1096.inter (is_open_prime_domain hW), fun x hx => ⟨h_arg_9304 hx, hUI hx⟩, Set.inter_subset_right, ?_⟩
  have hle : rea_101 p ((V₀ ∩ ima_100 p) \ U) ≤ rea_101 p (V₀ \ U) :=
    measure_mono (Set.diff_subset_diff_left Set.inter_subset_left)
  exact ENNReal.toReal_lt_of_lt_ofReal (hle.trans_lt hlt)

theorem summable_weight_of_small_diff (hW : pri_102) {U V : Set ℝ} (hU : MeasurableSet U) (hV : MeasurableSet V) (hUV : U ⊆ V)
    (h_loc_23300 : V ⊆ ima_100 p) :
    summable_on_cone_of_polynomial_bound p (recursive_weight_bound V) (recursive_weight_bound U) ≤ (p : ℝ) ^ 2 * (rea_101 p).real (V \ U) ∧
      summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (recursive_weight_bound V) ≤ (p : ℝ) ^ 2 * (rea_101 p).real (V \ U) := by
  haveI := Ari_102.Pri_101.OrthogonalIdempotentDecomposition_1.is_finite_measure_real_line (p := p)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ μ, ((recursive_weight_bound V μ : ℝ) - recursive_weight_bound U μ) ^ 2 ≤ (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ := by
    intro μ
    by_cases hμU : μ ∈ U
    · have h_loc_21540 := hUV hμU
      rw [Set.indicator_of_notMem fun h => h.2 hμU]
      unfold recursive_weight_bound
      rw [Set.indicator_of_mem hμU, Set.indicator_of_mem h_loc_21540]
      simp
    · by_cases h_loc_21540 : μ ∈ V
      · rw [Set.indicator_of_mem (show μ ∈ V \ U from ⟨h_loc_21540, hμU⟩)]
        unfold recursive_weight_bound
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_mem h_loc_21540]
        have h1 := one_lt_and_lt_prime_of_mem hW (h_loc_23300 h_loc_21540)
        rw [Real.coe_toNNReal _ (by linarith [h1.1])]
        simp only [NNReal.coe_zero, sub_zero]
        nlinarith [h1.1, h1.2]
      · rw [Set.indicator_of_notMem fun h => h_loc_21540 h.1]
        unfold recursive_weight_bound
        rw [Set.indicator_of_notMem hμU, Set.indicator_of_notMem h_loc_21540]
        simp
  have hint : Integrable ((V \ U).indicator fun _ => (p : ℝ) ^ 2) (rea_101 p) :=
    (integrable_const _).indicator (hV.diff hU)
  have com_102 : ∫ μ, (V \ U).indicator (fun _ => (p : ℝ) ^ 2) μ ∂rea_101 p = (p : ℝ) ^ 2 * (rea_101 p).real (V \ U) := by
    rw [integral_indicator_const _ (hV.diff hU), smul_eq_mul, mul_comm]
  constructor
  · unfold summable_on_cone_of_polynomial_bound
    rw [← com_102]
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall exists_ad_nilpotent_eigenvector_of_row_pairings)
  · unfold summable_on_cone_of_polynomial_bound
    rw [← com_102]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun μ => sq_nonneg _) hint
      (Filter.Eventually.of_forall fun μ => ?_)
    show ((recursive_weight_bound U μ : ℝ) - recursive_weight_bound V μ) ^ 2 ≤ _
    rw [show ((recursive_weight_bound U μ : ℝ) - recursive_weight_bound V μ) ^ 2 = ((recursive_weight_bound V μ : ℝ) - recursive_weight_bound U μ) ^ 2 by ring]
    exact exists_ad_nilpotent_eigenvector_of_row_pairings μ

theorem inv_card_le_one_sub_inv_card_1 {N : Finset (OnePoint (ZMod p))} (hk : 3 ≤ N.card) :
    (N.card : ℝ≥0)⁻¹ ≤ 1 - (N.card : ℝ≥0)⁻¹ := by
  have h1 : (N.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N.card))
  rw [← NNReal.coe_le_coe, NNReal.coe_sub h1]
  have prime_measure_eq_4 : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  have : (N.card : ℝ)⁻¹ ≤ 3⁻¹ := inv_anti₀ (by norm_num) prime_measure_eq_4
  push_cast
  linarith

variable {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n : ℕ}
  {N : Finset (OnePoint (ZMod p))} {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} {m : ℕ} {U : Set ℝ}

theorem sum_direction_eq_card (hW : pri_102) {V : Set ℝ} (hV : IsOpen V) (h_loc_23300 : V ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    real_place_factor p N (theta_direction_element S n m (recursive_weight_bound V) E₁ E₂) s = (N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound V) E₁ E₂ s := by
  have hε := inv_card_le_one_sub_inv_card_1 hk
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  refine PrimeResidueMeasure_1.eq_of_pairing_bounds ?_ (scaled_theta_line_norm_bound S hW hV h_loc_23300 hm hk hE s)
  have height_linear_forms_le := projective_residue_weight_successor S hW hV.measurableSet h_loc_23300 hm hk hE s
  rw [← theta_line_scale_eq S V congruent_one_pow s, projective_residue_weight_interval S hW hV.measurableSet h_loc_23300 hm hε hE (N.card : ℝ≥0) s]
  refine height_linear_forms_le.trans (le_of_eq ?_)
  have matrix_comparison_of_local_data : (N.card : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
    exact this.ne'
  rw [NNReal.coe_sub congruent_one_pow]
  push_cast
  field_simp
  ring

theorem exists_subset_of_card_ge_three (hW : pri_102) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) (hm : m < n) (hk : 3 ≤ N.card)
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (s : OnePoint (ZMod p)) :
    isi_100 ((N.card : ℝ≥0) • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) ^ 2 ≤
      matrix_family_bilinear_form (real_place_factor p N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) s)
        ((N.card : ℝ≥0) • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s) := by
  have hε := inv_card_le_one_sub_inv_card_1 hk
  have congruent_one_pow : (N.card : ℝ≥0)⁻¹ ≤ 1 := hε.trans tsub_le_self
  have matrix_comparison_of_local_data : (0 : ℝ) < N.card := by exact_mod_cast (by omega : 0 < N.card)
  have h_loc_10033 := recursive_weight_prime_condition hW hU hUI
  have key : real_place_factor p N (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂) s =
      (N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s := by
    refine eq_of_forall_dist_le fun δ hδ => ?_
    set ρ : ℝ := (δ / (2 * N.card)) ^ 2 / (2 * m + 2) with h_loc_19799
    have hρ : 0 < ρ := by positivity
    have hp0 : (0 : ℝ) < (p : ℝ) ^ 2 := by
      have := (Fact.out : p.Prime).pos
      positivity
    obtain ⟨V, hVo, hUV, h_loc_23300, h_mem_291⟩ := exists_open_superset_small_diff hW hU hUI (div_pos hρ hp0)
    obtain ⟨h_arg_1827, h_arg_5217⟩ := summable_weight_of_small_diff hW hU hVo.measurableSet hUV h_loc_23300
    have h_loc_18716 : (p : ℝ) ^ 2 * (rea_101 p).real (V \ U) ≤ ρ := by
      rw [lt_div_iff₀ hp0] at h_mem_291
      linarith
    have h_loc_19474 := recursive_weight_prime_condition hW hVo.measurableSet h_loc_23300
    have hb : 0 ≤ δ / (2 * N.card) := by positivity
    have h_loc_21028 : (2 * m + 2) * ρ = (δ / (2 * N.card)) ^ 2 := by
      rw [h_loc_19799]
      field_simp
    have outside_exceptional_primes : ∀ v, dist (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂ v) (theta_direction_element S n m (recursive_weight_bound V) E₁ E₂ v) ≤ δ / (2 * N.card) := by
      intro v
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [theta_direction_dist_bound S h_loc_10033 h_loc_19474 hm hE v, ← h_loc_21028]
      have h0 : 0 ≤ summable_on_cone_of_polynomial_bound p (recursive_weight_bound U) (recursive_weight_bound V) := integral_nonneg fun _ => sq_nonneg _
      nlinarith [h_arg_5217, h_loc_18716]
    have h_loc_176 : dist (theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound V) E₁ E₂ s)
        (theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s) ≤ δ / (2 * N.card) := by
      refine (sq_le_sq₀ dist_nonneg hb).1 ?_
      rw [theta_line_dist_sq S h_loc_19474 h_loc_10033 hm congruent_one_pow hE s, ← h_loc_21028]
      have h0 : 0 ≤ summable_on_cone_of_polynomial_bound p (recursive_weight_bound V) (recursive_weight_bound U) := integral_nonneg fun _ => sq_nonneg _
      have e1 : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : ((1 - (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast tsub_le_self
        nlinarith [NNReal.coe_nonneg (1 - (N.card : ℝ≥0)⁻¹)]
      have e2 : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ^ 2 ≤ 1 := by
        have : (((N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast congruent_one_pow
        nlinarith [NNReal.coe_nonneg (N.card : ℝ≥0)⁻¹]
      nlinarith [h_arg_1827, h_loc_18716]
    calc dist (real_place_factor p N (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂) s)
          ((N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s)
        ≤ dist (real_place_factor p N (theta_direction_element S n m (recursive_weight_bound U) E₁ E₂) s) (real_place_factor p N (theta_direction_element S n m (recursive_weight_bound V) E₁ E₂) s) +
            dist (real_place_factor p N (theta_direction_element S n m (recursive_weight_bound V) E₁ E₂) s)
              ((N.card : ℝ≥0) • theta_line_value S n m (N.card : ℝ≥0)⁻¹ (recursive_weight_bound U) E₁ E₂ s) := dist_triangle _ _ _
      _ ≤ ∑ _v ∈ N, δ / (2 * N.card) + (N.card : ℝ≥0) * (δ / (2 * N.card)) := by
          refine add_le_add ((ContinuousMeasureTheory_1.dist_place_factor_le_sum N s).trans (Finset.sum_le_sum fun v _ => outside_exceptional_primes v)) ?_
          rw [sum_direction_eq_card S hW hVo h_loc_23300 hm hk hE s, MetricCone.dist_smul_smul]
          exact mul_le_mul_of_nonneg_left h_loc_176 (NNReal.coe_nonneg _)
      _ = δ := by
          rw [Finset.sum_const, nsmul_eq_mul, NNReal.coe_natCast]
          field_simp
          ring
  rw [← theta_line_scale_eq S U congruent_one_pow s] at key
  have commutator_of_weight_vector : real_place_factor p N (fun v => projective_residue_weight S n (pri_103 (m + 1) (recursive_weight_bound U)) (pri_103 m (recursive_weight_bound U)) E₁ E₂ v) s =
      (N.card : ℝ≥0) • projective_residue_weight S n (interval_weight_sequence U m (N.card : ℝ≥0)⁻¹) (scale_weight_1 U m (N.card : ℝ≥0)⁻¹) E₁ E₂ s := key
  rw [commutator_of_weight_vector, pairing_self_eq_norm_sq]

end com_125.Cone
