module

public import P.BoundedParameterSetOfLoc_M68071
public import P.DisjointAverageNormDistBounds_M28661
import P.AlgebraicIndependentOfAdjoinEqTop_M62551
import P.DistLeOfObservableFamilyClose_M80661
import P.MatrixFamilyPairingComm_M10674
import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100

variable {K : Type} [Field K] (W : NormalizedMeasureAction K) [W.IsDense] {Γ Δ Θ : Type}

namespace Bracket

theorem bounded_parameter_set_smul_of_loc {c : characteristic_locus → Δ} (hc : Loc c) (ρ : ℝ≥0) : bou_100 c (ρ • witt_lift_matrix_condition W c) :=
  (box_cone_and_is_closed_of_bounded_parameters c).1.smul ρ _ (bounded_parameter_set_of_loc hc)

theorem zero_mem_polar_cone : mem_polar_cone_1 (0 : W.M.F) := fun p _ => by simp

theorem smul_mem_polar_cone {c : characteristic_locus → Δ} (hc : Loc c) (ρ : ℝ≥0) : mem_polar_cone_1 (ρ • witt_lift_matrix_condition W c) :=
  (mem_polar_cone_of_local hc).smul ρ

theorem add_nsmul_eq_succ_smul (y : W.M.F) (m : ℝ≥0) : y ⊞₂ m • y = (1 + m) • y := by
  rw [← smul_add_smul_same, one_smul]

theorem add_smul_valuation {Z : characteristic_locus → Θ} {c : characteristic_locus → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_loc_6434 : mem_polar_cone_1 x)
    (hx : bou_100 Z x) (m : ℝ≥0) : (x ⊞₂ witt_lift_matrix_condition W c) ⊞₂ m • witt_lift_matrix_condition W c = x ⊞₂ (1 + m) • witt_lift_matrix_condition W c := by
  have h := (polar_cone_of_indep hZc h_loc_6434 (zero_mem_polar_cone W) (by rwa [box_zero_eq_top]) hx (box_cone_and_is_closed_of_bounded_parameters Z).1.zero (bounded_parameter_set_of_loc (W := W) hc)
    (bounded_parameter_set_smul_of_loc W hc m)).2.2
  rw [zero_box_add_1, box_zero_eq_top] at h
  rw [h, add_nsmul_eq_succ_smul]

theorem valuation_pairing_eq_entropy {Z : characteristic_locus → Θ} {c : characteristic_locus → Δ} (hc : Loc c) (hZc : Indep Z c) {x : W.M.F} (h_loc_6434 : mem_polar_cone_1 x)
    (hx : bou_100 Z x) : matrix_family_bilinear_form (witt_lift_matrix_condition W c) (x ⊞₂ witt_lift_matrix_condition W c) = H c := by
  have h := (polar_cone_of_indep hZc (zero_mem_polar_cone W) h_loc_6434 (by rwa [zero_box_add_1]) (box_cone_and_is_closed_of_bounded_parameters Z).1.zero hx (bounded_parameter_set_of_loc (W := W) hc)
    (bounded_parameter_set_of_loc (W := W) hc)).2.1
  rw [zero_box_add_1, bilinear_form_zero_left, zero_add, pairing_self_eq_norm_sq, local_value_sq_eq hc] at h
  exact h

theorem valuation_matrix_le_sqrt {c : characteristic_locus → Δ} (hc : Loc c) {T : ℝ} (hT : H c ≤ T) : isi_100 (witt_lift_matrix_condition W c) ≤ Real.sqrt T := by
  rw [← Real.sqrt_sq (matrix_norm_nonneg (witt_lift_matrix_condition W c)), local_value_sq_eq hc]
  exact Real.sqrt_le_sqrt hT

end Bracket

open Bracket

theorem polar_cone_parameter_bound {U : characteristic_locus → Γ} {V : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hU : Loc U) (hV : Loc V) (int_109 : Loc Z)
    (hUV : Indep U V) (h_loc_20441 : Indep (exi_114 Z U) V) {a x : W.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_6434 : mem_polar_cone_1 x) (hx : bou_100 Z x)
    {Λ e e' T : ℝ} (hΛ : 1 ≤ Λ) (lie_bracket_eq_zero_of_ne : 0 ≤ e') (h_le_936 : H U ≤ T) (analytic_polynomial_condition_94 : H V ≤ T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition W V) (x ⊞₂ witt_lift_matrix_condition W V) ≤ e) (h_loc_7251 : matrix_family_bilinear_form a (witt_lift_matrix_condition W (exi_114 U V)) ≤ e')
    (hei_109 : 0 ≤ matrix_family_bilinear_form a (witt_lift_matrix_condition W U) + e') :
    matrix_family_bilinear_form x (witt_lift_matrix_condition W U) ≤ 2 * Λ * e' + T / (2 * Λ) + e * (1 + Λ) * Real.sqrt T := by
  obtain ⟨l, h_loc_16046⟩ : ∃ l : ℝ≥0, (l : ℝ) = Λ := ⟨⟨Λ, by linarith⟩, rfl⟩
  have level_ne_one : (1 : ℝ≥0) ≤ l := by rw [← NNReal.coe_le_coe, h_loc_16046, NNReal.coe_one]; exact hΛ
  obtain ⟨m, hlm, h_loc_23855⟩ : ∃ m : ℝ≥0, 1 + m = l ∧ (m : ℝ) = Λ - 1 :=
    ⟨l - 1, add_tsub_cancel_of_le level_ne_one, by rw [NNReal.coe_sub level_ne_one, NNReal.coe_one, h_loc_16046]⟩
  have hm0 : (0 : ℝ) ≤ m := m.2
  have h_loc_18883 := independent_sum_and_orthogonality (W := W) hUV
  have h_le_6095 : mem_polar_cone_1 (witt_lift_matrix_condition W U) := mem_polar_cone_of_local hU
  have h_le_7201 : mem_polar_cone_1 (witt_lift_matrix_condition W V) := mem_polar_cone_of_local hV
  have hfU : bou_100 U (witt_lift_matrix_condition W U) := bounded_parameter_set_of_loc hU
  have h_ne_zero_128 : bou_100 V (witt_lift_matrix_condition W V) := bounded_parameter_set_of_loc hV
  have h_le_709 : 0 ≤ H U := entropy_nonneg U
  have h_le_3818 : 0 ≤ H V := entropy_nonneg V
  have adj_101 : 0 ≤ T := h_le_709.trans h_le_936
  have hsplit : (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) ⊞₂ m • (witt_lift_matrix_condition W U) = l • witt_lift_matrix_condition W (exi_114 U V) := by
    have h := (polar_cone_of_indep hUV h_le_6095 (h_le_6095.smul m) (by rw [add_nsmul_eq_succ_smul]; exact h_le_6095.smul _) hfU
      ((box_cone_and_is_closed_of_bounded_parameters U).1.smul m _ hfU) ((box_cone_and_is_closed_of_bounded_parameters V).1.smul l _ h_ne_zero_128) (box_cone_and_is_closed_of_bounded_parameters V).1.zero).2.2
    rw [box_zero_eq_top, box_zero_eq_top, add_nsmul_eq_succ_smul, hlm] at h
    rw [h, h_loc_18883.1, smul_metric_cone_box]
  have h_le_4758 : matrix_family_bilinear_form a (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) ≤ (2 * Λ - 1) * e' := by
    have h1 := pairing_box_add_of_opposite a (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) (m • (witt_lift_matrix_condition W U))
    rw [hsplit, matrix_family_bilinear_form_smul_right, matrix_family_bilinear_form_smul_right, h_loc_16046, h_loc_23855] at h1
    have h2 : (Λ - 1) * (-e') ≤ (Λ - 1) * matrix_family_bilinear_form a (witt_lift_matrix_condition W U) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Λ * matrix_family_bilinear_form a (witt_lift_matrix_condition W (exi_114 U V)) ≤ Λ * e' := mul_le_mul_of_nonneg_left h_loc_7251 (by linarith)
    nlinarith
  have hng : isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) ^ 2 = H U + Λ ^ 2 * H V := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, h_loc_18883.2, local_value_sq_eq hU, mul_pow, local_value_sq_eq hV, h_loc_16046]
    ring
  have h_subset_126 : isi_100 (witt_lift_matrix_condition W V) ^ 2 = H V := local_value_sq_eq hV
  have h_le_4422 : 2 * Λ * (isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V) - Λ * H V) ≤ H U := by
    have hG := matrix_norm_nonneg (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V)
    have hN := matrix_norm_nonneg (witt_lift_matrix_condition W V)
    have hsq : (2 * Λ * (isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V))) ^ 2 ≤ (2 * Λ ^ 2 * H V + H U) ^ 2 := by
      have : (2 * Λ * (isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V))) ^ 2 = 4 * Λ ^ 2 * ((H U + Λ ^ 2 * H V) * H V) := by
        rw [← hng, ← h_subset_126]; ring
      rw [this]; nlinarith [sq_nonneg (H U)]
    have hR : 0 ≤ 2 * Λ ^ 2 * H V + H U := add_nonneg (mul_nonneg (by positivity) h_le_3818) h_le_709
    have hL : 0 ≤ 2 * Λ * (isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V)) := mul_nonneg (by linarith) (mul_nonneg hG hN)
    have h_loc_16342 : 2 * Λ * (isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V)) ≤ 2 * Λ ^ 2 * H V + H U := by nlinarith
    nlinarith [h_loc_16342]
  have h1 : matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U) + Λ * matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) := by
    have := pairing_box_add_of_opposite (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U) (l • (witt_lift_matrix_condition W V))
    rwa [matrix_family_bilinear_form_smul_right, h_loc_16046] at this
  have h2 : matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form a (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) + isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V) := by
    have := pairing_sub_le_dist_mul_norm (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) (a ⊞₂ (witt_lift_matrix_condition W V)) a
    rw [dist_comm, dist_add_right_1, matrix_family_pairing_comm (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V), matrix_family_pairing_comm (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V)] at this
    linarith
  have h_loc_24015 : bou_100 (exi_114 Z U) x := hx.mono (FiniteMeasureModels.observable_relation_prime_power_zero_one Z U)
  have h_loc_3503 : bou_100 (exi_114 Z U) (witt_lift_matrix_condition W U) := hfU.mono (FiniteMeasureModels.coordinate_pair_relation Z U)
  have h_loc_8298 := h_loc_20441.symm
  have h5 : matrix_family_bilinear_form (x ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U) = matrix_family_bilinear_form x (witt_lift_matrix_condition W U) := by
    have h := (polar_cone_of_indep h_loc_8298 h_le_7201 (zero_mem_polar_cone W) (by rwa [box_zero_eq_top]) h_ne_zero_128 (box_cone_and_is_closed_of_bounded_parameters V).1.zero h_loc_24015 h_loc_3503).2.1
    rwa [zero_box_add_1, bilinear_form_zero_right, zero_add, binary_sum_comm] at h
  have abv_100 : matrix_family_bilinear_form (x ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W V) = H V := by
    have h := (polar_cone_of_indep h_loc_8298 h_le_7201 h_le_7201 (by rw [show (witt_lift_matrix_condition W V) ⊞₂ (witt_lift_matrix_condition W V) = (1 + 1 : ℝ≥0) • (witt_lift_matrix_condition W V) by rw [← smul_add_smul_same, one_smul]]; exact h_le_7201.smul _) h_ne_zero_128 h_ne_zero_128 h_loc_24015
      (box_cone_and_is_closed_of_bounded_parameters (exi_114 Z U)).1.zero).2.1
    rwa [box_zero_eq_top, bilinear_form_zero_right, add_zero, pairing_self_eq_norm_sq, h_subset_126, binary_sum_comm] at h
  have h_loc_23778 : isi_100 (witt_lift_matrix_condition W U) ≤ Real.sqrt T := valuation_matrix_le_sqrt W hU h_le_936
  have h_loc_7426 : isi_100 (witt_lift_matrix_condition W V) ≤ Real.sqrt T := valuation_matrix_le_sqrt W hV analytic_polynomial_condition_94
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hdU : matrix_family_bilinear_form (x ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U) ≤ matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W U) + Real.sqrt T * e := by
    have h := pairing_sub_profile_bound (witt_lift_matrix_condition W U) (a ⊞₂ (witt_lift_matrix_condition W V)) (x ⊞₂ (witt_lift_matrix_condition W V))
    have h' : isi_100 (witt_lift_matrix_condition W U) * dist (a ⊞₂ (witt_lift_matrix_condition W V)) (x ⊞₂ (witt_lift_matrix_condition W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_loc_23778 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition W U), matrix_family_pairing_comm (witt_lift_matrix_condition W U)] at h
    linarith [(abs_le.mp h).1]
  have h_mem_1413 : matrix_family_bilinear_form (x ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W V) ≤ matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W V) + Real.sqrt T * e := by
    have h := pairing_sub_profile_bound (witt_lift_matrix_condition W V) (a ⊞₂ (witt_lift_matrix_condition W V)) (x ⊞₂ (witt_lift_matrix_condition W V))
    have h' : isi_100 (witt_lift_matrix_condition W V) * dist (a ⊞₂ (witt_lift_matrix_condition W V)) (x ⊞₂ (witt_lift_matrix_condition W V)) ≤ Real.sqrt T * e :=
      mul_le_mul h_loc_7426 hd dist_nonneg (Real.sqrt_nonneg T)
    rw [matrix_family_pairing_comm (witt_lift_matrix_condition W V), matrix_family_pairing_comm (witt_lift_matrix_condition W V)] at h
    linarith [(abs_le.mp h).1]
  rw [h5] at hdU
  rw [abv_100] at h_mem_1413
  have h_le_3422 : Λ * H V ≤ Λ * matrix_family_bilinear_form (a ⊞₂ (witt_lift_matrix_condition W V)) (witt_lift_matrix_condition W V) + Λ * (Real.sqrt T * e) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h_mem_1413 (by linarith)
  have h_le_3902 : 0 < 2 * Λ := by linarith
  have hq : isi_100 (witt_lift_matrix_condition W U ⊞₂ l • witt_lift_matrix_condition W V) * isi_100 (witt_lift_matrix_condition W V) - Λ * H V ≤ T / (2 * Λ) := by
    rw [le_div_iff₀ h_le_3902]; nlinarith
  nlinarith

theorem fixed_parameter_height_bound {c : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hc : Loc c) (int_109 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_6434 : mem_polar_cone_1 x') (hfix : bou_100 Z x') {e e' T : ℝ}
    (h_loc_1738 : H c ≤ T) (hna : isi_100 a ≤ 2 * Real.sqrt T) (hnx : isi_100 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) ≤ e) (hn : |isi_100 a ^ 2 - isi_100 x' ^ 2| ≤ e') :
    |matrix_family_bilinear_form a (witt_lift_matrix_condition W c)| ≤ (e' + e * (6 * Real.sqrt T + e)) / 2 := by
  have hH : isi_100 (witt_lift_matrix_condition W c) ^ 2 = H c := local_value_sq_eq hc
  have adj_101 : 0 ≤ T := (entropy_nonneg c).trans h_loc_1738
  have hs : Real.sqrt T ^ 2 = T := Real.sq_sqrt adj_101
  have hs0 : 0 ≤ Real.sqrt T := Real.sqrt_nonneg T
  have hx0 : matrix_family_bilinear_form x' (witt_lift_matrix_condition W c) = 0 := bilinear_form_eq_zero_of_indep hZc h_loc_6434 hfix (bounded_parameter_set_of_loc hc)
  have hA := norm_add_sq_1 a (witt_lift_matrix_condition W c)
  have hB := norm_add_sq_1 x' (witt_lift_matrix_condition W c)
  have he : 0 ≤ e := dist_nonneg.trans hd
  have hAB : |isi_100 (a ⊞₂ witt_lift_matrix_condition W c) - isi_100 (x' ⊞₂ witt_lift_matrix_condition W c)| ≤ e :=
    (abs_dist_sub_le (a ⊞₂ witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) 0).trans hd
  have hB0 := matrix_norm_nonneg (x' ⊞₂ witt_lift_matrix_condition W c)
  have h_ne_zero_861 := matrix_norm_nonneg (a ⊞₂ witt_lift_matrix_condition W c)
  have finite_module_eq : isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ≤ 3 * Real.sqrt T := by
    have hx2 : isi_100 x' ^ 2 ≤ 4 * T := by
      have := mul_le_mul hnx hnx (matrix_norm_nonneg x') (by positivity)
      nlinarith
    have submodule_independence : isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ^ 2 ≤ (3 * Real.sqrt T) ^ 2 := by
      rw [hB, hx0, hH]; nlinarith
    nlinarith
  have hsum : isi_100 (a ⊞₂ witt_lift_matrix_condition W c) + isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ≤ 6 * Real.sqrt T + e := by
    linarith [(abs_le.mp hAB).2]
  have hlo_102 : |isi_100 (a ⊞₂ witt_lift_matrix_condition W c) ^ 2 - isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ^ 2| ≤ e * (6 * Real.sqrt T + e) := by
    rw [show isi_100 (a ⊞₂ witt_lift_matrix_condition W c) ^ 2 - isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ^ 2 =
        (isi_100 (a ⊞₂ witt_lift_matrix_condition W c) - isi_100 (x' ⊞₂ witt_lift_matrix_condition W c)) * (isi_100 (a ⊞₂ witt_lift_matrix_condition W c) + isi_100 (x' ⊞₂ witt_lift_matrix_condition W c)) by ring,
      abs_mul, abs_of_nonneg (add_nonneg h_ne_zero_861 hB0)]
    exact mul_le_mul hAB hsum (add_nonneg h_ne_zero_861 hB0) he
  have h2 : 2 * matrix_family_bilinear_form a (witt_lift_matrix_condition W c) =
      (isi_100 (a ⊞₂ witt_lift_matrix_condition W c) ^ 2 - isi_100 (x' ⊞₂ witt_lift_matrix_condition W c) ^ 2) - (isi_100 a ^ 2 - isi_100 x' ^ 2) := by
    rw [hA, hB, hx0]; ring
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := abs_le.mp hlo_102
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := abs_le.mp hn
  rw [abs_le]
  constructor <;> linarith

theorem bounded_parameter_height_comparison {c : characteristic_locus → Δ} {Z : characteristic_locus → Θ} (hc : Loc c) (int_109 : Loc Z) (hZc : Indep Z c)
    {a x' : W.M.F} (ha : a.mul_volume_ball_le_lintegral_of_circle_average = 0) (hx' : x'.mul_volume_ball_le_lintegral_of_circle_average = 0) (h_loc_6434 : mem_polar_cone_1 x') (hfix : bou_100 Z x') {e e' T : ℝ}
    (h_loc_1738 : H c ≤ T) (hna : isi_100 a ≤ 2 * Real.sqrt T) (hnx : isi_100 x' ≤ 2 * Real.sqrt T)
    (hd : dist (a ⊞₂ witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) ≤ e) (hn : |isi_100 a ^ 2 - isi_100 x' ^ 2| ≤ e')
    {ρ : ℝ≥0} (hρ : 1 ≤ ρ) :
    dist (a ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ ρ • witt_lift_matrix_condition W c) ^ 2 ≤ e' + 4 * e * Real.sqrt T := by
  have hH : isi_100 (witt_lift_matrix_condition W c) ^ 2 = H c := local_value_sq_eq hc
  have h_mem_1663 : matrix_family_bilinear_form (witt_lift_matrix_condition W c) (witt_lift_matrix_condition W c) = H c := by rw [pairing_self_eq_norm_sq, hH]
  have hx0 : matrix_family_bilinear_form x' (witt_lift_matrix_condition W c) = 0 := bilinear_form_eq_zero_of_indep hZc h_loc_6434 hfix (bounded_parameter_set_of_loc hc)
  have h_le_5234 : 1 + (ρ - 1) = ρ := add_tsub_cancel_of_le hρ
  have h_loc_23855 : ((ρ - 1 : ℝ≥0) : ℝ) = (ρ : ℝ) - 1 := by rw [NNReal.coe_sub hρ, NNReal.coe_one]
  have h_le_5827 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have h_mem_1416 := add_smul_valuation W hc hZc h_loc_6434 hfix (ρ - 1)
  rw [h_le_5234] at h_mem_1416
  have hP : matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) + ((ρ : ℝ) - 1) * matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (witt_lift_matrix_condition W c) ≤
      matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ ρ • witt_lift_matrix_condition W c) := by
    have := pairing_box_add_of_opposite (a ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) ((ρ - 1) • witt_lift_matrix_condition W c)
    rwa [h_mem_1416, matrix_family_bilinear_form_smul_right, h_loc_23855] at this
  have hQ : matrix_family_bilinear_form a (x' ⊞₂ witt_lift_matrix_condition W c) + ρ * H c ≤ matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) := by
    have := pairing_box_add_of_opposite (x' ⊞₂ witt_lift_matrix_condition W c) a (ρ • witt_lift_matrix_condition W c)
    rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm _ (witt_lift_matrix_condition W c), valuation_pairing_eq_entropy W hc hZc h_loc_6434 hfix] at this
    rw [matrix_family_pairing_comm a, matrix_family_pairing_comm (a ⊞₂ ρ • witt_lift_matrix_condition W c)]
    exact this
  have hR : matrix_family_bilinear_form a (witt_lift_matrix_condition W c) + ρ * H c ≤ matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (witt_lift_matrix_condition W c) := by
    have := pairing_box_add_of_opposite (witt_lift_matrix_condition W c) a (ρ • witt_lift_matrix_condition W c)
    rw [matrix_family_bilinear_form_smul_right, h_mem_1663] at this
    rw [matrix_family_pairing_comm a, matrix_family_pairing_comm (a ⊞₂ ρ • witt_lift_matrix_condition W c)]
    exact this
  have hR' : ((ρ : ℝ) - 1) * (matrix_family_bilinear_form a (witt_lift_matrix_condition W c) + ρ * H c) ≤ ((ρ : ℝ) - 1) * matrix_family_bilinear_form (a ⊞₂ ρ • witt_lift_matrix_condition W c) (witt_lift_matrix_condition W c) :=
    mul_le_mul_of_nonneg_left hR (by linarith)
  have hS : isi_100 a ^ 2 + matrix_family_bilinear_form a (witt_lift_matrix_condition W c) - 2 * Real.sqrt T * e ≤ matrix_family_bilinear_form a (x' ⊞₂ witt_lift_matrix_condition W c) := by
    have h1 := pairing_box_add_of_opposite a a (witt_lift_matrix_condition W c)
    rw [pairing_self_eq_norm_sq] at h1
    have h2 := pairing_sub_le_dist_mul_norm a (a ⊞₂ witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c)
    have h3 : isi_100 a * dist (a ⊞₂ witt_lift_matrix_condition W c) (x' ⊞₂ witt_lift_matrix_condition W c) ≤ 2 * Real.sqrt T * e :=
      mul_le_mul hna hd dist_nonneg (by positivity)
    linarith
  have h_loc_24857 : isi_100 (a ⊞₂ ρ • witt_lift_matrix_condition W c) ^ 2 = isi_100 a ^ 2 + (ρ : ℝ) ^ 2 * H c + 2 * (ρ * matrix_family_bilinear_form a (witt_lift_matrix_condition W c)) := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, mul_pow, hH]
  have h_le_3333 : isi_100 (x' ⊞₂ ρ • witt_lift_matrix_condition W c) ^ 2 = isi_100 x' ^ 2 + (ρ : ℝ) ^ 2 * H c := by
    rw [norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, mul_pow, hH, hx0]; ring
  rw [dist_sq_eq_symm_integral, h_loc_24857, h_le_3333]
  obtain ⟨n1, power_growth_estimate_of_le_pow⟩ := abs_le.mp hn
  nlinarith

theorem bounded_parameter_sum_estimate {X : characteristic_locus → Γ} {c : characteristic_locus → Δ} (hX : Loc X) (hc : Loc c) (h_loc_8274 : Indep X c)
    {x x' : W.M.F} (h_loc_6434 : mem_polar_cone_1 x) (h_le_2412 : mem_polar_cone_1 x') (h_arg_1729 : mem_polar_cone_1 (x ⊞₂ x')) (hx : bou_100 X x) (hx' : bou_100 X x')
    (ρ : ℝ≥0) :
    dist (x ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ ρ • witt_lift_matrix_condition W c) = dist x x' := by
  have h := (polar_cone_of_indep h_loc_8274 h_loc_6434 h_le_2412 h_arg_1729 hx hx' (bounded_parameter_set_smul_of_loc W hc ρ) (bounded_parameter_set_smul_of_loc W hc ρ)).1
  rw [dist_self] at h
  have h' : dist (x ⊞₂ ρ • witt_lift_matrix_condition W c) (x' ⊞₂ ρ • witt_lift_matrix_condition W c) ^ 2 = dist x x' ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h'

theorem bounded_filtration_map_add_smul {X : characteristic_locus → Γ} {c : characteristic_locus → Δ} (hX : Loc X) (hc : Loc c) (h_loc_8274 : Indep X c)
    {x : W.M.F} (h_loc_6434 : mem_polar_cone_1 x) (hx : bou_100 X x) (ρ : ℝ≥0) :
    filtration_level_condition_bounded_filtration_map X (x ⊞₂ ρ • witt_lift_matrix_condition W c) = x := by
  have hk : observable_relation (fun _ : characteristic_locus => ()) c := fun _ _ _ => rfl
  have h1 : observable_relation (exi_114 X fun _ : characteristic_locus => ()) X := fun _ _ h => by simp [exi_114, h]
  rw [filtration_map_eq_of_mutual_observability (FiniteMeasureModels.observable_relation_prime_power_zero_one X (fun _ : characteristic_locus => ())) h1, filtration_map_independent_sum h_loc_8274 hk h_loc_6434 hx (bounded_parameter_set_smul_of_loc W hc ρ),
    bounded_filtration_map_const, (mem_polar_cone_iff_pairing_eq_zero _).mp (smul_mem_polar_cone W hc ρ), box_zero_eq_top]

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization
