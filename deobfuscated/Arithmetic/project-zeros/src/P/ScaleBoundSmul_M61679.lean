module

public import P.ExistsBoundAfterMatrixMap_M59365
public import P.UniformJointFiberBound_M87152
import P.LocalizedIndicatorWeightSubEq_M07097
import P.IntegralBlockFormInjective_M84051
import P.ZeroOneNeZero_M02445
import P.MatrixFamilyPairingComm_M10674
import P.DistNormalizeLeOfZero_M88122
import P.NormKroneckerEqMul_M07387
import P.ResidueWeightEqSucc_M71103
import P.ExistsGroupFactorization_M78171
import P.ExistsMaximalIdealOfValuation_M89781
import P.IndependentSumMatrixEstimate_M99878
import P.AlgebraicIndependentOfAdjoinEqTop_M59505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.MatrixMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

private theorem distinct_projective_points_estimate {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (L : w.A.M.F) (R : ℕ)
    (hL : weighted_atlas_transform.is_bounded_integral_filtration L R) {p : ℚ × ℚ} (hp : p ≠ 0) :
    (unimodular_family_construction (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
      (fun _ => L) R (fun _ => hL)).exi_107.exi_113 p = (k : ℝ≥0) • L := by
  set D := unimodular_family_construction (A := w.A) (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν)
    (fun _ => L) R (fun _ => hL) with hD
  have hM : w.A.M.paired_integrals_eq_diagonal = 1 := paired_integrals_unit w.A
  set N : Fin k → OnePoint ℚ := fun v => ((ν v : ℚ) : OnePoint ℚ) with h_loc_22791
  have hN : Function.Injective N := by
    intro a b h
    apply hν
    have h' : ((ν a : ℚ)) = (ν b : ℚ) := OnePoint.coe_injective h
    exact_mod_cast h'
  have hg : ∀ v, D.g v = weighted_atlas_transform.projective_point_matrix (N v) := by
    intro v
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D, unimodular_family_construction, projective_point_matrix, weighted_atlas_transform.projective_point_matrix, N, ]
  have h_loc_6445 : isi_100 (D.exi_107.exi_113 p) ≤ k * isi_100 L := by
    have h1 := (number_field_zeta_condition.affine_pair_dist hM hN (z := D.z) (z' := D.z) (fun _ => ⟨R, hL⟩) (fun _ => ⟨R, hL⟩) hp).2
    rw [number_field_zeta_condition.affine_pair_value_of_ne_zero hM D hg hp] at h1
    have hz : ∀ v, D.z v = L := fun _ => rfl
    simpa [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h1
  have hpos : ∑ v, matrix_family_bilinear_form (D.z v) L ≤ matrix_family_bilinear_form (D.exi_107.exi_113 p) L := weighted_atlas_transform.localized_indicator_weight_sub_eq D p hp L
  have hsum : ∑ v, matrix_family_bilinear_form (D.z v) L = k * isi_100 L ^ 2 := by
    have hz : ∀ v, matrix_family_bilinear_form (D.z v) L = isi_100 L ^ 2 := fun _ => pairing_self_eq_norm_sq L
    simp [hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := dist_sq_eq_symm_integral (D.exi_107.exi_113 p) ((k : ℝ≥0) • L)
  rw [gauss_valuation_smul, matrix_family_bilinear_form_smul_right] at hd
  have hF0 := matrix_norm_nonneg (D.exi_107.exi_113 p)
  have h_lt_325 := matrix_norm_nonneg L
  have matrix_comparison_of_local_data : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hsq : isi_100 (D.exi_107.exi_113 p) ^ 2 ≤ (k * isi_100 L) ^ 2 := pow_le_pow_left₀ hF0 h_loc_6445 2
  have hle : dist (D.exi_107.exi_113 p) ((k : ℝ≥0) • L) ^ 2 ≤ 0 := by
    rw [hd]
    push_cast
    nlinarith [hpos, hsum, hsq]
  have h0 : dist (D.exi_107.exi_113 p) ((k : ℝ≥0) • L) = 0 := by
    have := dist_nonneg (x := D.exi_107.exi_113 p) (y := (k : ℝ≥0) • L)
    nlinarith
  exact dist_eq_zero.1 h0

private theorem scale_bound_smul {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply Mri_100.ext
  funext a
  rw [Mri_100.truncated_filtration_step, Mri_100.smul_step_bounds (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ exc_101, neg_mul, div_mul_cancel₀ _ exc_101.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) exc_101

private theorem scaled_filtration_bound {x u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {o : ℝ}
    (hu : filtration_level_condition u (R / t)) (hud : dist u x ≤ o) :
    dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) (t • x) ≤ 2 * (t * o) + 1 := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hxu : dist (t • x) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left hud t.2
  have projection_relations_vanish : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    exact h1
  have c1 : dist ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) ≤ t * o := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • x) (t • u)
    rw [scale_bound_smul ht hu] at h
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hxu
  have h3 := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) (t • u) (t • x)
  linarith [dist_comm (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • x)) ((t • x).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)), dist_comm (t • u) (t • x)]

theorem square_corner_bounds_of_complexity {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (y : Inv_100 w Γ) {o : ℝ}
    (hR : wit_102 y (R / t) o) :
    SquareCornerBounds (has_100 hν pt t R fun _ => y) y (2 * o + 22 / t) := by
  intro X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨u, hu, hud⟩ := hR X hX
  have ho : 0 ≤ o := le_trans dist_nonneg hud
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    have hg := exists_ad_nilpotent_eigenvector_of_row_pairings.1
    rw [e1, e2] at hg
    norm_num at hg
  set L := weighted_atlas_transform.filtration_eq_self_of_bounded R (t • y.Y X) with h_loc_21268
  have hL : weighted_atlas_transform.is_bounded_integral_filtration L R := weighted_atlas_transform.bounded_integral_filtration_of_element R _
  have hlo_133 := distinct_projective_points_estimate hν L R hL tan_101
  have hY : (has_100 hν pt t R fun _ => y).Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L).exists_maximal_ideal_of_valuation := by
    rw [← hlo_133]
    rfl
  have h_loc_21451 : (t • y.Y X).mul_volume_ball_le_lintegral_of_circle_average = 0 := by
    rw [Mri_100.residue_weight_eq_succ, y.mean X hX, mul_zero]
  have h_mem_2130 : (t • y.Y X).exists_maximal_ideal_of_valuation = t • y.Y X := by
    have h := PrimeLocalAnalysis.polynomial_point_condition.dist_normalized_eq_abs_shift hm (t • y.Y X)
    rw [h_loc_21451, abs_zero] at h
    exact dist_eq_zero.1 h
  have prime_condition_of_integral_matrix : ((k : ℝ≥0) * t) ≠ 0 := mul_ne_zero (by exact_mod_cast hk.ne') ht.ne'
  have h_loc_20036 : y.Y X = ((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).exists_maximal_ideal_of_valuation) := by
    rw [h_mem_2130, smul_smul, smul_smul, mul_assoc, inv_mul_cancel₀ prime_condition_of_integral_matrix, one_smul]
  rw [hY, Mri_100.filtration_value_smul]
  calc dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.exists_maximal_ideal_of_valuation)) (y.Y X)
      = dist (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • L.exists_maximal_ideal_of_valuation))
          (((k : ℝ≥0) * t)⁻¹ • ((k : ℝ≥0) • (t • y.Y X).exists_maximal_ideal_of_valuation)) := by rw [← h_loc_20036]
    _ = (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * dist L.exists_maximal_ideal_of_valuation (t • y.Y X).exists_maximal_ideal_of_valuation) := by
        rw [Ari_102.MetricCone.dist_smul_smul, Ari_102.MetricCone.dist_smul_smul]
    _ ≤ (((k : ℝ≥0) * t)⁻¹ : ℝ≥0) * ((k : ℝ≥0) * (2 * (t * o) + 1)) := by
        gcongr
        exact (Mri_100.dist_normalize_le_of_zero hm L (t • y.Y X)).trans (scaled_filtration_bound ht hu hud)
    _ = 2 * o + 1 / t := by
        have matrix_comparison_of_local_data : (0 : ℝ) < k := by exact_mod_cast hk
        push_cast
        field_simp
    _ ≤ 2 * o + 22 / t := by
        have : (1 : ℝ) / t ≤ 22 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
        linarith

end ExtendedRiemannHypothesis_1.MatrixMeasure_1
