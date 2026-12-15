module

public import P.InvariantPairEstimate_M07945
import P.ConstantSquareCornerBounds_M88703
import P.ExistsWeightApproximation_M67128
import P.IsRatSmul_M96174
import P.LocalizedIndicatorWeightSubEq_M07097
import P.ScalarRetractionFamily_M61577
import P.PairingSingletonEqIntegral_M11882
import P.ExistsMaximalIdealOfValuation_M89781
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.ExistsUniformWeightPowerBound_M00188
import P.ExistsConstantStepBounds_M81629
import P.BoundedFiltration_M26432

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.FiberMatrixMeasure

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

private theorem bounded_filtration_of_level_condition {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : filtration_level_condition x R) : x.BoundedFiltration R :=
  ⟨fun _ ha => top_unique (h.1 ▸ x.anti ha), h.2⟩

private theorem level_condition_of_bounded {L : Type} [CompleteValuedLattice L] {x : Mri_100 L} {R : ℝ} (h : x.BoundedFiltration R) : filtration_level_condition x R :=
  ⟨h.low _ le_rfl, h.high⟩

private theorem bounded_integral_filtration_mono {z : w.A.M.F} {R R' : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z R) (hR : R ≤ R') :
    weighted_atlas_transform.is_bounded_integral_filtration z R' := by
  have hR' : (R : ℝ) ≤ R' := by exact_mod_cast hR
  refine ⟨h.1, top_unique (h.2.1 ▸ z.anti (by linarith)), bot_unique (h.2.2 ▸ z.anti (by linarith))⟩

private theorem bounded_filtration_smul_1 {u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : filtration_level_condition u (R / t)) : (t • u).BoundedFiltration (R : ℝ≥0) := by
  have exc_101 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  have hc : (t • u).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) = t • u := by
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
  have := Mri_100.bounded_filtration_truncate (t • u) (R : ℝ≥0)
  rwa [hc] at this


private theorem projective_point_size_le (a : ℤ) : valued_linear_size (projective_point_matrix a) ≤ 1 + a.natAbs := by
  unfold valued_linear_size
  refine Finset.sup_le fun q _ => ?_
  obtain ⟨i, j⟩ := q
  fin_cases i <;> fin_cases j <;> simp [projective_point_matrix]

private theorem double_pair_parity_estimate {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt)
    (y : Fin k → w.A.M.F) (N : ℕ) (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) N) (hf : ∀ v, w.A.type_a_weight_parity_condition (y v)) :
    w.A.type_a_weight_parity_condition ((tra_117 hν y N hy).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ∧
    w.d.D ((tra_117 hν y N hy).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
      ((k : ℝ) * N) ^ 2 * ht pt + 2000 * ((k : ℝ) * N) ^ 2 *
        Real.log (2 * (Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)) : ℕ) * ((k : ℝ) * N)) := by
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.2 exists_ad_nilpotent_eigenvector_of_row_pairings.1
  have h_ne_zero_340 : ∀ v, projective_point_matrix (ν v) 0 0 * pt.1 + projective_point_matrix (ν v) 0 1 * pt.2 ≠ 0 := fun v => by
    have := exists_ad_nilpotent_eigenvector_of_row_pairings.2 v
    simp only [projective_point_matrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    intro h
    apply this
    linarith
  let E : DenseRationalPlaceSystem.IntegralUnimodularTuple w.A k := com_125.bounded_ratio_data (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v))
    (pairwise_projective_cross_products_ne_1 hν) y N hy hf (Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)))
    (fun v => Finset.le_sup (f := fun v => valued_linear_size (projective_point_matrix (ν v))) (Finset.mem_univ v))
  have hoff : E.uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin pt) := com_125.coprime_pair_unimodular_family (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) hp h_ne_zero_340 y N hy
  have hE : tra_117 hν y N hy = E.toData_1 := rfl
  have h_loc_4634 : (E.arithmetic_compatibility_of_three_comparisons : ℝ) = k * N :=
    com_125.exists_weight_approximation (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y N hy
  have key := w.exists_bihomogeneous_coordinates.log_bound_5 E pt hp hoff
  have hq : ((pt.1 : ℚ), (pt.2 : ℚ)) = eventually_bounded_family_relation_of_mem_adjoin pt := rfl
  rw [hE, hq, weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion E.toData_1 hoff]
  refine ⟨DenseRationalPlaceSystem.weight_parity_transform E.toData_1 hf (eventually_bounded_family_relation_of_mem_adjoin pt), ?_⟩
  rw [h_loc_4634] at key
  exact key

private theorem eventually_exists_uniform_filtration_bound {z r u : w.A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ} {G D e o : ℝ}
    (hr : IsRat w.d r G D) (h_ne_zero_640 : dist r z ≤ e) (hu : filtration_level_condition u (R / t)) (h_loc_19454 : dist u z ≤ o) :
    ∃ y, w.A.type_a_weight_parity_condition y ∧ weighted_atlas_transform.is_bounded_integral_filtration y (2 * R + 1) ∧ w.d.D y ≤ t * D ∧
      dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • z)) y ≤ 3 + 3 * (t * e) + 2 * (t * o) := by
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have hs := com_125.IsRat.is_rat_smul hr t
  have hc := IsRat.prime_weight_bound_of_uniform_estimate w.exists_bihomogeneous_coordinates hs (R : ℝ≥0)
  set c := (t • r).prime_weight_bound_of_uniform_estimate (R : ℝ≥0) with h_arg_12545
  set m := |c.mul_volume_ball_le_lintegral_of_circle_average| with h_arg_5314
  have hcR : filtration_level_condition c R := by simpa using level_condition_of_bounded (Mri_100.bounded_filtration_truncate (t • r) (R : ℝ≥0))
  have h_loc_23855 : m ≤ R := (filtration_level_condition.exists_uniform_weight_power_bound hcR hm).2
  have hW : c.exists_maximal_ideal_of_valuation.BoundedFiltration ((R : ℝ≥0) + m) := bounded_filtration_of_level_condition hc.range
  obtain ⟨y, hfy, h_loc_8379, hlo_117, hdy⟩ := Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws.exists_scaled_filtration_approximation_1 w.d hc.fin hW 1
  rw [one_smul] at hdy
  have hce : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ + 1 ≤ 2 * R + 1 := by
    have : ⌈(1 : ℝ≥0) * (((R : ℝ≥0) : ℝ) + m)⌉₊ ≤ 2 * R := by
      apply Nat.ceil_le.2
      push_cast
      linarith
    omega
  have hzr : dist (t • z) (t • r) ≤ t * e := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left h_ne_zero_640 t.2
  have hzu : dist (t • z) (t • u) ≤ t * o := by
    rw [Ari_102.MetricCone.dist_smul_smul, dist_comm]
    exact mul_le_mul_of_nonneg_left h_loc_19454 t.2
  have a1 : dist (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • z)) ((t • z).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) ≤ 1 := by
    have h1 := Mri_100.dist_discretization_le (δ := 1) (θ := 0) one_pos ((t • z).prime_weight_bound_of_uniform_estimate (R : ℝ≥0))
    rw [hm, Real.sqrt_one, mul_one] at h1
    rw [dist_comm]
    exact h1
  have a2 : dist ((t • z).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) c ≤ t * e := by
    have h := (Mri_100.lipschitz_scaled_projection (R : ℝ≥0)).dist_le_mul (t • z) (t • r)
    simp only [NNReal.coe_one, one_mul] at h
    exact h.trans hzr
  have trace_bound_of_entry_bounds : (t • r).mul_volume_ball_le_lintegral_of_circle_average = 0 := hs.mean
  have a3 : dist c c.exists_maximal_ideal_of_valuation ≤ 2 * (t * e + t * o) := by
    rw [Ari_102.number_field_zeta_condition.RealScaleEstimates.dist_normalized_eq_abs_shift hm]
    have h1 := Mri_100.abs_sub_le_dist_of_normalized hm c (t • r)
    rw [trace_bound_of_entry_bounds, sub_zero] at h1
    have h2 := Mri_100.dist_truncation_le_twice_1 (x := t • r) (bounded_filtration_smul_1 ht hu)
    have h3 : dist (t • r) (t • u) ≤ t * e + t * o := by
      calc dist (t • r) (t • u) ≤ dist (t • r) (t • z) + dist (t • z) (t • u) := dist_triangle _ _ _
        _ ≤ t * e + t * o := by rw [dist_comm (t • r)]; linarith
    rw [dist_comm] at h1
    linarith
  have le_one_sub_inv_mul : dist c.exists_maximal_ideal_of_valuation y ≤ 2 := by rw [dist_comm]; exact hdy
  refine ⟨y, hfy, bounded_integral_filtration_mono h_loc_8379 hce, ?_, ?_⟩
  · calc w.d.D y ≤ (1 : ℝ≥0) * w.d.D c.exists_maximal_ideal_of_valuation := hlo_117
      _ ≤ t * D := by simpa using hc.ht
  · have := dist_triangle4 (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • z)) ((t • z).prime_weight_bound_of_uniform_estimate (R : ℝ≥0)) c y
    have := dist_triangle c c.exists_maximal_ideal_of_valuation y
    linarith

private theorem real_parameter_bound_1 {k t G a N Hn h S D : ℝ} (val_151 : 1 ≤ k) (hka : k ≤ a) (haG : a ≤ G)
    (hG : 216010 ≤ G) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (lie_103 : 0 ≤ N) (hN : N ≤ 3 * G ^ 4) (h_loc_2032 : 0 ≤ Hn) (h_le_6175 : Hn ≤ 2 * G)
    (log_height_linear_family : 0 ≤ h) (hh : h ≤ a) (hS : S ≤ k * t * G ^ 20)
    (hD : D ≤ S + (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N))) :
    3 * ((k * t)⁻¹ * D) ≤ G ^ 30 := by
  have continuous_matrix_eq : 1 ≤ G := by linarith
  have hne_106 : 0 ≤ G := by linarith
  have matrix_comparison_of_local_data : 0 ≤ k := by linarith
  have h_le_2092 : 1 ≤ k * t := by nlinarith
  have h_loc_11054 : 0 < k * t := by linarith
  have h_loc_213 : k ≤ G := hka.trans haG
  have h_le_6588 : h ≤ G := hh.trans haG
  have h_le_133 : 0 ≤ k * N := mul_nonneg matrix_comparison_of_local_data lie_103
  have h_loc_21313 : k * N ≤ 3 * G ^ 5 := by
    calc k * N ≤ G * (3 * G ^ 4) := mul_le_mul h_loc_213 hN lie_103 hne_106
      _ = 3 * G ^ 5 := by ring
  have h_le_2589 : (k * N) ^ 2 ≤ 9 * G ^ 10 := by
    calc (k * N) ^ 2 ≤ (3 * G ^ 5) ^ 2 := pow_le_pow_left₀ h_le_133 h_loc_21313 2
      _ = 9 * G ^ 10 := by ring
  have hP1 : (k * N) ^ 2 * h ≤ 9 * G ^ 11 := by
    calc (k * N) ^ 2 * h ≤ (9 * G ^ 10) * G := mul_le_mul h_le_2589 h_le_6588 log_height_linear_family (by positivity)
      _ = 9 * G ^ 11 := by ring
  have hP2 : 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 216000 * G ^ 16 := by
    have e1 : 2 * Hn * (k * N) ≤ 2 * (2 * G) * (3 * G ^ 5) :=
      mul_le_mul (by linarith) h_loc_21313 h_le_133 (by positivity)
    calc 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) ≤ 2000 * (9 * G ^ 10) * (2 * (2 * G) * (3 * G ^ 5)) := by
          gcongr
      _ = 216000 * G ^ 16 := by ring
  have h_loc_1520 : G ^ 11 ≤ G ^ 16 := pow_le_pow_right₀ continuous_matrix_eq (by norm_num)
  have h_le_5961 : 216009 * G ^ 16 ≤ G ^ 20 := by
    have : G ^ 20 = G ^ 4 * G ^ 16 := by ring
    have h4 : 216009 ≤ G ^ 4 := le_trans (by linarith) (le_self_pow₀ continuous_matrix_eq (by norm_num : 4 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  have h_le_3649 : 6 * G ^ 20 ≤ G ^ 30 := by
    have : G ^ 30 = G ^ 10 * G ^ 20 := by ring
    have hlo_156 : 6 ≤ G ^ 10 := le_trans (by linarith) (le_self_pow₀ continuous_matrix_eq (by norm_num : 10 ≠ 0))
    rw [this]
    exact mul_le_mul_of_nonneg_right hlo_156 (by positivity)
  set P := (k * N) ^ 2 * h + 2000 * (k * N) ^ 2 * (2 * Hn * (k * N)) with h_loc_20177
  have hP0 : 0 ≤ P := by positivity
  have hle_118 : P ≤ 216009 * G ^ 16 := by linarith
  have h_le_3096 : D ≤ k * t * G ^ 20 + P := by linarith
  have h_loc_6280 : (k * t)⁻¹ * P ≤ P := by
    rw [inv_mul_le_iff₀ h_loc_11054]
    nlinarith
  have hfin : (k * t)⁻¹ * D ≤ 2 * G ^ 20 := by
    calc (k * t)⁻¹ * D ≤ (k * t)⁻¹ * (k * t * G ^ 20 + P) :=
          mul_le_mul_of_nonneg_left h_le_3096 (inv_nonneg.2 h_loc_11054.le)
      _ = G ^ 20 + (k * t)⁻¹ * P := by field_simp
      _ ≤ 2 * G ^ 20 := by linarith
  linarith


theorem lattice_point_scale_bound {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (hk : 3 ≤ k) (h_mem_1543 : (k : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {pt : ℤ × ℤ}
    (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (log_height_le_of_size_bound : (∀ v, (|ν v| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) ∧ (|pt.1| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      (|pt.2| : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (t : ℝ≥0) (htT : sc.T ≤ t) (h_le_4013 : (t : ℝ) ≤ sc.G) (R : ℕ) (h_loc_22470 : (R : ℝ) ≤ sc.G ^ 4)
    (z : Fin k → Inv_100 w Γ) {o : ℝ} (ho : ∀ v, wit_102 (z v) (R / t) o)
    (hz : ∀ v, FiniteIndexData.cartier_image_condition (z v) (sc.G ^ 4) (sc.G ^ 20) (1 / sc.T)) :
    FiniteIndexData.cartier_image_condition (Inv_100.smul 3 (has_100 hν pt t R z)) (sc.G ^ 4) (sc.G ^ 30) (3 * (3 * o + 20 / sc.T)) := by
  classical
  intro X hX
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  obtain ⟨continuous_matrix_eq_2, -, -⟩ := aev_102
  have pol_110 : (216010 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (216010 : ℝ) ≤ 10 ^ 6)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 6 ≤ 5000))) continuous_matrix_eq_2
  clear continuous_matrix_eq_2
  have matrix_comparison_of_local_data : 0 < k := by omega
  have h_loc_23798 : (0 : ℝ) < k := by exact_mod_cast matrix_comparison_of_local_data
  have h_le_6537 : (0 : ℝ) < (t : ℝ) := by linarith
  have exc_101 : (0 : ℝ≥0) < t := by exact_mod_cast h_le_6537
  choose r hr h_ne_zero_640 using fun v => hz v X hX
  choose u hu h_loc_19454 using fun v => ho v X hX
  have h_le_1001 : 0 ≤ o := le_trans dist_nonneg (h_loc_19454 ⟨0, matrix_comparison_of_local_data⟩)
  choose y hfy h_loc_8379 hlo_117 hdy using fun v => eventually_exists_uniform_filtration_bound exc_101 (hr v) (h_ne_zero_640 v) (hu v) (h_loc_19454 v)
  obtain ⟨filtered_interpolant, h_finite_24⟩ := double_pair_parity_estimate hν exists_ad_nilpotent_eigenvector_of_row_pairings y (2 * R + 1) h_loc_8379 hfy
  have tan_101 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    obtain ⟨hg, -⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings
    intro h
    have h1 : (pt.1 : ℚ) = 0 := congrArg Prod.fst h
    have h2 : (pt.2 : ℚ) = 0 := congrArg Prod.snd h
    have e1 : pt.1 = 0 := by exact_mod_cast h1
    have e2 : pt.2 = 0 := by exact_mod_cast h2
    rw [e1, e2] at hg
    norm_num at hg
  obtain ⟨D', hD'⟩ : ∃ D', D' = tra_117 hν y (2 * R + 1) h_loc_8379 := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = wei_102 hν t R z X := ⟨_, rfl⟩
  rw [← hD'] at filtered_interpolant h_finite_24
  have h_le_3634 : weighted_atlas_transform.is_bounded_integral_filtration (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) D'.arithmetic_compatibility_of_three_comparisons := weighted_atlas_transform.Data_1.integral_filtration_at_infty D' tan_101
  have h_loc_4634 : (D'.arithmetic_compatibility_of_three_comparisons : ℝ) = k * ((2 * R + 1 : ℕ) : ℝ) := by
    rw [hD']
    exact com_125.exists_weight_approximation (fun v => projective_point_matrix (ν v)) (fun v => projective_point_det_ne_zero (ν v)) (pairwise_projective_cross_products_ne_1 hν) y _ h_loc_8379
  have dimension_eq := IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates filtered_interpolant (com_125.filtration_level_of_bounded_integral h_le_3634)
  have dimension_eq_1 := com_125.IsRat.is_rat_smul dimension_eq (((k : ℝ≥0) * t)⁻¹)
  have polynomial_data_16 := com_125.IsRat.is_rat_smul dimension_eq_1 3
  have h3 : ((3 : ℝ≥0) : ℝ) = 3 := by norm_num
  have hcoe : ((((k : ℝ≥0) * t)⁻¹ : ℝ≥0) : ℝ) = ((k : ℝ) * t)⁻¹ := by push_cast; ring
  have h_loc_11054 : (0 : ℝ) < k * t := mul_pos h_loc_23798 h_le_6537
  have hG : (216010 : ℝ) ≤ sc.G := by linarith
  have integral_extension_eq : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ (by linarith)
  refine ⟨_, polynomial_data_16.mono ?_ ?_, ?_⟩
  · rw [hcoe, h3]
    have h_loc_21451 : |(D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).mul_volume_ball_le_lintegral_of_circle_average| ≤ D'.arithmetic_compatibility_of_three_comparisons :=
      (filtration_level_condition.exists_uniform_weight_power_bound (com_125.filtration_level_of_bounded_integral h_le_3634) hm).2
    have hlo_118 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
    calc 3 * (((k : ℝ) * t)⁻¹ * ((D'.arithmetic_compatibility_of_three_comparisons : ℝ) + |(D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).mul_volume_ball_le_lintegral_of_circle_average|))
        ≤ 3 * (((k : ℝ) * t)⁻¹ * (2 * (k * (2 * R + 1)))) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
          apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 h_loc_11054.le)
          rw [h_loc_4634] at h_loc_21451 ⊢
          push_cast at h_loc_21451 ⊢
          linarith
      _ = 6 * (2 * R + 1) / t := by field_simp; ring
      _ ≤ sc.G ^ 4 := by
          rw [div_le_iff₀ h_le_6537]
          have : sc.G ^ 4 * 18 ≤ sc.G ^ 4 * t := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          linarith
  · rw [hcoe, h3]
    set a : ℝ := sc.T ^ (1 / 1000 : ℝ) with ha
    have h_loc_10277 : a ≤ sc.T := by
      have := Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ sc.T) (by norm_num : (1 / 1000 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    have haG : a ≤ sc.G := by linarith
    have hsup : ((Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)) : ℕ) : ℝ) ≤ 2 * sc.G := by
      obtain ⟨v, -, wed_100⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin k))
        ⟨⟨0, matrix_comparison_of_local_data⟩, Finset.mem_univ _⟩ fun v => valued_linear_size (projective_point_matrix (ν v))
      rw [wed_100]
      have h1 : ((valued_linear_size (projective_point_matrix (ν v)) : ℕ) : ℝ) ≤ ((1 + (ν v).natAbs : ℕ) : ℝ) := by
        exact_mod_cast projective_point_size_le (ν v)
      have h2 : (((ν v).natAbs : ℕ) : ℝ) = |(ν v : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      push_cast at h1
      rw [h2] at h1
      have := log_height_le_of_size_bound.1 v
      linarith
    have h_le_6442 : 0 ≤ ht pt := by unfold ht; exact Real.log_natCast_nonneg _
    have h_le_6878 : ht pt ≤ a := by
      unfold ht
      refine (Real.log_le_self (Nat.cast_nonneg _)).trans ?_
      have h1 : (((pt.1).natAbs : ℕ) : ℝ) = |(pt.1 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have h2 : (((pt.2).natAbs : ℕ) : ℝ) = |(pt.2 : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [Nat.cast_max, h1, h2]
      exact max_le log_height_le_of_size_bound.2.1 log_height_le_of_size_bound.2.2
    have hS : ∑ v, w.d.D (y v) ≤ k * t * sc.G ^ 20 := by
      calc ∑ v, w.d.D (y v) ≤ ∑ _v : Fin k, (t : ℝ) * sc.G ^ 20 := Finset.sum_le_sum fun v _ => hlo_117 v
        _ = k * t * sc.G ^ 20 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hN : (((2 * R + 1 : ℕ) : ℕ) : ℝ) ≤ 3 * sc.G ^ 4 := by push_cast; linarith
    have exh_100 : Real.log (2 * ((Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) ≤ 2 * ((Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)) : ℕ) : ℝ) *
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) := Real.log_le_self (by positivity)
    have analytic_norm_bound_eq : w.d.D (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤ ∑ v, w.d.D (y v) +
        ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 * ht pt + 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 *
        (2 * ((Finset.univ.sup fun v => valued_linear_size (projective_point_matrix (ν v)) : ℕ) : ℝ) * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ))) := by
      refine h_finite_24.trans ?_
      have : 0 ≤ 2000 * ((k : ℝ) * ((2 * R + 1 : ℕ) : ℝ)) ^ 2 := by positivity
      nlinarith
    exact real_parameter_bound_1 (by exact_mod_cast (by omega : 1 ≤ k)) h_mem_1543 haG hG (by linarith) (Nat.cast_nonneg _) hN
      (Nat.cast_nonneg _) hsup h_le_6442 h_le_6878 hS analytic_norm_bound_eq
  · have hY : (Inv_100.smul 3 (has_100 hν pt t R z)).Y X =
        (3 : ℝ≥0) • (((k : ℝ≥0) * t)⁻¹ • (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation) := by
      rw [hD]; rfl
    have hgg : D'.g = D.g := by rw [hD', hD]; rfl
    have h_loc_18643 : ∀ v, D'.z v = y v := fun v => by rw [hD']; rfl
    have h_loc_5154 : ∀ v, D.z v = weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X) := fun v => by rw [hD]; rfl
    have exists_normalized_moment_derivative := weighted_atlas_transform.dist_eval_le_sum_dist D' D hgg _ tan_101
    have has_deriv_at_linear_mul_difference : ∑ v, dist (D'.z v) (D.z v) ≤ k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
      calc _ ≤ ∑ _v : Fin k, (3 + 3 * ((t : ℝ) * (1 / sc.T)) + 2 * ((t : ℝ) * o)) :=
            Finset.sum_le_sum fun v _ => by rw [h_loc_18643, h_loc_5154, dist_comm]; exact hdy v
        _ = k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlo_173 := Mri_100.dist_normalize_le_of_zero hm (D'.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) (D.exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
    rw [hY, Ari_102.MetricCone.dist_smul_smul, Ari_102.MetricCone.dist_smul_smul, hcoe, h3]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 3)
    have adj_101 : (0 : ℝ) < sc.T := by linarith
    have e1 : ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) = 3 / t + 3 / sc.T + 2 * o := by
      field_simp
    have e2 : (3 : ℝ) / t ≤ 3 / sc.T := div_le_div_of_nonneg_left (by norm_num) adj_101 htT
    have spe_100 : (0 : ℝ) ≤ 1 / sc.T := by positivity
    calc ((k : ℝ) * t)⁻¹ * dist _ _ ≤ ((k : ℝ) * t)⁻¹ * (k * (3 + 3 * (t * (1 / sc.T)) + 2 * (t * o))) :=
          mul_le_mul_of_nonneg_left (hlo_173.trans (exists_normalized_moment_derivative.trans has_deriv_at_linear_mul_difference)) (inv_nonneg.2 h_loc_11054.le)
      _ ≤ 3 * o + 20 / sc.T := by
          rw [e1]
          have : (3 : ℝ) / sc.T + 3 / sc.T ≤ 20 / sc.T := by
            rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) adj_101.le
          linarith


end ExtendedRiemannHypothesis_1.Full_1.FiberMatrixMeasure
