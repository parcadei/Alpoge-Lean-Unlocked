module

public import P.RationalBoxApproximation_M51188
public import P.DetOneFamilyEstimate_M26220
public import P.CartierImageOfWeightedFiber_M35879
import P.DistFiltrationLeAddOne_M80903
import P.EqOfRatioCoordinates_M20194
import P.FinitePointModificationCongr_M12300
import P.LogQuadraticBound_M64423
import P.ExistsFiniteFiberOffExceptionalSet_M49581
import P.LocalizedIndicatorWeightSubEq_M07097
import P.MatrixActionMemOfMapsLe_M07785
import P.CompactChartDensityGluing_M69642
import P.DistNormalizedEqAbsShift_M98400
import P.PairingSingletonEqIntegral_M94734
import P.FiltrationLevelConditionBoundedFiltrat_M52114
import P.ExistsMaximalIdealOfValuation_M89781
import P.DistNormalizeLeOfZero_M88122
import P.ExistsUniformWeightPowerBound_M00188
import P.IndependentSumMatrixEstimate_M99878

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureFamily

variable {w : com_125.FlatUltrafilterModel}

open Classical in
theorem log_height_coordinate_bound {sc : RationalUltrascale} {Γ : Type} [Fintype Γ] {k : ℕ} (hk : 0 < k) (h_mem_1543 : (k : ℝ) ≤ sc.T)
    {ν : Fin k → ℤ} (hν : Function.Injective ν) {Hn : ℝ} (h_le_6175 : 1 ≤ Hn) (h_arg_2908 : ∀ v, |(ν v : ℝ)| ≤ Hn)
    (h_le_6254 : Real.log Hn ≤ sc.T) {pt : ℤ × ℤ} (exists_ad_nilpotent_eigenvector_of_row_pairings : lattice_point_condition ν pt) (h_loc_24970 : |(pt.1 : ℝ)| ≤ Hn ∧ |(pt.2 : ℝ)| ≤ Hn)
    {t : ℝ≥0} (ht : 1 ≤ t) {R₁ D₁ o : ℝ} (hR₁ : 1 ≤ R₁) (h_le_6526 : 0 ≤ D₁) (ho : 0 ≤ o) (h_le_1058 : o ≤ 1) {R : ℕ}
    (hR : (t : ℝ) * (R₁ + o) + 4 ≤ R) (hR' : (R : ℝ) ≤ t * (R₁ + o) + 5)
    (hΛ : ((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 100 ≤ sc.ω.Λ) (z : Fin k → Inv_100 w Γ) (X : characteristic_locus → Γ) (hX : siegel_uniformization_1 X)
    (hz : ∀ v, w.WeightedFiberEstimate ((z v).Y X) R₁ D₁ o) :
    ∃ r : w.A.M.F, IsRat w.d r (R₁ + o + 10) (((t : ℝ) * (R₁ + D₁ + 1) * sc.T) ^ 10) ∧
      dist r ((has_100 hν pt t R z).Y X) ≤ o + 10 / t ∧
      sc.ω.hol_101 (1 / sc.T) fun P =>
        (Function.Injective fun v => ((ν v : ℤ) : prime_field_alg_closure P)) →
        ∀ s : prime_field_alg_closure P, (∀ v, s ≠ ((ν v : ℤ) : prime_field_alg_closure P)) → s * (pt.2 : prime_field_alg_closure P) = (pt.1 : prime_field_alg_closure P) →
        ∀ (y : Fin k → (w.A.res P).M.F) (z' : OnePoint (prime_field_alg_closure P) → (w.A.res P).M.F),
          (∀ v, z' (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) = t • y v) →
          dist (w.A.map_105 P r) (((k : ℝ≥0) * t)⁻¹ • finite_point_modification (P : ℕ)
              (Finset.univ.image fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) z' (s : OnePoint (prime_field_alg_closure P))) ≤
            (∑ v, (dist (w.A.map_105 P ((z v).Y X)) (y v) + |(y v).mul_volume_ball_le_lintegral_of_circle_average|)) / k + o + 10 / t := by
  classical
  generalize h_arg_5284 : (t : ℝ) * (R₁ + D₁ + 1) * sc.T = M at hΛ ⊢
  have hT := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have val_151 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have matrix_comparison_of_local_data : (0 : ℝ) < k := by linarith
  have mem_base_of_mem_dvr_localizations : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have exc_101 : (0 : ℝ) < (t : ℝ) := by linarith
  have hm : paired_integrals_eq_diagonal (w.A.M.Sub Unit) = 1 := paired_integrals_unit w.A
  have log_height_rat_cast_le_1 : ∀ v, ExtendedRiemannHypothesis_1.FiniteIndexData.cartier_image_condition (z v) R₁ D₁ o := fun v => cartier_image_of_weighted_fiber (z v) X hX (hz v)
  obtain ⟨dou_100, hzI, hfin, h_loc_9617, hdist, -⟩ := cartier_family_bound hk hν ht (R₀ := R) log_height_rat_cast_le_1 hR X hX
  set exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ := fun v => projective_point_matrix (ν v) with h_ne_zero_105
  have dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1 := fun v => projective_point_det_ne_zero (ν v)
  have hap : Pairwise fun v v' => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std v' 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std v' 0 0 ≠ 0 := pairwise_projective_cross_products_ne_1 hν
  set h_loc_12894 : ℕ := ⌈Hn⌉₊ with h_loc_3138
  have h_loc_5617 : Hn ≤ (h_loc_12894 : ℝ) := Nat.le_ceil Hn
  have h_loc_19544 : (h_loc_12894 : ℝ) ≤ Hn + 1 := (Nat.ceil_lt_add_one (by linarith)).le
  have h_le_8439 : 1 ≤ h_loc_12894 := by exact_mod_cast (show (1 : ℝ) ≤ h_loc_12894 by linarith)
  have hH : ∀ v, valued_linear_size (exists_factorial_unit_threshold_of_std v) ≤ h_loc_12894 := by
    intro v
    have h1 : (ν v).natAbs ≤ h_loc_12894 := by
      have h2 : ((ν v).natAbs : ℝ) ≤ h_loc_12894 := by
        rw [Nat.cast_natAbs, Int.cast_abs]; exact (h_arg_2908 v).trans h_loc_5617
      exact_mod_cast h2
    unfold valued_linear_size
    refine Finset.sup_le fun q _ => ?_
    obtain ⟨i, j⟩ := q
    fin_cases i <;> fin_cases j <;> simp [h_ne_zero_105, projective_point_matrix] <;> omega
  have hp : IsCoprime pt.1 pt.2 := Int.isCoprime_iff_gcd_eq_one.mpr exists_ad_nilpotent_eigenvector_of_row_pairings.1
  have hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * pt.1 + exists_factorial_unit_threshold_of_std v 0 1 * pt.2 ≠ 0 := by
    intro v h
    apply exists_ad_nilpotent_eigenvector_of_row_pairings.2 v
    simp [h_ne_zero_105, projective_point_matrix] at h
    linarith
  have h_loc_19600 : Ari_102.ht pt ≤ Real.log h_loc_12894 := by
    unfold Ari_102.ht
    have a1 : (pt.1.natAbs : ℝ) ≤ h_loc_12894 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_loc_24970.1.trans h_loc_5617
    have a2 : (pt.2.natAbs : ℝ) ≤ h_loc_12894 := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h_loc_24970.2.trans h_loc_5617
    have hmax : ((max pt.1.natAbs pt.2.natAbs : ℕ) : ℝ) ≤ h_loc_12894 := by
      push_cast; exact max_le a1 a2
    rcases Nat.eq_zero_or_pos (max pt.1.natAbs pt.2.natAbs) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast h_le_8439)
    · exact Real.log_le_log (by exact_mod_cast h0) hmax
  have h_le_6537 : (1 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := one_le_mul_of_one_le_of_one_le mem_base_of_mem_dvr_localizations (by linarith)
  have h_le_1485 : sc.T ≤ M := h_arg_5284 ▸ le_mul_of_one_le_left adj_101.le h_le_6537
  have hM1 : 100 ≤ M := hT.trans h_le_1485
  have h_loc_15296 : (2 : ℝ) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
    nlinarith [mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) (show (0 : ℝ) ≤ R₁ + D₁ + 1 - 2 by linarith)]
  have h_loc_20011 : 2 * sc.T ≤ M := h_arg_5284 ▸ mul_le_mul_of_nonneg_right h_loc_15296 adj_101.le
  have submodule_integrality : M ≤ M ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h_loc_2220 : 100 ≤ M ^ 3 := hM1.trans submodule_integrality
  have hδ : 1 / M ^ 3 ≤ 1 / sc.T := one_div_le_one_div_of_le adj_101 (h_le_1485.trans submodule_integrality)
  have hδ₁ : 1 / sc.T ≤ 1 := by rw [div_le_one adj_101]; linarith
  have h_le_6036 : Real.log h_loc_12894 ≤ 1 + sc.T := by
    have h1 : Real.log h_loc_12894 ≤ Real.log (2 * Hn) :=
      Real.log_le_log (by exact_mod_cast h_le_8439) (by linarith)
    have h2 : Real.log (2 * Hn) = Real.log 2 + Real.log Hn :=
      Real.log_mul (by norm_num) (by linarith)
    have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    linarith
  have h_loc_10335 : Real.log h_loc_12894 ≤ M ^ 3 := by linarith
  have hlo_118 : (0 : ℝ) ≤ R₁ + o := by linarith
  have h_loc_14013 : (R : ℝ) ≤ 6 * ((t : ℝ) * (R₁ + D₁ + 1)) := by
    have h1 : (t : ℝ) * (R₁ + o) ≤ (t : ℝ) * (R₁ + D₁ + 1) := by
      apply mul_le_mul_of_nonneg_left _ exc_101.le; linarith
    linarith
  have h_loc_23798 : (k : ℝ) * R ≤ 6 * M := by
    calc (k : ℝ) * R ≤ sc.T * (6 * ((t : ℝ) * (R₁ + D₁ + 1))) :=
          mul_le_mul h_mem_1543 h_loc_14013 (Nat.cast_nonneg _) adj_101.le
      _ = 6 * M := by rw [← h_arg_5284]; ring
  have hM2 : (6 : ℝ) ≤ M ^ 2 := by nlinarith [hM1]
  have hρ : (k : ℝ) * R ≤ M ^ 3 :=
    h_loc_23798.trans (by calc 6 * M ≤ M ^ 2 * M := mul_le_mul_of_nonneg_right hM2 (by linarith)
      _ = M ^ 3 :=     by ring)
  have h_loc_22266 : ∑ v, w.d.D (dou_100 v) ≤ M := by
    calc ∑ v, w.d.D (dou_100 v) ≤ ∑ _v : Fin k, (t : ℝ) * D₁ := Finset.sum_le_sum fun v _ => h_loc_9617 v
      _ = k * ((t : ℝ) * D₁) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ sc.T * ((t : ℝ) * (R₁ + D₁ + 1)) := by
          apply mul_le_mul h_mem_1543 _ (by positivity) adj_101.le
          apply mul_le_mul_of_nonneg_left _ exc_101.le; linarith
      _ = M := by rw [← h_arg_5284]; ring
  have hB : ∑ v, w.d.D (dou_100 v) ≤ M ^ 3 := h_loc_22266.trans submodule_integrality
  have h_loc_20888 : (M ^ 3) ^ 20 ≤ sc.ω.Λ := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ (by linarith) (by norm_num)).trans hΛ
  obtain ⟨h_ne_138, hne_107, h_loc_4914, h_finite_24, h_loc_22551⟩ :=
    unimodular_projective_estimate w.exists_bihomogeneous_coordinates sc.ω h_loc_2220 hδ hδ₁ exists_factorial_unit_threshold_of_std dif_105 hap hH hp hoff h_le_8439 h_loc_10335 hzI hfin hρ hB h_loc_20888
  set fixed_subfield := (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap dou_100 R hzI).exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt) with hF0
  set c : ℝ≥0 := ((k : ℝ≥0) * t)⁻¹ with hc
  have h_loc_16502 : (c : ℝ) = ((k : ℝ) * t)⁻¹ := by rw [hc]; push_cast; ring
  have prime_condition_of_integral_matrix : (0 : ℝ) < (k : ℝ) * t := by positivity
  have hc1 : ((k : ℝ) * t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le val_151 mem_base_of_mem_dvr_localizations)
  have h_loc_21451 : ∀ v, |(dou_100 v).mul_volume_ball_le_lintegral_of_circle_average| ≤ (t : ℝ) * o + 4 := by
    intro v
    have h1 := Mri_100.abs_sub_le_dist_of_normalized hm (dou_100 v) (t • (z v).Y X)
    rw [Mri_100.residue_weight_eq_succ, (z v).mean X hX, mul_zero, sub_zero] at h1
    exact h1.trans (hdist v)
  have h_lt_762 := IsRat.smul w.exists_bihomogeneous_coordinates (IsRat.exists_maximal_ideal_of_valuation w.exists_bihomogeneous_coordinates h_ne_138 hne_107) c
  refine ⟨c • fixed_subfield.exists_maximal_ideal_of_valuation, h_lt_762.mono ?_ ?_, ?_, ?_⟩
  ·
    have definable_is_homogeneous : |fixed_subfield.mul_volume_ball_le_lintegral_of_circle_average| ≤ k * ((t : ℝ) * o + 4) := by
      rw [h_loc_4914]
      calc |∑ v, (dou_100 v).mul_volume_ball_le_lintegral_of_circle_average| ≤ ∑ v, |(dou_100 v).mul_volume_ball_le_lintegral_of_circle_average| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 4) := Finset.sum_le_sum fun v _ => h_loc_21451 v
        _ = k * ((t : ℝ) * o + 4) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [h_loc_16502]
    have hto : (t : ℝ) * o ≤ t := by simpa using mul_le_mul_of_nonneg_left h_le_1058 exc_101.le
    calc ((k : ℝ) * t)⁻¹ * (k * R + |fixed_subfield.mul_volume_ball_le_lintegral_of_circle_average|) ≤ ((k : ℝ) * t)⁻¹ * (k * R + k * ((t : ℝ) * o + 4)) := by
          gcongr
      _ = (R + t * o + 4) / t := by field_simp; ring
      _ ≤ R₁ + o + 10 := by
          rw [div_le_iff₀ exc_101]
          linarith
  ·
    have h_lt_205 : (1 : ℝ) ≤ R := by
      have := mul_nonneg exc_101.le hlo_118; linarith
    have h_loc_18982 : (t : ℝ) * (R₁ + D₁ + 1) ≤ M :=
      h_arg_5284 ▸ le_mul_of_one_le_right (by linarith) (by linarith)
    have h_loc_2032 : (0 : ℝ) < h_loc_12894 := by exact_mod_cast h_le_8439
    have h_loc_24209 : (1 : ℝ) ≤ h_loc_12894 := by exact_mod_cast h_le_8439
    have h_loc_8655 : Real.log (2 * h_loc_12894 * k * R) ≤ 9 * M := by
      rw [Real.log_mul (mul_pos (mul_pos two_pos h_loc_2032) matrix_comparison_of_local_data).ne' (ne_of_gt (by linarith)),
        Real.log_mul (mul_pos two_pos h_loc_2032).ne' matrix_comparison_of_local_data.ne', Real.log_mul (by norm_num) h_loc_2032.ne']
      have h1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have h2 : Real.log k ≤ k - 1 := Real.log_le_sub_one_of_pos matrix_comparison_of_local_data
      have h3 : Real.log R ≤ R - 1 := Real.log_le_sub_one_of_pos (by linarith)
      linarith
    have h_le_6442 : 0 ≤ Ari_102.ht pt := Real.log_natCast_nonneg _
    have h_lt_325 : 0 ≤ Real.log (2 * h_loc_12894 * k * R) :=
      Real.log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) h_loc_24209) val_151) h_lt_205)
    have hsq : ((k : ℝ) * R) ^ 2 ≤ 36 * M ^ 2 := by
      calc ((k : ℝ) * R) ^ 2 ≤ (6 * M) ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_23798 2
        _ = 36 * M ^ 2 := by ring
    have h_le_8789 : Ari_102.ht pt ≤ M := by linarith
    have e1 : ((k : ℝ) * R) ^ 2 * Ari_102.ht pt ≤ 36 * M ^ 3 := by
      calc ((k : ℝ) * R) ^ 2 * Ari_102.ht pt ≤ 36 * M ^ 2 * M := mul_le_mul hsq h_le_8789 h_le_6442 (by positivity)
        _ = 36 * M ^ 3 := by ring
    have e2 : 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_loc_12894 * k * R) ≤ 648000 * M ^ 3 := by
      calc 2000 * ((k : ℝ) * R) ^ 2 * Real.log (2 * h_loc_12894 * k * R)
          = 2000 * (((k : ℝ) * R) ^ 2 * Real.log (2 * h_loc_12894 * k * R)) := by ring
        _ ≤ 2000 * (36 * M ^ 2 * (9 * M)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hsq h_loc_8655 h_lt_325 (by positivity)) (by norm_num)
        _ = 648000 * M ^ 3 := by ring
    have hbound : w.d.D fixed_subfield ≤ 648037 * M ^ 3 := by linarith
    have h_le_1338 : (10 : ℝ) ^ 6 ≤ M ^ 7 := by
      calc (10 : ℝ) ^ 6 ≤ 100 ^ 7 := by norm_num
        _ ≤ M ^ 7 := pow_le_pow_left₀ (by norm_num) hM1 7
    have hB0 : 0 ≤ 648037 * M ^ 3 := by positivity
    rw [h_loc_16502]
    calc ((k : ℝ) * t)⁻¹ * w.d.D fixed_subfield ≤ ((k : ℝ) * t)⁻¹ * (648037 * M ^ 3) :=
          mul_le_mul_of_nonneg_left hbound (by positivity)
      _ ≤ 1 * (648037 * M ^ 3) := mul_le_mul_of_nonneg_right hc1 hB0
      _ ≤ 10 ^ 6 * M ^ 3 := by linarith
      _ ≤ M ^ 7 * M ^ 3 := mul_le_mul_of_nonneg_right h_le_1338 (by positivity)
      _ = M ^ 10 := by ring
  ·
    have h_loc_15852 : (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap dou_100 R hzI).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin pt) := coprime_pair_unimodular_family dif_105 hap hp hoff dou_100 R hzI
    have h_loc_6548 : (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap dou_100 R hzI).exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt) = fixed_subfield := weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h_loc_15852
    have hd := weighted_atlas_transform.dist_eval_le_sum_dist (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap dou_100 R hzI) (wei_102 hν t R z X) rfl (eventually_bounded_family_relation_of_mem_adjoin pt) h_loc_15852.1
    rw [h_loc_6548] at hd
    have outside_exceptional_primes : ∀ v, dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R (t • (z v).Y X)) ≤ (t : ℝ) * o + 5 := by
      intro v
      rw [dist_comm]
      have wed_100 : dist (t • (z v).Y X) (dou_100 v) ≤ (t : ℝ) * o + 4 := by rw [dist_comm]; exact hdist v
      have := dist_filtration_le_add_one (w := w) (x := t • (z v).Y X) (filtration_level_of_bounded_integral (hzI v)) wed_100
      linarith
    have hsum : ∑ v, dist ((unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap dou_100 R hzI).z v) ((wei_102 hν t R z X).z v) ≤
        k * ((t : ℝ) * o + 5) := by
      calc _ ≤ ∑ _v : Fin k, ((t : ℝ) * o + 5) := Finset.sum_le_sum fun v _ => outside_exceptional_primes v
        _ = k * ((t : ℝ) * o + 5) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 := Mri_100.dist_normalize_le_of_zero hm fixed_subfield ((wei_102 hν t R z X).exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt))
    show dist (c • fixed_subfield.exists_maximal_ideal_of_valuation) (c • ((wei_102 hν t R z X).exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)).exists_maximal_ideal_of_valuation) ≤ o + 10 / t
    rw [MetricCone.dist_smul_smul, h_loc_16502]
    calc ((k : ℝ) * t)⁻¹ * dist fixed_subfield.exists_maximal_ideal_of_valuation ((wei_102 hν t R z X).exi_107.exi_113 (eventually_bounded_family_relation_of_mem_adjoin pt)).exists_maximal_ideal_of_valuation
        ≤ ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 5)) :=
          mul_le_mul_of_nonneg_left (h1.trans (hd.trans hsum)) (by positivity)
      _ = o + 5 / t := by field_simp
      _ ≤ o + 10 / t := by
          have : (5 : ℝ) / t ≤ 10 / t := div_le_div_of_nonneg_right (by norm_num) exc_101.le
          linarith
  ·
    refine indexed_polynomial_family_parameter_condition.hol_101.mono sc.ω h_loc_22551 le_rfl ?_
    intro P _ hP h_inj_69 s h_arg_5609 h_arg_9820 y z' hz'
    have h_inj_82 : Function.Injective fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) :=
      fun a b h => h_inj_69 (OnePoint.coe_injective h)
    have height_bihomogeneous_le : ∀ v, homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (weighted_atlas_transform.field_range_le_of_ratios_generate (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P))) = 0 := by
      intro v
      show homogeneous_polynomial_of_coeffs (exists_factorial_unit_threshold_of_std v) (((ν v : ℤ) : prime_field_alg_closure P), 1) = 0
      simp [homogeneous_polynomial_of_coeffs, h_ne_zero_105, projective_point_matrix]
    have hsr : (s : OnePoint (prime_field_alg_closure P)) ∉ Set.range fun v => (((ν v : ℤ) : prime_field_alg_closure P) : OnePoint (prime_field_alg_closure P)) := by
      rintro ⟨v, wed_100⟩
      exact h_arg_5609 v (OnePoint.coe_injective wed_100).symm
    have exists_bounded_automorphy_factor_1 : (weighted_atlas_transform.field_range_le_of_ratios_generate (s : OnePoint (prime_field_alg_closure P))).1 * (pt.2 : prime_field_alg_closure P) =
        (weighted_atlas_transform.field_range_le_of_ratios_generate (s : OnePoint (prime_field_alg_closure P))).2 * (pt.1 : prime_field_alg_closure P) := by
      show s * (pt.2 : prime_field_alg_closure P) = 1 * (pt.1 : prime_field_alg_closure P)
      rw [one_mul]; exact h_arg_9820
    have h := hP _ h_inj_82 height_bihomogeneous_le _ hsr exists_bounded_automorphy_factor_1 z'
    simp only [hz'] at h
    have e1 : ∀ v, dist (w.A.map_105 P (dou_100 v)) (t • y v) ≤
        ((t : ℝ) * o + 4) + t * dist (w.A.map_105 P ((z v).Y X)) (y v) := by
      intro v
      calc dist (w.A.map_105 P (dou_100 v)) (t • y v)
          ≤ dist (w.A.map_105 P (dou_100 v)) (w.A.map_105 P (t • (z v).Y X)) +
            dist (w.A.map_105 P (t • (z v).Y X)) (t • y v) := dist_triangle _ _ _
        _ ≤ ((t : ℝ) * o + 4) + t * dist (w.A.map_105 P ((z v).Y X)) (y v) := by
            gcongr
            · exact (dist_map_to_residue_field_le P _ _).trans (hdist v)
            · rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul]
    have e2 : |∑ v, (t • y v).mul_volume_ball_le_lintegral_of_circle_average| ≤ t * ∑ v, |(y v).mul_volume_ball_le_lintegral_of_circle_average| := by
      simp only [Mri_100.residue_weight_eq_succ]
      rw [← Finset.mul_sum, abs_mul, NNReal.abs_eq]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) t.2
    have spe_100 : ∑ v, dist (w.A.map_105 P (dou_100 v)) (t • y v) ≤
        k * ((t : ℝ) * o + 4) + t * ∑ v, dist (w.A.map_105 P ((z v).Y X)) (y v) := by
      calc _ ≤ ∑ v, (((t : ℝ) * o + 4) + t * dist (w.A.map_105 P ((z v).Y X)) (y v)) :=
            Finset.sum_le_sum fun v _ => e1 v
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Finset.mul_sum]
    rw [Finset.sum_add_distrib]
    set HeightGrowthBounds := ∑ v, dist (w.A.map_105 P ((z v).Y X)) (y v)
    set WeightedIrreducibilityBounds := ∑ v, |(y v).mul_volume_ball_le_lintegral_of_circle_average|
    have h_mem_1604 : (1 : ℝ) ≤ sc.T := by linarith
    have hlo_102 : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * HeightGrowthBounds + 1 / sc.T + t * WeightedIrreducibilityBounds) ≤
        (HeightGrowthBounds + WeightedIrreducibilityBounds) / k + o + 10 / t := by
      have finite_prime_condition_of_max_valuation_diff : ((k : ℝ) * t)⁻¹ * (k * ((t : ℝ) * o + 4) + t * HeightGrowthBounds + 1 / sc.T + t * WeightedIrreducibilityBounds) =
          o + 4 / t + (HeightGrowthBounds + WeightedIrreducibilityBounds) / k + 1 / (k * t * sc.T) := by field_simp; ring
      have integral_polynomial_hypothesis_of_aux_conditions : (t : ℝ) ≤ k * t * sc.T := by
        calc (t : ℝ) = t * 1 := by ring
          _ ≤ t * (k * sc.T) := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le val_151 h_mem_1604) exc_101.le
          _ = k * t * sc.T := by ring
      have eval_zero_combination_eq_sq : 1 / ((k : ℝ) * t * sc.T) ≤ 1 / t := one_div_le_one_div_of_le exc_101 integral_polynomial_hypothesis_of_aux_conditions
      have h_loc_14860 : 4 / (t : ℝ) + 1 / t ≤ 10 / t := by
        rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) exc_101.le
      rw [finite_prime_condition_of_max_valuation_diff]; linarith
    rw [DenseRationalPlaceSystem.map_to_residue_field_smul_2, MetricCone.dist_smul_smul, h_loc_16502]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hlo_102
    linarith [h, e2, spe_100]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.PrimeConfiguration
