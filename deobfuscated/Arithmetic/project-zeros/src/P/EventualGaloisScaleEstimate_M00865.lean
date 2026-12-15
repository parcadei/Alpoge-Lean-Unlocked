module

public import P.SizeLeAddDist_M17219

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.prime_power_residue_family_condition ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility

set_option maxHeartbeats 800000 in
theorem eventual_galois_scale_estimate (hS : galois_field_measure_condition) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.skew_adjoint_of_hermitian_contraction a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε S S₁ hle_112 : ℝ}
    (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧ Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z) →
    1 ≤ z → (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) →
    (m : ℝ) ≤ Θ → z ≤ Θ → R / Real.sqrt (Fintype.card σ : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    FiniteIndexData.SeparatedScaleBounds S S₁ hle_112 → hle_112 ≤ (sc.T)⁻¹ → R ≤ S₁ / 2 → (Fintype.card σ : ℝ) * z ≤ S₁ → D ≤ S / 10 ^ 10 →
    Real.log S₁ ≤ Θ → 1 ≤ Fintype.card σ →
    (∀ v v', (a : ℤ) * (ν v - ν v') + 1 ≠ 0) → 0 ≤ o → o ≤ sc.T ^ (-(1 / 2 : ℝ)) → 0 ≤ ε → ε ≤ 1 →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ (s : RationalBoxApproximation w sc h η (root_certificate_family A f) q D R o ε) (R' : ℕ),
      (t : ℝ) * (R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 5) ≤ R' →
      (R' : ℝ) ≤ (t : ℝ) * (R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6) →
    ∀ (X₀ : characteristic_locus → Box q), siegel_uniformization_1 X₀ → ∀ (dou_100 : Fin k → w.A.M.F) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (dou_100 v) R'),
      (∀ v, dist (dou_100 v) (t • (e.int_100 (ν v) s.y).Y X₀) ≤ t * (o + 3 * hle_112) + 4) →
      (∀ v, isi_100 (dou_100 v) ≤ t * (Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (root_certificate_family A f))) +
          (ε + 2 * ϖ + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ))) ∧
      lam * (Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) -
          (ε + Θ ^ c₀ * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ)) ≤
        isi_100 ((tra_117 hH.inj dou_100 R' hz).exi_107.exi_113 ((1 : ℚ), 0)) := by
  obtain ⟨pre_100, hI⟩ := exists_endpoint_scale_exponent_1 hS
  refine ⟨pre_100 + 2, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_arg_11590 h_loc_20875 h_arg_3170 h_arg_5311 h_arg_12546 e f A q iq a h_arg_11040 k ν Hn J ϖ lam t D R o ε S S₁ hle_112
    hH h_le_4956 h_loc_10696 hSup hlo h_mem_2319 hqz coordinate_height_bound_one h_loc_5860 h_loc_10017 h_arg_13508 h_loc_5105 h_arg_11523 h_loc_5812 hδr hRS submodule_integrality h_mem_2232 h_arg_8680 hM1 exists_ad_nilpotent_eigenvector_of_row_pairings h_le_1001 ho hε0 congruent_one_pow
    h_le_491 h_arg_11681 h_loc_1570 hU s R' h_le_2760 h_loc_1580 X₀ h_le_5730 dou_100 hzI h_diff_64
  classical
  have hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := hH.exists_small_power_specialization
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 10)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have ht : sc.T ≤ (t : ℝ) := hme_102.trans h_loc_10696
  have exc_101 : (0 : ℝ) < t := by linarith
  have h_ne_zero_1091 : (0 : ℝ≥0) < t := by exact_mod_cast exc_101
  have matrix_comparison_of_local_data : 0 < k := by have := hH.scale_pow_le_current_index_1; omega
  have h_loc_21332 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hM1
  have h_mem_1607 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]; exact Real.sqrt_le_sqrt h_loc_21332
  have h_loc_5914 : Real.sqrt (Fintype.card σ : ℝ) ^ 2 = Fintype.card σ := Real.sq_sqrt (by positivity)
  set s2 : ℝ := sc.T ^ (-(1 / 2 : ℝ)) with det_eq_weight_two_minor
  have h_le_7329 : 0 ≤ s2 := by positivity
  have h_loc_4619 : s2 ^ 2 = sc.T⁻¹ := by
    rw [det_eq_weight_two_minor, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]
    norm_num [Real.rpow_neg_one]
  have h_loc_18083 : 100 * s2 ≤ o₁ sc := Mes_100.inverse_sqrt_le_scale_error hT
  have h_le_4087 : 0 ≤ o₁ sc := by unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_le_3385 : o₁ sc ≤ 1 := by
    unfold o₁ prime_power_residue_family_condition.neg_mul_error_bound; exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have h_le_8106 : o₁ sc ≤ Real.sqrt (o₁ sc) := by
    have h1 := Real.sqrt_le_sqrt h_le_3385
    rw [Real.sqrt_one] at h1
    calc o₁ sc = Real.sqrt (o₁ sc) * Real.sqrt (o₁ sc) := (Real.mul_self_sqrt h_le_4087).symm
      _ ≤ Real.sqrt (o₁ sc) * 1 := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = Real.sqrt (o₁ sc) := mul_one _
  have habs : 300 * sc.T⁻¹ ≤ o₁ sc := small_error_le_tolerance hT le_rfl
  have h_le_4541 : 0 ≤ sc.T⁻¹ := by positivity
  have h_loc_3363 : (t : ℝ)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ adj_101 ht
  have h_le_2448 : 0 ≤ (t : ℝ)⁻¹ := by positivity
  have h_loc_16547 : (t : ℝ) * (t : ℝ)⁻¹ = 1 := mul_inv_cancel₀ exc_101.ne'
  have h_loc_11725 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (le_mul_of_one_le_right (by positivity) coordinate_height_bound_one) h_loc_5860
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_loc_16166 : (Fintype.card σ : ℝ) ≤ sc.T := h_loc_11725.trans h_loc_22993
  have h_loc_20702 : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ 1 := by
    have h1 : (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 ≤ 1 := by
      rw [mul_pow, h_loc_5914, h_loc_4619, ← div_eq_mul_inv, div_le_one adj_101]; exact h_loc_16166
    by_contra hc
    push_neg at hc
    have h2 := mul_lt_mul'' hc hc zero_le_one zero_le_one
    rw [sq] at h1
    linarith
  have h_loc_8170 : (Fintype.card σ : ℝ) * sc.T⁻¹ ≤ Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 : (Fintype.card σ : ℝ) * sc.T⁻¹ = (Real.sqrt (Fintype.card σ : ℝ) * s2) ^ 2 := by
      rw [mul_pow, h_loc_5914, h_loc_4619]
    rw [h1, sq]
    exact mul_le_of_le_one_right (mul_nonneg (Real.sqrt_nonneg _) h_le_7329) h_loc_20702
  have h_lt_115 := Mes_100.log_scale_le_twice_sqrt hH.scale_power_mul_succ_le hH.varpi_sq_eq hH.varpi_nonneg
  have hPl := Mes_100.twice_card_places_le e
  have h_loc_16340 : Real.sqrt (2 * Fintype.card Pl : ℝ) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hPl

  have h_loc_2909 := fun v => Mes_100.endpoint_family_estimate hH ht h_loc_21332 ho hδr s X₀ h_le_5730 dou_100 h_diff_64 v
  have h_ne_zero_173 := hH.nodes ⟨0, matrix_comparison_of_local_data⟩
  set wi : ℤ := ν ⟨0, matrix_comparison_of_local_data⟩ with hwi
  have h_loc_11356 : 0 ≤ wi := by have := h_ne_zero_173.1; omega
  have h_loc_2162 : (wi : ℝ) ≤ Hn := h_ne_zero_173.2
  have h_loc_5617 : (1 : ℝ) ≤ Hn := le_trans (by exact_mod_cast h_ne_zero_173.1) h_loc_2162
  have h_loc_11712 : ParametricSpecializationBounds a ν Hn wi := ⟨h_loc_11356, h_loc_2162, fun v => exists_ad_nilpotent_eigenvector_of_row_pairings _ v⟩
  have h_le_3732 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) h_le_4956.cubic_splitting_bound
  have h_loc_16353 : h * sc.T ≤ sc.G :=
    le_trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le h_le_3732 pol_110) (by omega)) h_le_4956.bound_eq_trans
  have hle_120 : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left adj_101.le h_le_3732) h_loc_16353
  have h_le_6588 : h ≤ sc.G := le_trans (le_mul_of_one_le_right (by linarith) pol_110) h_loc_16353
  have h_le_4013 : (t : ℝ) ≤ sc.G := hH.le_of_maximal_lie_bound.trans h_le_6588
  have h_le_7418 : (10 : ℝ) ≤ sc.G :=
    le_trans (le_trans (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 5000 ≠ 0)) hT.1) hle_120
  have lift_compatibility_1 : (1000 : ℝ) ≤ sc.G ^ 3 := by
    calc (1000 : ℝ) = 10 ^ 3 := by norm_num
      _ ≤ sc.G ^ 3 := pow_le_pow_left₀ (by norm_num) h_le_7418 3
  have real_log_identity : 1000 * sc.G ^ 2 ≤ sc.G ^ 5 := by
    have : sc.G ^ 5 = sc.G ^ 2 * sc.G ^ 3 := by ring
    rw [this, mul_comm (1000 : ℝ)]; exact mul_le_mul_of_nonneg_left lift_compatibility_1 (sq_nonneg _)
  set R'' : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with hR''
  have h_ne_zero_1279 : 0 ≤ (t : ℝ) * sc.G ^ 5 := by positivity
  have h_loc_10097 : (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' := by
    rw [hR'']; push_cast; linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_loc_23813 : (R'' : ℝ) ≤ t * sc.G ^ 5 + 3 := by
    rw [hR'']; push_cast; linarith [Nat.ceil_lt_add_one h_ne_zero_1279]
  have h_loc_5775 : (R'' : ℝ) ≤ sc.G ^ 7 := by
    have abv_100 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have := mul_le_mul_of_nonneg_right h_le_4013 (by positivity : (0 : ℝ) ≤ sc.G ^ 5)
      calc (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := this
        _ = sc.G ^ 6 := by ring
    have h_le_3122 : (1 : ℝ) ≤ sc.G ^ 6 := one_le_pow₀ (by linarith)
    have h7 : sc.G ^ 7 = sc.G * sc.G ^ 6 := by ring
    have h_loc_9582 : 10 * sc.G ^ 6 ≤ sc.G * sc.G ^ 6 := mul_le_mul_of_nonneg_right h_le_7418 (by positivity)
    linarith
  have h_le_6734 : sc.G ^ 5 ≤ (R'' : ℝ) / t := by
    rw [le_div_iff₀ exc_101]; linarith
  have h_loc_21114 : (3 : ℝ) ≤ Real.log sc.T := by
    have h1 := Real.log_le_log (by positivity) hT.1
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    push_cast at h1
    linarith
  have h_loc_3391 : (3 : ℝ) ≤ Θ := h_loc_21114.trans h_le_4956.scaled_log_sq_le
  have theta_pow_le_scale_1 : Θ ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by omega)) h_le_4956.power_le_tensor_height
  have hlo_103 : Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T :=
    (Mes_100.sqrt_le_self_of_one_le_1 h_loc_21332).trans h_loc_16166
  have h_loc_18622 : (1 : ℝ) ≤ (Fintype.card σ : ℝ) * z := one_le_mul_of_one_le_of_one_le h_loc_21332 coordinate_height_bound_one
  have h_loc_1541 : Real.sqrt ((Fintype.card σ : ℝ) * z) ≤ sc.T :=
    (Mes_100.sqrt_le_self_of_one_le_1 h_loc_18622).trans (h_loc_5860.trans h_loc_22993)
  have h_le_7489 : 0 ≤ Real.log S₁ := Real.log_nonneg (by linarith)
  have h_loc_6413 : R ≤ Θ * Real.sqrt (Fintype.card σ : ℝ) := by
    rwa [div_le_iff₀ (by linarith)] at h_loc_5105
  have h_loc_15676 : R + 200 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ + 6 ≤ sc.G ^ 5 := by
    have a1 : Θ * Real.sqrt (Fintype.card σ : ℝ) ≤ sc.T * sc.T :=
      mul_le_mul theta_pow_le_scale_1 hlo_103 (Real.sqrt_nonneg _) adj_101.le
    have a2 : Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ sc.T * sc.T :=
      mul_le_mul h_loc_1541 (h_arg_8680.trans theta_pow_le_scale_1) h_le_7489 adj_101.le
    have a3 : sc.T * sc.T ≤ sc.G ^ 2 := by rw [sq]; exact mul_le_mul hle_120 hle_120 adj_101.le (by linarith)
    have le_one_sub_inv_mul : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have h_loc_279 : (R' : ℝ) ≤ R'' := by
    have := mul_le_mul_of_nonneg_left h_loc_15676 exc_101.le
    linarith
  have h_le_167 : R' ≤ R'' := by exact_mod_cast h_loc_279

  have h_loc_7742 : R + 100 * Real.sqrt ((Fintype.card σ : ℝ) * z) * Real.log S₁ ≤ (R' : ℝ) / t := by
    rw [le_div_iff₀ exc_101]; linarith
  have hyR : ∀ v, wit_102 (e.int_100 (ν v) s.y) ((R' : ℝ) / t) (o + 3 * hle_112) := fun v =>
    ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (witt_bound_of_cartier_image (integer_shift_box_bound e (ν v) h_loc_5812 (fun α => (hqz α).2.1) coordinate_height_bound_one submodule_integrality hRS h_mem_2232 s.rat)) h_loc_7742
  set o' : ℝ := o + 3 * hle_112 + (Fintype.card σ + 3) / sc.T with ho'
  have hle_125 : o + 3 * hle_112 ≤ o' := by rw [ho']; have : 0 ≤ ((Fintype.card σ : ℝ) + 3) / sc.T := by positivity
                                            linarith
  have h_loc_20382 : (0 : ℝ) ≤ S₁ := le_trans (by norm_num) h_loc_5812.power_lower_bound
  have prime_bound_le : 0 ≤ hle_112 := le_trans (by positivity) h_loc_5812.inv_scale_le
  have h_loc_7016 : ((Fintype.card σ : ℝ) + 3) / sc.T ≤ o' := by rw [ho']; linarith
  have hy : ∀ v, wit_102 (e.int_100 (ν v) s.y) ((R' : ℝ) / t) o' := fun v => Mes_100.witt_complexity_mono_2 (hyR v) hle_125
  have h_loc_24413 : sc.G * Fintype.card σ + 60 * Real.sqrt (Fintype.card σ) * Real.log sc.T + 1 ≤ (R'' : ℝ) / t := by
    have evr_100 : sc.G * Fintype.card σ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left (h_loc_16166.trans hle_120) (by linarith)
    have blm_100 : Real.sqrt (Fintype.card σ) * Real.log sc.T ≤ sc.G * sc.G :=
      mul_le_mul (hlo_103.trans hle_120) ((by linarith [Real.log_le_sub_one_of_pos adj_101] : Real.log sc.T ≤ sc.T).trans hle_120)
        h_le_5037 (by linarith)
    have le_one_sub_inv_mul : (1 : ℝ) ≤ sc.G ^ 2 := one_le_pow₀ (by linarith)
    linarith
  have hy' : ∀ v, wit_102 (e.int_100 (ν v) (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)) ((R'' : ℝ) / t) o' := fun v =>
    Mes_100.witt_complexity_mono_2 (ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (residue_cell_family_bound_1 e s.ζ s.good (ν v) hT h_loc_11725) h_loc_24413) h_loc_7016
  obtain ⟨X, hX, -⟩ := exists_independent_subset_rank_bound (Box (e.skew_adjoint_of_hermitian_contraction a q)) h_le_5730.1
  have h_le_4045 := endpoint_residue_sequence_bound hH.inj hH.val_111 wi matrix_comparison_of_local_data h_loc_11712.2.2 h_ne_zero_1091 h_le_167 hy hy' s.mab_100 X hX
  have hcell : ∀ α, ∃ ζ : ResidueCellEstimate w sc (e.skew_adjoint_of_hermitian_contraction a q α) ((endpoint_root_certificate e h η lam A f α).concatenate_intervals h η), prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro α
    refine (hSup _ (cubic_height_estimate hH α)).2 (e.skew_adjoint_of_hermitian_contraction a q α) ?_ ?_
    · have := (hqz α).1
      have : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
    · have h1 := (hqz α).2.2
      have h2 := h_loc_1570 α
      have h3 : 0 ≤ Real.log (q α) := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
      have h4 : 0 ≤ Real.log Hn := Real.log_nonneg h_loc_5617
      have h5 : 0 ≤ (c : ℝ) * Real.log sc.T := by positivity
      linarith
  choose ζ' hζ' using hcell
  have h_mem_2316 : (pre_100 : ℝ) + 1 ≤ c := by exact_mod_cast (by omega : pre_100 + 1 ≤ c)
  have h_loc_19879 : (pre_100 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by linarith) h_le_5037
  have h_mem_1049 : ∀ α, zc + pre_100 * Real.log sc.T ≤ Real.log (q α) ∧ zc + pre_100 * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ z := by
    intro α
    have tan_101 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have h_loc_928 : (0 : ℝ) < e.skew_adjoint_of_hermitian_contraction a q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hqa : Real.log (e.skew_adjoint_of_hermitian_contraction a q α) ≤ Real.log 2 + Real.log (q α) := by
      rw [← Real.log_mul (by norm_num) tan_101.ne']
      exact Real.log_le_log h_loc_928 (by exact_mod_cast Mes_100.coordinate_scale_le_twice e hH.truncated_coefficient_le q α)
    have exc_100 : Real.log 2 ≤ Real.log sc.T := by linarith [Real.log_two_lt_d9, h_loc_21114]
    have h1 := (hqz α).1
    have h2 : ((pre_100 : ℝ) + 1) * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_mem_2316 h_le_5037
    exact ⟨by linarith, by linarith, (hqz α).2.1, (hqz α).2.2⟩
  have h_loc_11573 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + pre_100 * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + pre_100 * Real.log sc.T ≤ Real.log (e.skew_adjoint_of_hermitian_contraction a q α) := fun α =>
    ⟨by linarith [(h_le_491 α).1], by linarith [(h_le_491 α).2]⟩
  have hle_113 : ∀ α, 20 * Θ + pre_100 * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [h_loc_1570 α]
  have h_le_1559 : sc.T ^ pre_100 ≤ (t : ℝ) := le_trans (pow_le_pow_right₀ pol_110 (by omega)) h_loc_10696
  have h_loc_16511 : RationalMatrixAlgebraConditions pre_100 Θ sc h η (Fintype.card σ) := RationalMatrixAlgebraConditions.mono (by omega) h_le_4956
  have hId := hI hH h_loc_16511 h_le_1559 h_loc_10017 hSup h_loc_11712 h_loc_10097 h_loc_5775 h_mem_1049 h_loc_5860 hlo h_mem_2319 h_loc_11573 h_arg_11681 hle_113 hU hM1 s.ζ ζ' s.good hζ' X hX

  have h_le_7972 : BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f)) =
      ∑ α, profile_comparison sc.n ((endpoint_root_certificate e h η lam A f α).concatenate_intervals h η) ((endpoint_root_certificate e h η lam A f α).concatenate_intervals h η) := rfl
  have h_le_7965 : Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) ≤
      isi_100 ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X) + Real.sqrt (Fintype.card σ : ℝ) * s2 := by
    have h1 := (abs_le.1 (Mes_100.residue_moment_family_bound_1 hζ' hX)).1
    apply Mes_100.sqrt_le_add_of_le_sq_add_sq (matrix_norm_nonneg _) (by positivity)
    rw [mul_pow, h_loc_5914, h_loc_4619, h_le_7972]
    have : (Fintype.card σ : ℝ) * (1 / sc.T) = Fintype.card σ * sc.T⁻¹ := by ring
    linarith
  set pt : ℤ × ℤ := ((a : ℤ) * wi + 1, (a : ℤ)) with h_arg_6087
  have harnack_imaginary_part : 1 ≤ a := hH.val_111.1
  have h_le_5898 : (((pt.1 : ℚ), (pt.2 : ℚ)) : ℚ × ℚ) ≠ 0 := by
    intro h0
    have h1 : ((a : ℤ) : ℚ) = 0 := by simpa [h_arg_6087] using congrArg Prod.snd h0
    have h2 : (a : ℤ) = 0 := by exact_mod_cast h1
    omega
  have h_loc_4797 : isi_100 ((e.inv_100 hH.inj wi t R' hH.val_111 s.y).Y X) ≤
      isi_100 ((has_100 hH.inj pt t R' (fun v => e.int_100 (ν v) s.y)).Y fun o => e.ex a wi (X o)) + Real.sqrt (2 * Fintype.card Pl) * ϖ :=
    ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.ResidueIndex.auxiliary_size_estimate_2 hH.val_111 hH.truncated_coefficient_le h_loc_11356 h_loc_2162 h_loc_5617 hH.scale_power_mul_succ_le hH.field_tower_derivation_property_of_uniformity hH.varpi_sq_eq
    hH.varpi_nonneg hH.inj t R' s.y X hX
  have hme_109 := int_108 (has_100 hH.inj pt t R' (fun v => e.int_100 (ν v) s.y)) (fun o => e.ex a wi (X o)) X₀
    (uniformization_comp_1 (e.extended_padic_condition hH.val_111 wi) X hX) h_le_5730
  have hme_108 : ((k : ℝ) * t) * isi_100 ((has_100 hH.inj pt t R' (fun v => e.int_100 (ν v) s.y)).Y X₀) ≤
      isi_100 ((wei_102 hH.inj t R' (fun v => e.int_100 (ν v) s.y) X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    change ((k : ℝ) * t) * isi_100 (((k : ℝ≥0) * t)⁻¹ •
      ((wei_102 hH.inj t R' (fun v => e.int_100 (ν v) s.y) X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))).exists_maximal_ideal_of_valuation) ≤ _
    rw [gauss_valuation_smul]
    have prime_condition_of_integral_matrix : ((k : ℝ) * t) ≠ 0 := by positivity
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ prime_condition_of_integral_matrix, one_mul]
    exact Mri_100.size_le_of_bounded_filtration (paired_integrals_unit w.A) _
  have h_loc_5629 : ∀ v, dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (e.int_100 (ν v) s.y).Y X₀)) ≤ 3 * (t * (o + 3 * hle_112)) + 5 := by
    intro v
    obtain ⟨u, hu, hdu⟩ := hyR v X₀ h_le_5730
    have h1 := ExtendedRiemannHypothesis_1.MatrixMeasure_1.MatrixMeasure_5.scaled_filtration_size_le h_ne_zero_1091 hu hdu
    have h2 := h_diff_64 v
    linarith [dist_triangle (dou_100 v) (t • (e.int_100 (ν v) s.y).Y X₀) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (e.int_100 (ν v) s.y).Y X₀))]
  have hdist : dist ((tra_117 hH.inj dou_100 R' hzI).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
      ((wei_102 hH.inj t R' (fun v => e.int_100 (ν v) s.y) X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) ≤
      ∑ v, dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (e.int_100 (ν v) s.y).Y X₀)) :=
    weighted_atlas_transform.dist_eval_le_sum_dist (tra_117 hH.inj dou_100 R' hzI) (wei_102 hH.inj t R' (fun v => e.int_100 (ν v) s.y) X₀) rfl _ h_le_5898
  have hsum : ∑ v, dist (dou_100 v) (weighted_atlas_transform.filtration_eq_self_of_bounded R' (t • (e.int_100 (ν v) s.y).Y X₀)) ≤ k * (3 * (t * (o + 3 * hle_112)) + 5) := by
    refine (Finset.sum_le_sum fun v _ => h_loc_5629 v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hfeq : isi_100 ((tra_117 hH.inj dou_100 R' hzI).exi_107.exi_113 ((1 : ℚ), 0)) =
      isi_100 ((tra_117 hH.inj dou_100 R' hzI).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ))) := by
    rw [(tra_117 hH.inj dou_100 R' hzI).exi_107.fib_105 (p := ((1 : ℚ), 0)) (by simp),
      (tra_117 hH.inj dou_100 R' hzI).exi_107.fib_105 (p := ((pt.1 : ℚ), (pt.2 : ℚ))) h_le_5898]
  have hlo_133 := Mes_100.siz_101 ((wei_102 hH.inj t R' (fun v => e.int_100 (ν v) s.y) X₀).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
    ((tra_117 hH.inj dou_100 R' hzI).exi_107.exi_113 ((pt.1 : ℚ), (pt.2 : ℚ)))
  rw [dist_comm] at hlo_133
  have hc1 := Mes_100.siz_101 ((e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X)
    ((e.inv_100 hH.inj wi t R' hH.val_111 s.y).Y X)
  rw [dist_comm] at hc1
  have nor_101 := Mes_100.siz_101 ((Inv_100.wei_100 fun α => (ζ' α).toInv_100).Y X)
    ((e.inv_100 hH.inj wi t R'' hH.val_111 (Inv_100.wei_100 fun α => (s.ζ α).toInv_100)).Y X)
  rw [dist_comm] at nor_101

  have h_ne_zero_368 : 0 ≤ (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc)) * Real.sqrt (Fintype.card σ : ℝ) := by
    have : 0 ≤ η ^ (1 / 4 : ℝ) := Real.rpow_nonneg hH.inv_sq_pos.le _
    positivity
  have h_loc_15991 := Real.sqrt_nonneg (Fintype.card σ : ℝ)
  have f1 : Real.sqrt (2 * Fintype.card Pl) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * ϖ :=
    mul_le_mul_of_nonneg_right h_loc_16340 hH.varpi_nonneg
  have f2 : Real.sqrt (Fintype.card σ : ℝ) * ϖ ≤ Real.sqrt (Fintype.card σ : ℝ) * (2 * Real.sqrt ϖ) :=
    mul_le_mul_of_nonneg_left h_lt_115 h_loc_15991
  have fin_102 : sc.T⁻¹ ≤ (Fintype.card σ : ℝ) * sc.T⁻¹ := le_mul_of_one_le_left h_le_4541 h_loc_21332
  have map_ring_bifiltration_exp_mul_exp : ((Fintype.card σ : ℝ) + 3) / sc.T = (Fintype.card σ : ℝ) * sc.T⁻¹ + 3 * sc.T⁻¹ := by
    rw [div_eq_mul_inv]; ring
  have lie_bracket_matrix_intertwine : Real.sqrt (Fintype.card σ : ℝ) * s2 ≤ Real.sqrt (Fintype.card σ : ℝ) * (o₁ sc / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) h_loc_15991
  have bracket_eq_zero_of_fixed : Real.sqrt (Fintype.card σ : ℝ) * o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    mul_le_mul_of_nonneg_left h_le_8106 h_loc_15991
  have bracket_map_of_fixed_vector : Real.sqrt (o₁ sc) ≤ Real.sqrt (Fintype.card σ : ℝ) * Real.sqrt (o₁ sc) :=
    le_mul_of_one_le_left (Real.sqrt_nonneg _) h_mem_1607
  have trace_matrix_mul_vec_eq_zero : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) * η ^ (1 / 4 : ℝ) :=
    mul_nonneg h_loc_15991 (Real.rpow_nonneg hH.inv_sq_pos.le _)
  have h_loc_18456 : (1 : ℝ) ≤ Θ ^ pre_100 := one_le_pow₀ (by linarith)
  have measure_bound_at_eight : Θ ^ pre_100 + 2 ≤ Θ ^ (pre_100 + 2) := by
    have h_le_2591 : 9 ≤ Θ ^ 2 := by have := mul_le_mul h_loc_3391 h_loc_3391 (by norm_num) (by linarith); rw [sq]; linarith
    have := mul_le_mul_of_nonneg_left h_le_2591 (by linarith : (0 : ℝ) ≤ Θ ^ pre_100)
    rw [pow_add]; linarith
  have measure_condition_nine := mul_le_mul_of_nonneg_right measure_bound_at_eight h_ne_zero_368
  have joint_observable_some_none : (10 : ℝ) / t = 10 * (t : ℝ)⁻¹ := div_eq_mul_inv _ _
  have h_loc_3848 := h_le_4045
  have hId' := hId
  have hC : Real.sqrt (BlockNormalForm.stage_measure_bound sc.n (root_window_weight h η (endpoint_root_certificate e h η lam A f))) -
      (ε + Θ ^ (pre_100 + 2) * (Real.sqrt ϖ + η ^ (1 / 4 : ℝ) + Real.sqrt (o₁ sc))) * Real.sqrt (Fintype.card σ : ℝ) ≤
      isi_100 ((has_100 hH.inj pt t R' (fun v => e.int_100 (ν v) s.y)).Y X₀) - (3 * (o + 3 * hle_112) + 5 * (t : ℝ)⁻¹) := by
    rw [ho'] at h_loc_3848
    rw [joint_observable_some_none] at h_loc_3848
    rw [map_ring_bifiltration_exp_mul_exp] at h_loc_3848
    linarith only [h_le_7965, nor_101, hId', hc1, h_loc_3848, h_loc_4797, hme_109, f1, f2, fin_102, h_loc_8170, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, trace_matrix_mul_vec_eq_zero, measure_condition_nine, ho, hδr, h_loc_3363,
      habs, h_loc_18083, h_le_8106, h_le_4541, h_le_7329, h_le_4087]
  have h_le_6593 : 0 ≤ lam := by rw [hH.log_node_product_eq_sum]; positivity
  have hfin := mul_le_mul_of_nonneg_left hC h_le_6593
  have h_le_5284 : ∀ N : ℝ, lam * N = (k : ℝ) * t * N := fun N => by rw [hH.log_node_product_eq_sum]
  have level_ne_one := h_le_5284 (isi_100 ((has_100 hH.inj pt t R' (fun v => e.int_100 (ν v) s.y)).Y X₀))
  have exc_100 : lam * (3 * (o + 3 * hle_112) + 5 * (t : ℝ)⁻¹) = (k : ℝ) * (3 * (t * (o + 3 * hle_112)) + 5) := by
    rw [hH.log_node_product_eq_sum]; linear_combination (5 * (k : ℝ)) * h_loc_16547
  refine ⟨h_loc_2909, ?_⟩
  linarith only [hfin, level_ne_one, exc_100, hfeq, hlo_133, hdist, hsum, hme_108]

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
