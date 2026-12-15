module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.LocalSizeAddLe_M30703
public import P.MatrixBoundsOfEntrywiseApprox_M14974

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData IntegrableFunctions_9

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

set_option maxHeartbeats 800000 in
theorem midpoint_approximation_comparison (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (h_arg_127 : w.InvariantPairApproximation sc Q a)
    (h_arg_14195 : w.InvariantPairApproximation sc Q b)
    (h_arg_285 : w.InvariantPairApproximation sc Q ((1 / 2 : ℝ≥0) • (a + b))) {h_arg_13010 : ResidueCellEstimate w sc q ((1 / 2 : ℝ≥0) • (a + b))} (h_loc_3135 : ResidueMomentBounds h_arg_13010)
    {ζ : ResidueCellEstimate w sc q a} {ζ' : ResidueCellEstimate w sc q b} (hζ : ResidueMomentBounds ζ) (hζ' : ResidueMomentBounds ζ')
    {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X) : |matrix_family_bilinear_form (ζ.Y X) (ζ'.Y X) - profile_comparison sc.n a b| ≤ neg_mul_error_bound sc 2 ^ 2 / 100 := by
  classical
  obtain ⟨adj_101, h_loc_24771, he⟩ := hT
  have h_loc_8039 := sc.hundred_le_thirtieth_power
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le (by norm_num) h_loc_8039
  have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) h_loc_8039
  obtain ⟨S, h_loc_17124⟩ : ∃ S : ℝ, S = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, h_arg_10601⟩ : ∃ t : ℝ, t = sc.T ^ (-(1 / 4) : ℝ) := ⟨_, rfl⟩
  have polynomial_field_data : (10 : ℝ) ^ 5 ≤ S := by
    have h1 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
      Real.rpow_le_rpow (by positivity) adj_101 (by norm_num)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = (10 : ℝ) ^ 5 := by
      rw [← Real.rpow_natCast (10 : ℝ) 5000, ← Real.rpow_mul (by norm_num),
        show ((5000 : ℕ) : ℝ) * (1 / 1000) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [h_loc_17124]; linarith
  have hS1 : 1 ≤ S := le_trans (by norm_num) polynomial_field_data
  have h_le_2819 : (1600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (1600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) adj_101
  clear adj_101
  have h_le_6323 : S ≤ S ^ 2 := by nlinarith
  have hsq : ∀ r : ℝ, 0 ≤ r → r ^ 2 ≤ S + 1 → r ≤ 2 * S := fun r hr h => by
    rcases le_or_gt r (2 * S) with h' | hc
    · exact h'
    · exfalso
      linarith only [mul_lt_mul' hc.le hc (by linarith : (0 : ℝ) ≤ 2 * S) (by linarith : (0 : ℝ) < r), h, hS1, h_le_6323]
  have analytic_condition_12 : S ^ 2 ≤ sc.T := by
    rw [h_loc_17124, ← Real.rpow_two, ← Real.rpow_mul h_loc_18580.le]
    calc sc.T ^ (1 / 1000 * 2 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have exc_101 : 0 < t := by rw [h_arg_10601]; exact Real.rpow_pos_of_pos h_loc_18580 _
  have mem_base_of_mem_dvr_localizations : t ≤ 1 := by rw [h_arg_10601]; exact Real.rpow_le_one_of_one_le_of_nonpos pol_110 (by norm_num)
  have analytic_estimate_of_local_bounds : sc.T⁻¹ = t ^ 4 := by
    rw [h_arg_10601, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le,
      show (-(1 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have h_loc_3384 : 1 / sc.T = t ^ 4 := by rw [one_div, analytic_estimate_of_local_bounds]
  have h_loc_16547 : t ^ 4 ≤ t ^ 2 := pow_le_pow_of_le_one exc_101.le mem_base_of_mem_dvr_localizations (by norm_num)
  have height_pair_one : t ^ 2 ≤ t := by nlinarith
  have h_le_4970 : t ^ 4 ≤ 1 := by linarith
  have h_le_3249 : Real.log Q ≤ S := by rw [h_loc_17124]; exact h_loc_21966
  have h_le_950 : 2 * S ≤ S ^ 2 := by nlinarith
  have h_loc_2990 : Real.log Q ≤ sc.T / 2 := by linarith
  have h_le_5149 : sc.n * Real.log sc.Y ≤ S := by rw [h_loc_17124]; exact h_loc_24771
  have h_loc_6344 : 100 * sc.e * sc.T ≤ t ^ 4 ∧ 1600 * (sc.e * sc.T) ≤ (sc.T ^ 2)⁻¹ := by
    have ten_101 : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
      rw [Real.rpow_neg h_loc_18580.le]; norm_cast
    have h1 : sc.e * sc.T ≤ (sc.T ^ 20)⁻¹ * sc.T :=
      mul_le_mul_of_nonneg_right (he.trans ten_101.le) h_loc_18580.le
    have h_loc_4145 : (sc.T ^ 20)⁻¹ * sc.T = (sc.T ^ 19)⁻¹ := by field_simp
    have hp : 1600 * sc.T ^ 2 ≤ sc.T ^ 19 := by
      have : sc.T ≤ sc.T ^ 17 := le_self_pow₀ pol_110 (by norm_num)
      calc 1600 * sc.T ^ 2 ≤ sc.T ^ 17 * sc.T ^ 2 := by gcongr; linarith
        _ = sc.T ^ 19 := by ring
    have h2 : 1600 * (sc.T ^ 19)⁻¹ ≤ (sc.T ^ 2)⁻¹ := by
      rw [show (1600 : ℝ) * (sc.T ^ 19)⁻¹ = 1600 / sc.T ^ 19 by ring, show (sc.T ^ 2)⁻¹ = 1 / sc.T ^ 2 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h3 : (sc.T ^ 2)⁻¹ ≤ sc.T⁻¹ := inv_anti₀ h_loc_18580 (by nlinarith)
    rw [h_loc_4145] at h1
    have h_le_8340 : 0 ≤ sc.e * sc.T := mul_nonneg sc.ramification_index_pos.le h_loc_18580.le
    constructor <;> linarith
  obtain ⟨h_loc_18083, h_arg_3093⟩ := h_loc_6344
  obtain ⟨B, h_ne_zero_1238, hBX⟩ := PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q) hX.1
  have h_loc_7251 : siegel_uniformization_1 (fun o => (B o, X o)) := uniform_pair_iff.2 ⟨h_ne_zero_1238, hX, hBX⟩
  have hB' : siegel_uniformization_1 (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) := by
    have h := Indep.finite_polynomial_system_estimate h_ne_zero_1238 hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
    exact h.1
  have h_loc_5694 : Loc B := h_ne_zero_1238.1
  have h_loc_20310 : mem_polar_cone_1 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := mem_polar_cone_of_local h_loc_5694
  have hFf : bou_100 B (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) := bounded_parameter_set_of_loc h_loc_5694
  have hH : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) ^ 2 = Real.log Q := by
    rw [local_value_sq_eq h_loc_5694, siegel_uniformization_1.H h_ne_zero_1238, ZMod.card]
  have h_loc_14619 : ∀ p : w.A.M.F, bou_100 X p → matrix_family_bilinear_form p (witt_lift_matrix_condition w.A.toNormalizedMeasureAction B) = 0 := fun p hp => by
    have h := PrimeIndexedMeasures.bilinear_add_eq_right_of_indep hBX h_loc_20310 hFf (bounded_parameter_set_zero_2 (w := w) X) hp
    rw [box_zero_eq_top, bilinear_form_zero_left] at h
    rw [matrix_family_pairing_comm]; exact h
  have isa_101 := ζ.cell Q hQ h_loc_2990 h_arg_127 B X h_loc_7251
  have coordinate_transform := ζ'.cell Q hQ h_loc_2990 h_arg_14195 B X h_loc_7251
  have scaled_observable_family := h_arg_13010.cell Q hQ h_loc_2990 h_arg_285 B X h_loc_7251
  have fx : bou_100 X (ζ.Y X) := ζ.fix X hX
  have exists_map_of_commuting_action : bou_100 X (ζ'.Y X) := ζ'.fix X hX
  have exists_valuation_comparison_family : bou_100 X (h_arg_13010.Y X) := h_arg_13010.fix X hX
  have n746359 := h_arg_127.abs_sq_sub_profile_le w hB'
  have power_bounds_of_rank_le := h_arg_14195.abs_sq_sub_profile_le w hB'
  have valuation_prime_pow_mul_le := h_arg_285.abs_sq_sub_profile_le w hB'
  have h_loc_19567 := h_arg_127.pairing_sub_profile_bound w h_arg_14195 hB'
  have h_loc_1495 := h_arg_127.pairing_sub_profile_bound w h_arg_285 hB'
  have iBM := h_arg_14195.pairing_sub_profile_bound w h_arg_285 hB'
  have xA := hζ.norm_sq_eq_step_sum X hX
  have shifted_entries_eq_blocks := hζ'.norm_sq_eq_step_sum X hX
  have mM := h_loc_3135.norm_sq_eq_step_sum X hX
  have eventually_eq_chart_transition := (profile_comparison_self_le_1 h_arg_127 hB').trans h_le_5149
  have chart_repr_eventually_eq_comp := (profile_comparison_self_le_1 h_arg_14195 hB').trans h_le_5149
  have polynomial_size_bound_5 := (profile_comparison_self_le_1 h_arg_285 hB').trans h_le_5149
  have I : ∀ {c d : ℕ → ℝ → ℝ≥0} (_ : w.InvariantPairApproximation sc Q c) (_ : w.InvariantPairApproximation sc Q d) (k : ℕ),
      Integrable (fun μ => (c k μ : ℝ) * d k μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) :=
    fun local_section_transform valuation_level_ideal k => integrable_supported_profile local_section_transform.concatenate_intervals.1 valuation_level_ideal.concatenate_intervals.1 local_section_transform.le_one valuation_level_ideal.le_one local_section_transform.supp k
  have h_loc_23318 := integrable_weighted_product_div (n := sc.n) (I h_arg_127 h_arg_127) (I h_arg_127 h_arg_14195)
  have h_loc_13447 := integrable_weighted_product_div (n := sc.n) (I h_arg_14195 h_arg_127) (I h_arg_14195 h_arg_14195)
  have h_loc_3443 := integrable_weighted_product_div (n := sc.n) (I h_arg_285 h_arg_127) (I h_arg_285 h_arg_14195)
  have h_loc_6019 := profile_comparison_comm sc.n b a
  have h_loc_16992 := profile_comparison_comm sc.n ((1 / 2 : ℝ≥0) • (a + b)) a
  have h_loc_23627 := profile_comparison_comm sc.n ((1 / 2 : ℝ≥0) • (a + b)) b
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction B with hF
  set u := h_arg_127.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) with hu
  set v := h_arg_14195.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) with wed_100
  set z := h_arg_285.Y (valuation_of_directional_difference B (exists_uniform_adjoint_residual_bound X)) with hz
  set x := ζ.Y X with hx
  set y := ζ'.Y X with hy
  set com_124 := h_arg_13010.Y X with parabolic_automorphism_and_mul_inv
  rw [h_loc_3384] at xA shifted_entries_eq_blocks mM
  have nu : isi_100 u ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at n746359; linarith only [n746359.2, eventually_eq_chart_transition, h_loc_18083, h_le_4970])
  have integral_field_realization_norm_of_coords : isi_100 v ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at power_bounds_of_rank_le; linarith only [power_bounds_of_rank_le.2, chart_repr_eventually_eq_comp, h_loc_18083, h_le_4970])
  have nz : isi_100 z ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at valuation_prime_pow_mul_le; linarith only [valuation_prime_pow_mul_le.2, polynomial_size_bound_5, h_loc_18083, h_le_4970])
  have mem_succ_of_bounded_iteration : isi_100 x ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at xA; linarith only [xA.2, eventually_eq_chart_transition, h_le_4970])
  have ny : isi_100 y ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at shifted_entries_eq_blocks; linarith only [shifted_entries_eq_blocks.2, chart_repr_eventually_eq_comp, h_le_4970])
  have nm : isi_100 com_124 ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [abs_le] at mM; linarith only [mM.2, polynomial_size_bound_5, h_le_4970])
  have h_loc_20774 : isi_100 F ≤ 2 * S := hsq _ (matrix_norm_nonneg _) (by rw [hH]; linarith only [h_le_3249])
  have hSt : t ^ 4 ≤ S * t ^ 4 := le_mul_of_one_le_left (by positivity) hS1
  have differential_height_data_of_coordinates_2 : ∀ j c : w.A.M.F, bou_100 X c → dist (j ⊞₂ F) (c ⊞₂ F) ≤ 1 / sc.T → isi_100 j ≤ 2 * S →
      isi_100 c ≤ 2 * S → |isi_100 j ^ 2 - isi_100 c ^ 2| ≤ 2 * t ^ 4 → |matrix_family_bilinear_form j F| ≤ 5 * S * t ^ 4 := by
    intro j c trace_mul_nilpotent_eq_zero d1 hj hc hq
    rw [h_loc_3384] at d1
    have h := integral_square_difference_bound j c F (h_loc_14619 c trace_mul_nilpotent_eq_zero)
    have s1 : isi_100 (j ⊞₂ F) + isi_100 (c ⊞₂ F) ≤ 8 * S := by
      have := local_size_add_le j F; have := local_size_add_le c F; linarith
    have p1 : dist (j ⊞₂ F) (c ⊞₂ F) * (isi_100 (j ⊞₂ F) + isi_100 (c ⊞₂ F)) ≤ t ^ 4 * (8 * S) :=
      mul_le_mul d1 s1 (add_nonneg (matrix_norm_nonneg _) (matrix_norm_nonneg _)) (by positivity)
    calc |matrix_family_bilinear_form j F| ≤ _ := h
      _ ≤ (t ^ 4 * (8 * S) + 2 * t ^ 4) / 2 := by gcongr
      _ ≤ 5 * S * t ^ 4 := by linarith only [hSt]
  have hα := differential_height_data_of_coordinates_2 u x fx isa_101 nu mem_succ_of_bounded_iteration (by
    rw [abs_le] at n746359 xA ⊢; constructor <;> linarith only [n746359.1, n746359.2, xA.1, xA.2, h_loc_18083])
  have hβ := differential_height_data_of_coordinates_2 v y exists_map_of_commuting_action coordinate_transform integral_field_realization_norm_of_coords ny (by
    rw [abs_le] at power_bounds_of_rank_le shifted_entries_eq_blocks ⊢; constructor <;> linarith only [power_bounds_of_rank_le.1, power_bounds_of_rank_le.2, shifted_entries_eq_blocks.1, shifted_entries_eq_blocks.2, h_loc_18083])
  have hμ := differential_height_data_of_coordinates_2 z com_124 exists_valuation_comparison_family scaled_observable_family nz nm (by
    rw [abs_le] at valuation_prime_pow_mul_le mM ⊢; constructor <;> linarith only [valuation_prime_pow_mul_le.1, valuation_prime_pow_mul_le.2, mM.1, mM.2, h_loc_18083])
  have hmid : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ 1600 * (sc.e * sc.T) := by
    have e1 : isi_100 ((2 : ℝ≥0) • z) ^ 2 = 4 * isi_100 z ^ 2 := by rw [gauss_valuation_smul]; push_cast; ring
    have e2 : matrix_family_bilinear_form (u ⊞₂ v) ((2 : ℝ≥0) • z) = 2 * matrix_family_bilinear_form z (u ⊞₂ v) := by
      rw [matrix_family_bilinear_form_smul_right, matrix_family_pairing_comm (u ⊞₂ v) z]; push_cast; ring
    have ib := pairing_box_add_of_opposite z u v
    have c1 := matrix_family_pairing_comm z u
    have c2 := matrix_family_pairing_comm z v
    have n1 := norm_add_sq_1 u v
    rw [dist_sq_eq_symm_integral, e1, e2, n1]
    rw [abs_le] at n746359 power_bounds_of_rank_le valuation_prime_pow_mul_le h_loc_19567 h_loc_1495 iBM
    linarith only [n746359.1, n746359.2, power_bounds_of_rank_le.1, power_bounds_of_rank_le.2, valuation_prime_pow_mul_le.1, valuation_prime_pow_mul_le.2, h_loc_19567.1, h_loc_19567.2, h_loc_1495.1, h_loc_1495.2, iBM.1, iBM.2, ib, c1, c2,
      h_loc_23318, h_loc_13447, h_loc_3443, h_loc_6019, h_loc_16992, h_loc_23627]
  have h_loc_15713 : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ≤ sc.T⁻¹ := by
    have h : dist (u ⊞₂ v) ((2 : ℝ≥0) • z) ^ 2 ≤ sc.T⁻¹ ^ 2 := by rw [inv_pow]; linarith only [hmid, h_arg_3093]
    exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 h_loc_18580.le) two_ne_zero).1 h
  have hγ : |matrix_family_bilinear_form (u ⊞₂ v) F - 2 * matrix_family_bilinear_form z F| ≤ 2 * S * t ^ 4 := by
    have h := pairing_sub_profile_bound F (u ⊞₂ v) ((2 : ℝ≥0) • z)
    rw [matrix_family_pairing_comm F (u ⊞₂ v), matrix_family_pairing_comm F ((2 : ℝ≥0) • z), bilinear_form_smul_left] at h
    push_cast at h
    calc _ ≤ isi_100 F * dist (u ⊞₂ v) ((2 : ℝ≥0) • z) := h
      _ ≤ 2 * S * t ^ 4 := by rw [← analytic_estimate_of_local_bounds]; exact mul_le_mul h_loc_20774 h_loc_15713 dist_nonneg (by linarith)
  have prime_bound_le : matrix_family_bilinear_form (u ⊞₂ v) F - matrix_family_bilinear_form u F - matrix_family_bilinear_form v F ≤ 25 * S * t ^ 4 := by
    rw [abs_le] at hγ hα hβ hμ
    linarith only [hγ.1, hγ.2, hα.1, hβ.1, hμ.1, hμ.2]
  have h_le_6014 := bilinear_difference_bound u v F nu integral_field_realization_norm_of_coords h_loc_20774 prime_bound_le
  have h_le_1179 := bilinear_difference_bound x y F mem_succ_of_bounded_iteration ny h_loc_20774 (δ := 0) (by
    rw [h_loc_14619 x fx, h_loc_14619 y exists_map_of_commuting_action, h_loc_14619 (x ⊞₂ y) (ModularMeasures.exists_uniform_witt_bound_1 fx exists_map_of_commuting_action)]; norm_num)
  simp only [mul_zero, Real.sqrt_zero, add_zero] at h_le_1179
  have lift_radius : dist (y ⊞₂ F) (v ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_loc_3384]; exact coordinate_transform
  have dX : dist (x ⊞₂ F) (u ⊞₂ F) ≤ t ^ 4 := by rw [dist_comm, ← h_loc_3384]; exact isa_101
  have t1 := pairing_sub_profile_bound (x ⊞₂ F) (y ⊞₂ F) (v ⊞₂ F)
  have t2 := pairing_sub_profile_bound (v ⊞₂ F) (x ⊞₂ F) (u ⊞₂ F)
  have measure_element : isi_100 (x ⊞₂ F) ≤ 4 * S := by have := local_size_add_le x F; linarith
  have h_ne_212 : isi_100 (v ⊞₂ F) ≤ 4 * S := by have := local_size_add_le v F; linarith
  have p1 : isi_100 (x ⊞₂ F) * dist (y ⊞₂ F) (v ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul measure_element lift_radius dist_nonneg (by linarith)
  have p2 : isi_100 (v ⊞₂ F) * dist (x ⊞₂ F) (u ⊞₂ F) ≤ 4 * S * t ^ 4 :=
    mul_le_mul h_ne_212 dX dist_nonneg (by linarith)
  have c1 := matrix_family_pairing_comm (x ⊞₂ F) (v ⊞₂ F)
  have c2 := matrix_family_pairing_comm (v ⊞₂ F) (u ⊞₂ F)
  have r1 : √(2 * (25 * S * t ^ 4)) ≤ 8 * S * t ^ 2 := by
    rw [show 8 * S * t ^ 2 = √((8 * S * t ^ 2) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [mul_le_mul_of_nonneg_right h_le_6323 (by positivity : (0 : ℝ) ≤ t ^ 4), (by positivity : (0 : ℝ) ≤ S ^ 2 * t ^ 4)])
  have hA1 : S * t ^ 4 ≤ S ^ 2 * t ^ 2 := mul_le_mul h_le_6323 h_loc_16547 (by positivity) (by positivity)
  have hA2 : S ^ 2 * t ^ 2 ≤ S ^ 2 * t := mul_le_mul_of_nonneg_left height_pair_one (by positivity)
  have bracket_quadratic_form_le : 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 16 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 2 * S)]
  have r2 : 25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)) ≤ 41 * S ^ 2 * t ^ 2 := by linarith only [bracket_quadratic_form_le, hA1]
  have add_le_mul_add_div : √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 10 * S * t := by
    rw [show 10 * S * t = √((10 * S * t) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by linarith only [r2, sq_nonneg (S * t)])
  have definable_formula_exists_arrays : 3 * (2 * S) * √(2 * (25 * S * t ^ 4)) ≤ 48 * S ^ 2 * t ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left r1 (by positivity : (0 : ℝ) ≤ 6 * S)]
  have eva_104 : 4 * (2 * S) * √(2 * (25 * S * t ^ 4 + 2 * S * √(2 * (25 * S * t ^ 4)))) ≤ 80 * S ^ 2 * t := by
    linarith only [mul_le_mul_of_nonneg_left add_le_mul_add_div (by positivity : (0 : ℝ) ≤ 8 * S)]
  have fin : 25000 * (S ^ 2 * t) ≤ neg_mul_error_bound sc 2 ^ 2 := by
    have h_loc_20363 : S ^ 2 * t = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) := by
      rw [Real.rpow_add h_loc_18580, Real.rpow_mul h_loc_18580.le, Real.rpow_two, h_loc_17124, h_arg_10601]
    have odd_box_size_mul_square : neg_mul_error_bound sc 2 ^ 2 = sc.T ^ ((1 / 1000 : ℝ) * 2 + -(1 / 4)) * sc.T ^ (29 / 1125 : ℝ) := by
      unfold neg_mul_error_bound
      rw [← Real.rpow_add h_loc_18580, ← Real.rpow_two, ← Real.rpow_mul h_loc_18580.le]
      congr 1
      norm_num
    have h_loc_21370 : S ≤ sc.T ^ (29 / 1125 : ℝ) := by
      rw [h_loc_17124]; exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    rw [odd_box_size_mul_square, ← h_loc_20363]
    have h0 : 0 ≤ S ^ 2 * t := by positivity
    have h_loc_10886 : (25000 : ℝ) ≤ S := le_trans (by norm_num) polynomial_field_data
    linarith only [mul_le_mul_of_nonneg_left h_loc_21370 h0, mul_le_mul_of_nonneg_left h_loc_10886 h0]
  have hx0 := h_loc_14619 x fx
  have hy0 := h_loc_14619 y exists_map_of_commuting_action
  rw [abs_le] at h_le_6014 h_le_1179 h_loc_19567 hα hβ t1 t2 ⊢
  constructor <;> linarith only [h_le_6014.1, h_le_6014.2, h_le_1179.1, h_le_1179.2, h_loc_19567.1, h_loc_19567.2, hα.1, hα.2, hβ.1, hβ.2, t1.1, t1.2,
    t2.1, t2.2, c1, c2, p1, p2, hx0, hy0, h_loc_18083, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, hA1, hA2, hSt, fin]

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
