module

public import P.NegMulErrorBound_M48366
public import P.SquareCornerBounds_M08298
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ProfileComparisonTransfer_M01917
public import P.ExistsUniformPairApproximationBound_M60352
public import P.EntropySqrtBound_M64358
public import P.InvariantPairApproximationEstimate_M26940
public import P.ExistsUniformWeightPowerBound_M38826
public import P.EventuallyNormSubFderivLeSecondVariabl_M94378

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.prime_power_residue_family_condition

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem comparison_congr_right {Γ Δ' : Type} [Fintype Γ] [Fintype Δ'] {act : Γ → Δ' → Γ} {ξ : Inv_100 w Γ} {y y' : Inv_100 w Δ'}
    {δ : ℝ} (h : Le act ξ y δ) (hy : ∀ V, y.Y V = y'.Y V) : Le act ξ y' δ :=
  ⟨h.1, fun A V h_loc_752 => by rw [← hy V]; exact h.2 A V h_loc_752⟩

theorem profile_comparison_self_le_3 {Q' : ℕ} [NeZero Q'] (J : w.InvariantPairApproximation sc Q' a) (hX : ∃ X : characteristic_locus → ZMod Q', siegel_uniformization_1 X) :
    profile_comparison sc.n a a ≤ sc.n * Real.log sc.Y := by
  obtain ⟨X, hX⟩ := hX
  obtain ⟨P, h_loc_14536, _⟩ := indexed_polynomial_family_parameter_condition.hol_101.exists sc.ω (J.names X hX) sc.ultrascale_error_lt_one
  have h7 := sc.ω.seven_le_mem P h_loc_14536
  have hlo : sc.lo ≤ (P : ℝ) := (sc.exists_computable_growth_exponent P h_loc_14536).1
  have h_loc_19448 : (P : ℝ) ≤ sc.Y := (sc.exists_computable_growth_exponent P h_loc_14536).2
  have h_le_6454 : 1 ≤ sc.Y := by
    have : (7 : ℝ) ≤ P := by exact_mod_cast h7
    linarith
  have hs : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h =>
    ⟨(J.supp m μ h).1, by linarith [(J.supp m μ h).2]⟩
  exact profile_comparison_self_le_log J.concatenate_intervals.1 J.le_one h_le_6454 hs

theorem residue_coefficient_translation {Δ : Type} [Fintype Δ] (κ : Δ → ℤ) :
    padic_coefficient_condition fun v : ZMod q × Δ => v.1 + ((κ v.2 : ℤ) : ZMod q) := by
  intro c
  have e : {v : ZMod q × Δ // v.1 + ((κ v.2 : ℤ) : ZMod q) = c} ≃ Δ :=
    { toFun := fun v => v.1.2
      invFun := fun d => ⟨(c - ((κ d : ℤ) : ZMod q), d), by simp⟩
      left_inv := fun v => by
        obtain ⟨⟨x, d⟩, wed_100⟩ := v
        ext <;> simp [← wed_100]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, mul_comm]

theorem sq_rpow_eq_rpow_two_mul {T : ℝ} (hT : 0 < T) (r : ℝ) : (T ^ r) ^ 2 = T ^ (2 * r) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hT.le]
  ring_nf

theorem metric_cone_scale_estimate {X' : Type*} [MetricSpace X'] [MetricCone X'] [Had_100 X'] {x F : X'} {θ : ℝ≥0}
    (h_le_5931 : θ ≤ 1) (hip : matrix_family_bilinear_form x F = 0) {N T : ℝ} (hT : 0 < T) (hx : isi_100 x ^ 2 ≤ N) (hF : isi_100 F ^ 2 ≤ N)
    (hN : 2 * N ≤ T) : isi_100 (x ⊞₂ θ • F) ≤ T ^ (1 / 2 : ℝ) := by
  have h_ne_zero_1249 : (0 : ℝ) ≤ θ := θ.2
  have h_lt_437 : (θ : ℝ) ≤ 1 := by exact_mod_cast h_le_5931
  have h_loc_6551 : (θ : ℝ) ^ 2 ≤ 1 := by nlinarith
  have h_loc_20848 := mul_le_mul h_loc_6551 hF (sq_nonneg _) zero_le_one
  have hs0 : 0 ≤ T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hT.le _
  have det_eq_weight_two_minor : (T ^ (1 / 2 : ℝ)) ^ 2 = T := by rw [sq_rpow_eq_rpow_two_mul hT]; norm_num
  have hsq : isi_100 (x ⊞₂ θ • F) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
    rw [det_eq_weight_two_minor, norm_add_sq_1, gauss_valuation_smul, matrix_family_bilinear_form_smul_right, hip, mul_zero, mul_zero, add_zero, mul_pow]
    nlinarith
  exact (pow_le_pow_iff_left₀ (matrix_norm_nonneg _) hs0 two_ne_zero).1 hsq

theorem recursive_degree_scale_estimate (hT : modular_divisibility_data_condition_1 sc) :
    2 / sc.T + 2 * neg_mul_error_bound sc 1 + 80 * (neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ)) ≤ neg_mul_error_bound sc 2 ^ 2 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  have he1 : neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3) : ℝ) := by simp only [neg_mul_error_bound]; norm_num
  have intertwine_transformed_operator : neg_mul_error_bound sc 2 = sc.T ^ (-(1 / 9) : ℝ) := by simp only [neg_mul_error_bound]; norm_num
  have hE : neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) = sc.T ^ (-(1 / 3) + 1 / 2000 : ℝ) := by
    rw [he1, ← Real.rpow_add h_loc_18580]
  have h_le_6909 : 1 ≤ sc.T ^ (1 / 2000 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_317 : 1 / sc.T ≤ neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) := by
    rw [hE, one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_le_3180 : neg_mul_error_bound sc 1 ≤ neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) :=
    le_mul_of_one_le_right (by rw [he1]; exact Real.rpow_nonneg h_loc_18580.le _) h_le_6909
  have h_mem_1597 : (84 : ℝ) ≤ sc.T ^ (1991 / 18000 : ℝ) := by
    have hb : (84 : ℝ) ^ 10 ≤ sc.T := by
      have h1 : (84 : ℝ) ^ 10 ≤ 10 ^ 20 := by norm_num
      have h2 : (10 : ℝ) ^ 20 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact h1.trans (h2.trans adj_101)
    have hr := Real.rpow_le_rpow (by positivity) hb (by norm_num : (0 : ℝ) ≤ 1 / 10)
    have h_loc_12096 : ((84 : ℝ) ^ 10) ^ ((1 : ℝ) / 10) = 84 := by
      rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)
    rw [h_loc_12096] at hr
    exact hr.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num))
  have hsplit : neg_mul_error_bound sc 2 ^ 2 = sc.T ^ (1991 / 18000 : ℝ) * (neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ)) := by
    rw [hE, ← Real.rpow_add h_loc_18580, intertwine_transformed_operator, sq_rpow_eq_rpow_two_mul h_loc_18580]; norm_num
  have hEpos : 0 ≤ neg_mul_error_bound sc 1 * sc.T ^ (1 / 2000 : ℝ) := by rw [hE]; exact Real.rpow_nonneg h_loc_18580.le _
  rw [hsplit]
  have h_loc_20011 : 2 / sc.T = 2 * (1 / sc.T) := by ring
  linarith only [h_loc_20011, h_le_317, h_le_3180, mul_le_mul_of_nonneg_right h_mem_1597 hEpos]

theorem invariant_pair_modulus_estimate {θ : ℝ≥0} (h_arg_4851 : ∀ m μ, a m μ ≤ θ) (h_le_5931 : θ ≤ 1) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : modular_divisibility_data_condition_1 sc) (_J : w.InvariantPairApproximation sc Q a)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_le_3885 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_arg_3066 : w.InvariantPairApproximation sc Q₂ a) {ζ : ResidueCellEstimate w sc q a} (hζ : ResidueMomentBounds ζ)
    {Δ : Type} [Fintype Δ] {β : characteristic_locus → Δ} (hβ : Loc β) (h_mem_1364 : siegel_uniformization_1 β) (hH : H β ≤ sc.T ^ (1 / 1000 : ℝ)) {X : characteristic_locus → ZMod q} (hX : siegel_uniformization_1 X)
    (h_arg_3956 : Indep X β) (κ : Δ → ℤ) (hκ : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ q) :
    dist (ζ.Y (valuation_of_directional_difference X (κ ∘ β)) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) (ζ.Y X ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction β) ≤
      neg_mul_error_bound sc 2 := by
  have adj_101 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have pol_110 : 1 ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) adj_101
  have h_loc_18580 : 0 < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_ne_zero_1243 : 1 ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have tan_101 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have h_loc_1783 : (q : ℝ) ≤ Q := le_trans (le_mul_of_one_le_right tan_101 h_ne_zero_1243) hQ
  have h_loc_21299 : ∀ d, |(κ d : ℝ)| * sc.T ^ 4 ≤ Q := fun d => (hκ d).trans h_loc_1783
  have h_exists_63 := Indep.finite_polynomial_system_estimate hX h_arg_3956 fun d => Equiv.addRight ((κ d : ℤ) : ZMod q)
  have h_loc_6201 : siegel_uniformization_1 (valuation_of_directional_difference X (κ ∘ β)) := h_exists_63.1
  have h_loc_21708 : Indep (valuation_of_directional_difference X (κ ∘ β)) β := h_exists_63.2
  set F := witt_lift_matrix_condition w.A.toNormalizedMeasureAction β with h_loc_13165
  set u := ζ.Y X with h_arg_9824
  set u' := ζ.Y (valuation_of_directional_difference X (κ ∘ β)) with h_arg_13884
  let y : Inv_100 w (ZMod q × Δ) :=
    add (exi_108 Prod.fst fst_satisfies_prime_condition ζ.toInv_100) (square_corner_bounds_map θ Prod.snd (exists_bounded_local_ideal_expansion : Inv_100 w (ZMod q × Δ)))
  have h_loc_7960 : ∀ V : characteristic_locus → ZMod q × Δ,
      y.Y V = ζ.Y (fun o => (V o).1) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2) := by
    intro V
    show ζ.Y (fun o => (V o).1) ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)) = _
    rw [binary_sum_comm (0 : w.A.M.F), box_zero_eq_top]
  have L1 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => residue_shift_2 Q q b v.1) _J.toEquivariantApproximation.toInv_100 y (neg_mul_error_bound sc 1) :=
    le_add_right_1 (action_le_reindex (invariant_pair_scale_comparison (fun m μ => le_refl (a m μ)) _J _J hQ₂ h_le_3885 h_arg_3066 hζ hQ h_loc_21966 hT)
      (fst_satisfies_prime_condition (Γ := ZMod q) (Φ := Δ))) _
  have h_loc_365 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toEquivariantApproximation.toInv_100
      (square_corner_bounds_map θ Prod.snd (exists_bounded_local_ideal_expansion : Inv_100 w (ZMod q × Δ))) (neg_mul_error_bound sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_loc_752 => ?_⟩
    obtain ⟨hA, hV, h_mem_830⟩ := (uniform_pair_iff (E := A) (E' := V)).1 h_loc_752
    obtain ⟨hV1, hV2, -⟩ := (uniform_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h_loc_6225 : Indep A (fun o => (V o).2) := h_mem_830.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
    have hle_122 : H (fun o => (V o).2) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [siegel_uniformization_1.H hV2]; rw [siegel_uniformization_1.H h_mem_1364] at hH; exact hH
    have h := AdelicIntegration_1.uniformization_of_modular_divisibility hT h_loc_21966 _J h_arg_4851 hA hV2.1 h_loc_6225 hle_122 κ h_loc_21299
    show dist (_J.Y A ⊞₂ ((0 : w.A.M.F) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2)))
      (_J.Y (fun o => A o + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂
        ((0 : w.A.M.F) ⊞₂ θ • witt_lift_matrix_condition w.A.toNormalizedMeasureAction (fun o => (V o).2))) ≤ neg_mul_error_bound sc 1
    rw [binary_sum_comm (0 : w.A.M.F), box_zero_eq_top, dist_comm]
    exact h
  have L2 : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + ((κ v.2 : ℤ) : ZMod Q)) _J.toEquivariantApproximation.toInv_100 y
      (neg_mul_error_bound sc 1) :=
    comparison_congr_right (le_add_right_1 h_loc_365 (exi_108 Prod.fst fst_satisfies_prime_condition ζ.toInv_100))
      (fun V => binary_sum_comm _ _)
  have CompatibleTorsionAction := le_comp_add L1 L2
  let χ : ZMod q × Δ → ZMod q := fun v => v.1 + ((κ v.2 : ℤ) : ZMod q)
  have L : Le (fun (b : ZMod Q) (v : ZMod q × Δ) => b + (((χ v).val : ℕ) : ZMod Q)) _J.toEquivariantApproximation.toInv_100 y
      (4 * neg_mul_error_bound sc 1) := by
    refine ⟨fun v => (Equiv.addRight _).bijective, fun A V h_loc_752 => ?_⟩
    obtain ⟨hA, hV, h_mem_830⟩ := (uniform_pair_iff (E := A) (E' := V)).1 h_loc_752
    obtain ⟨hV1, hV2, h_le_2144⟩ := (uniform_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    have h1 := CompatibleTorsionAction.2 A V h_loc_752
    have h2 := AdelicIntegration_1.invariant_pair_approximation_estimate_3 hT h_loc_21966 hQ _J hA hV1 hV2.1 h_mem_830 h_le_2144 κ hκ
    calc dist (_J.Y A ⊞₂ y.Y V) (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V)
        ≤ dist (_J.Y A ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V) +
          dist (_J.Y (fun o => A o + (((V o).1.val : ℕ) : ZMod Q) + ((κ (V o).2 : ℤ) : ZMod Q)) ⊞₂ y.Y V)
            (_J.Y (fun o => A o + (((χ (V o)).val : ℕ) : ZMod Q)) ⊞₂ y.Y V) := dist_triangle _ _ _
      _ ≤ (neg_mul_error_bound sc 1 + neg_mul_error_bound sc 1) + (2 * neg_mul_error_bound sc 1 + 0) := by
          refine add_le_add h1 (le_trans (dist_translate_scaled_sum _ _ _ _) ?_)
          rw [dist_self]
          exact add_le_add h2 le_rfl
      _ = 4 * neg_mul_error_bound sc 1 := by ring
  have hG : profile_comparison sc.n a a ≤ sc.T ^ (1 / 1000 : ℝ) :=
    (profile_comparison_self_le_3 _J ⟨_, (PrimeLocalAnalysis.exists_independent_subset_rank_bound (ZMod Q) hX.1).choose_spec.1⟩).trans hT.2.1
  set ScaleDominates : ℝ := sc.T ^ (1 / 2000 : ℝ) with h_arg_11782
  have h_le_6909 : 1 ≤ ScaleDominates := Real.one_le_rpow pol_110 (by norm_num)
  have h_le_6100 : ScaleDominates ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h_loc_5749 : ScaleDominates ^ 2 = sc.T ^ (1 / 1000 : ℝ) := by
    rw [h_arg_11782, ← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]; norm_num
  have hga : profile_comparison sc.n a a ≤ ScaleDominates ^ 2 := h_loc_5749 ▸ hG
  have h_loc_10340 : siegel_uniformization_1 (exi_114 X β) := uniform_pair_iff.2 ⟨hX, h_mem_1364, h_arg_3956⟩
  have h_loc_7254 : ∀ V : characteristic_locus → ZMod q × Δ, siegel_uniformization_1 V → isi_100 (y.Y V) ≤ sc.T ^ (1 / 2 : ℝ) := by
    intro V hV
    obtain ⟨hV1, hV2, h_le_2144⟩ := (uniform_pair_iff (E := fun o => (V o).1) (E' := fun o => (V o).2)).1 hV
    rw [h_loc_7960]
    have h_loc_19530 : matrix_family_bilinear_form (ζ.Y fun o => (V o).1) (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) = 0 :=
      (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_le_2144 (ζ.fix _ hV1)).2
    have h_loc_12245 : isi_100 (witt_lift_matrix_condition w.A.toNormalizedMeasureAction fun o => (V o).2) ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
      rw [local_value_sq_eq hV2.1, siegel_uniformization_1.H hV2]; rw [siegel_uniformization_1.H h_mem_1364] at hH; exact hH
    have hnx := abs_le.1 (hζ.norm_sq_eq_step_sum _ hV1)
    have h_le_8034 : 1 / sc.T ≤ 1 := by rw [div_le_one h_loc_18580]; exact pol_110
    have polynomial_criterion_of_level_bounds : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have det_eq_weight_two_minor : (sc.T ^ (1 / 2 : ℝ)) ^ 2 = sc.T := by rw [sq_rpow_eq_rpow_two_mul h_loc_18580]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg h_loc_18580.le _
    have h_le_889 : (9 : ℝ) ≤ sc.T :=
      le_trans (le_trans (by norm_num : (9 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) adj_101
    have h_le_7763 : 3 ≤ sc.T ^ (1 / 2 : ℝ) := by nlinarith only [det_eq_weight_two_minor, h_le_889, hs0]
    refine metric_cone_scale_estimate h_le_5931 h_loc_19530 h_loc_18580 (N := sc.T ^ (1 / 1000 : ℝ) + 1)
      (by linarith only [hnx.2, hG, h_le_8034]) (by linarith only [h_loc_12245]) ?_
    nlinarith only [polynomial_criterion_of_level_bounds, det_eq_weight_two_minor, h_le_7763, hs0]
  have hip := profile_comparison_transfer_1 hT h_le_6909 h_le_6100 hga hga χ (residue_coefficient_translation κ) _J y h_loc_7254 L hQ h_loc_21966 _J hζ h_loc_10340
  rw [h_loc_7960] at hip
  change profile_comparison sc.n a a - neg_mul_error_bound sc 1 - 10 * (4 * neg_mul_error_bound sc 1) * ScaleDominates ≤ matrix_family_bilinear_form (u ⊞₂ θ • F) u' at hip
  have h_loc_6260 := abs_le.1 (hζ.norm_sq_eq_step_sum X hX)
  have h_loc_12229 := abs_le.1 (hζ.norm_sq_eq_step_sum _ h_loc_6201)
  have h0 : matrix_family_bilinear_form u F = 0 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_arg_3956 (ζ.fix X hX)).2
  have h_loc_23187 : matrix_family_bilinear_form u' F = 0 := (bilinear_pair_of_indep (W := w.A.toNormalizedMeasureAction) h_loc_21708 (ζ.fix _ h_loc_6201)).2
  set f := θ • F with h_arg_5757
  have eq_zero_of_rat_mul_integral : matrix_family_bilinear_form u f = 0 := by rw [h_arg_5757, matrix_family_bilinear_form_smul_right, h0, mul_zero]
  have h_loc_6604 : matrix_family_bilinear_form u' f = 0 := by rw [h_arg_5757, matrix_family_bilinear_form_smul_right, h_loc_23187, mul_zero]
  have hn1 : isi_100 (u ⊞₂ f) ^ 2 = isi_100 u ^ 2 + isi_100 f ^ 2 := by rw [norm_add_sq_1, eq_zero_of_rat_mul_integral]; ring
  have hn2 : isi_100 (u' ⊞₂ f) ^ 2 = isi_100 u' ^ 2 + isi_100 f ^ 2 := by rw [norm_add_sq_1, h_loc_6604]; ring
  have hsup : matrix_family_bilinear_form (u ⊞₂ f) u' + matrix_family_bilinear_form (u ⊞₂ f) f ≤ matrix_family_bilinear_form (u ⊞₂ f) (u' ⊞₂ f) := pairing_box_add_of_opposite _ _ _
  have hff : isi_100 f ^ 2 ≤ matrix_family_bilinear_form (u ⊞₂ f) f := by
    have h := pairing_box_add_of_opposite f u f
    rw [matrix_family_pairing_comm f u, eq_zero_of_rat_mul_integral, pairing_self_eq_norm_sq, zero_add] at h
    rwa [matrix_family_pairing_comm]
  have has_deriv_at_linear_mul_difference : dist (u' ⊞₂ f) (u ⊞₂ f) ^ 2 ≤ 2 / sc.T + 2 * neg_mul_error_bound sc 1 + 80 * (neg_mul_error_bound sc 1 * ScaleDominates) := by
    rw [dist_sq_eq_symm_integral, hn1, hn2, matrix_family_pairing_comm (u' ⊞₂ f)]
    have h_loc_20011 : 2 / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith only [hsup, hff, hip, h_loc_6260.2, h_loc_12229.2, h_loc_20011]
  have h_le_5020 : 0 ≤ neg_mul_error_bound sc 2 := Real.rpow_nonneg h_loc_18580.le _
  exact (pow_le_pow_iff_left₀ dist_nonneg h_le_5020 two_ne_zero).1 (has_deriv_at_linear_mul_difference.trans (h_arg_11782 ▸ recursive_degree_scale_estimate hT))

end ExtendedRiemannHypothesis_1.prime_power_residue_family_condition
