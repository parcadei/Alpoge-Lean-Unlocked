module
public import P.ResidueMeasureOfGalois_M86618
public import P.ExistsChartForParameterFiber_M97304
public import P.TransformEqIffRestrictionEq_M82399
public import P.CardEquivariantDomainMapLe_M98020
public import P.UniformExponentialScaleBound_M99222
public import P.FiniteBallConditionOfLe_M17259
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem pow_le_rpow_of_mul_le_1 {Θ T : ℝ} (hΘ : 1 ≤ Θ) {c k n : ℕ} (hn : 0 < n) (hk : k * n ≤ c)
    (h : Θ ^ c ≤ T) : Θ ^ k ≤ T ^ (1 / (n : ℝ)) := by
  have h0 : (0 : ℝ) ≤ Θ ^ k := by positivity
  have h1 : Θ ^ k = ((Θ ^ k) ^ n) ^ (1 / (n : ℝ)) := by
    rw [← Real.rpow_natCast (Θ ^ k) n, ← Real.rpow_mul h0, mul_one_div_cancel (by exact_mod_cast hn.ne'), Real.rpow_one]
  rw [h1]
  refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hΘ hk).trans h

theorem quadratic_and_cubic_scale_bounds {Θ : ℝ} (h : 100 ≤ Θ) :
    2 * Θ ≤ Θ ^ 2 ∧ Θ * (2 * Θ) ≤ Θ ^ 3 ∧ 2 * (Θ + Θ) ≤ Θ ^ 2 ∧ Θ * Θ ≤ Θ ^ 3 := by
  have h1 := mul_nonneg (sq_nonneg Θ) (sub_nonneg.2 h)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg Θ], by nlinarith, by nlinarith [sq_nonneg Θ]⟩

theorem exists_residue_scale_constants (hTS : residue_class_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∃ C₀ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ (ε Θ : ℝ) (m κ : ℕ), 0 < ε → ε ≤ 1 / 10 → g.η ≤ 1 / 10 → κ = ⌈ε⁻¹ ^ 2⌉₊ → 1 ≤ m → m ≤ sc.n →
      (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → ε⁻¹ ≤ Θ → sc.n * Real.log sc.Y ≤ Θ → 100 ≤ Θ → (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ), kl ≤ i₀ → i₀ + linear_approximation_filter ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → linear_approximation_filter = ⌈Real.log 2 / g.η⌉₊ →
      kl = ⌈Real.log ε⁻¹ / g.η⌉₊ →
    ∀ (G : Type) [Fintype G] [DecidableEq G] [Nonempty G] (q q' : ℕ) [NeZero q] [NeZero q']
      (Y : marked_geometric_fiber → Inv_100 w (residue_family G κ m → ZMod q)) (ρ : marked_geometric_fiber → ℕ),
      (Fintype.card G : ℝ) ≤ sc.T → (∀ v, (ρ v : ℝ) ≤ Θ) → (q' : ℝ) ≤ q → Real.log q ≤ Θ →
      (Fintype.card (residue_family G κ m) : ℝ) ≤ Θ →
    ∀ (Rx : ℕ) (o : ℝ),
      (∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
        (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') (marked_fiber_triple i) (ρ (marked_fiber_triple i) : ℝ≥0) (Y (marked_fiber_triple i)))) (Rx / ϖ) o) →
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * (C : ℝ) ^ (2 * m) * ((κ : ℝ) * m) ^ (2 * C) * sc.T ^ (2 * c) ≤ q' →
      ((C : ℝ) / ε) ^ (2 * m) * sc.T ^ c ≤ N₁ →
    ∀ ζ : ∀ α : residue_family G κ m, ResidueCellEstimate w sc N₁ (finite_ball_weight_3 g i₀ kl linear_approximation_filter (α.1.2, α.2)), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) →
      Le (combine_residue_families_1 (q := fun _ => N₁)) (siegel_family_average ϖ Rx fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v))
        (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 (5 * m + sum_eq_zero_of_moments_eq_zero fun v => (ρ v : ℝ≥0)))
          (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (ζ α).toInv_100)))
        (C₀ * (C * m ^ 3 * √ε + prime_power_residue_family_condition.neg_mul_error_bound sc 5 + o + prime_power_residue_family_condition.neg_mul_error_bound sc 7) * √(Fintype.card (residue_family G κ m))) := by
  classical
  obtain ⟨c₀, h_arg_5202⟩ := hTS
  refine ⟨c₀, fun ce hce => ?_⟩
  obtain ⟨differentiability_condition_6, differential_continuity_condition_35, eq_zero_of_forall_lie_eq_zero, hT⟩ := h_arg_5202 ce hce
  obtain ⟨analytic_matrix_data, h_arg_6516, cN, hN⟩ := matrix_family_prime_weight_condition.NonnegativeLogBounds_1.uniform_exponential_scale_bound differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero
  refine ⟨differentiability_condition_6, max differential_continuity_condition_35 ⌈analytic_matrix_data⌉₊, eq_zero_of_forall_lie_eq_zero + cN + differential_continuity_condition_35 + 3000, ?_⟩
  intro w sc g h_loc_2635 h_loc_16275 h_mem_1191 h_le_4697 he h_loc_22471 ε Θ m κ hε0 congruent_one_pow hη hκ hm1 hmn h_loc_10017 h_loc_6687 h_le_7869 h_arg_9109 h_loc_7234 h_loc_16224 theta_pow_le_scale_1 ϖ i₀ kl linear_approximation_filter
    exists_compatible_local_transform hi₀ hϖ h_loc_10353 h_le_1483 G _ _ _ q q' _ _ Y ρ h_loc_5913 h_loc_341 h_loc_10235 h_loc_3603 h_loc_20499 Rx o h_loc_1031 N₁ _ h_arg_370 h_arg_1450 ζ hζ
  set C : ℕ := max differential_continuity_condition_35 ⌈analytic_matrix_data⌉₊ with h_loc_13171
  set c : ℕ := eq_zero_of_forall_lie_eq_zero + cN + differential_continuity_condition_35 + 3000 with h_arg_12545
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_loc_20804 : (differential_continuity_condition_35 : ℝ) ≤ C := by exact_mod_cast le_max_left _ _
  have h_le_2453 : analytic_matrix_data ≤ (C : ℝ) := (Nat.le_ceil analytic_matrix_data).trans (by exact_mod_cast le_max_right _ _)
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_16275.2.2.1
  have h_mem_2083 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have continuous_matrix_eq : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_2083).trans h_mem_1191
  have h_loc_16494 : AdmissibleScale eq_zero_of_forall_lie_eq_zero sc g sc.T := com_125.AdmissibleScale.finite_ball_condition_of_le h_loc_16275 pol_110 (by omega)
  have h_loc_5098 : (g.β * sc.T) ^ eq_zero_of_forall_lie_eq_zero ≤ sc.G := (pow_le_pow_right₀ h_mem_2083 (by omega)).trans h_mem_1191
  have h_le_242 : sc.G ^ eq_zero_of_forall_lie_eq_zero ≤ sc.ω.Λ := (pow_le_pow_right₀ continuous_matrix_eq (by omega)).trans h_le_4697
  have h_le_4596 : Θ ^ eq_zero_of_forall_lie_eq_zero ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
  have h_le_1469 : 1 ≤ κ := by
    rw [hκ]
    exact Nat.succ_le_of_lt (Nat.ceil_pos.2 (by positivity))
  have h_le_5962 : 1 ≤ N₁ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N₁)
  have hcast : ((κ * m : ℕ) : ℝ) ^ (2 * (C : ℝ)) = ((κ : ℝ) * m) ^ (2 * C) := by
    rw [show (2 * (C : ℝ)) = ((2 * C : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    push_cast
    ring
  obtain ⟨N, hN1, h_loc_10425, h_arg_7236, hNB, h_loc_11732, h_arg_2643⟩ := hN (C : ℝ) h_le_2453 c (by omega) sc.T ε κ m N₁ q' h_loc_22210 hε0 congruent_one_pow
    hm1 h_le_1469 h_le_5962 (by rw [hcast]; exact_mod_cast h_arg_370) (by exact_mod_cast h_arg_1450)
  haveI : NeZero N := ⟨by omega⟩
  have h_le_5243 : Real.log N ≤ Θ := by
    have lie_103 : (0 : ℝ) < N := by exact_mod_cast hN1
    exact (Real.log_le_log lie_103 (h_loc_10425.trans h_loc_10235)).trans h_loc_3603
  obtain ⟨𝓔, -, hinj, log_height_le_of_size_bound, szp_100⟩ := hT w sc g h_loc_2635 h_loc_16494 h_loc_5098 h_le_242 he h_loc_22471 ε Θ m κ hε0 congruent_one_pow hη hκ hm1 hmn h_loc_10017
    h_loc_6687 h_le_7869 h_arg_9109 h_loc_7234 (h_loc_20804.trans h_loc_16224) h_le_4596 ϖ i₀ kl linear_approximation_filter exists_compatible_local_transform hi₀ hϖ h_loc_10353 h_le_1483 N h_arg_7236 h_le_5243
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (1 : ℝ) ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.inv_sq_pos.le; positivity)
  have h_lt_115 : (2 / 5 : ℝ) ≤ ϖ := by
    have : (1 : ℝ) ≤ g.β * Real.exp (i₀ * g.η) := one_le_mul_of_one_le_of_one_le h_le_1699 parabolic_lie_automorphism_exp_of_nilpotent_ad
    rw [hϖ]
    linarith
  have h_le_3950 : Θ ^ differential_continuity_condition_35 * 100 ≤ sc.T := by
    have h1 : Θ ^ differential_continuity_condition_35 * Θ ≤ sc.T := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
    have h2 : (0 : ℝ) ≤ Θ ^ differential_continuity_condition_35 := by positivity
    exact (mul_le_mul_of_nonneg_left h_loc_7234 h2).trans h1
  have h_ne_zero_1094 : (0 : ℝ) ≤ ϖ := ϖ.2
  have h_le_632 : 40 ≤ (ϖ : ℝ) * sc.T := by linarith [mul_le_mul h_lt_115 h_loc_22210 (by norm_num) h_ne_zero_1094]
  have hR1 : (ϖ : ℝ) * Θ ^ differential_continuity_condition_35 ≤ (⌈(ϖ : ℝ) * Θ ^ differential_continuity_condition_35⌉₊ : ℕ) := Nat.le_ceil _
  have h_le_389 : ((⌈(ϖ : ℝ) * Θ ^ differential_continuity_condition_35⌉₊ : ℕ) : ℝ) ≤ ϖ * sc.T := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ϖ * Θ ^ differential_continuity_condition_35 by positivity)
    have h3 : (ϖ : ℝ) * (Θ ^ differential_continuity_condition_35 * 100) ≤ ϖ * sc.T := mul_le_mul_of_nonneg_left h_le_3950 h_ne_zero_1094
    linarith [h1, h3, h_le_632]
  obtain ⟨-, -, -, height_linear_forms_le⟩ := szp_100 _ hR1 h_le_389
  have hM1 : (1 : ℝ) ≤ √(Fintype.card (residue_family G κ m) : ℝ) := by
    haveI : Nonempty (Fin κ) := ⟨⟨0, by omega⟩⟩
    rw [Real.one_le_sqrt]
    exact_mod_cast Fintype.card_pos
  have h_loc_22949 : (0 : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have h_loc_3391 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := pow_le_rpow_of_mul_le_1 h_le_5806 (k := 3) (n := 1000) (by norm_num) (by omega) theta_pow_le_scale_1
    convert this using 2 <;> norm_num
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have := pow_le_rpow_of_mul_le_1 h_le_5806 (k := 2) (n := 100) (by norm_num) (by omega) theta_pow_le_scale_1
    convert this using 2 <;> norm_num
  have h_le_2888 : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1
  obtain ⟨h_le_1707, h_le_8154, h_arg_1118, h_loc_18456⟩ := quadratic_and_cubic_scale_bounds h_loc_7234
  have hM : (Fintype.card (residue_family G κ m) : ℝ) * (2 * Θ) ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ((mul_le_mul_of_nonneg_right h_loc_20499 (by linarith)).trans h_le_8154).trans h_loc_3391
  have hr : ∀ v, (m : ℝ) + (ρ v : ℝ) ≤ sc.T := fun v => by linarith [h_loc_341 v]
  have hS : Real.log (∏ _α : residue_family G κ m, (q : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Real.log_pow, Finset.card_univ]
    refine le_trans ?_ h_loc_3391
    have hlo_200 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have h1 : (Fintype.card (residue_family G κ m) : ℝ) * Real.log q ≤ Θ * Θ := mul_le_mul h_loc_20499 h_loc_3603 hlo_200 (by linarith)
    linarith
  have hΛ : 2 * (Θ + Θ) ≤ sc.T ^ (1 / 100 : ℝ) := by linarith
  have orbit_height : ∀ v, FiniteIndexData.dist_le_of_observable_family_close (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Real.log (∏ _α : residue_family G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    refine FiniteIndexData.analytic_matrix_bounds_mono (complex_period_condition.analytic_bounds_coordinate_factor (q' := fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v) le_rfl) ?_ le_rfl
    push_cast
    linarith [h_loc_341 v]
  have hle : ∀ v, Le (equivariant_residue_action 𝓔 N) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v))
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ v : ℝ≥0) id (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * √(Fintype.card (residue_family G κ m) : ℝ)) := fun v =>
    FiniteIndexData.family_le_mono (SignedPairingCounts.injective_weight_vector_bound h_loc_22471 v 𝓔 N _ Θ hinj log_height_le_of_size_bound hNB h_loc_10235 h_loc_3603 h_loc_7234 (ρ v)
      (h_loc_341 v) (hr v) hM (Y v)) (le_mul_of_one_le_right h_loc_22949 hM1)
  have h_le_3902 : (0 : ℝ) ≤ 2 * (Θ + Θ) := by linarith
  let h_loc_16220 : marked_geometric_fiber → Prop := fun v => ∃ i : Fin 3, marked_fiber_triple i = v
  let x : marked_geometric_fiber → Inv_100 w (∀ _ : residue_family G κ m, ZMod q') := fun v =>
    if h_loc_16220 v then complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v) else FiniteIndexData.exists_bounded_local_ideal_expansion
  have hxB : ∀ i : Fin 3, x (marked_fiber_triple i) =
      complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') (marked_fiber_triple i) (ρ (marked_fiber_triple i) : ℝ≥0) (Y (marked_fiber_triple i)) :=
    fun i => if_pos ⟨i, rfl⟩
  have h_loc_19431 : ∀ v, FiniteIndexData.dist_le_of_observable_family_close (x v) (Real.log (∏ _α : residue_family G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0 := by
    intro v
    by_cases wed_100 : h_loc_16220 v
    · have hxv : x v = complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos wed_100
      rw [hxv]
      exact orbit_height v
    · have hxv : x v = FiniteIndexData.exists_bounded_local_ideal_expansion := if_neg wed_100
      rw [hxv]
      intro X X' _ _ τ _ _ _
      simp only [FiniteIndexData.exists_bounded_local_ideal_expansion, dist_self, zero_add]
      exact mul_nonneg h_le_3902 (by unfold int_to_lex_product; positivity)
  have hle' : ∀ v, Le (equivariant_residue_action 𝓔 N) (x v)
      (Inv_100.wei_100 fun _ : G => FiniteIndexData.square_corner_bounds_map (ρ v : ℝ≥0) id (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N)))
      (prime_power_residue_family_condition.neg_mul_error_bound sc 5 * √(Fintype.card (residue_family G κ m) : ℝ)) := by
    intro v
    by_cases wed_100 : h_loc_16220 v
    · have hxv : x v = complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v) := if_pos wed_100
      rw [hxv]
      exact hle v
    · have hxv : x v = FiniteIndexData.exists_bounded_local_ideal_expansion := if_neg wed_100
      rw [hxv]
      refine ⟨(hle v).1, fun A X _ => ?_⟩
      simp only [FiniteIndexData.exists_bounded_local_ideal_expansion, dist_self]
      exact mul_nonneg h_loc_22949 (Real.sqrt_nonneg _)
  have h_loc_21254 : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (x v)) (Rx / ϖ) o := by
    intro v
    by_cases wed_100 : h_loc_16220 v
    · obtain ⟨i, rfl⟩ := wed_100
      rw [hxB i]
      exact h_loc_1031 i
    · have hxv : x v = FiniteIndexData.exists_bounded_local_ideal_expansion := if_neg wed_100
      rw [hxv]
      intro X hX
      obtain ⟨u, -, hu⟩ := h_loc_1031 0 X hX
      refine ⟨0, Ari_102.PrimeLocalAnalysis.AverageEstimates.zero_mem_filtration_zero (by positivity), ?_⟩
      have h0 : (Inv_100.smul (bounded_weighted_family_estimate v) (FiniteIndexData.exists_bounded_local_ideal_expansion : Inv_100 w (∀ _ : residue_family G κ m, ZMod q'))).Y X = 0 := by
        simp [Inv_100.smul, FiniteIndexData.exists_bounded_local_ideal_expansion]
      rw [h0, dist_self]
      exact dist_nonneg.trans hu
  have hx := height_linear_forms_le G (fun _ => q') x ρ (prime_power_residue_family_condition.neg_mul_error_bound sc 5) (Real.log (∏ _α : residue_family G κ m, (q : ℝ))) (2 * (Θ + Θ)) 0
    h_loc_5913 hS hΛ h_loc_341 (fun _ => hNB) h_loc_19431 Rx o h_loc_21254 hle' N₁ h_loc_11732 h_arg_2643 ζ hζ
  have hme_108 : siegel_family_average ϖ Rx x = siegel_family_average ϖ Rx fun v => complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : residue_family G κ m => q') v (ρ v : ℝ≥0) (Y v) := by
    unfold siegel_family_average
    simp only [hxB]
  rw [hme_108] at hx
  refine FiniteIndexData.family_le_mono hx ?_
  have h1 : (differential_continuity_condition_35 : ℝ) * m ^ 3 * √ε ≤ (C : ℝ) * m ^ 3 * √ε := by gcongr
  have first_period_eq : (0 : ℝ) ≤ √(Fintype.card (residue_family G κ m) : ℝ) := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) first_period_eq

end ExtendedRiemannHypothesis_1.SignedPairingIdentities
