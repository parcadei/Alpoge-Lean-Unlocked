module
public import P.BilinearOperationBound_M26065
public import P.ResidueMeasureOfGalois_M86618
public import P.LocalExponentSumSubCorrection_M52190
public import P.ExistsResidueScaleConstants_M70088
public import P.SquareCornerBoundsTrans_M37519
public import P.BoundedParameterSetOfRelation_M90875
public import P.SiegelUniformizationFstOfProd_M67785
public import P.ExistsResidueCellWithMomentBounds_M18009
public import P.SumCharacterReindex_M17708
public import P.ScaleSqLeBeta_M40412
public import P.ModulusGrowthEstimate_M78314
public import P.NatCastLePowOfTwoLe_M11689
public import P.PrimeIdealInterpolationFormula_M41230

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates
open ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

theorem exists_residue_scale_threshold (hTS : SignedPairingIdentities.residue_class_measure_condition) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c₀ sc g →
    AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.InvariantPairApproximation sc q (ball_weight_sequence g f))
      (continuous_measure_condition_3 : ∀ α : Unit × Fin (m + 1),
        w.InvariantPairApproximation sc N₁ (SignedPairingIdentities.finite_ball_weight_3 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le combine_residue_families_1 (modular_invariant_family m k J q' ϖ R)
        (Inv_100.combine_siegel_families (Inv_100.wei_100 fun _ : Unit × Fin (m + 1) => Inv_100.differential_height_data_of_coordinates_2 ((5 * r - k : ℕ) : ℝ≥0))
          (Inv_100.smul (5 * m : ℝ≥0) (Inv_100.wei_100 fun α => (continuous_measure_condition_3 α).toEquivariantApproximation.toInv_100))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := SignedPairingIdentities.exists_residue_scale_constants hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, extend_local_section, block_matrix_complexity_bound, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + extend_local_section + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g h_loc_2635 h_loc_16275 h_mem_1191 h_loc_22471 h_le_4697 he Θ r m k hm h_arg_14437 hrn h_loc_3961 hΘ theta_pow_le_scale_1 h_loc_24771 h_mem_2083 hη ϖ i₀ hi₀ h_loc_8597 hϖ f pairing_neg_left hf
    q q' N₁ R _ _ _ hN₁ hq' hq h_loc_3603 h_le_1929 h_arg_2631 hR h_loc_22470 J continuous_measure_condition_3
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let scale_eq_1 : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + extend_local_section))
  let ρ : marked_geometric_fiber → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = marked_fiber_weight_1 k v := by
    intro v; cases v <;> simp [ρ, marked_fiber_weight_1]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let linear_approximation_filter : ℕ := ⌈Real.log 2 / g.η⌉₊
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_loc_22471.1
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos pol_110
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10 := by omega
  have h_subset_83 : 10 ^ 5 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h_loc_19875 : c = 10 ^ 5 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) ^ 2 := rfl
  have h_loc_12064 : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) → b ≤ A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10)) * (A + C₀ + C + extend_local_section + block_matrix_complexity_bound + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [h_loc_19875, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have h_le_7149 : (2 * C + 2 + extend_local_section) * block_matrix_complexity_bound ≤ c := h_loc_12064 _ _ (by omega) (by omega)
  have h_le_208 : (4 * C + 6) * extend_local_section + 2 * C + 2 * block_matrix_complexity_bound ≤ c := by
    have e1 : (4 * C + 6) * extend_local_section ≤ (6 * C + 2 * block_matrix_complexity_bound + 6) * extend_local_section := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * block_matrix_complexity_bound + 6) * (extend_local_section + 1) = (6 * C + 2 * block_matrix_complexity_bound + 6) * extend_local_section + (6 * C + 2 * block_matrix_complexity_bound + 6) := by ring
    have spe_100 := h_loc_12064 (6 * C + 2 * block_matrix_complexity_bound + 6) (extend_local_section + 1) (by omega) (by omega)
    omega
  have h_loc_9540 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have h_loc_3732 : 1000 * (2 * C + 2) ≤ c := by omega
  have h_le_5862 : block_matrix_complexity_bound ≤ c := by omega
  have h_le_294 : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_loc_18456 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_le_3767.le c) theta_pow_le_scale_1 (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast h_le_3767.le (by omega : c ≠ 0)] at h
  have h_loc_8249 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ h_le_3767.le h_loc_18456 a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul adj_101.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le pol_110 ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have h_le_419 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ h_le_5806 h
  have h_loc_18351 : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg h_le_3767.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos h_le_3767 _
  have congruent_one_pow : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ h_le_5806
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using h_le_419 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← h_loc_18351, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h_le_1469 : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have h_le_1871 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [h_loc_18351, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ h_le_5806
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have h_le_8410 : Θ ^ (2 * C + 2 + extend_local_section) ≤ scale_eq_1 := le_max_right _ _
  have h_loc_6891 : ∀ a : ℕ, a ≤ 2 * C + 2 + extend_local_section → Θ ^ a ≤ scale_eq_1 := fun a h => (h_le_419 a _ h).trans h_le_8410
  have h_le_6167 : Θ ≤ scale_eq_1 := by simpa using h_loc_6891 1 (by omega)
  have h_loc_16964 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have h_loc_16100 : (m : ℝ) ≤ scale_eq_1 := by linarith
  have h_loc_54 : (Fintype.card (SignedPairingIdentities.residue_family Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [SignedPairingIdentities.residue_family]
  have h_le_1129 : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have h_loc_14050 : (κ : ℝ) ≤ scale_eq_1 := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [h_loc_6891 (2 * C + 2) (by omega)]
  have h_loc_5719 : (Fintype.card (SignedPairingIdentities.residue_family Unit κ m) : ℝ) ≤ scale_eq_1 := by
    rw [h_loc_54]; linarith [h_loc_6891 (2 * C + 2) (by omega)]
  have h_le_1269 : ε⁻¹ ≤ scale_eq_1 := by rw [h_loc_18351]; exact h_loc_6891 C (by omega)
  have h_le_6239 : sc.n * Real.log sc.Y ≤ scale_eq_1 := by linarith
  have h_le_4409 : 100 ≤ scale_eq_1 := by linarith
  have h_loc_11999 : (extend_local_section : ℝ) ≤ scale_eq_1 := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) extend_local_section
    have h2 : (extend_local_section : ℝ) ≤ 1 + extend_local_section * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ extend_local_section := Nat.cast_nonneg _
      have h4 : (extend_local_section : ℝ) * 1 ≤ extend_local_section * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ extend_local_section = Θ ^ extend_local_section := by ring_nf
    linarith [h_loc_6891 extend_local_section (by omega)]
  have h_loc_20072 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [h_loc_18351, Real.log_pow]
  have h_loc_5913 : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using pol_110
  have h_loc_20094 : ∀ v, (ρ v : ℝ) ≤ scale_eq_1 := by
    intro v; cases v
    · show (k : ℝ) ≤ scale_eq_1
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ scale_eq_1
      simp; linarith
  have h_loc_10017 : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨h_loc_10235, hQ, exh_100, h_le_5590, h_arg_14070, h_loc_14182⟩ :=
    ExpLogBound.modulus_growth_estimate_1 h_loc_22471 h_le_294 h_le_5806 (show m ≤ r by omega) hq' hq h_loc_3603
  obtain ⟨h_arg_1583, h_arg_4439, h_arg_219⟩ := LogarithmicGrowth_1.admissible_scale_of_growth h_le_5862 h_loc_2635 h_loc_22471 h_loc_16275 h_mem_1191 h_le_4697
  obtain ⟨h_le_632, h_loc_12198⟩ := LogarithmicGrowth_1.ball_radius_scale_bound h_loc_2635 h_loc_22471 hϖ hR h_loc_22470
  have h_loc_17865 := LogarithmicGrowth_1.scale_le_exp_of_log_le h_loc_2635 h_loc_22471 h_mem_2083
  obtain ⟨h_arg_7484, h_arg_8423⟩ := LogExpComparison.power_scale_parameter_bound (κ := κ) h_le_208 hΘ rfl h_loc_10017 h_le_1871 h_loc_17865 hN₁ hq'
  have h_le_5474 : scale_eq_1 ^ block_matrix_complexity_bound ≤ sc.T := by
    simp only [scale_eq_1]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + extend_local_section)) with h | h <;> rw [h]
    · exact h_loc_14182 block_matrix_complexity_bound h_le_5862
    · rw [← pow_mul]; exact (h_le_419 _ c h_le_7149).trans theta_pow_le_scale_1
  have h_loc_8469 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast h_arg_14437
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ h_le_3767.le
      rw [sq]; linarith
    have h3 := h_loc_8249 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact h_le_1129.trans (h_loc_8249 _ h_loc_3732)
  have h_le_7460 : Real.log q ≤ scale_eq_1 := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, h_le_1469⟩)⟩
  have hcell : ∀ α : SignedPairingIdentities.residue_family Unit κ m, ∃ z : ResidueCellEstimate w sc N₁ (SignedPairingIdentities.finite_ball_weight_3 g i₀ kl linear_approximation_filter (α.1.2, α.2)),
      z.toInv_100 = (continuous_measure_condition_3 ((), α.2)).toEquivariantApproximation.toInv_100 ∧ prime_power_residue_family_condition.ResidueMomentBounds z := fun α =>
    prime_power_residue_family_condition.exists_residue_cell_with_moment_bounds h_loc_22471 h_le_5590 (continuous_measure_condition_3 ((), α.2))
  choose ζ hζ using hcell
  have exists_uniform_witt_lifts := Full_1.bounded_family_estimate (w := w) h_loc_22471 (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => ball_weight_sequence g f) (fun _ => J.concatenate_intervals) (fun _ => J.le_one) (fun _ => J) h_loc_8469 hnm hQ exh_100 h_le_1929 h_le_632 h_loc_12198
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : marked_geometric_fiber → Inv_100 w (SignedPairingIdentities.residue_family Unit κ m → ZMod q) := fun v =>
    complex_period_condition.invariant_family_of_approximations (Q := fun _ : SignedPairingIdentities.residue_family Unit κ m => q) (marked_fiber_weight_1 k v) fun _ => J
  have h_loc_1031 : ∀ i : Fin 3, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate (marked_fiber_triple i))
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : SignedPairingIdentities.residue_family Unit κ m => q') (marked_fiber_triple i) (ρ (marked_fiber_triple i) : ℝ≥0) (Y (marked_fiber_triple i))))
      ((κ * R : ℕ) / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro i
    rw [hρ]
    refine exists_uniform_witt_lifts.2 (marked_fiber_triple i) ?_
    intro u hu
    fin_cases i <;> simp [marked_fiber_triple] at hu <;> subst hu <;> norm_num
  have h_loc_14268 := hE w sc g h_loc_2635 h_arg_1583 h_arg_4439 h_arg_219 he h_loc_22471 ε scale_eq_1 m κ hε0 congruent_one_pow hη rfl hm hmn h_loc_16100 h_loc_14050 h_le_1269
    h_le_6239 h_le_4409 h_loc_11999 h_le_5474 ϖ i₀ kl linear_approximation_filter hi₀ h_loc_8597 hϖ rfl h_loc_20072 Unit q q' Y ρ h_loc_5913 h_loc_20094 h_loc_10235 h_le_7460 h_loc_5719
    (κ * R) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) h_loc_1031 N₁ h_arg_8423 h_arg_7484 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + SignedPairingIdentities.sum_eq_zero_of_moments_eq_zero (marked_fiber_weight_1 k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [SignedPairingIdentities.sum_eq_zero_of_moments_eq_zero, Fin.sum_univ_three, marked_fiber_triple, bounded_weighted_family_estimate, marked_fiber_weight_1]
  have hζ1 : ∀ α, (ζ α).toInv_100 = (continuous_measure_condition_3 ((), α.2)).toEquivariantApproximation.toInv_100 := fun α => (hζ α).1
  simp only [hρ, hζ1] at h_loc_14268
  have h1 := FiniteIndexData.action_bound_of_square_error h_loc_14268 exists_uniform_witt_lifts.1
  rw [hpc] at h1
  have h2 := ResidueLowerBounds.residue_combination_comparison (modular_invariant_family m k J q' ϖ R) (fun β => (continuous_measure_condition_3 β).toEquivariantApproximation.toInv_100) _ _ h1
  have h3 := Full_1.action_le_of_product_le combine_residue_families_1 _ _ h_le_1469 h2
  refine FiniteIndexData.family_le_mono h3 ?_
  exact FiniteRealBounds.prime_ideal_interpolation_formula (C := C) rfl h_loc_9540 hΘ theta_pow_le_scale_1 rfl h_loc_10017 h_le_1469

end ExtendedRiemannHypothesis_1.Full_1.PrimeGrowthEstimates

end
