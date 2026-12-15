module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.WeightedProductCoordinateBound_M31763
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.ScaleIndexLe_M03445


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeightDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical

private theorem witt_complexity_bound_mono_2 {w : FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' : Inv_100 w Γ} {R R' o o' e : ℝ}
    (h : wit_102 y R o) (hn : SquareCornerBounds y' y e) (he : e ≤ 0) (hR : R ≤ R') (ho : o ≤ o') : wit_102 y' R' o' := by
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hu
    refine ⟨top_unique ?_, fun a ha => h2 a (lt_of_le_of_lt hR ha)⟩
    rw [← h1]
    exact u.anti (by linarith)
  · have h3 := hn X hX
    linarith [dist_triangle u (y.Y X) (y'.Y X), dist_comm (y.Y X) (y'.Y X)]

private theorem le_real_power_of_pow_le {y T : ℝ} {k : ℕ} (hk : k ≠ 0) (hy : 0 ≤ y) (hT : y ^ k ≤ T) :
    y ≤ T ^ ((1 : ℝ) / k) := by
  calc y = (y ^ k) ^ ((k : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hy hk).symm
    _ ≤ T ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg hy k) hT (by positivity)
    _ = T ^ ((1 : ℝ) / k) := by rw [one_div]

theorem signed_pairing_scale_estimate (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (admissible_parameter_pair : ℕ) (D R o ε U δ : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ admissible_parameter_pair →
    (admissible_parameter_pair : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ S : UniformModulusBoxApproximation w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.InvariantPairApproximation sc Q₁ ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : marked_geometric_fiber, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (replicate_siegel_family r (Inv_100.wei_100 fun a => (J a).toEquivariantApproximation.toInv_100))))
        (((Fintype.card σ₀ * R' : ℕ) : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ⟨0, fun C _ A => ⟨2000 + 243 * (⌈|A|⌉₊ + 2), fun c hc => ?_⟩⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ hs hst hr1 hrm hmn h_linIndep_45 hlt_103 h_le_3447 hlo_172 h_loc_3603 hq'
    h_le_5079 h_loc_10765 hε0 congruent_one_pow hD0 hD1 hR1 eva_108 h_le_1001 h_le_1058 hδ dedekind_valuation double_le_scaled_pow aev_102 S Q₀ Q₁ _ _ h_ne_zero_368 h_loc_3705 h_loc_19982 h_loc_3706 h_le_8668 exh_100 J R'
    h_le_2760 h_loc_1580 v wed_100
  haveI := eva_108
  have hc1 : 2000 ≤ c := le_trans (Nat.le_add_right 2000 _) hc
  have nor_101 : (⌈|A|⌉₊ + 2) * 243 ≤ c := by
    rw [mul_comm]
    exact le_trans (Nat.le_add_left _ _) hc
  have hc0 : c ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) hc1)
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_7234 : (100 : ℝ) ≤ Θ := hst.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_3568 : ∀ k : ℕ, k ≤ c → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_5806 hk).trans hst.pow_le
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Θ ^ 2) ^ 1000 ≤ sc.T := by
      rw [← pow_mul, show 2 * 1000 = 2000 by norm_num]
      exact h_loc_3568 2000 hc1
    have h2 := le_real_power_of_pow_le (k := 1000) (by norm_num) (pow_nonneg h_le_3767 2) h1
    rwa [show ((1000 : ℕ) : ℝ) = 1000 by norm_num] at h2
  have h_le_2888 : Θ + 4 ≤ Θ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767
    rw [sq]
    linarith
  have hσ1 : 1 ≤ Fintype.card σ₀ := Fintype.card_pos
  have hMr : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have h1 : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h2 : (0 : ℝ) ≤ (r : ℝ) + 1 := by positivity
    exact le_mul_of_one_le_left h2 h1
  have h_loc_20499 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := hst.names
  have hnm : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v <;> norm_num [bounded_weighted_family_estimate]
  have hρ : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) + r + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    push_cast
    linarith
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    rintro u rfl
    rcases wed_100 with h | h | h
    · cases h
      norm_num
    · cases h
      norm_num
    · cases h
  have hY : (1 : ℝ) ≤ sc.Y := by
    have := (com_125.GaloisFamily.ultrascale_lower_bounds sc).2
    linarith
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_le_3732 : (1 : ℝ) ≤ h := by
    have h1 : sc.T ^ c ≤ h := hs.scale_pow_le_2
    have h2 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ pol_110
    linarith
  have log_height_linear_family : (0 : ℝ) < h := by linarith
  have h_loc_16353 : h ≤ (h * sc.T) ^ c := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right log_height_linear_family.le pol_110
    have h2 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
    exact h1.trans (le_self_pow₀ h2 hc0)
  have h_loc_2149 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q₀ := by
    have hτ : sc.T * h⁻¹ ≤ sc.τ := hs.scale_mul_inv_le_tau
    have h_ne_zero_1243 : (10 : ℝ) ≤ sc.T ^ 10 := by
      have := le_self_pow₀ pol_110 (by norm_num : (10 : ℕ) ≠ 0)
      linarith
    have h_loc_13118 : sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := pow_le_pow_right₀ hY (Nat.le_mul_of_pos_left _ (by norm_num))
    have h_le_5584 : (0 : ℝ) ≤ sc.Y ^ (3 * sc.n) := pow_nonneg h_mem_1528 _
    have h_le_7510 : sc.Y ^ (3 * sc.n) * h ≤ q' := le_trans (mul_le_mul_of_nonneg_left h_loc_16353 h_le_5584) hq'
    have h_loc_6632 : sc.Y ^ (3 * sc.n) * h * sc.T ^ 10 ≤ Q₀ :=
      le_trans (mul_le_mul_of_nonneg_right h_le_7510 (pow_nonneg adj_101.le 10)) h_ne_zero_368
    have h1 : 10 * sc.Y ^ sc.n ≤ sc.T ^ 10 * sc.Y ^ (3 * sc.n) :=
      mul_le_mul h_ne_zero_1243 h_loc_13118 (pow_nonneg h_mem_1528 _) (pow_nonneg adj_101.le 10)
    have h_le_4907 : 0 ≤ sc.T * h⁻¹ := mul_nonneg adj_101.le (inv_nonneg.mpr log_height_linear_family.le)
    calc 10 * sc.Y ^ sc.n * sc.T ≤ (sc.T ^ 10 * sc.Y ^ (3 * sc.n)) * sc.T := mul_le_mul_of_nonneg_right h1 adj_101.le
      _ = sc.T * (sc.Y ^ (3 * sc.n) * sc.T ^ 10) := by ring
      _ = (sc.T * h⁻¹) * (sc.Y ^ (3 * sc.n) * h * sc.T ^ 10) := by
        field_simp
      _ ≤ sc.τ * Q₀ := mul_le_mul hτ h_loc_6632 (by positivity) (by linarith [sc.tau_pos])
  have hE := complex_period_condition.invariant_pair_estimate (Q := fun _ : σ₀ × Fin (r + 1) => Q₁)
    (Q' := fun _ : σ₀ × Fin (r + 1) => Q₀) aev_102 v hv' 0 (bounded_weighted_family_estimate v) hρ (fun α => J α.1) (fun _ => h_loc_2149)
    (fun _ => exh_100) hnm
  have hN := (complex_period_condition.square_corner_comparison (q' := fun _ : σ₀ × Fin (r + 1) => Q₀) v 0
    (ResidueWeights_1.weighted_product_coordinate_bound w r J)).smul (bounded_weighted_family_estimate v)
  refine witt_complexity_bound_mono_2 hE hN (by simp) ?_ ?_
  ·
    have h_lt_1220 : 0 < 2 / 5 * h := by linarith
    rw [Real.coe_toNNReal _ h_lt_1220.le, le_div_iff₀ h_lt_1220]
    push_cast
    have hσ : (1 : ℝ) ≤ Fintype.card σ₀ := by exact_mod_cast hσ1
    have h_ne_zero_650 : (0 : ℝ) ≤ R' := Nat.cast_nonneg _
    have h1 := le_mul_of_one_le_left h_ne_zero_650 hσ
    have h2 : sc.G ^ 2 * (2 / 5 * h) = 2 / 5 * h * sc.G ^ 2 := mul_comm _ _
    linarith
  ·
    have h_le_2670 : (Θ ^ (⌈|A|⌉₊ + 2)) ^ 243 ≤ sc.T := by
      rw [← pow_mul]
      exact h_loc_3568 _ nor_101
    have h_le_999 := le_real_power_of_pow_le (k := 243) (by norm_num) (pow_nonneg h_le_3767 _) h_le_2670
    have hlo_101 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = (sc.T ^ ((1 : ℝ) / ((243 : ℕ) : ℝ)))⁻¹ := by
      unfold prime_power_residue_family_condition.neg_mul_error_bound
      rw [Real.rpow_neg adj_101.le]
      norm_num
    have h_le_4521 : 0 < Θ ^ A := Real.rpow_pos_of_pos (by linarith) A
    have hA : Θ ^ A * 200 ≤ Θ ^ (⌈|A|⌉₊ + 2) := by
      have h1 : Θ ^ A ≤ Θ ^ (⌈|A|⌉₊ : ℕ) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h_le_5806 ((le_abs_self A).trans (Nat.le_ceil _))
      have h2 : (200 : ℝ) ≤ Θ ^ 2 := by
        have h3 := mul_le_mul_of_nonneg_right h_loc_7234 h_le_3767
        rw [sq]
        linarith
      rw [pow_add]
      exact mul_le_mul h1 h2 (by norm_num) (pow_nonneg h_le_3767 _)
    have hM1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]
      exact Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    have matrix_comparison_of_local_data : 0 < Θ ^ (⌈|A|⌉₊ + 2) := pow_pos (by linarith) _
    rw [hlo_101, Real.rpow_neg h_le_3767]
    have hfin : (Θ ^ A * 200)⁻¹ ≤ (Θ ^ A)⁻¹ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200 := by
      rw [mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (inv_nonneg.mpr h_le_4521.le) hM1) (by norm_num)
    exact ((inv_anti₀ matrix_comparison_of_local_data h_le_999).trans (inv_anti₀ (mul_pos h_le_4521 (by norm_num)) hA)).trans hfin

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeightDistribution
