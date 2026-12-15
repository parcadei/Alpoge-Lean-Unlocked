module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618
public import P.WeightedSumLeOfMargin_M06181


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeightDistribution

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.PrimeMeasureTheory

open Classical

theorem power_scale_error_estimate {C₀ A Θ t x o : ℝ} {r M c N : ℕ} (hC₀ : 1 ≤ C₀) (hΘ : 100 ≤ Θ) (h_loc_18456 : Θ ^ c ≤ t)
    (hxc : x ^ c ≤ t) (hr : (r : ℝ) ≤ x + 1) (h_le_1001 : 0 ≤ o) (ho : o ≤ t ^ (-(6 / 10 : ℝ)))
    (hM : 1 ≤ (M : ℝ)) (h_loc_4026 : 40 ≤ c) (h_loc_24499 : 20 * A ≤ c) (hN : 200 * (4 * C₀ + 1) ≤ N) (hle_103 : 40 * N ≤ c) :
    C₀ * r ^ 2 * o + t ^ (-(9 / 10 : ℝ)) ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
  have hc0 : 0 < c := by omega
  have h_le_5806 : 1 ≤ Θ := by linarith
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := le_trans (one_le_pow₀ h_le_5806) h_loc_18456
  have exc_101 : 0 ≤ t := by linarith
  set b : ℝ := t ^ ((1 : ℝ) / 40) with hb
  have polynomial_estimate_of_embedding_weights : ∀ k : ℕ, b ^ k = t ^ ((k : ℝ) / 40) := by
    intro k
    rw [hb, ← Real.rpow_natCast, ← Real.rpow_mul exc_101]
    congr 1
    ring
  have hb1 : 1 ≤ b := Real.one_le_rpow mem_base_of_mem_dvr_localizations (by norm_num)
  have analytic_polynomial_condition_of_special_linear : 0 < b := by linarith
  have denominator_mul_height_le_prod : t = b ^ 40 := by rw [polynomial_estimate_of_embedding_weights]; norm_num
  have h_le_3292 : 200 * (4 * C₀ + 1) ≤ b := by
    have h1 : ((100 : ℝ) ^ N) ^ 40 ≤ b ^ 40 := by
      rw [← denominator_mul_height_le_prod, ← pow_mul]
      calc (100 : ℝ) ^ (N * 40) ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hΘ c
        _ ≤ t := h_loc_18456
    have h2 : (100 : ℝ) ^ N ≤ b := le_of_pow_le_pow_left₀ (by norm_num) analytic_polynomial_condition_of_special_linear.le h1
    have h3 : (1 : ℝ) + N * 99 ≤ (1 + 99) ^ N := one_add_mul_le_pow (by norm_num) N
    norm_num at h3
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hxb : x ≤ b := by
    by_contra hlt
    push_neg at hlt
    have h1 : b ^ c < x ^ c := pow_lt_pow_left₀ hlt analytic_polynomial_condition_of_special_linear.le (by omega)
    have h2 : b ^ 40 ≤ b ^ c := pow_le_pow_right₀ hb1 h_loc_4026
    linarith
  have rea_104 : (r : ℝ) ^ 2 ≤ 4 * b ^ 2 := by
    have h1 : (r : ℝ) ≤ 2 * b := by linarith
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    nlinarith
  have ho' : o ≤ (b ^ 24)⁻¹ := by
    rw [polynomial_estimate_of_embedding_weights, ← Real.rpow_neg exc_101]
    convert ho using 2
    norm_num
  have h_loc_25196 : t ^ (-(9 / 10 : ℝ)) = (b ^ 36)⁻¹ := by
    rw [polynomial_estimate_of_embedding_weights, ← Real.rpow_neg exc_101]
    norm_num
  have h_le_4521 : (b ^ 2)⁻¹ ≤ Θ ^ (-A) := by
    rcases le_or_gt A 0 with hA | hA
    · have h1 : 1 ≤ Θ ^ (-A) := Real.one_le_rpow h_le_5806 (by linarith)
      have h2 : (b ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hb1)
      linarith
    · rw [Real.rpow_neg (by linarith)]
      apply inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
      have hcpos : (0 : ℝ) < c := by exact_mod_cast hc0
      calc Θ ^ A = (Θ ^ c) ^ (A / c) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            field_simp
        _ ≤ t ^ (A / c) := Real.rpow_le_rpow (by positivity) h_loc_18456 (by positivity)
        _ ≤ t ^ (((2 : ℕ) : ℝ) / 40) := by
            apply Real.rpow_le_rpow_of_exponent_le mem_base_of_mem_dvr_localizations
            rw [div_le_iff₀ hcpos]
            push_cast
            linarith
        _ = b ^ 2 := (polynomial_estimate_of_embedding_weights 2).symm
  have h_mem_1607 : 1 ≤ Real.sqrt M := by
    have h1 := Real.sqrt_le_sqrt hM
    rwa [Real.sqrt_one] at h1
  set u : ℝ := b⁻¹ with hu
  have hu0 : 0 < u := inv_pos.2 analytic_polynomial_condition_of_special_linear
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ hb1
  have hbu : b * u = 1 := mul_inv_cancel₀ analytic_polynomial_condition_of_special_linear.ne'
  have h_loc_12531 : (4 * C₀ + 1) * u ≤ 1 / 200 := by
    have h1 : 200 * (4 * C₀ + 1) * u ≤ b * u := mul_le_mul_of_nonneg_right h_le_3292 hu0.le
    rw [hbu] at h1
    linarith
  have h_le_4156 : (b ^ 24)⁻¹ = u ^ 24 := by rw [hu, inv_pow]
  have h_loc_6622 : (b ^ 36)⁻¹ = u ^ 36 := by rw [hu, inv_pow]
  have e2 : (b ^ 2)⁻¹ = u ^ 2 := by rw [hu, inv_pow]
  have h_loc_20452 : b ^ 2 * u ^ 24 = u ^ 22 := by
    have h1 : b ^ 2 * u ^ 24 = (b * u) ^ 2 * u ^ 22 := by ring
    rw [h1, hbu]
    ring
  have h_loc_5346 : u ^ 22 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_loc_21707 : u ^ 36 ≤ u ^ 3 := pow_le_pow_of_le_one hu0.le hu1 (by norm_num)
  have h_ne_zero_802 : 0 ≤ C₀ := by linarith
  have h_le_3038 : o ≤ u ^ 24 := h_le_4156 ▸ ho'
  have L1 : C₀ * r ^ 2 * o ≤ 4 * C₀ * u ^ 22 := by
    have h1 := mul_le_mul (mul_le_mul_of_nonneg_left rea_104 h_ne_zero_802) h_le_3038 h_le_1001 (by positivity)
    calc C₀ * r ^ 2 * o ≤ C₀ * (4 * b ^ 2) * u ^ 24 := h1
      _ = 4 * C₀ * (b ^ 2 * u ^ 24) := by ring
      _ = 4 * C₀ * u ^ 22 := by rw [h_loc_20452]
  have maximal_valuation_difference : u ^ 2 / 200 ≤ Θ ^ (-A) * Real.sqrt M / 200 := by
    have h_le_3767 : 0 ≤ Θ ^ (-A) := Real.rpow_nonneg (by linarith) _
    have h1 : u ^ 2 ≤ Θ ^ (-A) * Real.sqrt M := by
      rw [← e2]
      calc (b ^ 2)⁻¹ ≤ Θ ^ (-A) := h_le_4521
        _ = Θ ^ (-A) * 1 := (mul_one _).symm
        _ ≤ Θ ^ (-A) * Real.sqrt M := mul_le_mul_of_nonneg_left h_mem_1607 h_le_3767
    linarith
  rw [h_loc_25196, h_loc_6622]
  have h3 : 4 * C₀ * u ^ 22 ≤ 4 * C₀ * u ^ 3 := mul_le_mul_of_nonneg_left h_loc_5346 (by linarith)
  have h4 : (4 * C₀ + 1) * u ^ 3 = u ^ 2 * ((4 * C₀ + 1) * u) := by ring
  have h5 : u ^ 2 * ((4 * C₀ + 1) * u) ≤ u ^ 2 * (1 / 200) := mul_le_mul_of_nonneg_left h_loc_12531 (by positivity)
  nlinarith

theorem pairing_bound_of_residue_measure (hH : galois_field_measure_condition) (hT : ExtendedRiemannHypothesis_1.SignedPairingIdentities.residue_class_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ,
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
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : σ₀ × Fin (r + 1) => q') v 0 (replicate_siegel_family r S.st.y)))
        ((admissible_parameter_pair : ℝ) / ((Real.toNNReal (2 / 5 * h)) : ℝ)) (Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 200) := by
  refine ⟨0, fun ce _ => ?_⟩
  obtain ⟨C₀, h_le_6552, hC₀⟩ := ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1.finite_residue_family_estimate
  refine ⟨C₀, fun C hC A => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hC₀ C hC ce
  refine ⟨max (max c₁ 40) (max ⌈20 * A⌉₊ (40 * ⌈200 * (4 * C₀ + 1)⌉₊)), fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hD hlt_103 h_le_3447 hq' hlq hY h_le_7125 h_mem_1540
    hε0 congruent_one_pow hD0 h_loc_17854 hR1 eva_108 h_le_1001 ho hδ dedekind_valuation double_le_scaled_pow h_loc_22471 S Q₀ Q₁ _ _ h1 h2 h3 h4 h5 abv_100 J R' h_le_2760 h_loc_1580 v wed_100
  have adj_101 : 0 ≤ sc.T := le_trans (by positivity) h_loc_22471.1
  have hU : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h7 := Real.rpow_nonneg adj_101 (1 / 1000 : ℝ)
    linarith
  have combine_arithmetic_bounds := hc₁ c (by omega) Θ B x w sc h η m r σ₀ g q q' admissible_parameter_pair D R o ε U δ hS hSt hr1 hrm hmn hD hq' hlq h_le_7125 h_mem_1540
    hD0 h_loc_17854 hR1 eva_108 h_le_1001 ho hδ hU S v
  have hh : 0 ≤ 2 / 5 * h := by
    have h7 : 0 ≤ sc.T ^ c := by positivity
    have h_loc_9582 := hS.scale_pow_le_2
    linarith
  rw [Real.coe_toNNReal _ hh]
  have hx1 : 1 < ⌈x⌉₊ := by
    have h7 := hSt.measure_eq_of_bound
    have h_loc_9582 := hS.scale_error_le_fourth_pow
    omega
  have hx : (1 : ℝ) < x := by exact_mod_cast Nat.lt_ceil.1 hx1
  have hr : (r : ℝ) ≤ x + 1 := by
    have h7 : (r : ℝ) ≤ m := by exact_mod_cast hrm
    have h_loc_9582 : (sc.n : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast hS.scale_error_le_fourth_pow
    have h_loc_102 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    linarith
  have hM : 1 ≤ (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) := by
    haveI := eva_108
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (σ₀ × Fin (r + 1)))
  have h_loc_24499 : 20 * A ≤ c := by
    have h7 := Nat.le_ceil (20 * A)
    have h_loc_9582 : (⌈20 * A⌉₊ : ℝ) ≤ c := by exact_mod_cast (by omega : ⌈20 * A⌉₊ ≤ c)
    linarith
  have hlo_101 := power_scale_error_estimate (C₀ := C₀) (A := A) (N := ⌈200 * (4 * C₀ + 1)⌉₊) h_le_6552 hSt.ge hSt.pow_le hS.hundred_le_thirtieth_power hr
    h_le_1001 ho hM (by omega) h_loc_24499 (Nat.le_ceil _) (by omega)
  exact fun X hX => (combine_arithmetic_bounds X hX).imp fun _ hu => ⟨hu.1, hu.2.trans hlo_101⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeightDistribution
