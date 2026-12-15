module
public import P.ExistsUniformBallExponent_M02168
public import P.ComparisonOfZeroCornerBounds_M72005
public import P.ScaleEstimateOfDimensionLe_M15333
public import P.WeightedScaleEstimate_M60145
public import P.TwistBijective_M01943
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

namespace ResidueClasses_1

theorem lex_product_decay_1 {T τ S : ℝ} (hT : 100 ≤ T) (h_le_4907 : 0 ≤ τ) (hτ : τ ≤ 2 / T) (hS : S ≤ T ^ (1 / 1000 : ℝ)) :
    int_to_lex_product τ S ≤ 2 * T ^ (-((1 / 3 : ℝ) ^ 7)) := by
  have adj_101 : 0 ≤ T := by linarith
  have h_loc_18580 : 0 < T := by linarith
  have pol_110 : 1 ≤ T := by linarith
  have hsq : √T * √T = T := Real.mul_self_sqrt adj_101
  have det_eq_weight_two_minor : 2 ≤ √T := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have h_lt_710 : 0 < √T := by linarith
  have h_loc_20011 : 2 / T ≤ T ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg adj_101, ← Real.sqrt_eq_rpow, div_le_iff₀ h_loc_18580]
    calc (2 : ℝ) ≤ √T := det_eq_weight_two_minor
      _ = (√T)⁻¹ * T := by rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h_lt_710.ne', hsq]
  have h_cont_91 : τ ≤ T ^ (-(1 / 2 : ℝ)) := hτ.trans h_loc_20011
  have hA : τ ^ ((3 : ℝ) / 4) ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ ^ ((3 : ℝ) / 4) ≤ (T ^ (-(1 / 2 : ℝ))) ^ ((3 : ℝ) / 4) :=
          Real.rpow_le_rpow h_le_4907 h_cont_91 (by norm_num)
      _ = T ^ (-(3 / 8 : ℝ)) := by rw [← Real.rpow_mul adj_101]; norm_num
  have hB : τ * S ≤ T ^ (-(3 / 8 : ℝ)) := by
    calc τ * S ≤ τ * T ^ (1 / 1000 : ℝ) := mul_le_mul_of_nonneg_left hS h_le_4907
      _ ≤ T ^ (-(1 / 2 : ℝ)) * T ^ (1 / 1000 : ℝ) :=
          mul_le_mul_of_nonneg_right h_cont_91 (Real.rpow_nonneg adj_101 _)
      _ = T ^ (-(1 / 2 : ℝ) + 1 / 1000) := (Real.rpow_add h_loc_18580 _ _).symm
      _ ≤ T ^ (-(3 / 8 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have ten_101 : (T ^ (-(3 / 16 : ℝ))) ^ 2 = T ^ (-(3 / 8 : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101]; norm_num
  have hk : int_to_lex_product τ S ≤ 2 * T ^ (-(3 / 16 : ℝ)) := by
    unfold int_to_lex_product
    calc √(3 * τ ^ ((3 : ℝ) / 4) + τ * S) ≤ √((2 * T ^ (-(3 / 16 : ℝ))) ^ 2) :=
          Real.sqrt_le_sqrt (by rw [mul_pow, ten_101]; linarith)
      _ = 2 * T ^ (-(3 / 16 : ℝ)) := Real.sqrt_sq (mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101 _))
  exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)) (by norm_num))

theorem residue_error_bound_1 (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) {ϖ : ℝ} (i₀ : ℕ) (hT : 2500 ≤ sc.T)
    (hϖ : ϖ = 2 / 5 * (g.β * Real.exp (i₀ * g.η))) (h_mem_1684 : g.β⁻¹ ≤ sc.τ) :
    0 < ϖ ∧ 1000 / ϖ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
  have adj_101 : 0 ≤ sc.T := by linarith
  have h_loc_18580 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hβ := g.beta_condition
  have hex : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) g.inv_sq_pos.le)
  have h_irred : 2 / 5 * g.β ≤ ϖ := by
    rw [hϖ]
    have := mul_le_mul_of_nonneg_left hex hβ.le
    linarith
  have h_lt_46 : 0 < ϖ := lt_of_lt_of_le (by positivity) h_irred
  refine ⟨h_lt_46, ?_⟩
  have h1 : 1000 / ϖ ≤ 2500 * g.β⁻¹ := by
    calc 1000 / ϖ ≤ 1000 / (2 / 5 * g.β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) h_irred
      _ = 2500 * g.β⁻¹ := by field_simp; ring
  have h2 : sc.e / sc.T ≤ 1 / sc.T / sc.T := div_le_div_of_nonneg_right sc.linear_count_le_log_cube adj_101
  have h3 : (sc.e / sc.T) ^ 4 ≤ (1 / sc.T / sc.T) ^ 4 :=
    pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101) h2 4
  have h4 : 2500 * (1 / sc.T / sc.T) ^ 4 ≤ (sc.T ^ 7)⁻¹ := by
    have h7 : 0 < sc.T ^ 7 := pow_pos h_loc_18580 7
    rw [show (1 / sc.T / sc.T) ^ 4 = 1 / (sc.T * sc.T ^ 7) by field_simp]
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) h7]
    linarith [mul_le_mul_of_nonneg_right hT h7.le]
  have h5 : (sc.T ^ 7)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [show (sc.T ^ 7)⁻¹ = sc.T ^ (-(7 : ℝ)) by
      rw [Real.rpow_neg adj_101, show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have abv_100 := sc.tau_eq_1
  linarith

theorem pow_le_rpow_of_mul_le {Θ T : ℝ} {C j : ℕ} (hΘ : 1 ≤ Θ) (theta_pow_le_scale_1 : Θ ^ (1000 * C) ≤ T) (hj : j ≤ C) :
    Θ ^ j ≤ T ^ (1 / 1000 : ℝ) := by
  have h0 : 0 ≤ Θ ^ j := by positivity
  have h1 : (Θ ^ j) ^ 1000 ≤ T := by
    rw [← pow_mul]; exact (pow_le_pow_right₀ hΘ (by omega)).trans theta_pow_le_scale_1
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((1000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast h0 (by norm_num)] at h2
  convert h2 using 2
  norm_num

end ResidueClasses_1

open ResidueClasses_1 in
theorem finite_measure_scale_estimate_2 : ∃ C₁ c₁ : ℕ, ∀ C c : ℕ, C₁ ≤ C → c₁ ≤ c →
    ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {ε Θ : ℝ} {κ m N q' : ℕ} [NeZero N] [NeZero q']
      {𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ)} {ϖ : ℝ≥0} {R i₀ kl linear_approximation_filter : ℕ},
    FiniteMeasureScaleBounds c sc g → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → 0 < ε → κ = ⌈ε⁻¹ ^ 2⌉₊ → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ → 100 ≤ Θ →
    (C : ℝ) ≤ Θ → Θ ^ c ≤ sc.T → (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) → (ϖ : ℝ) * Θ ^ C ≤ R →
    (R : ℝ) ≤ ϖ * sc.T → Function.Injective (domain_weight_vector 𝓔 N) →
    (∀ x α, |(domain_weight_vector 𝓔 N x α : ℝ)| ≤ N * (C : ℝ) ^ m * ((κ : ℝ) * m) ^ C) → Real.log N ≤ Θ → sc.T ^ c ≤ N →
    Θ ^ (1000 * C) ≤ sc.T → 1 ≤ m → (q' : ℝ) * sc.T ^ c ≤ N →
    FiniteIndexData.dist_le_of_observable_family_close (lattice_span_locus_mono (w := w) 𝓔 N ϖ R) (Θ ^ C) (100 * m) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) →
    ∀ ζ : ∀ β : NormalizedWeightCoordinates κ 0, ResidueCellEstimate w sc q' (normalized_ball_weight g i₀ kl linear_approximation_filter β), (∀ β, prime_power_residue_family_condition.ResidueMomentBounds (ζ β)) →
    Le (marked_fiber_weight (k := 0) 𝓔 N (N₁ := q')) (lattice_span_locus_mono (w := w) 𝓔 N ϖ R)
      (FiniteIndexData.add (Inv_100.differential_height_data_of_coordinates_2 ((m - 0 : ℕ) : ℝ≥0)) (Inv_100.smul ((4 * m + 0 : ℕ) : ℝ≥0) (Inv_100.wei_100 fun β => (ζ β).toInv_100)))
      (C₁ * ((m + 1) * prime_power_residue_family_condition.neg_mul_error_bound sc 7)) := by
  obtain ⟨ComputableRingEnumeration, h_arg_8774⟩ := exists_uniform_ball_exponent
  refine ⟨4 * ComputableRingEnumeration + 208, 12, ?_⟩
  intro C c hC hc w sc g ε Θ κ m N q' _ _ 𝓔 ϖ R i₀ kl linear_approximation_filter h_loc_2635 h_loc_22471 hε hκ h_loc_10017 h_loc_6687 hΘ h_loc_16224 theta_pow_le_scale_1 hϖ hR1 h_le_389
    hinj noe_100 h_le_5243 h_le_5949 h_le_5220 hm hq' orbit_height ζ hζ
  have h_loc_1703 : 8 ≤ C := by omega
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) ≤ sc.T := by linarith
  have h_loc_18580 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_loc_7693 : (2500 : ℝ) ≤ sc.T := le_trans ((by norm_num : (2500 : ℝ) ≤ 10 ^ 4).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num) : (10 : ℝ) ^ 4 ≤ 10 ^ 5000)) h_loc_22471.1
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_le_5161 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := Real.rpow_nonneg adj_101 _
  have hme_102 : sc.T ≤ sc.T ^ c := le_self_pow₀ pol_110 (by omega)
  have h_loc_3903 : Real.log sc.T ≤ Θ := (Real.log_le_log h_loc_18580 (hme_102.trans h_le_5949)).trans h_le_5243
  have hS : Θ ^ C ≤ sc.T ^ (1 / 1000 : ℝ) := ResidueClasses_1.pow_le_rpow_of_mul_le h_le_5806 h_le_5220 le_rfl
  have h_le_1600 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simpa using ResidueClasses_1.pow_le_rpow_of_mul_le (j := 1) h_le_5806 h_le_5220 (by omega)
  have h_loc_3391 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := ResidueClasses_1.pow_le_rpow_of_mul_le h_le_5806 h_le_5220 (by omega)
  have h_le_4833 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_loc_6687 (by linarith) (by positivity) (by linarith)
    have e2 : Θ * (Θ + 1) ≤ Θ ^ 3 := by
      have : Θ + 1 ≤ Θ * Θ := by nlinarith only [hΘ]
      calc Θ * (Θ + 1) ≤ Θ * (Θ * Θ) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Θ ^ 3 := by ring
    linarith
  have h_mem_2439 : Real.log N ≤ sc.T ^ (1 / 1000 : ℝ) := h_le_5243.trans h_le_1600
  have hF : 100 ≤ ⌊sc.T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have dimension_eq : (1 : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by exact_mod_cast (show 1 ≤ ⌊sc.T⌋₊ by omega)
  have h_le_5388 : (⌊sc.T⌋₊ : ℝ) ≤ sc.T := Nat.floor_le adj_101
  have h_mem_1883 : sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one sc.T
    linarith
  obtain ⟨MonotoneOrbitBounds, h_loc_15795⟩ : ∃ MonotoneOrbitBounds : ℕ, MonotoneOrbitBounds = q' * ⌊sc.T⌋₊ ^ 8 := ⟨_, rfl⟩
  have h_ne_zero_844 : MonotoneOrbitBounds ≠ 0 := by rw [h_loc_15795]; exact mul_ne_zero (NeZero.ne q') (pow_ne_zero _ (by omega))
  have : NeZero MonotoneOrbitBounds := ⟨h_ne_zero_844⟩
  have h_loc_18374 : (MonotoneOrbitBounds : ℝ) = q' * (⌊sc.T⌋₊ : ℝ) ^ 8 := by rw [h_loc_15795]; push_cast; ring
  have h_loc_25002 : (MonotoneOrbitBounds : ℝ) * sc.T ^ 4 ≤ N := by
    rw [h_loc_18374]
    have a1 : (⌊sc.T⌋₊ : ℝ) ^ 8 ≤ sc.T ^ 8 := pow_le_pow_left₀ (by positivity) h_le_5388 8
    have a2 : sc.T ^ 12 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 hc
    have tan_101 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    calc (q' : ℝ) * (⌊sc.T⌋₊ : ℝ) ^ 8 * sc.T ^ 4 ≤ q' * sc.T ^ 8 * sc.T ^ 4 := by gcongr
      _ = q' * sc.T ^ 12 := by ring
      _ ≤ q' * sc.T ^ c := mul_le_mul_of_nonneg_left a2 tan_101
      _ ≤ N := hq'
  have h_le_2890 : Real.log MonotoneOrbitBounds ≤ Θ := by
    have h_loc_16874 : (1 : ℝ) ≤ MonotoneOrbitBounds := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h_ne_zero_844
    have : (MonotoneOrbitBounds : ℝ) ≤ N := by
      have := mul_le_mul_of_nonneg_left (one_le_pow₀ pol_110 : (1 : ℝ) ≤ sc.T ^ 4) (by linarith : (0 : ℝ) ≤ MonotoneOrbitBounds)
      linarith
    exact (Real.log_le_log (by linarith) this).trans h_le_5243
  have h_inj_13 : Function.Injective (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) := by
    intro x y hxy
    have hx0 := Finset.mem_singleton.mp x.1.2
    have hy0 := Finset.mem_singleton.mp y.1.2
    refine Prod.ext (Subtype.ext (hx0.trans hy0.symm)) (funext fun α => ?_)
    have h := congrFun hxy α
    simp only [domain_weight_vector, hx0, hy0, Pi.zero_apply, mul_zero, zero_add, Nat.cast_inj] at h
    exact ZMod.val_injective _ h
  have hB0 : ∀ x α, |(domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds x α : ℝ)| ≤ MonotoneOrbitBounds := by
    intro x α
    have hx0 := Finset.mem_singleton.mp x.1.2
    simp only [domain_weight_vector, hx0, Pi.zero_apply, mul_zero, zero_add, Int.cast_natCast]
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (ZMod.val_lt _).le
  have h_loc_11946 : ∀ v, Le (transform_equivariant_map 𝓔 N ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))
      (FiniteIndexData.square_corner_bounds_map (marked_fiber_weight_2 m 0 v) id (invariant_family_of_fiber (w := w) 0 v (domain_weight_vector ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ)) MonotoneOrbitBounds))) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) :=
    fun v => modular_injection_bound h_loc_22471 (by omega) hinj h_inj_13 hB0 h_loc_25002 h_mem_2439 h_le_4833 v
  obtain ⟨h_lt_46, h_loc_21473⟩ := ResidueClasses_1.residue_error_bound_1 sc g i₀ h_loc_7693 hϖ h_loc_2635.1.2
  have h_irred : 0 < ϖ := by exact_mod_cast h_lt_46
  have ho : 100 / (ϖ : ℝ) ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 :=
    (div_le_div_of_nonneg_right (by norm_num) h_lt_46.le).trans h_loc_21473
  have h_loc_21124 : (sc.T)⁻¹ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have hmono : ∀ {Γ : Type} [Fintype Γ] {y : Inv_100 w Γ} {valuation_filtration_piece : ℝ},
      FiniteIndexData.wit_102 y valuation_filtration_piece (sc.T)⁻¹ → FiniteIndexData.wit_102 y valuation_filtration_piece (prime_power_residue_family_condition.neg_mul_error_bound sc 7) :=
    fun h X hX => (h X hX).imp fun _ hu => ⟨hu.1, hu.2.trans h_loc_21124⟩
  have h_loc_13890 : ∀ v, FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (invariant_family_of_fiber (w := w) m v (domain_weight_vector 𝓔 N))) ((R : ℝ) / ϖ) (prime_power_residue_family_condition.neg_mul_error_bound sc 7) :=
    fun v => hmono (ResidueClasses_1.scale_estimate_of_dimension_le hΘ h_loc_6687 h_loc_10017 hm h_loc_1703 h_loc_16224 h_lt_46 hR1 hinj noe_100 h_le_5243 h_loc_3903 v)
  obtain ⟨hei_109, h_loc_24493, R₀, h_loc_4946⟩ := ResidueClasses_1.weighted_scale_estimate (w := w) (sc := sc) (κ := κ) (m := m) (MonotoneOrbitBounds := MonotoneOrbitBounds)
    hΘ h_loc_6687 h_loc_10017 h_loc_1703 h_lt_46 hR1 h_le_2890 h_loc_3903
  obtain ⟨h_ne_42, h_le_5681⟩ := ResidueClasses_1.square_corner_parabolic_of_large_error (w := w) (sc := sc) (g := g) (κ := κ) (MonotoneOrbitBounds := MonotoneOrbitBounds) (N₁ := q')
    (R := R) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter) h_irred h_loc_21473
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = ((κ * (0 + 1) * q' : ℕ) : ℝ) / MonotoneOrbitBounds := ⟨_, rfl⟩
  have h_loc_1538 : (0 : ℝ) < MonotoneOrbitBounds := by exact_mod_cast Nat.pos_of_ne_zero h_ne_zero_844
  have h_le_4907 : 0 ≤ τ := by rw [hτ]; positivity
  have h_le_6668 : ((κ * (0 + 1) * q' : ℕ) : ℝ) ≤ τ * MonotoneOrbitBounds := by rw [hτ]; exact (div_mul_cancel₀ _ h_loc_1538.ne').ge
  have h_loc_7507 : (κ : ℝ) ≤ (⌊sc.T⌋₊ : ℝ) := by
    have h_loc_23135 : (κ : ℝ) ≤ sc.T := h_loc_6687.trans ((le_self_pow₀ h_le_5806 (by omega)).trans theta_pow_le_scale_1)
    exact_mod_cast Nat.le_floor h_loc_23135
  have h_loc_24018 : τ ≤ 2 / sc.T := by
    rw [hτ, div_le_div_iff₀ h_loc_1538 h_loc_18580, h_loc_18374]
    push_cast
    have tan_101 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
    have h_loc_669 : (⌊sc.T⌋₊ : ℝ) ^ 2 ≤ (⌊sc.T⌋₊ : ℝ) ^ 8 := pow_le_pow_right₀ dimension_eq (by norm_num)
    have e1 : (κ : ℝ) * sc.T ≤ (⌊sc.T⌋₊ : ℝ) * (2 * (⌊sc.T⌋₊ : ℝ)) :=
      mul_le_mul h_loc_7507 h_mem_1883 adj_101 (by positivity)
    have e2 : (κ : ℝ) * sc.T ≤ 2 * (⌊sc.T⌋₊ : ℝ) ^ 8 := by nlinarith only [e1, h_loc_669]
    have spe_100 := mul_le_mul_of_nonneg_left e2 tan_101
    linarith
  have hτ1 : τ ≤ 1 := h_loc_24018.trans (by rw [div_le_one h_loc_18580]; linarith)
  have hk := ResidueClasses_1.lex_product_decay_1 hT h_le_4907 h_loc_24018 hS
  have h := h_arg_8774 (w := w) (sc := sc) (g := g) (κ := κ) (m := m) (k := 0) (N := N) (MonotoneOrbitBounds := MonotoneOrbitBounds) (N₁ := q')
    (𝓔 := 𝓔) (h_arg_8394 := ({0} : Finset (NormalizedWeightCoordinates κ 0 → ℤ))) (ϖ := ϖ) (R := R) (R₀ := R₀) (i₀ := i₀) (kl := kl) (linear_approximation_filter := linear_approximation_filter)
    (δ := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (δ' := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (o := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (e := prime_power_residue_family_condition.neg_mul_error_bound sc 7) (S := Θ ^ C) (τ := τ)
    h_loc_22471 (by omega) h_irred ho hS hinj h_inj_13 (Finset.singleton_nonempty 0) h_loc_13890 (fun v => hmono (hei_109 v))
    (fun v => hmono (h_loc_24493 v)) h_le_5161 h_le_5161 h_le_5161 h_loc_11946 orbit_height h_le_4907 hτ1 h_le_6668 (hmono h_loc_4946) h_ne_42 ζ hζ (h_le_5681 ζ)
  refine FiniteIndexData.family_le_mono h ?_
  have shifted_commutator_sandwich_eq_zero : 100 * (m : ℝ) * int_to_lex_product τ (Θ ^ C) ≤ 100 * m * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 7) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  have g1 : 0 ≤ (m : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 7 := by positivity
  have g2 : 0 ≤ (ComputableRingEnumeration : ℝ) * ((m : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 7) := by positivity
  push_cast
  linarith only [shifted_commutator_sandwich_eq_zero, g1, g2, h_le_5161]

end ExtendedRiemannHypothesis_1.SignedPairingIdentities.ResidueMeasure_1
