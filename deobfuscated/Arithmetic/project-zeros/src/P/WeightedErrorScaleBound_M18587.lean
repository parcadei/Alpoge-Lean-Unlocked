module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.CubicSplittingHeightData_M83958
public import P.ConcatenateIntervalsSmul_M00426
public import P.RescaledIntervalsEqMin_M58647
public import P.UltrascaleSizeUpperBound_M17051
public import P.AffineRelationRootEnumeration_M84537
public import P.UniformWeightScaleEstimate_M27595
public import P.InvariantPairMidpointEstimate_M69813
public import P.ExistsBoundAfterMatrixMap_M59365

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

theorem affine_relation_rescale {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (hP : P.AffineRelationSystem m k₀ k₁) {c θ : ℝ≥0} (h_loc_17786 : c * θ ≤ 1) :
    (scale_root_enumeration_certificate c (rescale_root_certificate P θ)).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [scale_root_enumeration_certificate, rescale_root_certificate]
    exact mul_le_mul_of_nonneg_left (min_le_min (h1 k hjj') le_rfl) (by positivity)
  · simp only [scale_root_enumeration_certificate, rescale_root_certificate]
    exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans h_loc_17786
  · simp [scale_root_enumeration_certificate, rescale_root_certificate, h3 j k hj]
  · refine h4 j k fun h0 => eva_108 ?_
    simp [scale_root_enumeration_certificate, rescale_root_certificate, h0]

theorem weighted_product_coordinatewise_apply {w : FlatUltrafilterModel} {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    (c : ℝ≥0) (F : ∀ α, Inv_100 w (Γ α)) (X : characteristic_locus → ∀ α, Γ α) :
    (Inv_100.smul c (Inv_100.wei_100 F)).Y X = (Inv_100.wei_100 fun α => Inv_100.smul c (F α)).Y X := by
  show c • prime_power_fiber_scaling_finset_sum Finset.univ (fun α => (F α).Y fun o => X o α) =
    prime_power_fiber_scaling_finset_sum Finset.univ fun α => c • (F α).Y fun o => X o α
  exact com_125.smul_finset_sum_character _ _ _

theorem square_corner_bounds_trans {w : FlatUltrafilterModel} {Γ : Type} [Fintype Γ] {y y' y'' : Inv_100 w Γ} {e e' : ℝ} (h : SquareCornerBounds y y' e)
    (h' : SquareCornerBounds y' y'' e') : SquareCornerBounds y y'' (e + e') := fun X hX =>
  (dist_triangle _ _ _).trans (add_le_add (h X hX) (h' X hX))

theorem weighted_error_scale_bound {sc : RationalUltrascale} (hT : (10 : ℝ) ^ 5000 ≤ sc.T) :
    10 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 + 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT
  have h23 : prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  have h21 : (21 : ℝ) ≤ sc.T ^ (1 / 30 : ℝ) := by
    rw [show (1 / 30 : ℝ) = (30 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos (by norm_num) adj_101.le (by norm_num),
      show (30 : ℝ) = ((30 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact le_trans (le_trans (by norm_num : (21 : ℝ) ^ 30 ≤ 10 ^ 40) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hsplit : prime_power_residue_family_condition.neg_mul_error_bound sc 3 = sc.T ^ (-((1 / 3 : ℝ) ^ 9)) * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [← Real.rpow_add adj_101]
    congr 1
    ring
  have h_loc_18716 : sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ (21 : ℝ)⁻¹ := by
    rw [Real.rpow_neg adj_101.le]
    exact inv_anti₀ (by norm_num) (h21.trans (Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)))
  have hpos : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    positivity
  have h1 : 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 1 :=
    calc 21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)) ≤ 21 * (21 : ℝ)⁻¹ := by gcongr
      _ = 1 := by norm_num
  calc 10 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 + 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 ≤ 21 * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by linarith
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 9 * (21 * sc.T ^ (-((1 / 3 : ℝ) ^ 3 - (1 / 3) ^ 9)))                 := by
        rw [hsplit]
        unfold prime_power_residue_family_condition.neg_mul_error_bound
        ring
    _ ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 * 1 := mul_le_mul_of_nonneg_left h1 hpos
    _ = prime_power_residue_family_condition.neg_mul_error_bound sc 9 := mul_one _

theorem exists_ball_measure_threshold (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q₁ : ℕ) [NeZero q] [NeZero q₁] (k₀ : ℤ) (D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ),
    CubicSplittingHeightData ce c Θ B x sc h η β m r σ₀ g q q₁ k₀ D R o e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em →
    ∀ Y : RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) q q₁ (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2))
      (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em,
    ∃ ζ : ∀ α : σ₀ × Fin (r + 1), ResidueCellEstimate w sc q ((root_enumeration r (g α.1) α.2).concatenate_intervals h η),
      (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (ζ α)) ∧
        SquareCornerBounds (box_siegel_family q₁ Y.y) (Inv_100.wei_100 fun α => (ζ α).toInv_100)
          ((10 * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_arg_4160, hG⟩ := ResidueWeights_2.FiniteWeightSum.ultrascale_size_upper_bound hH
  refine ⟨max h_arg_4160 20, fun ce hce => ?_⟩
  obtain ⟨cG, combine_polynomial_atlases⟩ := hG ce (le_trans (le_max_left _ _) hce)
  refine ⟨max cG 3000, fun c hc => ?_⟩
  intro Θ B x w sc h η β m r σ₀ _ _ g q q₁ _ _ k₀ D R o ν e U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em H Y
  have h_le_1902 : 20 ≤ ce := le_trans (le_max_right _ _) hce
  have h_le_6064 : 3000 ≤ c := le_trans (le_max_right _ _) hc
  have hco_100 := combine_polynomial_atlases c (le_trans (le_max_left _ _) hc)
  have h_loc_7234 : (100 : ℝ) ≤ Θ := H.step.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_loc_7234
  have ten_101 : Θ ^ 3000 ≤ sc.T := le_trans (pow_le_pow_right₀ h_le_5806 h_le_6064) H.step.pow_le
  have adj_101 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
  have grading_compatibility_of_conjugation : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h0 : (0 : ℝ) ≤ Θ ^ 2 := by positivity
    rw [show (1 / 1000 : ℝ) = (1000 : ℝ)⁻¹ by norm_num, Real.le_rpow_inv_iff_of_pos h0 adj_101.le (by norm_num),
      show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact le_trans (pow_le_pow_right₀ h_le_5806 (by norm_num)) ten_101
  have h_le_2888 : 100 * Θ ≤ Θ ^ 2 := by nlinarith
  have key : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  have h_loc_434 : (10 : ℝ) ^ 5000 ≤ sc.T :=
    calc (10 : ℝ) ^ 5000 = ((10 : ℝ) ^ 2) ^ 2500 := by rw [← pow_mul]
      _ ≤ Θ ^ 2500 := pow_le_pow_left₀ (by norm_num) (by norm_num; linarith) 2500
      _ ≤ Θ ^ 3000 := pow_le_pow_right₀ h_le_5806 (by norm_num)
      _ ≤ sc.T := ten_101
  have h_loc_22471 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc := by
    unfold prime_power_residue_family_condition.modular_divisibility_data_condition_1
    refine ⟨h_loc_434, le_trans H.step.log_growth_bound_1 key, ?_⟩
    rw [H.exists_normal_closure_valuations.eval_fderiv_eq_sum, show (-20 : ℝ) = -((20 : ℕ) : ℝ) by norm_num, Real.rpow_neg adj_101.le, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_1902)
  have h_loc_23734 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := H.step.names.trans key
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have tan_101 : (0 : ℝ) < q := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have h_ne_zero_1000 : (0 : ℝ) < q₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q₁))
  have h_loc_4636 : (q₁ : ℝ) ≤ q := le_trans (le_mul_of_one_le_right h_ne_zero_1000.le h_ne_zero_1243) H.family_eq
  have h_loc_8500 : (q₁ : ℝ) * sc.T ^ 4 ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) h_ne_zero_1000.le) H.family_eq
  have hlq : Real.log q ≤ Θ := H.measure_eq_1
  have h_le_6038 : Real.log q₁ ≤ Θ := (Real.log_le_log h_ne_zero_1000 h_loc_4636).trans H.measure_eq_1
  have h_loc_3903 : Real.log sc.T ≤ Θ := by
    have h1 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ pol_110) H.exists_normal_closure_valuations.scale_pow_le_2
    calc Real.log sc.T ≤ Real.log (h * sc.T) := Real.log_le_log adj_101 (le_mul_of_one_le_left adj_101.le h1)
      _ ≤ Θ := H.step.hT
  have h_loc_5194 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  obtain ⟨N, hN1, h_le_1119, h_le_5243⟩ : ∃ N : ℕ, sc.T ≤ N ∧ (0 : ℝ) < N ∧ Real.log N ≤ 1 + Θ := by
    refine ⟨⌈sc.T⌉₊, Nat.le_ceil _, lt_of_lt_of_le adj_101 (Nat.le_ceil _), ?_⟩
    have hN2 : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := Nat.ceil_le_two_mul (le_trans (by norm_num) pol_110)
    calc Real.log ⌈sc.T⌉₊ ≤ Real.log (2 * sc.T) := Real.log_le_log (lt_of_lt_of_le adj_101 (Nat.le_ceil _)) hN2
      _ = Real.log 2 + Real.log sc.T := Real.log_mul (by norm_num) adj_101.ne'
      _ ≤ 1 + Θ := by linarith
  have h_le_7275 : 0 < N := Nat.cast_pos.mp h_le_1119
  obtain ⟨Q, h_ne_zero_368, hQ, h_arg_13764⟩ : ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ Real.log Q ≤ 11 * Θ + 10 := by
    refine ⟨q * N ^ 10, Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne q)) (pow_pos h_le_7275 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le hN1 10) tan_101.le
    · push_cast
      rw [Real.log_mul tan_101.ne' (pow_ne_zero _ h_le_1119.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  have h_lt_421 : (0 : ℝ) < Q := Nat.cast_pos.mpr h_ne_zero_368
  obtain ⟨Q₂, h_loc_5132, hQ₂, h_arg_8387⟩ : ∃ Q₂ : ℕ, 0 < Q₂ ∧ (Q : ℝ) * sc.T ^ 10 ≤ Q₂ ∧
      Real.log Q₂ ≤ 21 * Θ + 20 := by
    refine ⟨Q * N ^ 10, Nat.mul_pos h_ne_zero_368 (pow_pos h_le_7275 _), ?_, ?_⟩
    · push_cast
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ adj_101.le hN1 10) h_lt_421.le
    · push_cast
      rw [Real.log_mul h_lt_421.ne' (pow_ne_zero _ h_le_1119.ne'), Real.log_pow]
      push_cast
      linarith
  haveI : NeZero Q₂ := ⟨h_loc_5132.ne'⟩
  have h_le_4437 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_le_7035 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_17215 : (q₁ : ℝ) ≤ Q := h_loc_4636.trans (le_trans (le_mul_of_one_le_right tan_101.le h_ne_zero_1243) hQ)
  have h_loc_8661 : (q₁ : ℝ) ≤ Q₂ := h_loc_17215.trans (le_trans (le_mul_of_one_le_right h_lt_421.le h_ne_zero_1243) hQ₂)
  have selected_weight_index : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m 0 (integer_scale η) → ∀ f : ℕ → ℝ → ℝ≥0, P.concatenate_intervals h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ Θ → ∃ ζ : ResidueCellEstimate w sc Q' f, prime_power_residue_family_condition.ResidueMomentBounds ζ := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hco_100 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.exists_normal_closure_valuations H.step H.nat_abs_le_level_bound H.scale_product_le_first_modulus P hP).1
      Q' h1 h2
  have h_loc_6288 : ∀ P : RootEnumerationCertificate, P.AffineRelationSystem m 0 (integer_scale η) → ∀ f : ℕ → ℝ → ℝ≥0, P.concatenate_intervals h η = f →
      ∀ (Q' : ℕ) [NeZero Q'], (q₁ : ℝ) ≤ Q' → Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.InvariantPairApproximation sc Q' f) := by
    intro P hP f hf Q' _ h1 h2
    subst hf
    exact (hco_100 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q₁ H.exists_normal_closure_valuations H.step H.nat_abs_le_level_bound H.scale_product_le_first_modulus P hP).2
      Q' h1 (h2.trans h_loc_22993)
  have ha : ∀ α : σ₀ × Fin (r + 1), (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)).AffineRelationSystem m 0 (integer_scale η) := fun α =>
    ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (LogarithmicWeights.affine_relation_root_enumeration H.one_le_rank (fun k => H.depth.1 α.1 k)
      (fun k hk => LogarithmicWeights.residue_family_support_bounds H.inv_sq_pos H.depth α.1 k hk) α.2) (1 / 2)
  have h_loc_17786 : (10 : ℝ≥0) * (1 / 10) ≤ 1 := by norm_num
  obtain ⟨ζ, hζ, h_loc_19040⟩ := Y.mab_100
  suffices hlo_102 : ∀ ac : σ₀ × Fin (r + 1) → ℕ → ℝ → ℝ≥0,
      ac = (fun α => (10 : ℝ≥0) • fun j μ =>
        min ((root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)).concatenate_intervals h η j μ) (1 / 10)) →
      ∃ h_loc_17181 : ∀ α, ResidueCellEstimate w sc q (ac α), (∀ α, prime_power_residue_family_condition.ResidueMomentBounds (h_loc_17181 α)) ∧
        SquareCornerBounds (box_siegel_family q₁ Y.y) (Inv_100.wei_100 fun α => (h_loc_17181 α).toInv_100)
          ((10 * e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) by
    exact hlo_102 (fun α => (root_enumeration r (g α.1) α.2).concatenate_intervals h η) (funext fun α => by
      rw [root_certificate_estimate r H.one_le_rank (g α.1) α.2 (Nat.lt_succ_iff.mp α.2.isLt),
        ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_smul, ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min])
  intro ac hac
  subst hac
  choose h_arg_13010 h_loc_3135 using fun α => selected_weight_index _ (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10)) _
    (ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min _ (1 / 10) h η) q h_loc_4636 hlq
  choose h_arg_11793 h_loc_11328 using fun α => selected_weight_index _ (ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 10)) _
    (ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_scale _ (1 / 10) h η) q₁ le_rfl h_le_6038
  choose h_arg_8863 h_arg_10171 using fun α => selected_weight_index _ (ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 10)) _
    (ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_scale _ (1 / 10) h η) q h_loc_4636 hlq
  choose h_arg_10522 h_arg_5955 using fun α => selected_weight_index _
    (ResidueWeights_2.NonnegativeEstimates.affine_relations_scale_1 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
    (ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_smul (1 / 2) _ h η) q h_loc_4636 hlq
  choose h_arg_3883 h_arg_11413 using fun α => selected_weight_index _
    (ResidueWeights_2.NonnegativeEstimates.affine_relations_average (ha α) (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10))) _
    (ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_min _ (1 / 10) h η) q h_loc_4636 hlq
  choose h_arg_11529 h_arg_12076 using fun α => selected_weight_index _
    (ResidueWeights_2.NonnegativeEstimates.affine_relations_average (ha α) (ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 10))) _
    (ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_sub _ (1 / 10) h η) q h_loc_4636 hlq
  have h_le_2373 := fun α => And.intro (h_loc_6288 _ (ha α) _ rfl Q h_loc_17215 h_le_4437)
    (And.intro (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10)) _
        (ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min _ (1 / 10) h η) Q h_loc_17215 h_le_4437)
      (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 10)) _
        (ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_scale _ (1 / 10) h η) Q h_loc_17215 h_le_4437))
  have h_loc_5423 := fun α => And.intro
    (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.affine_relations_scale_1 (ha α) (show (1 / 2 : ℝ≥0) ≤ 1 by norm_num)) _
      (ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_smul (1 / 2) _ h η) Q h_loc_17215 h_le_4437)
    (And.intro (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.affine_relations_average (ha α) (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10))) _
        (ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_min _ (1 / 10) h η) Q h_loc_17215 h_le_4437)
      (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.affine_relations_average (ha α) (ResidueWeights_2.NonnegativeEstimates.affine_relation_system_scale (ha α) (1 / 10))) _
        (ResidueWeights_2.NonnegativeEstimates.concatenate_half_add_sub _ (1 / 10) h η) Q h_loc_17215 h_le_4437))
  have h_loc_10239 := fun α => h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10)) _
    (ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min _ (1 / 10) h η) Q₂ h_loc_8661 h_le_7035
  have h_le_4015 : (sc.T)⁻¹ ≤ ((1 / 10 : ℝ≥0) : ℝ) := by
    have h1 : (sc.T)⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) sc.hundred_le_thirtieth_power
    norm_num at h1 ⊢
    linarith
  have h_loc_14297 := prime_power_residue_family_condition.uniform_weight_scale_estimate (w := w) (sc := sc) (q := fun _ : σ₀ × Fin (r + 1) => q)
    (q' := fun _ : σ₀ × Fin (r + 1) => q₁) (Q := fun _ : σ₀ × Fin (r + 1) => Q)
    (a := fun α => (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)).concatenate_intervals h η) (θ := 1 / 10) h_le_4015 (by rw [← NNReal.coe_le_coe]; norm_num)
    h_loc_22471 h_loc_23734 ζ h_arg_13010 h_arg_11793 h_arg_8863 hζ h_loc_3135 h_loc_11328 h_arg_10171 h_arg_10522 h_arg_3883 h_arg_11529 h_arg_5955 h_arg_11413 h_arg_12076 (fun _ => h_loc_8500) (fun _ => hQ)
    (fun _ => h_le_4437) h_le_2373 h_loc_5423 (fun _ => Q₂) (fun _ => hQ₂) (fun _ => h_le_7035) h_loc_10239
  have h_loc_15793 := ExtendedRiemannHypothesis_1.FiniteIndexData.SquareCornerBounds.square_corner_bounds_lift (1 / 10) (fun _ : σ₀ × Fin (r + 1) => q₁) h_loc_19040
  have h_loc_12240 : ∀ P : RootEnumerationCertificate, (scale_root_enumeration_certificate 10 (rescale_root_certificate P (1 / 10))).concatenate_intervals h η =
      (10 : ℝ≥0) • fun j μ => min (P.concatenate_intervals h η j μ) (1 / 10) := fun P => by
    rw [ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_smul, ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min]
  have h_loc_5037 : ∀ P : RootEnumerationCertificate, (scale_root_enumeration_certificate (1 / 2) (rescale_root_certificate P (1 / 10) + scale_root_enumeration_certificate 10 (rescale_root_certificate P (1 / 10)))).concatenate_intervals h η =
      (1 / 2 : ℝ≥0) • ((fun j μ => min (P.concatenate_intervals h η j μ) (1 / 10)) +
        (10 : ℝ≥0) • fun j μ => min (P.concatenate_intervals h η j μ) (1 / 10)) := fun P => by
    rw [ResidueWeights_2.NonnegativeEstimates.concatenate_intervals_add_min, h_loc_12240, ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min]
  have affine_relation_system_of_lt_prime := fun α => affine_relation_rescale (ha α) h_loc_17786
  have h_loc_11859 := fun α => ResidueWeights_2.NonnegativeEstimates.affine_relations_average (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10)) (affine_relation_system_of_lt_prime α)
  choose h_loc_17181 h_loc_18873 using fun α => selected_weight_index _ (affine_relation_system_of_lt_prime α) _ (h_loc_12240 _) q h_loc_4636 hlq
  choose h_arg_39 h_diff_4 using fun α => selected_weight_index _ (h_loc_11859 α) _ (h_loc_5037 _) q h_loc_4636 hlq
  have eval2_smul_of_is_homogeneous := fun α => prime_power_residue_family_condition.invariant_pair_midpoint_estimate 10 hQ h_le_4437 h_loc_22471
    (h_loc_6288 _ (ResidueWeights_2.NonnegativeEstimates.rescale_affine_relations (ha α) (1 / 10)) _
      (ResidueWeights_2.NonnegativeEstimates.rescaled_intervals_eq_min _ (1 / 10) h η) Q h_loc_17215 h_le_4437).some
    (h_loc_6288 _ (affine_relation_system_of_lt_prime α) _ (h_loc_12240 _) Q h_loc_17215 h_le_4437).some (h_loc_6288 _ (h_loc_11859 α) _ (h_loc_5037 _) Q h_loc_17215 h_le_4437).some
    (h_diff_4 α) (h_loc_3135 α) (h_loc_18873 α)
  have h_loc_12147 : ∀ α, SquareCornerBounds (Inv_100.smul 10 (h_arg_13010 α).toInv_100) (h_loc_17181 α).toInv_100 (11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := fun α X hX =>
    ((eval2_smul_of_is_homogeneous α) X hX).trans (le_of_eq (by norm_num))
  have hpi := ExtendedRiemannHypothesis_1.FiniteIndexData.SquareCornerBounds.wei_100 h_loc_12147
  have intertwine_transformed_operator : 0 ≤ 11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  have hsum : Real.sqrt (∑ _α : σ₀ × Fin (r + 1), (11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) ^ 2) =
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq intertwine_transformed_operator]
  have hb := weighted_error_scale_bound h_loc_434
  have hs : 0 ≤ Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) := Real.sqrt_nonneg _
  refine ⟨h_loc_17181, h_loc_18873, fun X hX => ?_⟩
  have h1 := (ExtendedRiemannHypothesis_1.FiniteIndexData.SquareCornerBounds.smul 10 (square_corner_bounds_trans h_loc_15793 h_loc_14297)) X hX
  have h2 : dist ((Inv_100.smul 10 (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100)).Y X) ((Inv_100.wei_100 fun α => (h_loc_17181 α).toInv_100).Y X) ≤
      Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) * (11 * prime_power_residue_family_condition.neg_mul_error_bound sc 2) := by
    rw [weighted_product_coordinatewise_apply]
    exact (hpi X hX).trans (le_of_eq hsum)
  refine (dist_triangle _ ((Inv_100.smul 10 (Inv_100.wei_100 fun α => (h_arg_13010 α).toInv_100)).Y X) _).trans ?_
  refine (add_le_add h1 h2).trans ?_
  have hbs := mul_le_mul_of_nonneg_right hb hs
  have hlo_156 : ((10 : ℝ≥0) : ℝ) = 10 := by norm_num
  rw [hlo_156]
  nlinarith [hbs, hs]

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteLogSums_3
