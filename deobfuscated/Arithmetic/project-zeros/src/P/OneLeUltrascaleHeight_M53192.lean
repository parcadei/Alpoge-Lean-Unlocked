module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ExistsUniformScaleConstants_M87616
public import P.ExistsUniformWeightThreshold_M49591
public import P.AffineRelationRootEnumeration_M84537
public import P.WtNonneg_M99748
public import P.PrimeParameterGrowthBound_M36701
public import P.UltrascalePowerBoundsMono_M20950
public import P.ResidueConditionMono_M52460
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1

open Classical

namespace FiniteCardinality

theorem rational_box_error_estimate {w : FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q q₁ : ℕ} [NeZero q]
    [NeZero q₁] {a b : σ → RootEnumerationCertificate} {θ c : ℝ≥0} {D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em : ℝ}
    (S : RationalBoxApproximation_1 w sc h η σ q q₁ a b θ c D R o ν e lo U δ δ₁ WeightedIrreducibilityBounds h_arg_11968 em) {D' R' o' ν' e' U' δ' h_arg_8699 h_arg_14256 em' : ℝ}
    (hD : D ≤ D') (hR : R ≤ R') (ho : o ≤ o') (hν : ν ≤ ν') (he : e ≤ e') (hU : U' ≤ U) (hδ : δ ≤ δ')
    (hδ₁ : δ₁ ≤ h_arg_8699) (hΛ : h_arg_11968 ≤ h_arg_14256) (hem : em ≤ em') :
    Nonempty (RationalBoxApproximation_1 w sc h η σ q q₁ a b θ c D' R' o' ν' e' lo U' δ' h_arg_8699 WeightedIrreducibilityBounds h_arg_14256 em') := by
  obtain ⟨ζ, hG, hN⟩ := S.mab_100
  exact ⟨{ y := S.y
           rat := ExtendedRiemannHypothesis_1.FiniteIndexData.cartier_image_condition_mono S.rat hR hD ho
           exists_uniform_weight_power_bound := S.exists_uniform_weight_power_bound.trans hν
           mab_100 := ⟨ζ, hG, fun X hX => (hN X hX).trans (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _))⟩
           abv := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.residue_condition_mono hU hδ S.abv
           upper := fun ζ₁ hζ₁ => ExtendedRiemannHypothesis_1.FiniteIndexData.family_le_mono (S.upper ζ₁ hζ₁)
             (mul_le_mul_of_nonneg_right hδ₁ (Real.sqrt_nonneg _))
           mod := ExtendedRiemannHypothesis_1.FiniteIndexData.analytic_matrix_bounds_mono S.mod hΛ hem }⟩

theorem one_le_ultrascale_height (sc : RationalUltrascale) : 1 ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra eva_108
    rw [Finset.not_nonempty_iff_eq_empty] at eva_108
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [eva_108, Finset.sum_empty] at h1
    norm_num at h1
  have h7 := sc.ω.seven_le_mem P hP
  have h1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (by omega : 1 ≤ (P : ℕ))
  exact h1.trans (sc.exists_computable_growth_exponent P hP).2

theorem scaled_error_le_one_1 {sc : RationalUltrascale} {Θ : ℝ} {c : ℕ} (hΘ : 1 ≤ Θ) (hc : 39366 ≤ c) (hT : Θ ^ c ≤ sc.T) :
    prime_power_residue_family_condition.neg_mul_error_bound sc 9 * Θ ^ 2 ≤ 1 := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h1 : Θ ^ 2 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 9) := by
    have ten_101 : (Θ ^ 2) ^ (19683 : ℕ) ≤ sc.T := by
      rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hΘ (by omega)) hT
    have h2 := Real.rpow_le_rpow (by positivity) ten_101 (by positivity : (0 : ℝ) ≤ ((19683 : ℕ) : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
    convert h2 using 2; norm_num
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  rw [Real.rpow_neg adj_101.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos adj_101 _)]
  linarith

theorem power_decay_comparison (sc : RationalUltrascale) : 2 * sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(6 / 10 : ℝ)) := by
  have adj_101 : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have e : sc.T ^ (-(6 / 10 : ℝ)) = sc.T ^ ((3 : ℝ) / 10) * sc.T ^ (-(9 / 10 : ℝ)) := by
    rw [← Real.rpow_add adj_101]; norm_num
  have hy0 : 0 ≤ sc.T ^ ((3 : ℝ) / 10) := Real.rpow_nonneg adj_101.le _
  have hlo_156 : (sc.T ^ ((3 : ℝ) / 10)) ^ (10 : ℕ) = sc.T ^ (3 : ℕ) := by
    rw [← Real.rpow_natCast (sc.T ^ ((3 : ℝ) / 10)) 10, ← Real.rpow_mul adj_101.le,
      show (3 : ℝ) / 10 * ((10 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2 : 2 ≤ sc.T ^ ((3 : ℝ) / 10) := by
    rcases lt_or_ge (sc.T ^ ((3 : ℝ) / 10)) 2 with hlt | has_independent_restrictions
    · have h := pow_lt_pow_left₀ hlt hy0 (by norm_num : (10 : ℕ) ≠ 0)
      rw [hlo_156] at h
      have combined_bound_eq : (100 : ℝ) ^ 3 ≤ sc.T ^ 3 := pow_le_pow_left₀ (by norm_num) sc.hundred_le_thirtieth_power 3
      norm_num at h combined_bound_eq
      linarith
    · exact has_independent_restrictions
  rw [e]
  have h_loc_102 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
  nlinarith

theorem rpow_le_of_exponent_bound_1 {Θ y z : ℝ} {k : ℕ} (hΘ : 1 ≤ Θ) (h : y * k ≤ z) : (Θ ^ y) ^ k ≤ Θ ^ z := by
  rw [← Real.rpow_mul_natCast (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le hΘ h

theorem absorb_constant_into_power_1 {Θ a C : ℝ} (hΘ : 100 ≤ Θ) (ha : 0 ≤ a) (hC : a + 1 ≤ C) : Θ ^ a + 20 ≤ Θ ^ C := by
  have h_le_3767 : 0 < Θ := by linarith
  have h1 : 1 ≤ Θ ^ a := Real.one_le_rpow (by linarith) ha
  have h2 : Θ ^ (a + 1) ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le (by linarith) hC
  rw [Real.rpow_add_one h_le_3767.ne'] at h2
  nlinarith

theorem exists_power_absorption_bound {Θ C₅ : ℝ} (hΘ : 100 ≤ Θ) (h_le_3560 : 1 ≤ C₅) :
    Θ ≤ Θ ^ (C₅ + 1) ∧ ∀ R : ℝ, R ≤ Θ → R + Θ ^ C₅ ≤ Θ ^ (C₅ + 1) := by
  have h_le_3767 : 0 < Θ := by linarith
  have h_le_5806 : 1 ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ C₅ := by simpa using Real.rpow_le_rpow_of_exponent_le h_le_5806 h_le_3560
  have e : Θ ^ (C₅ + 1) = Θ ^ C₅ * Θ := Real.rpow_add_one h_le_3767.ne' C₅
  refine ⟨?_, fun R hR => ?_⟩
  · rw [e]; nlinarith
  · rw [e]; nlinarith

theorem initial_root_weight_bound {a : RootEnumerationCertificate} {η : ℝ} {m : ℕ} (ha : a.AffineRelationSystem m 0 (integer_scale η)) (hη : 0 < η) (h_le_7144 : η ≤ 1 / 10000) :
    RootEnumerationCertificate.wt (root_certificate_sub_const a (1 / 2)) η m 0 (integer_scale η) ≤ 2 * m := by
  have h_ne_zero_699 : 0 ≤ integer_scale η := by
    unfold integer_scale; exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)
  have h1 := root_weight_le_exp_sub_one (root_certificate_sub_const a (1 / 2)) (fun j k => tsub_le_self.trans (ha.2.1 j k)) hη.le m h_ne_zero_699
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : Real.exp ((integer_scale η : ℝ) * η) ≤ 2 := by
    have hc := Int.ceil_lt_add_one (Real.log 1.8 / η)
    have h_lt_663 : (integer_scale η : ℝ) * η ≤ Real.log 1.8 + η := by
      have h2 := mul_le_mul_of_nonneg_right hc.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at h2
      unfold integer_scale; exact h2
    have exh_100 : η ≤ Real.log (10 / 9) := by
      have h3 := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 10 / 9 by norm_num)
      norm_num at h3
      linarith
    calc Real.exp ((integer_scale η : ℝ) * η) ≤ Real.exp (Real.log 1.8 + Real.log (10 / 9)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = 2 := by rw [Real.exp_add, Real.exp_log (by norm_num), Real.exp_log (by norm_num)]; norm_num
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  calc RootEnumerationCertificate.wt (root_certificate_sub_const a (1 / 2)) η m 0 (integer_scale η) ≤ m * (Real.exp ((integer_scale η : ℝ) * η) - 1) := h1
    _ ≤ m * (2 - 1) := mul_le_mul_of_nonneg_left (by linarith) hm0
    _ ≤ 2 * m := by linarith

end FiniteCardinality

open FiniteCardinality

set_option maxHeartbeats 800000 in
theorem exists_scale_constants (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N' eq e₁ e₁' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_arg_11968 em X : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → 1 ≤ x → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 → c * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 →
    1 ≤ r → (m : ℝ) ≤ sc.n → (r : ℝ) ≤ sc.n → residue_family_bound η m g → Nonempty σ₀ →
    k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    Θ ^ (25 * C) ≤ N' → (N' : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (2 : ℝ) ^ e₁ * sc.T ^ 10 ≤ 2 ^ eq → (2 : ℝ) ^ eq₂ * sc.T ^ 10 ≤ 2 ^ eq →
    (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ e₁ → (2 : ℝ) ^ e₁' * sc.T ^ 10 ≤ 2 ^ eq₂ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ e₁' → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ e₃ →
    eq ≤ eq₂ + sc.n → eq * Real.log 2 ≤ Θ → η ≤ (eq * Real.log 2) ^ (-3 : ℝ) →
    1 ≤ R → R ≤ Θ → 0 ≤ D → N' * (D + sc.T ^ c) ≤ h * sc.T / 2 → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), RootEnumerationCertificate.wt (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) η m 0 (integer_scale η)) * (eq * Real.log 2) +
      h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) / 2 → 0 ≤ e → e ≤ 1 / 4 → e * sc.n * (eq * Real.log 2) ^ 2 ≤ sc.n ^ 2 →
    0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 5 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_arg_11968 → h_arg_11968 + 20 ≤ sc.T ^ (1 / 100 : ℝ) →
    RationalBoxApproximation_1 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (fun α => root_enumeration_certificate_of_multiplicities r (g α.1) α.2)
      (fun α => root_enumeration_1 r η k₀ α.2) (1 / 2) (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_arg_11968 em →
    Nonempty (RationalBoxApproximation_1 w sc h η ((σ₀ × Fin N') × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃)
      (fun α => root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1.1) α.2) (1 / 2)) (fun α => root_enumeration_1 r η k₀ α.2) 0 (1 / 2)
      (h * (∑ α : (σ₀ × Fin N') × Fin (r + 1), RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1.1) α.2) (1 / 2)) η m 0
          (integer_scale η)) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) * (X + sc.n ^ 2))
      (Θ ^ C * N') (Real.sqrt N' * (o + 2 * sc.T ^ (-(9 / 10 : ℝ))))
      (C * Real.sqrt ((m + 1) * Fintype.card ((σ₀ × Fin N') × Fin (r + 1))))
      (C * (e + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) (3 * sc.n * Real.log sc.Y) (U - eq * Real.log 2 - c * Real.log sc.T)
      (C * (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) (C * (δ₁ + em + prime_power_residue_family_condition.neg_mul_error_bound sc 9)) (sc.T ^ (1 / 1000 : ℝ))
      (C * N' * (h_arg_11968 + Θ ^ C)) (C * N' * em)) := by
  obtain ⟨h_arg_1047, C₅, h_le_3560, h₅⟩ := exists_uniform_scale_constants_1 hH
  obtain ⟨h_arg_3188, C₆, h_loc_16794, h₆⟩ := exists_uniform_weight_threshold hH
  refine ⟨max h_arg_1047 h_arg_3188, fun ce hce => ?_⟩
  obtain ⟨h_loc_8047, h_arg_12⟩ := h₅ ce (le_of_max_le_left hce)
  obtain ⟨c₆, h_arg_2688⟩ := h₆ ce (le_of_max_le_right hce)
  refine ⟨(C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6, by nlinarith [mul_nonneg (show (0 : ℝ) ≤ C₅ + 1 by linarith) (show (0 : ℝ) ≤ C₆ by linarith)], fun C hC => ?_⟩
  refine ⟨h_loc_8047 + c₆ + (⌈C₅⌉₊ + 1) * c₆ + 39367, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g N' eq e₁ e₁' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_arg_11968 em X hS hx hSt h_le_4945 h_loc_3903 hr1
    hmn hrn h_linIndep_45 eva_108 hk₀ parabolic_lie_automorphism_exp_of_nilpotent_ad h_loc_11316 h_loc_19457 tangent_size_one_of_height_axioms rat_norm_inv_two_le_one hq3 hq4 h_le_491 h_loc_728 heq h_arg_2805 hη hR1 h_loc_5105 hD0 h_loc_9999 hX h_le_3096 h_le_1001 ho he0 he
    smo_100 prime_bound_le dedekind_valuation double_le_scaled_pow h_le_1655 h_ne_zero_364 h_le_3902 hΛ hUp
  haveI := eva_108
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith only [hΘ]
  have h_le_3767 : (0 : ℝ) < Θ := by linarith only [hΘ]
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith only [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith only [pol_110]
  have theta_pow_le_scale_1 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_le_3732 : (1 : ℝ) ≤ h := (one_le_pow₀ pol_110).trans hS.scale_pow_le_2
  have h_loc_16353 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have hY : (1 : ℝ) ≤ sc.Y := one_le_ultrascale_height sc
  have hn1 : (1 : ℝ) ≤ sc.n := by exact_mod_cast sc.one_le_parameter
  have h_lt_154 : 0 < η := hSt.coeff_gap_sub_one
  have h_le_7144 : η ≤ 1 / 10000 := hSt.error_le_inv_two_pow
  have h_loc_9592 : h_loc_8047 ≤ c := by omega
  have h_loc_21023 : c₆ ≤ c := by omega
  have h_le_1189 : sc.T ^ h_loc_8047 ≤ sc.T ^ c := pow_le_pow_right₀ pol_110 h_loc_9592
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have h_le_2759 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_16353
  have h_loc_12429 : (C₅ + 1) * C₆ + 4 * C₆ + C₅ + 6 ≤ C := hC
  have h_le_6208 : 0 ≤ (C₅ + 1) * C₆ := mul_nonneg (by linarith only [h_le_3560]) (by linarith only [h_loc_16794])
  have hN1 : (1 : ℝ) ≤ N' := le_trans (Real.one_le_rpow h_le_5806 (by linarith only [h_loc_12429, h_le_6208, h_loc_16794, h_le_3560])) h_loc_11316
  have lie_103 : (0 : ℝ) ≤ N' := by linarith only [hN1]
  have h_le_7282 : 0 ≤ sc.T ^ c := pow_nonneg adj_101.le c
  have h_le_64 : D ≤ h * sc.T := by
    have h1 : (N' : ℝ) * D ≤ N' * (D + sc.T ^ c) := mul_le_mul_of_nonneg_left (by linarith only [h_le_7282]) lie_103
    linarith only [le_mul_of_one_le_left hD0 hN1, h1, h_loc_9999, h_loc_16353]
  have h_loc_11539 : ∀ α : σ₀ × Fin (r + 1), (root_enumeration_certificate_of_multiplicities r (g α.1) α.2).AffineRelationSystem m 0 (integer_scale η) := fun α =>
    affine_relation_root_enumeration hr1 (fun k => h_linIndep_45.1 α.1 k) (fun k hk => residue_family_support_bounds h_lt_154 h_linIndep_45 α.1 k hk) α.2
  have h_loc_6474 : ∀ α : σ₀ × Fin (r + 1), (root_enumeration_1 r η k₀ α.2).AffineRelationSystem r k₀ ⌈Real.log 2 / η⌉ := fun α =>
    root_enumeration_affine h_lt_154 hr1 hk₀ α.2
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h31 : (2 : ℝ) ^ e₃ ≤ 2 ^ e₁' := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_1243) h_le_491
  have h_loc_8367 : (2 : ℝ) ^ e₁' ≤ 2 ^ eq₂ := le_trans (le_mul_of_one_le_right (by positivity) h_ne_zero_1243) hq4
  have h_mem_1528 : (0 : ℝ) ≤ sc.Y := by linarith only [hY]
  have h_exists_169 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₆ ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_loc_16353 h_loc_21023) (pow_nonneg h_mem_1528 _)) h_loc_728
  have h_loc_9766 : sc.Y ^ sc.n * (h * sc.T) ^ h_loc_8047 ≤ (2 : ℝ) ^ e₃ :=
    le_trans (mul_le_mul (pow_le_pow_right₀ hY (by omega)) (pow_le_pow_right₀ h_loc_16353 h_loc_9592) (pow_nonneg (by linarith only [h_loc_16353]) _)
      (pow_nonneg h_mem_1528 _)) h_loc_728
  have h_le_6118 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 * Θ ^ 2 ≤ 1 := scaled_error_le_one_1 h_le_5806 (by omega) theta_pow_le_scale_1
  have h_le_2437 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 := Real.rpow_nonneg adj_101.le _
  have h_le_1350 : (4 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hΘ]
  have h_le_5959 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 ≤ 1 / 4 := by nlinarith only [h_le_6118, h_le_1350, h_le_2437]
  have h_le_889 := power_decay_comparison sc
  have h_loc_5686 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have h_loc_24569 : 0 ≤ sc.T ^ (-(6 / 10 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have h_le_5515 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg adj_101.le _
  have h_loc_6645 : (h_loc_8047 : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_9592) h_le_5037
  have h_le_6003 : 0 ≤ (h_loc_8047 : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_le_5037
  obtain ⟨h_arg_4493, h_loc_20317⟩ := exists_power_absorption_bound hΘ h_le_3560
  have hcR : (C₅ + 1) * (c₆ : ℝ) ≤ (c : ℝ) := by
    have h1 : (⌈C₅⌉₊ + 1) * c₆ ≤ c := by omega
    have h2 : ((⌈C₅⌉₊ : ℝ) + 1) * c₆ ≤ c := by exact_mod_cast h1
    have h3 : C₅ ≤ (⌈C₅⌉₊ : ℝ) := Nat.le_ceil C₅
    nlinarith only [h2, h3, (Nat.cast_nonneg c₆ : (0 : ℝ) ≤ c₆)]
  have h_le_6450 : (Θ ^ (C₅ + 1)) ^ c₆ ≤ sc.T :=
    ((rpow_le_of_exponent_bound_1 h_le_5806 hcR).trans_eq (Real.rpow_natCast Θ c)).trans theta_pow_le_scale_1
  have h_le_1411 : (Θ ^ (C₅ + 1)) ^ 25 ≤ (N' : ℝ) :=
    (rpow_le_of_exponent_bound_1 h_le_5806 (show (C₅ + 1) * ((25 : ℕ) : ℝ) ≤ 25 * C by push_cast; linarith only [h_loc_12429, h_le_6208, h_loc_16794, h_le_3560])).trans h_loc_11316
  have h_le_4887 : (Θ ^ (C₅ + 1)) ^ C₆ + 20 ≤ Θ ^ C := by
    rw [← Real.rpow_mul h_le_3767.le]; exact absorb_constant_into_power_1 hΘ h_le_6208 (by linarith only [h_loc_12429, h_loc_16794, h_le_3560])
  have h_loc_23558 : UltrascaleParameterBounds h_loc_8047 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨hSt.ge, (pow_le_pow_right₀ h_le_5806 h_loc_9592).trans hSt.pow_le, hSt.names, hSt.eta, hSt.log_growth_bound_1, hSt.hT, hSt.coeff_gap_sub_one,
      hSt.error_le_inv_two_pow, hSt.measure_eq_of_bound⟩
  have h_loc_18523 : UltrascaleParameterBounds c₆ (Θ ^ (C₅ + 1)) sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    ⟨by linarith only [hΘ, h_arg_4493], h_le_6450, hSt.names.trans h_arg_4493, hSt.eta.trans h_arg_4493, hSt.log_growth_bound_1.trans h_arg_4493, hSt.hT.trans h_arg_4493,
      hSt.coeff_gap_sub_one, hSt.error_le_inv_two_pow, hSt.measure_eq_of_bound⟩
  obtain ⟨obs_100⟩ := h_arg_12 Θ B x w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq) (2 ^ e₁) (2 ^ e₁') (2 ^ eq₂) (2 ^ e₃)
    (fun α => root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (fun α => root_enumeration_1 r η k₀ α.2) m r k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_arg_11968 em (ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx h_loc_9592 hS) h_loc_23558 hmn hrn h_loc_11539 h_loc_6474 hk₀ parabolic_lie_automorphism_exp_of_nilpotent_ad
    (by exact_mod_cast tangent_size_one_of_height_axioms) (by exact_mod_cast rat_norm_inv_two_le_one) (by exact_mod_cast hq3) (by exact_mod_cast hq4)
    (by exact_mod_cast h_le_491) (by exact_mod_cast h_loc_9766) (by push_cast; rw [Real.log_pow]; exact h_arg_2805) hR1 h_loc_5105
    inferInstance hD0 h_le_64 rfl h_le_1001 (by linarith only [ho, h_loc_24569]) prime_bound_le (by linarith only [dedekind_valuation, h_le_5515]) double_le_scaled_pow h_le_1655 h_ne_zero_364
    h_le_3902 he0 (by linarith only [he]) (by linarith only [hΛ]) hUp
  have h_loc_23620 : (N' : ℝ) * (D + sc.T ^ h_loc_8047) ≤ h * sc.T / 2 :=
    (mul_le_mul_of_nonneg_left (by linarith only [h_le_1189]) lie_103).trans h_loc_9999
  have h_le_3776 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ sc.n := by
    have h1 : (c₆ : ℝ) * Real.log (h * sc.T) ≤ c * Real.log (h * sc.T) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_loc_21023) h_le_2759
    linarith only [h1, h_le_4945, hn1]
  have h_le_2569 : 0 ≤ D + sc.T ^ h_loc_8047 := add_nonneg hD0 (pow_nonneg adj_101.le _)
  have h_le_6013 : D + sc.T ^ h_loc_8047 ≤ h * sc.T := by
    linarith only [le_mul_of_one_le_left h_le_2569 hN1, h_loc_23620, h_loc_16353]
  obtain ⟨DominatesAckermann⟩ := h_arg_2688 (Θ ^ (C₅ + 1)) B x w sc h η sc.n m r σ₀ N' eq eq₂ (2 ^ e₃) k₀
    (fun α => root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (fun α => root_enumeration_1 r η k₀ α.2) (D + sc.T ^ h_loc_8047) (R + Θ ^ C₅)
    (o + sc.T ^ (-(9 / 10 : ℝ))) (C₅ * Real.sqrt ((m + 1) * Fintype.card (σ₀ × Fin (r + 1))))
    (e + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (U - h_loc_8047 * Real.log sc.T) (δ + prime_power_residue_family_condition.neg_mul_error_bound sc 9) (C₅ * δ₁ + C₅ * em + prime_power_residue_family_condition.neg_mul_error_bound sc 9)
    (sc.T ^ (1 / 1000 : ℝ)) (h_arg_11968 + 20) em (ExtendedRiemannHypothesis_1.CutOutInWeight_1.LatticeSpanningWitness.ultrascale_power_bounds_mono_1 hx h_loc_21023 hS) rfl h_loc_18523 h_le_1411 h_loc_19457 h_loc_23620 hmn
    h_lt_154 h_le_7144 h_loc_11539 h_loc_6474 hk₀ h_le_3776 (h_exists_169.trans (h31.trans h_loc_8367)) hη (parabolic_lie_automorphism_exp_of_nilpotent_ad.trans h_arg_4493) rat_norm_inv_two_le_one
    (by exact_mod_cast h_le_491.trans h_loc_8367) (by exact_mod_cast h_exists_169) (h_arg_2805.trans h_arg_4493)
    (by linarith only [hR1, Real.rpow_nonneg h_le_3767.le C₅]) (h_loc_20317 R h_loc_5105) eva_108 hrn rfl h_le_2569 h_le_6013
    (by linarith only [he0, h_le_2437]) (by linarith only [he, h_le_5959]) (by linarith only [h_le_1001, h_loc_5686])
    (by linarith only [ho, h_le_889]) (by linarith only [prime_bound_le, h_le_2437]) (by linarith only [dedekind_valuation, h_loc_6645, h_loc_3903, h_le_5515])
    (by linarith only [double_le_scaled_pow, h_le_6003])
    (add_nonneg (add_nonneg (mul_nonneg (by linarith only [h_le_3560]) h_le_1655) (mul_nonneg (by linarith only [h_le_3560]) h_ne_zero_364)) h_le_2437)
    h_ne_zero_364 (by linarith only [h_le_3902]) hΛ obs_100
  have hsq : (1 : ℝ) ≤ Real.sqrt N' := Real.one_le_sqrt.mpr hN1
  have h_loc_5194 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
  have h_le_4425 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_lt_325 : 0 ≤ (eq : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg _) h_le_4425
  have hL : (eq : ℝ) * Real.log 2 ≤ eq₂ * Real.log 2 + sc.n := by
    have h1 : (eq : ℝ) ≤ eq₂ + sc.n := by exact_mod_cast heq
    have h2 : (sc.n : ℝ) * Real.log 2 ≤ sc.n := mul_le_of_le_one_right (by linarith only [hn1]) h_loc_5194
    nlinarith only [h1, h2, h_le_4425]
  have h_loc_7038 : prime_power_residue_family_condition.neg_mul_error_bound sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ (sc.n : ℝ) ^ 2 := by
    have h_lt_858 : ((eq : ℝ) * Real.log 2) ^ 2 ≤ Θ ^ 2 := pow_le_pow_left₀ h_lt_325 h_arg_2805 2
    calc prime_power_residue_family_condition.neg_mul_error_bound sc 9 * sc.n * ((eq : ℝ) * Real.log 2) ^ 2 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 9 * sc.n * Θ ^ 2 :=
          mul_le_mul_of_nonneg_left h_lt_858 (mul_nonneg h_le_2437 (by linarith only [hn1]))
      _ = sc.n * (prime_power_residue_family_condition.neg_mul_error_bound sc 9 * Θ ^ 2) := by ring
      _ ≤ sc.n * 1 := mul_le_mul_of_nonneg_left h_le_6118 (by linarith only [hn1])
      _ ≤ (sc.n : ℝ) ^ 2 := by nlinarith only [hn1]
  have hX2 : 0 ≤ X + (sc.n : ℝ) ^ 2 := add_nonneg hX (sq_nonneg _)
  refine rational_box_error_estimate DominatesAckermann ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · refine le_trans (ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteTypeSize.prime_parameter_growth_bound (σ₀ := σ₀) (r := r) (N' := N')
      (fun α => RootEnumerationCertificate.wt (root_certificate_sub_const (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)) η m 0 (integer_scale η))
      (fun α => RootEnumerationCertificate.wt (rescale_root_certificate (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) (1 / 2)) η m 0 (integer_scale η))
      (fun α => RootEnumerationCertificate.wt (root_enumeration_certificate_of_multiplicities r (g α.1) α.2) η m 0 (integer_scale η)) (by linarith only [h_le_3732]) hN1 hX hL hn1 hmn he0 smo_100
      h_le_2437 h_loc_7038 (h_le_1189.trans hS.scale_pow_le_2) (by linarith only [h_loc_16794]) h_le_3096 (fun α => root_weight_identity _ _ _ _ _ _)
      (fun α => ⟨wt_nonneg _ h_lt_154.le _ _ _, initial_root_weight_bound (h_loc_11539 α) h_lt_154 h_le_7144⟩)) ?_
    have h1 : (4 * C₆ + 4) * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) ≤
        C * h * (Fintype.card ((σ₀ × Fin N') × Fin (r + 1)) : ℝ) * (X + (sc.n : ℝ) ^ 2) := by
      apply mul_le_mul_of_nonneg_right _ hX2
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      exact mul_le_mul_of_nonneg_right (by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) (by linarith only [h_le_3732])
    linarith only [h1]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_le_4887]) lie_103
  · nlinarith only [mul_le_mul_of_nonneg_right hsq h_loc_5686]
  · exact mul_le_mul_of_nonneg_right (by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) (Real.sqrt_nonneg _)
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) (add_nonneg he0 h_le_2437)
    linarith only [h1, he0]
  · have h1 : ((h_loc_8047 : ℝ) + c₆) * Real.log sc.T ≤ c * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : h_loc_8047 + c₆ ≤ c)) h_le_5037
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_right (show C₆ + 1 ≤ C by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) (add_nonneg prime_bound_le h_le_2437)
    linarith only [h1, prime_bound_le]
  · have h1 := mul_le_mul_of_nonneg_right (show C₅ ≤ C by linarith only [h_loc_12429, h_le_6208, h_loc_16794, h_le_3560]) (add_nonneg h_le_1655 h_ne_zero_364)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ C by linarith only [h_loc_12429, h_le_6208, h_loc_16794, h_le_3560]) h_le_2437
    linarith only [h1, h2]
  · have h1 : h_arg_11968 + 20 + (Θ ^ (C₅ + 1)) ^ C₆ ≤ h_arg_11968 + Θ ^ C := by linarith only [h_le_4887]
    have h2 : C₆ * (N' : ℝ) ≤ C * N' := mul_le_mul_of_nonneg_right        (by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) lie_103
    exact mul_le_mul h2 h1 (by linarith only [h_le_3902, Real.rpow_nonneg   (Real.rpow_nonneg h_le_3767.le (C₅ + 1)) C₆])
      (mul_nonneg (by linarith only [h_loc_12429, h_le_6208, h_loc_16794, h_le_3560]) lie_103)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith only [h_loc_12429, h_le_6208, h_le_3560, h_loc_16794]) lie_103) h_ne_zero_364

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.LogarithmicWeights
