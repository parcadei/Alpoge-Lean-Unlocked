module

public import P.PadicCoefficientPrecompEquiv_M65327

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ModularSum_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility
theorem exists_nat_log_window {x lo : ℝ} (hx : 1 ≤ x) :
    ∃ Q : ℕ, 0 < Q ∧ x ≤ Q ∧ lo ≤ Real.log Q ∧ Real.log Q ≤ max (Real.log x) lo + Real.log 2 := by
  set M := max x (Real.exp lo) with hM
  have hM1 : 1 ≤ M := le_trans hx (le_max_left _ _)
  have first_period_eq : 0 < M := by linarith
  refine ⟨⌈M⌉₊, Nat.ceil_pos.mpr first_period_eq, (le_max_left _ _).trans (Nat.le_ceil _), ?_, ?_⟩
  · have hQ : Real.exp lo ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans (Nat.le_ceil _)
    have := Real.log_le_log (Real.exp_pos lo) hQ
    rwa [Real.log_exp] at this
  · have hc : (⌈M⌉₊ : ℝ) ≤ 2 * M := by
      have := Nat.ceil_lt_add_one first_period_eq.le
      linarith
    have hc0 : (0 : ℝ) < ⌈M⌉₊ := by exact_mod_cast Nat.ceil_pos.mpr first_period_eq
    have h_le_912 : Real.log M ≤ max (Real.log x) lo := by
      rcases le_total x (Real.exp lo) with h | h
      · rw [hM, max_eq_right h, Real.log_exp]; exact le_max_right _ _
      · rw [hM, max_eq_left h]; exact le_max_left _ _
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log hc0 hc
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) first_period_eq.ne'
      _ ≤ max (Real.log x) lo + Real.log 2 := by linarith

theorem log_cost_le_half {S₁ s : ℝ} (hS : 10 ^ 9 ≤ S₁) (hs : 0 ≤ s) (det_eq_weight_two_minor : s ^ 2 ≤ S₁) :
    100 * s * Real.log S₁ ≤ S₁ / 2 := by
  have hS0 : 0 < S₁ := by linarith
  set u := Real.sqrt S₁ with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have h_ne_zero_489 : u ^ 2 = S₁ := Real.sq_sqrt hS0.le
  have finite_family_of_valuation_bound : s ≤ u := by
    have := Real.sqrt_le_sqrt det_eq_weight_two_minor
    rwa [Real.sqrt_sq hs] at this
  have hu1 : 31622 ≤ u := by nlinarith
  have exh_100 : Real.log S₁ = 2 * Real.log u := by
    rw [← h_ne_zero_489, Real.log_pow]; push_cast; ring
  have exc_100 := Real.log_two_lt_d9
  have hlu : Real.log u ≤ 10 * Real.log 2 + (u / 1024 - 1) := by
    have hu' : 0 < u / 1024 := by positivity
    have h1 := Real.log_le_sub_one_of_pos hu'
    have e : Real.log u = Real.log 1024 + Real.log (u / 1024) := by
      rw [← Real.log_mul (by norm_num) hu'.ne']; congr 1; ring
    have e2 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
      rw [show (1024 : ℝ) = 2 ^ 10 by norm_num, Real.log_pow]; push_cast; ring
    linarith
  have h_le_2543 : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  have h_loc_8826 : 400 * Real.log u ≤ u := by linarith
  rw [exh_100]
  nlinarith [mul_le_mul_of_nonneg_right finite_family_of_valuation_bound h_le_2543, mul_le_mul_of_nonneg_left h_loc_8826 hu0]

theorem log_ratio_cost_le {S₁ hle_112 s θ : ℝ} (hS : 10 ^ 9 ≤ S₁) (hδ : 1 / S₁ ≤ hle_112) (hδ1 : hle_112 ≤ 1)
    (hs1 : 1 ≤ s) (hsS : s ≤ S₁) (hθ : θ ≤ 1) :
    20 * θ * s * (1 + Real.log (s / hle_112)) + 1 ≤ 100 * s * Real.log S₁ := by
  have hS0 : 0 < S₁ := by linarith
  have prime_bound_le : 0 < hle_112 := lt_of_lt_of_le (by positivity) hδ
  have hs0 : 0 < s := by linarith
  have coefficient_norm_4 : 1 ≤ Real.log S₁ := by
    have he : Real.exp 1 ≤ S₁ := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) he
    rwa [Real.log_exp] at this
  have h_loc_23497 : Real.log s ≤ Real.log S₁ := Real.log_le_log hs0 hsS
  have h_le_6938 : -Real.log S₁ ≤ Real.log hle_112 := by
    have := Real.log_le_log (by positivity) hδ
    rw [one_div, Real.log_inv] at this
    exact this
  have module_condition_of_valuation_and_aut : Real.log (s / hle_112) = Real.log s - Real.log hle_112 := Real.log_div hs0.ne' prime_bound_le.ne'
  have h_lt_325 : 0 ≤ 1 + Real.log (s / hle_112) := by
    have h1 : 1 ≤ s / hle_112 := (one_le_div prime_bound_le).mpr (hδ1.trans hs1)
    have := Real.log_nonneg h1
    linarith
  have h_loc_4062 : 1 + Real.log (s / hle_112) ≤ 1 + 2 * Real.log S₁ := by rw [module_condition_of_valuation_and_aut]; linarith
  have h1 : θ * (s * (1 + Real.log (s / hle_112))) ≤ s * (1 + Real.log (s / hle_112)) := by
    rcases le_total 0 θ with h0 | h0
    · exact mul_le_of_le_one_left (mul_nonneg hs0.le h_lt_325) hθ
    · have : θ * (s * (1 + Real.log (s / hle_112))) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 (mul_nonneg hs0.le h_lt_325)
      linarith [mul_nonneg hs0.le h_lt_325]
  have h2 : s * (1 + Real.log (s / hle_112)) ≤ s * (1 + 2 * Real.log S₁) := mul_le_mul_of_nonneg_left h_loc_4062 hs0.le
  have h3 : s ≤ s * Real.log S₁ := le_mul_of_one_le_right hs0.le coefficient_norm_4
  have e : 20 * θ * s * (1 + Real.log (s / hle_112)) = 20 * (θ * (s * (1 + Real.log (s / hle_112)))) := by ring
  have e2 : s * (1 + 2 * Real.log S₁) = s + 2 * (s * Real.log S₁) := by ring
  have spe_100 : 100 * s * Real.log S₁ = 100 * (s * Real.log S₁) := by ring
  rw [e, spe_100]
  linarith

theorem affine_relation_min {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_loc_2816 : P.AffineRelationSystem m k₀ k₁) :
    RootEnumerationCertificate.AffineRelationSystem (fun j k => min (P j k) θ) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_loc_2816
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact min_le_min_right _ (h1 k hij)
  · intro j k
    exact (min_le_left _ _).trans (h2 j k)
  · intro j k hj
    simp only [h3 j k hj]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))
  · intro j k eva_108
    apply h4 j k
    intro h0
    apply eva_108
    simp only [h0]
    exact min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))

theorem affine_relations_midpoint {P : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ} (θ : ℝ≥0) (h_loc_2816 : P.AffineRelationSystem m k₀ k₁) :
    RootEnumerationCertificate.AffineRelationSystem (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := h_loc_2816
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k i j hij
    exact mul_le_mul_of_nonneg_left (add_le_add (h1 k hij) (min_le_min_right _ (h1 k hij))) zero_le
  · intro j k
    have hp := h2 j k
    have hm : min (P j k) θ ≤ 1 := (min_le_left _ _).trans hp
    calc (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ) ≤ 1 / 2 * (1 + 1) := by gcongr
      _ = 1 := by norm_num
  · intro j k hj
    simp [h3 j k hj]
  · intro j k eva_108
    apply h4 j k
    intro h0
    apply eva_108
    simp [h0]

theorem concatenate_eq_root_weight_sub (P : RootEnumerationCertificate) (h η : ℝ) (θ : ℝ≥0) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => P j k - θ) h η = fun j μ => P.concatenate_intervals h η j μ - θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals]
  split_ifs
  · rfl
  · exact (zero_tsub θ).symm

theorem concatenate_min (P : RootEnumerationCertificate) (h η : ℝ) (θ : ℝ≥0) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => min (P j k) θ) h η = fun j μ => min (P.concatenate_intervals h η j μ) θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals]
  split_ifs
  · rfl
  · exact (min_eq_left ((zero_le : (0 : ℝ≥0) ≤ θ))).symm

theorem concatenate_intervals_add_min (P : RootEnumerationCertificate) (h η : ℝ) (θ : ℝ≥0) :
    RootEnumerationCertificate.concatenate_intervals (fun j k => (1 / 2 : ℝ≥0) * (P j k + min (P j k) θ)) h η =
      (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + fun j μ => min (P.concatenate_intervals h η j μ) θ) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

theorem neg_mul_error_bound_mono_1 {sc : RationalUltrascale} (pol_110 : 1 ≤ sc.T) {i j : ℕ} (hij : i ≤ j) : prime_power_residue_family_condition.neg_mul_error_bound sc i ≤ prime_power_residue_family_condition.neg_mul_error_bound sc j := by
  unfold prime_power_residue_family_condition.neg_mul_error_bound
  apply Real.rpow_le_rpow_of_exponent_le pol_110
  have : (1 / 3 : ℝ) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
  linarith

theorem log_card_box_le_sq {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)] {z : ℝ}
    (hqz : ∀ α, Real.log (q α) ≤ z) : Real.log (Fintype.card (ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box q)) ≤ Fintype.card σ * z := by
  have hpos : ∀ α, (q α : ℝ) ≠ 0 := fun α => by exact_mod_cast NeZero.ne (q α)
  simp only [ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.Box, Fintype.card_pi, ZMod.card]
  push_cast
  rw [Real.log_prod (fun α _ => hpos α)]
  calc ∑ α, Real.log (q α) ≤ ∑ _α : σ, z := Finset.sum_le_sum fun α _ => hqz α
    _ = Fintype.card σ * z := by simp

theorem error_bound_one_le_five {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) : prime_power_residue_family_condition.neg_mul_error_bound sc 3 + prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := by
  have pol_110 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h13 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := neg_mul_error_bound_mono_1 pol_110 (by norm_num)
  set x := sc.T ^ ((8 : ℝ) / 243) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : 2 ≤ x := by
    have h_le_3716 : x ^ (243 : ℕ) = sc.T ^ (8 : ℕ) := by
      rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    by_contra h_loc_6654
    have hlt : x < 2 := lt_of_not_ge h_loc_6654
    have h1 : x ^ (243 : ℕ) < 2 ^ (243 : ℕ) := pow_lt_pow_left₀ hlt hx0 (by norm_num)
    have h2 : sc.T ≤ sc.T ^ (8 : ℕ) := le_self_pow₀ pol_110 (by norm_num)
    have h3 : (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ 5000 :=
      calc (2 : ℝ) ^ (243 : ℕ) ≤ 10 ^ (243 : ℕ) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
        _ ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h4 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
    have h5 : sc.T ^ (8 : ℕ) < sc.T ^ (8 : ℕ) :=
      calc sc.T ^ (8 : ℕ) = x ^ (243 : ℕ) := h_le_3716.symm
        _ < 2 ^ (243 : ℕ) := h1
        _ ≤ 10 ^ 5000 := h3
        _ ≤ sc.T := h4
        _ ≤ sc.T ^ (8 : ℕ) := h2
    exact lt_irrefl _ h5
  have integral_polynomial_hypothesis_of_aux_conditions : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = x * prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by
    unfold prime_power_residue_family_condition.neg_mul_error_bound
    rw [hx, ← Real.rpow_add adj_101]
    norm_num
  have h3 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 3 := by unfold prime_power_residue_family_condition.neg_mul_error_bound; positivity
  rw [integral_polynomial_hypothesis_of_aux_conditions]
  nlinarith

end ExtendedRiemannHypothesis_1.ModularSum_1
