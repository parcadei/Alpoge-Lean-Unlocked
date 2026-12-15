module
public import P.BilinearOperationBound_M26065
public import P.LogModuliScaleEstimate_M34453
public import P.InvariantFamilyComparison_M94936
public import P.InvariantPairEstimate_M07945
public import P.ExistsUniformPairApproximationBound_M60352
public import P.SiegelUniformizationFstOfProd_M67785
public import P.UniformizationOfBijectiveAction_M14048
public import P.FiniteIndexBoundsMono_M22007

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.Full_1.FiniteSetMeasure_8

theorem le_rpow_inv_of_pow_le {a T : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T) {N : ℕ} (hN : N ≠ 0) (h : a ^ N ≤ T) :
    a ≤ T ^ (1 / (N : ℝ)) := by
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hT _) hN, ← Real.rpow_natCast (T ^ (1 / (N : ℝ))),
    ← Real.rpow_mul hT, one_div_mul_cancel (Nat.cast_ne_zero.2 hN), Real.rpow_one]
  exact h

theorem sqrt_mul_sq_le_mul {n D : ℝ} (hn : 1 ≤ n) (hD : 0 ≤ D) : Real.sqrt (n * D ^ 2) ≤ n * D := by
  have h0 : 0 ≤ n * D ^ 2 * (n - 1) := mul_nonneg (mul_nonneg (by linarith) (sq_nonneg D)) (by linarith)
  calc Real.sqrt (n * D ^ 2) ≤ Real.sqrt ((n * D) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    _ = n * D := Real.sqrt_sq (mul_nonneg (by linarith) hD)

theorem quadratic_mul_neg_third_le {T r : ℝ} (hT : 1 ≤ T) (hr : 0 ≤ r) (hx : r + 100 ≤ T ^ (1 / 1000 : ℝ)) :
    18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ T ^ (-(1 / 243 : ℝ)) := by
  have adj_101 : 0 < T := by linarith
  have hx3 : (T ^ (1 / 1000 : ℝ)) ^ 3 = T ^ (3 / 1000 : ℝ) := by
    rw [← Real.rpow_natCast (T ^ (1 / 1000 : ℝ)) 3, ← Real.rpow_mul adj_101.le]
    norm_num
  have hle : 18 * (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 := by
    have h1 : (r + 1) ^ 2 ≤ (T ^ (1 / 1000 : ℝ)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc 18 * (r + 1) ^ 2 ≤ T ^ (1 / 1000 : ℝ) * (T ^ (1 / 1000 : ℝ)) ^ 2 :=
          mul_le_mul (by linarith) h1 (by positivity) (by linarith)
      _ = (T ^ (1 / 1000 : ℝ)) ^ 3 := by ring
  calc 18 * (r + 1) ^ 2 * T ^ (-(1 / 3 : ℝ)) ≤ (T ^ (1 / 1000 : ℝ)) ^ 3 * T ^ (-(1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg adj_101.le _)
    _ = T ^ ((3 / 1000 : ℝ) + -(1 / 3 : ℝ)) := by rw [hx3, ← Real.rpow_add adj_101]
    _ ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)

theorem absorb_scale_error {T β ϖ : ℝ} (hT : 1 ≤ T) (hx : 100 ≤ T ^ (1 / 1000 : ℝ)) (hβ : T ≤ β) (hϖ : 2 / 5 * β ≤ ϖ) :
    3 * (4 * (2 * T ^ (-(1 / 243 : ℝ))) + 20 * T ^ (-(1 / 243 : ℝ)) + 100 / ϖ) ≤ 20 * T ^ (-(1 / 729 : ℝ)) := by
  have adj_101 : 0 < T := by linarith
  have h5 : 0 ≤ T ^ (-(1 / 243 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have abv_100 : 0 ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_nonneg adj_101.le _
  have h1 : 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (-(1 / 729 : ℝ)) := by
    calc 84 * T ^ (-(1 / 243 : ℝ)) ≤ T ^ (1 / 1000 : ℝ) * T ^ (-(1 / 243 : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) h5
      _ = T ^ ((1 / 1000 : ℝ) + -(1 / 243 : ℝ)) := (Real.rpow_add adj_101 _ _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have h_ne_zero_1094 : 0 < ϖ := by linarith
  have h2 : 3 * (100 / ϖ) ≤ 750 / T := by
    rw [← mul_div_assoc, div_le_div_iff₀ h_ne_zero_1094 adj_101]
    linarith
  have h3 : 750 / T ≤ T ^ (-(1 / 729 : ℝ)) := by
    have hxx : T ^ (1 / 1000 : ℝ) * T ^ (1 / 1000 : ℝ) = T ^ (2 / 1000 : ℝ) := by
      rw [← Real.rpow_add adj_101]
      norm_num
    calc 750 / T ≤ T ^ (2 / 1000 : ℝ) / T := by
          rw [div_le_div_iff_of_pos_right adj_101, ← hxx]
          nlinarith
      _ = T ^ ((2 / 1000 : ℝ) - 1) := (Real.rpow_sub_one adj_101.ne' _).symm
      _ ≤ T ^ (-(1 / 729 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  generalize 100 / ϖ = A at h2 ⊢
  generalize 750 / T = B at h2 h3
  linarith

end ExtendedRiemannHypothesis_1.Full_1.FiniteSetMeasure_8

namespace ExtendedRiemannHypothesis_1.Full_1.ResidueWeights
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData

set_option maxHeartbeats 800000 in
theorem paired_large_modulus_bound {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} (hT : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) {r : ℕ}
    (hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ))
    {Q Q' q q' : ℕ} [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q']
    (h_loc_23378 : (q' : ℝ) * sc.T ^ 10 ≤ Q') (h_loc_1783 : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (h_loc_10235 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q)
    (h_loc_2990 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ))
    {a : ℕ → ℝ → ℝ≥0} {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (hab : ∀ α m μ, g' α m μ ≤ a m μ)
    (ExtendedLieSubalgebraData : ∀ α, w.InvariantPairApproximation sc Q (g' α)) (J : w.InvariantPairApproximation sc q a) (v : marked_geometric_fiber) (wed_100 : ∀ u : ℤ, v = some u → |u| ≤ 2) :
    Le combine_residue_families_1 (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 ExtendedLieSubalgebraData))
      (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => q) 0 fun _ => J))
      (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  classical
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hcard : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hcard]; linarith
  have h_le_646 : 0 ≤ Real.log (Q : ℝ) := Real.log_natCast_nonneg Q
  have h_le_5968 : 0 ≤ Real.log (Q' : ℝ) := Real.log_natCast_nonneg Q'
  have integral_base_eq : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ pol_110 (by norm_num)
  have hQq : (q : ℝ) * sc.T ^ 4 ≤ Q := le_trans (mul_le_mul_of_nonneg_left integral_base_eq (Nat.cast_nonneg _)) h_loc_1783
  have h_loc_21966 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_loc_6446 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hxx : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) = sc.T ^ ((1 / 1000 : ℝ) + 1 / 1000) :=
          (Real.rpow_add adj_101 _ _).symm
      _ ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  have h_le_335 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 1 := Real.rpow_nonneg adj_101.le _
  have he1 : prime_power_residue_family_condition.neg_mul_error_bound sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have h_le_2983 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
  have hc : ∀ α : Unit × Fin (r + 1), ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0 : ℝ≥0) : ℝ) ≤ r := fun α => by
    simp only [add_zero, NNReal.coe_natCast]
    exact_mod_cast Nat.sub_le _ _
  have h1 : ∀ α : Unit × Fin (r + 1), Le (prime_power_residue_family_condition.residue_shift_2 Q q)
      (Inv_100.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) (ExtendedLieSubalgebraData α).toEquivariantApproximation.toInv_100)
      (Inv_100.smul ((((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + 0)) J.toEquivariantApproximation.toInv_100) (r * prime_power_residue_family_condition.neg_mul_error_bound sc 1) := fun α =>
    FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (prime_power_residue_family_condition.residue_shift_bound (hab α) (ExtendedLieSubalgebraData α) J hQq hT h_loc_21966) _)
      (mul_le_mul_of_nonneg_right (hc α) h_le_335)
  have hpi : Le combine_residue_families_1 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 ExtendedLieSubalgebraData) (complex_period_condition.invariant_family_of_approximations (Q := fun _ => q) 0 fun _ => J)
      (Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2)) := FiniteIndexData.weighted_product_estimate_1 h1
  have hsq : Real.sqrt (∑ _α : Unit × Fin (r + 1), ((r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1) ^ 2) ≤ (r + 1) * (r * prime_power_residue_family_condition.neg_mul_error_bound sc 1) := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact FiniteSetMeasure_8.sqrt_mul_sq_le_mul (by linarith) (mul_nonneg hr0 h_le_335)
  have orbit_height := indexed_residue_family_bound hT (Φ := Unit) (r := r) 0 hnm (Q := fun _ => Q) (fun _ => h_loc_21966) ExtendedLieSubalgebraData
    (S := (r + 1) * Real.log Q) (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard])
  have hS : Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤ (r + 1) * Real.log Q := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, hcard]
  have exh_100 : Real.log (∏ _α : Unit × Fin (r + 1), (Q' : ℝ)) + Real.log (∏ _α : Unit × Fin (r + 1), (Q : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Real.log_pow, Real.log_pow, hcard]
    have h2 : ((r : ℝ) + 1) * (Real.log Q + Real.log Q') ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_loc_2990 (by linarith) (Real.rpow_nonneg adj_101.le _)
    have h3 : sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add adj_101]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    linarith
  have hq : ∀ _α _β : Unit × Fin (r + 1), (3 : ℝ) ^ r * (r + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := fun _ _ => by
    have h0 : (0 : ℝ) ≤ (q' : ℝ) * 3 ^ r * (r + 1) := by positivity
    calc (3 : ℝ) ^ r * (r + 1) * q' * sc.T ^ 4 = ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 4 := by ring
      _ ≤ ((q' : ℝ) * 3 ^ r * (r + 1)) * sc.T ^ 10 := mul_le_mul_of_nonneg_left integral_base_eq h0
      _ ≤ q := h_loc_10235
  have h_loc_576 := complex_period_condition.invariant_family_comparison (Q := fun _ => Q) (q := fun _ => q) (Q' := fun _ => Q') (q' := fun _ => q')
    hT v wed_100 0 (by simp only [NNReal.coe_zero, add_zero]; linarith) _ _ (FiniteIndexData.family_le_mono hpi hsq) orbit_height hS
    (fun _ => le_trans (mul_le_mul_of_nonneg_left integral_base_eq (Nat.cast_nonneg _)) h_loc_23378) hq exh_100 hnm
  refine FiniteIndexData.family_le_mono h_loc_576 ?_
  have h_le_7875 : ((r : ℝ) + 1) * Real.log Q ≤ sc.T := by
    have : ((r : ℝ) + 1) * Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) :=
      mul_le_mul (by linarith) h_loc_21966 h_le_646 (Real.rpow_nonneg adj_101.le _)
    linarith
  have hk : int_to_lex_product (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1 := by
    rw [he1]
    unfold int_to_lex_product
    have ha : (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_mul adj_101.le]
      exact Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have hb : sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-(2 / 3 : ℝ)) := by
      calc sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q) ≤ sc.T ^ (-3 : ℝ) * sc.T :=
            mul_le_mul_of_nonneg_left h_le_7875 (Real.rpow_nonneg adj_101.le _)
        _ = sc.T ^ ((-3 : ℝ) + 1) := by rw [Real.rpow_add adj_101, Real.rpow_one]
        _ ≤ sc.T ^ (-(2 / 3 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
    have h_le_7863 : (2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2 = 4 * sc.T ^ (-(2 / 3 : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast (sc.T ^ (-(1 / 3 : ℝ))) 2, ← Real.rpow_mul adj_101.le]
      norm_num
    have h2n : 0 ≤ 2 * sc.T ^ (-(1 / 3 : ℝ)) := mul_nonneg (by norm_num) (Real.rpow_nonneg adj_101.le _)
    calc Real.sqrt (3 * (sc.T ^ (-3 : ℝ)) ^ ((3 : ℝ) / 4) + sc.T ^ (-3 : ℝ) * (((r : ℝ) + 1) * Real.log Q))
        ≤ Real.sqrt ((2 * sc.T ^ (-(1 / 3 : ℝ))) ^ 2) := Real.sqrt_le_sqrt (by rw [h_le_7863]; linarith)
      _ = 2 * sc.T ^ (-(1 / 3 : ℝ)) := Real.sqrt_sq h2n
  have aev_102 : Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ r + 1 := by
    rw [hcard]
    calc Real.sqrt ((r : ℝ) + 1) ≤ Real.sqrt (((r : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = r + 1 := Real.sqrt_sq (by linarith)
  have a3 := FiniteSetMeasure_8.quadratic_mul_neg_third_le pol_110 hr0 hx
  rw [← he1, ← h_le_2983] at a3
  simp only [NNReal.coe_zero, add_zero]
  have a1 : (r : ℝ) * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * Real.sqrt (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤
      r * prime_power_residue_family_condition.neg_mul_error_bound sc 1 * (r + 1) := mul_le_mul_of_nonneg_left aev_102 (mul_nonneg hr0 h_le_335)
  have a2 : 8 * (r : ℝ) * int_to_lex_product (sc.T ^ (-3 : ℝ)) (((r : ℝ) + 1) * Real.log Q) ≤ 8 * r * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 1) :=
    mul_le_mul_of_nonneg_left hk (by positivity)
  nlinarith [mul_nonneg (mul_nonneg hr0 hr0) h_le_335, mul_nonneg hr0 h_le_335]

end ExtendedRiemannHypothesis_1.Full_1.ResidueWeights

namespace ExtendedRiemannHypothesis_1.Full_1
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter

set_option maxHeartbeats 800000 in
theorem exists_rank_split_scale_bound : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), FiniteMeasureScaleBounds c sc g →
    (g.β * sc.T) ^ c ≤ sc.G → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.G ^ c ≤ sc.ω.Λ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ r → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.tendsto_centered_value_log i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ R : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q Q' q q' : ℕ) [NeZero Q] [NeZero Q'] [NeZero q] [NeZero q'], (q' : ℝ) * sc.T ^ 10 ≤ Q' → (q : ℝ) * sc.T ^ 10 ≤ Q →
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) → Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) →
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' →
    ∀ (J₁ : ∀ α, w.InvariantPairApproximation sc Q (finite_ball_profile_2 g f r k α)) (CommutingMultiplicative : ∀ α, w.InvariantPairApproximation sc Q (indexed_ball_profile g f r m α))
      (J : w.InvariantPairApproximation sc q (ball_weight_sequence g f)),
      Le combine_residue_families_1 (invariant_approximation_family r k m J₁ CommutingMultiplicative Q' ϖ R) (modular_invariant_family r 0 J q' ϖ R) (20 * prime_power_residue_family_condition.neg_mul_error_bound sc 6) := by
  refine ⟨2000, ?_⟩
  intro w sc g h_loc_2635 h_arg_295 hT h_arg_6896 Θ r m k h_arg_1915 h_arg_4096 h_arg_11817 h_loc_3961 hΘ h_loc_18456 h_arg_5582 h_arg_6655 h_arg_6698 ϖ i₀ h_arg_393 hϖ f _hf h_arg_7118 R hR
    h_arg_3168 Q Q' q q' _ _ _ _ h_loc_23378 h_loc_1783 h_arg_834 h_loc_10235 h_loc_2990 h_loc_3603 hτ J₁ CommutingMultiplicative J
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : 0 < sc.T := by linarith
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_1350 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h := FiniteSetMeasure_8.le_rpow_inv_of_pow_le (pow_nonneg (by linarith : (0 : ℝ) ≤ Θ) 2) adj_101.le (N := 1000) (by norm_num)
      (by rw [← pow_mul]; exact h_loc_18456)
    simpa using h
  have hx : (r : ℝ) + 100 ≤ sc.T ^ (1 / 1000 : ℝ) := by nlinarith
  obtain ⟨-, hW⟩ := h_loc_2635
  unfold AdmissibleScale at hW
  obtain ⟨-, -, h_loc_22088, -⟩ := hW
  have hβ : sc.T ≤ g.β := le_trans (le_self_pow₀ pol_110 (by norm_num)) h_loc_22088
  have h_ne_zero_1094 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hϖ]
    have := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg i₀) g.inv_sq_pos.le)
    nlinarith [g.beta_condition]
  have h_loc_5338 : (0 : ℝ) < ϖ := by linarith [g.beta_condition]
  have h_lt_46 : (0 : ℝ≥0) < ϖ := NNReal.coe_pos.1 h_loc_5338
  have h_loc_22470 : sc.G ^ 2 ≤ (R : ℝ) / (ϖ : ℝ) := (le_div_iff₀ h_loc_5338).2 (by linarith)
  have h_le_5184 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)) h_loc_23378
  have h_le_232 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := le_trans hτ (mul_le_mul_of_nonneg_left h_le_5184 sc.tau_pos.le)
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by simp; linarith
  have h_loc_8932 : ∀ v : marked_geometric_fiber, ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := fun v => by cases v <;> norm_num [bounded_weighted_family_estimate]
  have h0 : ∀ v : marked_geometric_fiber, marked_fiber_weight_1 0 v = 0 := fun v => by cases v <;> simp [marked_fiber_weight_1]
  have h_le_2983 : 0 ≤ prime_power_residue_family_condition.neg_mul_error_bound sc 5 := Real.rpow_nonneg adj_101.le _
  have hE : ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0},
      (∀ α m μ, g' α m μ ≤ ball_weight_sequence g f m μ) → ∀ ExtendedLieSubalgebraData : ∀ α, w.InvariantPairApproximation sc Q (g' α),
      Le combine_residue_families_1 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 ExtendedLieSubalgebraData)))
        (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') v (marked_fiber_weight_1 0 v)
          (complex_period_condition.invariant_family_of_approximations (Q := fun _ => q) (marked_fiber_weight_1 0 v) fun _ => J))) (4 * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5)) := by
    intro v wed_100 g' hab ExtendedLieSubalgebraData
    rw [h0 v]
    refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (ResidueWeights.paired_large_modulus_bound hT hx h_loc_23378 h_loc_1783 h_loc_10235 h_loc_2990 hab ExtendedLieSubalgebraData J v wed_100) _) ?_
    exact mul_le_mul_of_nonneg_right (h_loc_8932 v) (by linarith)
  have hIs : ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) → ∀ {g' : Unit × Fin (r + 1) → ℕ → ℝ → ℝ≥0}
      (ExtendedLieSubalgebraData : ∀ α, w.InvariantPairApproximation sc Q (g' α)),
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => Q') v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ => Q) 0 ExtendedLieSubalgebraData)))
        ((R : ℝ) / (ϖ : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro v wed_100 g' ExtendedLieSubalgebraData
    refine CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate (Q' := fun _ => Q') hT v wed_100 0 (bounded_weighted_family_estimate v) ?_ ExtendedLieSubalgebraData (fun _ => h_le_232)
      (fun _ => h_loc_2990) hnm) h_loc_22470
    have := h_loc_8932 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_loc_1519 : ∀ v : marked_geometric_fiber, (∀ u : ℤ, v = some u → |u| ≤ 2) →
      FiniteIndexData.wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : Unit × Fin (r + 1) => q') v (marked_fiber_weight_1 0 v)
          (complex_period_condition.invariant_family_of_approximations (Q := fun _ => q) (marked_fiber_weight_1 0 v) fun _ => J))) ((R : ℝ) / (ϖ : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
    intro v wed_100
    rw [h0 v]
    refine CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono (complex_period_condition.invariant_pair_estimate (Q' := fun _ => q') hT v wed_100 0 (bounded_weighted_family_estimate v) ?_ (fun _ => J)
      (fun _ => hτ) (fun _ => h_loc_3603) hnm) h_loc_22470
    have := h_loc_8932 v
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have hei_109 : ∀ α m' μ, finite_ball_profile_2 g f r k α m' μ ≤ ball_weight_sequence g f m' μ := fun α m' μ => by
    unfold finite_ball_profile_2; split_ifs <;> simp
  have h_loc_13721 : ∀ α m' μ, indexed_ball_profile g f r m α m' μ ≤ ball_weight_sequence g f m' μ := fun α m' μ => by
    unfold indexed_ball_profile; split_ifs <;> simp
  have par_101 : ∀ u : ℤ, (some (-2) : marked_geometric_fiber) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hm1 : ∀ u : ℤ, (some (-1) : marked_geometric_fiber) = some u → |u| ≤ 2 := fun u hu => by
    obtain rfl := Option.some.inj hu; norm_num
  have hinf : ∀ u : ℤ, (none : marked_geometric_fiber) = some u → |u| ≤ 2 := fun u hu => by simp at hu
  have exists_ad_nilpotent_eigenvector_of_row_pairings : FiniteIndexData.lattice_point_condition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by decide, fun v => by simp⟩
  unfold invariant_approximation_family modular_invariant_family siegel_family_average
  refine FiniteIndexData.family_le_mono (FiniteIndexData.le_smul (FiniteIndexData.indexed_action_comparison zero_one_two_injective exists_ad_nilpotent_eigenvector_of_row_pairings (by norm_num) h_lt_46 (δ := 4 * (2 * prime_power_residue_family_condition.neg_mul_error_bound sc 5))
    (o := prime_power_residue_family_condition.neg_mul_error_bound sc 5) ?_ ?_ ?_) 3) ?_
  · intro i
    fin_cases i
    · exact hE none hinf h_loc_13721 CommutingMultiplicative
    · exact hE (some (-2)) par_101 hei_109 J₁
    · exact hE (some (-1)) hm1 hei_109 J₁
  · intro i
    fin_cases i
    · exact hIs none hinf CommutingMultiplicative
    · exact hIs (some (-2)) par_101 J₁
    · exact hIs (some (-1)) hm1 J₁
  · intro i
    fin_cases i
    · exact h_loc_1519 none hinf
    · exact h_loc_1519 (some (-2)) par_101
    · exact h_loc_1519 (some (-1)) hm1
  · have hF := FiniteSetMeasure_8.absorb_scale_error pol_110 (by linarith) hβ h_ne_zero_1094
    have h_loc_12676 : prime_power_residue_family_condition.neg_mul_error_bound sc 5 = sc.T ^ (-(1 / 243 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
    have h_le_2425 : prime_power_residue_family_condition.neg_mul_error_bound sc 6 = sc.T ^ (-(1 / 729 : ℝ)) := by rw [prime_power_residue_family_condition.neg_mul_error_bound]; norm_num
    rw [← h_loc_12676, ← h_le_2425] at hF
    push_cast
    linarith

end ExtendedRiemannHypothesis_1.Full_1

