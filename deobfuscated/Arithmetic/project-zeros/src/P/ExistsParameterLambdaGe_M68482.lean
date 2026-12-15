module

public import P.InvariantPairEstimate_M07945
public import P.UniformBoundOfGeneratedAlgebra_M34049
public import P.SiegelUniformizationCoordinate_M48199
public import P.IsRatSmul_M96174

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeDistribution_13

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.complex_period_condition

variable {w : com_125.FlatUltrafilterModel}

variable {Φ : Type} [Fintype Φ] [DecidableEq Φ] {r : ℕ} {Q : Φ × Fin (r + 1) → ℕ} [∀ α, NeZero (Q α)]

theorem exists_parameter_lambda_ge (L : ℝ) : ∃ ω : indexed_polynomial_family_parameter_condition, L ≤ ω.Λ := by
  set Λ : ℝ := max L 1 with hΛ
  have h_le_3902 : 0 < Λ := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (⌈Real.exp Λ⌉₊ + 7)
  have h_le_1056 : 7 ≤ p := by omega
  have hpe : Real.exp Λ ≤ p := by
    have h1 : Real.exp Λ ≤ (⌈Real.exp Λ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ((⌈Real.exp Λ⌉₊ : ℕ) : ℝ) ≤ p := by exact_mod_cast (by omega : ⌈Real.exp Λ⌉₊ ≤ p)
    linarith
  have exh_100 : Λ ≤ Real.log p := by
    rw [← Real.log_exp Λ]; exact Real.log_le_log (Real.exp_pos _) hpe
  let P : Nat.Primes := ⟨p, hpp⟩
  refine ⟨indexed_polynomial_family_parameter_condition.mk {P} (fun Q => if Q = P then 1 else 0) Λ h_le_3902 ?_ ?_ ?_ ?_ ?_, le_max_left _ _⟩
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    exact h_le_1056
  · intro Q
    split_ifs <;> norm_num
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    simp [hQ]
  · simp
  · intro Q hQ
    rw [Finset.mem_singleton] at hQ
    subst hQ
    simp only [↓reduceIte]
    rw [le_div_iff₀ h_le_3902, one_mul]
    exact exh_100

private theorem large_scale_parameter_bound (ω : indexed_polynomial_family_parameter_condition) {S R₀ B₀ : ℝ} {N : ℕ} (hS : 100 ≤ S) (hΛ : S ^ 10 ≤ ω.Λ)
    (hR₀ : 0 ≤ R₀) (hB₀ : 0 ≤ B₀) (hRS : R₀ ≤ S) (hBS : B₀ ≤ S) (h_loc_19003 : (N : ℝ) * (R₀ + 1 / S) ≤ S)
    (h_loc_1383 : (N : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤ S)
    {σ : Type} (u : σ → w.A.M.F) :
    ∀ l : List σ, l.length ≤ N → (∀ i ∈ l, IsRat w.d (u i) R₀ B₀) →
      ∃ z, IsRat w.d z (l.length * (R₀ + 1 / S))
          (l.length * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S)) ∧
        dist z ((l.map u).foldr (· ⊞₂ ·) 0) ≤ l.length * (1 / S) := by
  have hS0 : 0 < S := by linarith
  have prime_bound_le : 0 ≤ 1 / S := by positivity
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have exh_100 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_lt_341 : 0 ≤ R₀ + 1 / S := by linarith
  have h_ne_zero_173 : 0 ≤ B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by positivity
  intro l
  induction l with
  | nil =>
    intro _ _
    exact ⟨0, by simpa using IsRat.exists_bounded_local_ideal_expansion w.exists_bihomogeneous_coordinates, by simp⟩
  | cons a l ih =>
    intro hlen hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons] at hlen ⊢
    have hl' : ∀ i ∈ l, IsRat w.d (u i) R₀ B₀ := fun i hi => hl i (List.mem_cons_of_mem a hi)
    obtain ⟨z, hz, hd⟩ := ih (by omega) hl'
    have h_loc_9304 : (l.length : ℝ) + 1 ≤ N := by exact_mod_cast hlen
    have h_loc_16342 : (l.length : ℝ) * (R₀ + 1 / S) ≤ N * (R₀ + 1 / S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_lt_341
    have h_le_1965 : (l.length : ℝ) * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) ≤
        N * (B₀ + 10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S) :=
      mul_le_mul_of_nonneg_right (by linarith) h_ne_zero_173
    obtain ⟨z', hz', hd', -⟩ := uniform_bound_of_generated_algebra w.exists_bihomogeneous_coordinates ω hS le_rfl hδ1 hRS (h_loc_16342.trans h_loc_19003) hBS
      (h_le_1965.trans h_loc_1383) hΛ (hl a List.mem_cons_self) hz
    refine ⟨z', hz'.mono ?_ ?_, ?_⟩
    · push_cast; linarith
    · have key : 10 ^ 4 * (R₀ + l.length * (R₀ + 1 / S) + 1) * Real.log S ≤
          10 ^ 4 * (N * (R₀ + 1 / S) + R₀ + 1) * Real.log S := by
        apply mul_le_mul_of_nonneg_right _ exh_100; linarith
      push_cast; linarith
    · calc dist z' (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0)
          ≤ dist z' (u a ⊞₂ z) + dist (u a ⊞₂ z) (u a ⊞₂ (l.map u).foldr (· ⊞₂ ·) 0) := dist_triangle _ _ _
        _ ≤ 1 / S + (dist (u a) (u a) + dist z ((l.map u).foldr (· ⊞₂ ·) 0)) :=
          add_le_add hd' (dist_translate_scaled_sum _ _ _ _)
        _ ≤ ((l.length + 1 : ℕ) : ℝ) * (1 / S) := by push_cast; simp only [dist_self]; linarith

private theorem dist_fold_sum_le {σ : Type} (u v : σ → w.A.M.F) {e : ℝ} :
    ∀ l : List σ, (∀ i ∈ l, dist (u i) (v i) ≤ e) →
      dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) ≤ l.length * e := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons a l ih =>
    intro hl
    simp only [List.length_cons, List.map_cons, List.foldr_cons]
    have h1 := hl a List.mem_cons_self
    have h2 := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    calc _ ≤ dist (u a) (v a) + dist ((l.map u).foldr (· ⊞₂ ·) 0) ((l.map v).foldr (· ⊞₂ ·) 0) :=
          dist_translate_scaled_sum _ _ _ _
      _ ≤ ((l.length + 1 : ℕ) : ℝ) * e := by push_cast; linarith

private theorem sum_character_eq_foldr {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    prime_power_fiber_scaling_finset_sum s u = (s.toList.map u).foldr (· ⊞₂ ·) 0 := rfl

theorem modular_product_card_estimate {sc : RationalUltrascale} (aev_102 : prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc) (ρ₀ : ℝ≥0) (hρ : (r : ℝ) + ρ₀ ≤ sc.T ^ (1 / 1000 : ℝ))
    {g : Φ × Fin (r + 1) → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.InvariantPairApproximation sc (Q α) (g α))
    (hnm : (Fintype.card (Φ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) :
    FiniteIndexData.cartier_image_condition (ExtendedRiemannHypothesis_1.complex_period_condition.invariant_family_of_approximations ρ₀ J) (sc.T ^ (1 / 100 : ℝ) * sc.G) (sc.T ^ (1 / 100 : ℝ) * sc.G ^ 2) (2 / sc.T ^ 2) := by
  intro X hX
  obtain ⟨h_loc_434, -, h_loc_6344⟩ := aev_102
  set k : ℝ := sc.T ^ (1 / 1000 : ℝ) with hk
  set G : ℝ := sc.G with h_loc_7129
  set N : ℕ := Fintype.card (Φ × Fin (r + 1)) with h_loc_22791
  have adj_101 : 0 < sc.T := lt_of_lt_of_le (by norm_num) sc.hundred_le_thirtieth_power
  have matrix_comparison_of_local_data : 0 ≤ k := Real.rpow_nonneg adj_101.le _
  have h_mem_1604 : sc.T = k ^ 1000 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_22210 : sc.T ^ (1 / 100 : ℝ) = k ^ 10 := by
    rw [hk, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_le_7234 : (10 : ℝ) ^ 5 ≤ k := by
    have h := Real.rpow_le_rpow (by positivity) h_loc_434 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 1000 : ℝ) = 10 ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [h2] at h; exact h
  clear h_loc_434
  have val_151 : 1 ≤ k := le_trans (by norm_num) h_le_7234
  have h_mem_1543 : k ≤ sc.T := by rw [h_mem_1604]; exact le_self_pow₀ val_151 (by norm_num)
  have hle_120 : sc.T ≤ G := sc.cubic_splitting_bound
  have h_loc_213 : k ≤ G := h_mem_1543.trans hle_120
  have continuous_matrix_eq : 1 ≤ G := val_151.trans h_loc_213
  have hne_106 : 0 < G := by linarith
  have lie_103 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h_loc_2770 : ∀ α, siegel_uniformization_1 fun o => X o α := fun α => com_125.siegel_uniformization_coordinate_3 (X := fun α o => X o α) hX α
  choose y hy h_loc_14963 using fun α => (J α).approx _ (h_loc_2770 α)
  set c : Φ × Fin (r + 1) → ℝ≥0 := fun α => (((r - (α.2 : ℕ) : ℕ) : ℝ≥0) + ρ₀) with hc
  have h_loc_24255 : ∀ α, (c α : ℝ) ≤ k := fun α => by
    have : (((r - (α.2 : ℕ) : ℕ) : ℝ)) ≤ r := by exact_mod_cast Nat.sub_le _ _
    simp only [hc, NNReal.coe_add, NNReal.coe_natCast]
    linarith
  have hu : ∀ α, IsRat w.d (c α • y α) (k * G) (k * G) := fun α =>
    (IsRat.is_rat_smul (hy α) (c α)).mono (mul_le_mul_of_nonneg_right (h_loc_24255 α) hne_106.le)
      (mul_le_mul_of_nonneg_right (h_loc_24255 α) hne_106.le)
  have huv : ∀ α, dist (c α • y α) (c α • (J α).Y (fun o => X o α)) ≤ k * sc.e := fun α => by
    rw [Ari_102.MetricCone.dist_smul_smul_1]
    exact mul_le_mul (h_loc_24255 α) (h_loc_14963 α) dist_nonneg matrix_comparison_of_local_data
  set S : ℝ := k ^ 10 * G ^ 2 with hS
  have h_loc_10401 : (10 : ℝ) ^ 50 ≤ k ^ 10 := by
    have := pow_le_pow_left₀ (by norm_num) h_le_7234 10
    rw [← pow_mul] at this; exact this
  have differential_eq : G ≤ G ^ 2 := le_self_pow₀ continuous_matrix_eq two_ne_zero
  have hS1 : k ^ 10 ≤ S := by
    have := mul_le_mul_of_nonneg_left (one_le_pow₀ continuous_matrix_eq : (1 : ℝ) ≤ G ^ 2) (pow_nonneg matrix_comparison_of_local_data 10)
    rw [hS]; linarith
  have h_loc_2220 : 100 ≤ S := le_trans (by norm_num) (h_loc_10401.trans hS1)
  have hS0 : 0 < S := by linarith
  have hδ1 : 1 / S ≤ 1 := by rw [div_le_one hS0]; linarith
  have prime_bound_le : 0 ≤ 1 / S := by positivity
  have he0 := sc.ramification_index_pos
  have h_le_4145 : sc.e * sc.T ≤ 1 := (le_div_iff₀ adj_101).1 sc.linear_count_le_log_cube
  have valuation_condition_of_analytic_hypotheses : k ^ 2 ≤ k ^ 10 := pow_le_pow_right₀ val_151 (by norm_num)
  have hlo_139 : (10 : ℝ) ^ 40 ≤ k ^ 8 := by
    have := pow_le_pow_left₀ (by norm_num) h_le_7234 8
    rw [← pow_mul] at this; exact this
  have h_loc_4624 : 2 * k ^ 2 ≤ k ^ 10 := by
    have e1 : k ^ 10 = k ^ 8 * k ^ 2 := by ring
    have := mul_le_mul_of_nonneg_right hlo_139 (pow_nonneg matrix_comparison_of_local_data 2)
    rw [e1]; linarith [pow_nonneg matrix_comparison_of_local_data 2]
  have h_le_866 : 5 * 10 ^ 5 * k ^ 3 ≤ k ^ 10 := by
    have h_le_2910 : (10 : ℝ) ^ 35 ≤ k ^ 7 := by
      have := pow_le_pow_left₀ (by norm_num) h_le_7234 7
      rw [← pow_mul] at this; exact this
    have e1 : k ^ 10 = k ^ 7 * k ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right h_le_2910 (pow_nonneg matrix_comparison_of_local_data 3)
    rw [e1]; linarith [pow_nonneg matrix_comparison_of_local_data 3]
  have hΛ : S ^ 10 ≤ sc.ω.Λ := by
    have h_le_2525 : k ^ 5 ≤ sc.T := by rw [h_mem_1604]; exact pow_le_pow_right₀ val_151 (by norm_num)
    have pullback_vector_eq : k ^ 5 * sc.e ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h_le_2525 he0.le
      rw [mul_comm sc.T] at this; linarith
    have h_loc_10555 : G * k ^ 5 ≤ G / sc.e := by
      rw [le_div_iff₀ he0]
      calc G * k ^ 5 * sc.e = G * (k ^ 5 * sc.e) := by ring
        _ ≤ G * 1 := mul_le_mul_of_nonneg_left pullback_vector_eq hne_106.le
        _ = G := mul_one G
    calc S ^ 10 = (G * k ^ 5) ^ 20 := by rw [hS]; ring
      _ ≤ (G / sc.e) ^ 20 := pow_le_pow_left₀ (by positivity) h_loc_10555 20
      _ ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_le_5726 : 0 ≤ k * G := by positivity
  have hRS : k * G ≤ S := by
    rw [hS]; exact mul_le_mul (le_self_pow₀ val_151 (by norm_num)) differential_eq hne_106.le (pow_nonneg matrix_comparison_of_local_data 10)
  have hinner : (N : ℝ) * (k * G + 1 / S) ≤ 2 * k ^ 2 * G := by
    have h1 : k * G + 1 / S ≤ 2 * (k * G) := by
      have := one_le_mul_of_one_le_of_one_le val_151 continuous_matrix_eq
      linarith
    calc (N : ℝ) * (k * G + 1 / S) ≤ k * (2 * (k * G)) := mul_le_mul hnm h1 (by positivity) matrix_comparison_of_local_data
      _ = 2 * k ^ 2 * G := by ring
  have h_loc_9449 : (N : ℝ) * (k * G + 1 / S) ≤ k ^ 10 * G :=
    hinner.trans (mul_le_mul_of_nonneg_right h_loc_4624 hne_106.le)
  have h_loc_19003 : (N : ℝ) * (k * G + 1 / S) ≤ S :=
    h_loc_9449.trans (by rw [hS]; exact mul_le_mul_of_nonneg_left differential_eq (pow_nonneg matrix_comparison_of_local_data 10))
  have h_le_6265 : Real.log S ≤ 12 * G := by
    have h_loc_22808 : S ≤ G ^ 12 := by
      have := pow_le_pow_left₀ matrix_comparison_of_local_data h_loc_213 10
      calc S = k ^ 10 * G ^ 2 := hS
        _ ≤ G ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = G ^ 12 := by ring
    calc Real.log S ≤ Real.log (G ^ 12) := Real.log_le_log hS0 h_loc_22808
      _ = 12 * Real.log G := by rw [Real.log_pow]; norm_num
      _ ≤ 12 * G := by linarith [Real.log_le_sub_one_of_pos hne_106]
  have hle_124 : 0 ≤ Real.log S := Real.log_nonneg (by linarith)
  have h_le_1708 : (N : ℝ) * (k * G + 1 / S) + k * G + 1 ≤ 4 * k ^ 2 * G := by
    have h1 : k * G ≤ k ^ 2 * G := mul_le_mul_of_nonneg_right (le_self_pow₀ val_151 two_ne_zero) hne_106.le
    have h2 : 1 ≤ k ^ 2 * G := one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_151) continuous_matrix_eq
    linarith
  have h_loc_24104 : k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
      5 * 10 ^ 5 * k ^ 2 * G ^ 2 := by
    have h1 : 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S ≤
        10 ^ 4 * (4 * k ^ 2 * G) * (12 * G) :=
      mul_le_mul (by linarith) h_le_6265 hle_124 (by positivity)
    have h2 : k * G ≤ k ^ 2 * G ^ 2 :=
      mul_le_mul (le_self_pow₀ val_151 two_ne_zero) differential_eq hne_106.le (pow_nonneg matrix_comparison_of_local_data 2)
    have e1 : (10 : ℝ) ^ 4 * (4 * k ^ 2 * G) * (12 * G) = 480000 * (k ^ 2 * G ^ 2) := by ring
    have e2 : (5 : ℝ) * 10 ^ 5 * k ^ 2 * G ^ 2 = 500000 * (k ^ 2 * G ^ 2) := by ring
    rw [e2]; linarith
  have h_loc_1383 : (N : ℝ) * (k * G + 10 ^ 4 * ((N : ℝ) * (k * G + 1 / S) + k * G + 1) * Real.log S) ≤
      k ^ 10 * G ^ 2 := by
    calc _ ≤ k * (5 * 10 ^ 5 * k ^ 2 * G ^ 2) := mul_le_mul hnm h_loc_24104 (by positivity) matrix_comparison_of_local_data
      _ = 5 * 10 ^ 5 * k ^ 3 * G ^ 2 := by ring
      _ ≤ k ^ 10 * G ^ 2 := mul_le_mul_of_nonneg_right h_le_866 (by positivity)
  have hlen : (Finset.univ : Finset (Φ × Fin (r + 1))).toList.length = N := by
    rw [Finset.length_toList, Finset.card_univ]
  obtain ⟨z, hz, h_diff_64⟩ := large_scale_parameter_bound sc.ω h_loc_2220 hΛ h_le_5726 h_le_5726 hRS hRS h_loc_19003 h_loc_1383 (fun α => c α • y α)
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList hlen.le (fun i _ => hu i)
  have h_loc_17015 := dist_fold_sum_le (fun α => c α • y α) (fun α => c α • (J α).Y (fun o => X o α))
    (Finset.univ : Finset (Φ × Fin (r + 1))).toList (fun i _ => huv i)
  rw [hlen] at hz h_diff_64 h_loc_17015
  have hY : (ExtendedRiemannHypothesis_1.complex_period_condition.invariant_family_of_approximations ρ₀ J).Y X =
      ((Finset.univ : Finset (Φ × Fin (r + 1))).toList.map
        (fun α => c α • (J α).Y (fun o => X o α))).foldr (· ⊞₂ ·) 0 := rfl
  refine ⟨z, hz.mono ?_ ?_, ?_⟩
  · rw [h_loc_22210]; exact h_loc_9449
  · rw [h_loc_22210]; exact h_loc_1383
  · rw [hY]
    refine (dist_triangle _ _ _).trans ((add_le_add h_diff_64 h_loc_17015).trans ?_)
    have h_le_7694 : sc.e * sc.T ^ 20 ≤ 1 := by
      have h := h_loc_6344
      rw [Real.rpow_neg adj_101.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
      have h_loc_19907 : 0 < sc.T ^ 20 := by positivity
      calc sc.e * sc.T ^ 20 ≤ (sc.T ^ 20)⁻¹ * sc.T ^ 20 := mul_le_mul_of_nonneg_right h h_loc_19907.le
        _ = 1 := inv_mul_cancel₀ h_loc_19907.ne'
    have pol_110 : 1 ≤ sc.T := le_trans (by norm_num) sc.hundred_le_thirtieth_power
    have hA : (N : ℝ) * (1 / S) * sc.T ^ 2 ≤ 1 := by
      have h_le_8129 : sc.T ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ adj_101.le hle_120 2
      have h_loc_17465 : (N : ℝ) * sc.T ^ 2 ≤ k * G ^ 2 := mul_le_mul hnm h_le_8129 (by positivity) matrix_comparison_of_local_data
      have h_mem_802 : k * G ^ 2 ≤ S := by
        rw [hS]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ val_151 (by norm_num)) (by positivity)
      calc (N : ℝ) * (1 / S) * sc.T ^ 2 = (N * sc.T ^ 2) / S := by ring
        _ ≤ S / S := div_le_div_of_nonneg_right (h_loc_17465.trans h_mem_802) hS0.le
        _ = 1 := div_self hS0.ne'
    have hB : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ 1 := by
      have h_le_5734 : k ^ 2 ≤ sc.T := by rw [h_mem_1604]; exact pow_le_pow_right₀ val_151 (by norm_num)
      have h1 : (N : ℝ) * (k * sc.e) * sc.T ^ 2 ≤ k ^ 2 * sc.e * sc.T ^ 2 := by
        have := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hnm (by positivity : (0 : ℝ) ≤ k * sc.e))
          (by positivity : (0 : ℝ) ≤ sc.T ^ 2)
        calc _ ≤ k * (k * sc.e) * sc.T ^ 2 := this
          _ = _ := by ring
      have h2 : k ^ 2 * sc.e * sc.T ^ 2 ≤ sc.e * sc.T ^ 3 := by
        have := mul_le_mul_of_nonneg_right h_le_5734 (by positivity : (0 : ℝ) ≤ sc.e * sc.T ^ 2)
        calc k ^ 2 * sc.e * sc.T ^ 2 = k ^ 2 * (sc.e * sc.T ^ 2) := by ring
          _ ≤ sc.T * (sc.e * sc.T ^ 2) := this
          _ = _ := by ring
      have h3 : sc.e * sc.T ^ 3 ≤ sc.e * sc.T ^ 20 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ pol_110 (by norm_num)) he0.le
      linarith
    rw [le_div_iff₀ (by positivity), add_mul]
    linarith

end ExtendedRiemannHypothesis_1.PrimeDistribution_13

