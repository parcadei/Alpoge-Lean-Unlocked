module

public import P.CubicSplittingHeightData_M17872
public import P.RationalMatrixAlgebraConditions_M91135
public import P.PrimeUltrascaleBounds_M93821
public import P.LowerScaleLeHeight_M69977

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.FiniteRestriction

set_option maxHeartbeats 800000 in
theorem exists_uniform_endpoint_scale_exponent : ∀ c' : ℕ, ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ}
    {lo U zc Θ : ℝ} {σ Pl h_arg_11590 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_arg_11590]
    [Nonempty σ] {e : endpoint_order_condition Pl h_arg_11590 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} (hH : CubicSplittingHeightData sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    RationalMatrixAlgebraConditions c Θ sc h η (Fintype.card σ) → finite_ball_condition w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) → 1 ≤ Hn →
    ∃ (g : FiniteSetWithZeroAndFinset) (Q : σ → ℕ) (_ : ∀ α, NeZero (Q α)), g.β = h ∧ g.η = η ∧ FiniteMeasureScaleBounds c' sc g ∧
      (g.β * sc.T) ^ c' ≤ sc.G ∧
      BlockNormalForm.PrimeUltrascaleBounds c' sc g e (root_window_weight h η (root_certificate_family A f)) m 0 k₁.toNat 5 q Q
        (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) ∧
      (∀ α, lo ≤ Real.log (Q α) ∧ Real.log (Q α) ≤ U ∧
        ∀ z : ℝ, (∀ α', Real.log (q α') ≤ z) → Real.log (Q α) ≤ z + Real.log Hn + 10 * Θ) ∧
      ∀ α, Nonempty (w.InvariantPairApproximation sc (Q α) (root_window_weight h η (root_certificate_family A f) α)) := by
  intro c'
  refine ⟨c' + 1, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc Θ σ Pl h_arg_11590 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t hH h_le_4956 hSup h_loc_441 hlo
    hU hUT h_le_6175
  classical
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : 0 < sc.T := by linarith
  have pol_110 : 1 ≤ sc.T := by linarith
  have hme_102 : 1 ≤ sc.T ^ (c' + 1) := one_le_pow₀ pol_110
  have h_le_3732 : 1 ≤ h := hme_102.trans h_le_4956.cubic_splitting_bound
  have log_height_linear_family : 0 < h := by linarith
  have h_loc_16353 : 1 ≤ h * sc.T := by nlinarith
  have h_le_5037 : 0 ≤ Real.log sc.T := Real.log_nonneg pol_110
  have hΘ : Real.log sc.T ≤ Θ := h_le_4956.scaled_log_sq_le
  have h_le_3767 : 0 ≤ Θ := h_le_5037.trans hΘ
  have h_loc_24559 : (h * sc.T) ^ (c' + 1) ≤ sc.lo := h_le_4956.lower_scale_ge
  have h_le_6454 : 1 ≤ sc.Y := ((one_le_pow₀ h_loc_16353).trans h_loc_24559).trans (lower_scale_le_height sc)
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_le_2736 : (c' : ℝ) * Real.log (h * sc.T) ≤ Θ := by
    have h1 : ((c' + 1 : ℕ) : ℝ) * Real.log (h * sc.T) ≤ Real.log sc.Y := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) (h_loc_24559.trans (lower_scale_le_height sc))
    have h2 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_loc_16353
    push_cast at h1
    nlinarith [h_le_4956.log_scale_bound_1]
  have ten_101 : (h * sc.T) ^ c' ≤ Real.exp Θ := by
    calc (h * sc.T) ^ c' = Real.exp (c' * Real.log (h * sc.T)) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_le_2736
  have h_loc_13118 : sc.Y ^ sc.n ≤ Real.exp Θ := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (by positivity)]
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 h_le_4956.log_scale_1
  have h_loc_8922 : sc.T ^ (1 / 100 : ℝ) ≤ Real.exp Θ := by
    rw [Real.rpow_def_of_pos adj_101]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h_loc_17865 : sc.T ≤ Real.exp Θ := by
    calc sc.T = Real.exp (Real.log sc.T) := (Real.exp_log adj_101).symm
      _ ≤ Real.exp Θ := Real.exp_le_exp.2 hΘ
  have h_loc_9582 : (8 : ℝ) ≤ Real.exp Θ := by linarith
  have h_le_4973 : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow pol_110 (by norm_num)
  have hr : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have tangent_size_one_of_height_axioms : ∀ α, (1 : ℝ) ≤ q α := fun α => by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (q α))
  have h_loc_3603 : ∀ α, 0 ≤ Real.log (q α) := fun α => Real.log_nonneg (tangent_size_one_of_height_axioms α)
  have h_loc_6340 : 0 ≤ ((c' + 1 : ℕ) : ℝ) * Real.log sc.T := mul_nonneg (Nat.cast_nonneg _) h_le_5037
  have h_le_6036 : Real.log Hn ≤ U := by
    have := hU α₀
    have := h_loc_3603 α₀
    linarith
  have hUle : U ≤ sc.T ^ (1 / 1000 : ℝ) - 30 * Real.log sc.T := by linarith
  have h_loc_18716 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T / 100 := by
    have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
      have h3 : (2 : ℝ) ^ (1000 : ℕ) ≤ sc.T := le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 1000).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 1000 ≤ 5000))) h_le_4956.exists_small_power_specialization.1
      calc (2 : ℝ) = ((2 : ℝ) ^ (1000 : ℕ)) ^ (1 / 1000 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    have hTs : sc.T = (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
    have hs0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    generalize sc.T ^ (1 / 1000 : ℝ) = s at h2 hTs hs0 ⊢
    rw [hTs]
    have h4 : s * 100 ≤ s ^ 1000 := by
      have h5 : (100 : ℝ) ≤ 2 ^ 999 := by
        calc (100 : ℝ) ≤ 2 ^ 7 := by norm_num
          _ ≤ 2 ^ 999 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      calc s * 100 ≤ s * 2 ^ 999 := by gcongr
        _ ≤ s * s ^ 999 := by gcongr
        _ = s ^ 1000 := by ring
    linarith
  obtain ⟨H, h_arg_11003⟩ : ∃ H : ℝ, H = Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := ⟨_, rfl⟩
  have h_loc_2318 : (0 : ℝ) ≤ (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) := Nat.cast_nonneg _
  have hfl : (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := Nat.floor_le (by positivity)
  have hle_101 : 1 ≤ H := by rw [h_arg_11003]; linarith
  have h_le_121 : H ≤ 2 * Hn * sc.T ^ (1 / 100 : ℝ) := by rw [h_arg_11003]; nlinarith
  have h_le_6254 : Real.log H ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 : Real.log H ≤ Real.log 2 + Real.log Hn + (1 / 100) * Real.log sc.T := by
      calc Real.log H ≤ Real.log (2 * Hn * sc.T ^ (1 / 100 : ℝ)) := Real.log_le_log (by linarith) h_le_121
        _ = _ := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
            Real.log_rpow adj_101]
    have h2 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) (by linarith)
    linarith
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℕ, E = ⌈H * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have hp1 : 1 ≤ (h * sc.T) ^ c' := one_le_pow₀ h_loc_16353
  have hB1 : 1 ≤ H * (h * sc.T) ^ c' := one_le_mul_of_one_le_of_one_le hle_101 hp1
  have number_field_polynomial_4 : H * (h * sc.T) ^ c' ≤ E := by rw [h_loc_18443]; exact Nat.le_ceil _
  have double_block_equiv_1 : (E : ℝ) ≤ 2 * (H * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ H * (h * sc.T) ^ c')
    rw [h_loc_18443]
    linarith
  have h_le_4664 : (E : ℝ) ≤ 4 * Hn * (Real.exp Θ * Real.exp Θ) := by
    have h1 : H * (h * sc.T) ^ c' ≤ (2 * Hn * Real.exp Θ) * Real.exp Θ := by
      refine mul_le_mul (h_le_121.trans ?_) ten_101 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left h_loc_8922 (by linarith)
    linarith
  obtain ⟨M, h_arg_5284⟩ : ∃ M : ℕ, M = ⌈Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c'⌉₊ := ⟨_, rfl⟩
  have h_loc_6085 : 1 ≤ Real.exp (max lo 0) := Real.one_le_exp (le_max_right _ _)
  have h_le_4706 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ h_le_6454
  have submodule_independence : 1 ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_loc_6085 h_le_4706) hp1
  have hM1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ M := by rw [h_arg_5284]; exact Nat.le_ceil _
  have hM2 : (M : ℝ) ≤ 2 * (Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c') := by
    have h1 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c')
    rw [h_arg_5284]
    linarith
  have h_le_5587 : (M : ℝ) ≤ 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) := by
    have h1 : Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' ≤
        Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ :=
      mul_le_mul (mul_le_mul (Real.exp_le_exp.2 (max_le hlo (by linarith))) h_loc_13118 (by positivity)
        (by positivity)) ten_101 (by positivity) (by positivity)
    linarith
  have h_le_3760 : (1 : ℝ) ≤ E := hB1.trans number_field_polynomial_4
  have h_le_546 : 1 ≤ E := by exact_mod_cast h_le_3760
  have h_loc_5528 : (1 : ℝ) ≤ M := submodule_independence.trans hM1
  have h_le_4356 : 1 ≤ M := by exact_mod_cast h_loc_5528
  obtain ⟨F, h_loc_13165⟩ : ∃ F : σ → ℕ, F = fun α => if e.torus_realization_condition α then E else 1 := ⟨_, rfl⟩
  have dimension_eq : ∀ α, 1 ≤ F α := fun α => by rw [h_loc_13165]; dsimp only; split_ifs <;> omega
  have hFE : ∀ α, F α ≤ E := fun α => by rw [h_loc_13165]; dsimp only; split_ifs <;> omega
  have h_loc_1691 : ∀ π, F (e.up π) = E := fun π => by
    have hu : e.torus_realization_condition (e.up π) := ⟨π, rfl⟩
    rw [h_loc_13165]; simp [hu]
  have h_loc_5434 : ∀ π, F (e.lo π) = 1 := fun π => by
    have hn : ¬ e.torus_realization_condition (e.lo π) := by
      rintro ⟨π', h'⟩
      simp [endpoint_order_condition.up, endpoint_order_condition.lo] at h'
    rw [h_loc_13165]; simp [hn]
  have h_loc_16468 : ∀ α, (1 : ℝ) ≤ F α := fun α => by exact_mod_cast dimension_eq α
  have h_loc_14043 : ∀ α, (F α : ℝ) ≤ E := fun α => by exact_mod_cast hFE α
  obtain ⟨Q, h_loc_22225⟩ : ∃ Q : σ → ℕ, Q = fun α => q α * M * F α := ⟨_, rfl⟩
  have one_sub_commutes_ad : ∀ α, (Q α : ℝ) = q α * M * F α := fun α => by rw [h_loc_22225]; push_cast; ring
  have h_loc_6374 : ∀ α, NeZero (Q α) := fun α => ⟨by
    rw [h_loc_22225]
    exact Nat.mul_ne_zero (Nat.mul_ne_zero (NeZero.ne _) (by omega)) (by have := dimension_eq α; omega)⟩
  have h_loc_2104 : ∀ α, (M : ℝ) ≤ Q α := fun α => by
    rw [one_sub_commutes_ad]
    calc (M : ℝ) = 1 * M * 1 := by ring
      _ ≤ q α * M * F α :=
        mul_le_mul (mul_le_mul_of_nonneg_right (tangent_size_one_of_height_axioms α) (Nat.cast_nonneg M)) (h_loc_16468 α) zero_le_one
          (by positivity)
  have h_lt_421 : ∀ α, (0 : ℝ) < Q α := fun α => by linarith [h_loc_2104 α]
  have h_loc_22335 : ∀ α, Real.log (Q α) ≤ Real.log (q α) + Real.log Hn + 8 * Θ := by
    intro α
    have hb : (Q α : ℝ) ≤ q α * Hn * Real.exp (8 * Θ) := by
      rw [one_sub_commutes_ad]
      have h1 : (M : ℝ) * F α ≤
          2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) :=
        mul_le_mul h_le_5587 ((h_loc_14043 α).trans h_le_4664) (by positivity) (by positivity)
      have h2 : Real.exp (8 * Θ) =
          Real.exp Θ * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) := by
        simp only [← Real.exp_add]; ring_nf
      have h0 : 0 ≤ Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ)) :=
        mul_nonneg (by linarith) (by positivity)
      have h3 : 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ)) ≤
          Hn * Real.exp (8 * Θ) := by
        rw [h2]
        calc 2 * (Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (4 * Hn * (Real.exp Θ * Real.exp Θ))
            = 8 * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) := by ring
          _ ≤ Real.exp Θ * (Hn * ((Real.exp (3 * Θ) * Real.exp Θ * Real.exp Θ) * (Real.exp Θ * Real.exp Θ))) :=
            mul_le_mul_of_nonneg_right h_loc_9582 h0
          _ = _ := by ring
      calc (q α : ℝ) * M * F α = q α * (M * F α) := by ring
        _ ≤ q α * (Hn * Real.exp (8 * Θ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h3) (by linarith [tangent_size_one_of_height_axioms α])
        _ = _ := by ring
    have tan_101 : (0 : ℝ) < q α := by linarith [tangent_size_one_of_height_axioms α]
    have h_loc_2032 : (0 : ℝ) < Hn := by linarith
    calc Real.log (Q α) ≤ Real.log (q α * Hn * Real.exp (8 * Θ)) := Real.log_le_log (h_lt_421 α) hb
      _ = _ := by
        rw [Real.log_mul (mul_pos tan_101 h_loc_2032).ne' (Real.exp_pos _).ne', Real.log_mul tan_101.ne' h_loc_2032.ne',
          Real.log_exp]
  have h_loc_3196 : ∀ α, Real.log (Q α) ≤ U := fun α => by linarith [h_loc_22335 α, hU α]
  have h_loc_8283 : ∀ α, max lo 0 ≤ Real.log (Q α) := fun α => by
    calc max lo 0 = Real.log (Real.exp (max lo 0)) := (Real.log_exp _).symm
      _ ≤ Real.log (Q α) := by
        refine Real.log_le_log (Real.exp_pos _) ?_
        have h1 : Real.exp (max lo 0) ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
          rw [mul_assoc]
          exact le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le h_le_4706 hp1)
        linarith [h_loc_2104 α]
  have h_loc_22704 : (50 : ℝ) ≤ Θ := by
    have h1 : (2 : ℝ) ^ (100 : ℕ) ≤ sc.T :=
      le_trans ((pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 10) 100).trans
        (pow_le_pow_right₀ (by norm_num) (by norm_num : 100 ≤ 5000))) h_le_4956.exists_small_power_specialization.1
    have h2 : Real.log ((2 : ℝ) ^ (100 : ℕ)) ≤ Real.log sc.T := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    have h3 := Real.log_two_gt_d9
    push_cast at h2
    linarith
  have hlt_103 : 0 < η := h_le_4956.inv_sq_pos
  have h_le_900 : η ≤ 1 / 50 := by
    have h1 := h_le_4956.scale_eq_4
    have h2 : Θ ^ (-((c' + 1 : ℕ) : ℝ)) = (Θ ^ (c' + 1))⁻¹ := by
      rw [Real.rpow_neg h_le_3767, Real.rpow_natCast]
    have h3 : Θ ≤ Θ ^ (c' + 1) := by
      calc Θ = Θ ^ 1 := (pow_one Θ).symm
        _ ≤ Θ ^ (c' + 1) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h2] at h1
    calc η ≤ (Θ ^ (c' + 1))⁻¹ := h1
      _ ≤ Θ⁻¹ := inv_anti₀ (by linarith) h3
      _ ≤ 1 / 50 := by rw [one_div]; exact inv_anti₀ (by norm_num) h_loc_22704
  have h_le_6030 : Real.exp ((k₁.toNat : ℕ) * η) ≤ 1.9 := by
    rcases le_or_gt 0 k₁ with hk | hk
    · have hc : ((k₁.toNat : ℕ) : ℝ) = (k₁ : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk
      rw [hc]
      exact hH.ratio
    · have hc : k₁.toNat = 0 := Int.toNat_eq_zero.2 hk.le
      rw [hc]
      norm_num
  have h_loc_12435 : ((k₁.toNat : ℕ) : ℝ) * η ≤ 1 := by
    have h1 := Real.add_one_le_exp (((k₁.toNat : ℕ) : ℝ) * η)
    linarith
  have h_loc_17807 : sc.T⁻¹ ≤ η := by
    calc sc.T⁻¹ = sc.T ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ ≤ η := h_le_4956.log_bound_6
  have h_le_363 : ((k₁.toNat : ℕ) : ℝ) ≤ sc.T := by
    have h1 : ((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹ ≤ 1 :=
      (mul_le_mul_of_nonneg_left h_loc_17807 (Nat.cast_nonneg _)).trans h_loc_12435
    calc ((k₁.toNat : ℕ) : ℝ) = (((k₁.toNat : ℕ) : ℝ) * sc.T⁻¹) * sc.T := by field_simp
      _ ≤ 1 * sc.T := mul_le_mul_of_nonneg_right h1 adj_101.le
      _ = sc.T := one_mul _
  have h_loc_11702 : sc.T ^ c' ≤ sc.T ^ (c' + 1) := pow_le_pow_right₀ pol_110 (Nat.le_succ c')
  have h_le_6505 : (h * sc.T) ^ c' ≤ (h * sc.T) ^ (c' + 1) := pow_le_pow_right₀ h_loc_16353 (Nat.le_succ c')
  have hinv : (sc.T ^ (c' + 1))⁻¹ ≤ (sc.T ^ c')⁻¹ := inv_anti₀ (by positivity) h_loc_11702
  subst h_arg_11003
  refine ⟨⟨h, η, k₁.toNat, log_height_linear_family, hlt_103, h_le_900⟩, Q, h_loc_6374, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨h_le_4956.linear_count_le_log_cube.trans hinv, h_le_4956.prime_estimate_identity⟩, h_le_363, h_le_6030.trans (by linarith), ?_, ?_, ?_, h_le_4956.valuation_identity, ?_,
      h_le_4956.scale_bounds_1⟩
    · exact (pow_le_pow_right₀ pol_110 (Nat.le_succ c')).trans h_le_4956.cubic_splitting_bound
    · exact h_le_6505.trans h_le_4956.lower_scale_ge
    · exact h_le_6505.trans h_le_4956.bound_trans_eq
    · intro P hP
      obtain ⟨p1, p2⟩ := h_le_4956.thin P hP
      refine ⟨p1, p2.trans ?_⟩
      exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · exact h_le_6505.trans h_le_4956.bound_eq_trans
  ·
    have h_loc_17165 : (sc.T ^ c' : ℝ) ≤ M := by
      have h1 : sc.T ^ c' ≤ (h * sc.T) ^ c' := pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_3732) c'
      have h2 : (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' :=
        le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h_loc_6085 h_le_4706)
      linarith
    refine ⟨by norm_num, by norm_num; linarith, by simp, ?_, hH.nat_abs_le_level_bound, fun α => (profile_bounded_and_le_one (hH.ok α)).1,
      fun α => (profile_bounded_and_le_one (hH.ok α)).2, fun α => ball_bound_concatenate_intervals (hH.ok α) hH.zero_le_zero_eq _ rfl rfl rfl,
      fun α j μ eva_108 => exists_index_of_profile_ne_zero (hH.ok α) hH.zero_le_zero_eq _ rfl rfl eva_108,
      endpoint_variation_estimate e hH.le_auxiliary_bound hH.generated_subring_le hH.energy_gap_le_perturbed_norm_sq, ?_, ?_, ?_, ?_, ?_, hle_101, h_le_6254, h_le_4956.step_bound.trans hr⟩
    · have h1 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) h_loc_22210
      push_cast
      linarith
    · intro α
      have h1 : (m : ℝ) * Real.log 5 + c' * Real.log sc.T ≤ Real.log (q α) := by
        have h2 := h_loc_441 α
        have h3 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
        push_cast at h2
        linarith
      calc ((5 : ℕ) : ℝ) ^ m * sc.T ^ c' = Real.exp (m * Real.log 5 + c' * Real.log sc.T) := by
            rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow, Real.exp_log (by positivity),
              Real.exp_log (by positivity)]
            norm_num
        _ ≤ Real.exp (Real.log (q α)) := Real.exp_le_exp.2 h1
        _ = q α := Real.exp_log (by linarith [tangent_size_one_of_height_axioms α])
    · intro α
      rw [one_sub_commutes_ad]
      calc (q α : ℝ) * sc.T ^ c' ≤ q α * M := mul_le_mul_of_nonneg_left h_loc_17165 (by positivity)
        _ ≤ q α * M * F α := le_mul_of_one_le_right (by positivity) (h_loc_16468 α)
    · intro α
      have h1 : sc.Y ^ sc.n * (h * sc.T) ^ c' ≤ Real.exp (max lo 0) * sc.Y ^ sc.n * (h * sc.T) ^ c' := by
        rw [mul_assoc]
        exact le_mul_of_one_le_left (by positivity) h_loc_6085
      dsimp only
      linarith [h_loc_2104 α]
    · intro α
      linarith [h_loc_3196 α]
    · intro π
      dsimp only
      rw [one_sub_commutes_ad, one_sub_commutes_ad, h_loc_1691, h_loc_5434]
      have h_loc_8304 : (q (e.lo π) : ℝ) ≤ q (e.up π) := by
        have h1 := hH.field_tower_derivation_property_of_uniformity π
        have h2 : (1 : ℝ) ≤ Hn * J := one_le_mul_of_one_le_of_one_le h_le_6175 (by linarith [hH.scale_power_mul_succ_le])
        have h3 := mul_le_mul_of_nonneg_right h2 (by linarith [tangent_size_one_of_height_axioms (e.lo π)] : (0 : ℝ) ≤ q (e.lo π))
        linarith
      push_cast
      calc (Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c' * 1 * (q (e.lo π) * M * 1)
          = ((Hn + (⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ)) * (h * sc.T) ^ c') * (q (e.lo π) * M) := by ring
        _ ≤ E * (q (e.up π) * M) :=
          mul_le_mul number_field_polynomial_4 (mul_le_mul_of_nonneg_right h_loc_8304 (by positivity)) (by positivity) (by positivity)
        _ = q (e.up π) * M * E := by ring
  · exact fun α => ⟨(le_max_left _ _).trans (h_loc_8283 α), h_loc_3196 α, fun z hz => by linarith [h_loc_22335 α, hz α]⟩
  · exact fun α => (hSup _ (hH.ok α)).1 (Q α) ((le_max_left _ _).trans (h_loc_8283 α)) (by linarith [h_loc_3196 α])

end ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.linear_form_valuation_bound
