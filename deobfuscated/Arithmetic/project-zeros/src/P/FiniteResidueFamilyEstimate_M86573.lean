module
public import P.EqZeroOfGridVanishing_M91130
public import P.ConcatenateEqFiniteBallProfile_M69944
public import P.SiegelScaleEstimate_M48164
public import P.TransformEqIffRestrictionEq_M82399
public import P.InvariantPairEstimate_M07945
public import P.UniformizationOfBijectiveAction_M14048
public import P.BoundedWeightedFamilyEstimate_M60266
public import P.FiniteIndexBoundsMono_M22007
public import P.SevenLeScale_M02033

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition ExtendedRiemannHypothesis_1.PrimeMeasureTheory

theorem finite_residue_family_estimate (hH : com_125.galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∀ BoundedProjectionData : ℕ, ∃ C₀ : ℕ, ∀ C : ℕ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (B x : ℝ) (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (h η ε Θ : ℝ) (m κ kl linear_approximation_filter N R : ℕ) [NeZero N],
    ∀ hS : ModularScaleParameters ce C c B x sc h η ε Θ m κ kl linear_approximation_filter N R,
    ∀ (e q : ℕ) [NeZero q], 3 * sc.n * Real.log sc.Y ≤ e * Real.log 2 →
      e * Real.log 2 ≤ 9 / 20 * sc.T ^ (1 / 1000 : ℝ) → (2 ^ e : ℝ) * 3 ^ m * (m + 1) * sc.T ^ 10 ≤ q →
      Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ (a : Fin κ → ℕ → ℝ → ℝ≥0), (∀ φ, com_125.profile_comparison sc.n (a φ) (a φ) ≤ sc.T) →
    ∀ J₀ : ∀ φ, w.InvariantPairApproximation sc q (a φ),
    ∀ 𝓔 : Finset (NormalizedWeightCoordinates κ m → ℤ), weight_encoding_condition BoundedProjectionData 𝓔 N →
      (N : ℝ) * (BoundedProjectionData : ℝ) ^ m * ((κ : ℝ) * m) ^ BoundedProjectionData * sc.T ^ 4 ≤ 2 ^ e →
    ∀ v : marked_geometric_fiber, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      wit_102 (Inv_100.smul (bounded_weighted_family_estimate v) (complex_period_condition.eval2_pderiv_sum_smul_map (fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) v 0 (complex_period_condition.invariant_family_of_approximations (Q := fun _ : NormalizedWeightCoordinates κ m => q) 0 fun α => J₀ α.1)))
        (((κ * ⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ : ℕ) : ℝ) / (nonnegative_scale_2 h : ℝ)) (prime_power_residue_family_condition.neg_mul_error_bound sc 5) := by
  refine ⟨0, fun ce _ BoundedProjectionData => ⟨0, fun C _ => ⟨3000, fun c hc => ?_⟩⟩⟩
  intro B x w sc h η ε Θ m κ kl linear_approximation_filter N R _ hS e q _ he1 intertwine_transformed_operator hq hlq a ha J₀ 𝓔 h_loc_20222 hN v wed_100
  have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [hS.hundred_le_theta]
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have theta_pow_le_scale_1 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h_le_1678 : Θ ^ (3000 : ℕ) ≤ sc.T := (pow_le_pow_right₀ h_le_5806 hc).trans hS.finite_family_condition_35
    have hr := Real.rpow_le_rpow (by positivity) h_le_1678 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    have he : (Θ ^ (3000 : ℕ)) ^ (1 / 1000 : ℝ) = Θ ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
      norm_num
    rw [he] at hr
    exact hr
  have hm : (m : ℝ) ≤ Θ := hS.log_eq
  have hκ : (κ : ℝ) ≤ Θ := hS.local_log_condition
  have h_loc_23247 : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases wed_100 with wed_100 | wed_100 | wed_100 <;> rw [wed_100] at hu <;> simp at hu <;> subst hu <;> norm_num
  have h_loc_8932 : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [bounded_weighted_family_estimate]
    | some _ => simp [bounded_weighted_family_estimate]; norm_num
  have hρ : ((bounded_weighted_family_estimate v : ℝ≥0) : ℝ) + m + ((0 : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have : (4 : ℝ) + Θ ≤ Θ ^ (3 : ℕ) := by
      have h1 : 2 * Θ ≤ Θ * Θ := by nlinarith [hS.hundred_le_theta]
      have h2 : Θ * Θ ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.hundred_le_theta]
      linarith [hS.hundred_le_theta]
    simp only [NNReal.coe_zero, add_zero]
    linarith
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith [sc.seven_le_scale]
  have log_height_linear_family : 0 < h := hS.hh
  have h_loc_16353 : 1 ≤ h * sc.T := by
    have h1 : 1 ≤ sc.T ^ c := one_le_pow₀ (by linarith [sc.hundred_le_thirtieth_power])
    have h2 : sc.T ^ c ≤ h := hS.exists_normal_closure_valuations.scale_pow_le_2
    nlinarith [sc.hundred_le_thirtieth_power]
  have h_le_4025 : 10 * h ≤ sc.Y := by
    have h1 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_loc_16353 (by omega)
    have h2 : (h * sc.T) ^ c ≤ sc.lo := hS.exists_normal_closure_valuations.lower_scale_ge
    have h3 : sc.lo ≤ sc.Y := sc.lower_scale_le_height
    nlinarith [sc.hundred_le_thirtieth_power]
  have h_le_5584 : sc.Y ^ (3 * sc.n) ≤ (2 : ℝ) ^ e := by
    have hl : Real.log (sc.Y ^ (3 * sc.n)) ≤ Real.log ((2 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).1 hl
  have hn1 : 1 ≤ sc.n := sc.one_le_parameter
  have ten_101 : sc.Y ^ sc.n * (10 * h) ≤ (2 : ℝ) ^ e := by
    have h_le_6678 : sc.Y ≤ sc.Y ^ (2 * sc.n) := le_self_pow₀ h_le_6454 (by omega)
    calc sc.Y ^ sc.n * (10 * h) ≤ sc.Y ^ sc.n * sc.Y ^ (2 * sc.n) := by
          gcongr
          exact h_le_4025.trans h_le_6678
      _ = sc.Y ^ (3 * sc.n) := by rw [← pow_add]; ring_nf
      _ ≤ (2 : ℝ) ^ e := h_le_5584
  have hτ : sc.T * h⁻¹ ≤ sc.τ := hS.exists_normal_closure_valuations.scale_mul_inv_le_tau
  have hQ' : ∀ α : NormalizedWeightCoordinates κ m, 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (((fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) α : ℕ) : ℝ) := by
    intro α
    push_cast
    calc 10 * sc.Y ^ sc.n * sc.T = (sc.T * h⁻¹) * (sc.Y ^ sc.n * (10 * h)) := by
          field_simp
      _ ≤ sc.τ * (2 : ℝ) ^ e := mul_le_mul hτ ten_101 (by positivity) sc.tau_pos.le
  have exh_100 : ∀ α : NormalizedWeightCoordinates κ m, Real.log (((fun _ : NormalizedWeightCoordinates κ m => q) α : ℕ) : ℝ) +
      Real.log (((fun _ : NormalizedWeightCoordinates κ m => 2 ^ e) α : ℕ) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro α
    push_cast
    rw [Real.log_pow]
    have := Real.rpow_nonneg adj_101.le (1 / 1000 : ℝ)
    linarith
  have hnm : (Fintype.card (Fin κ × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    have : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ ^ (3 : ℕ) := by
      have h_loc_8506 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
      have h1 : (κ : ℝ) * ((m : ℝ) + 1) ≤ Θ * (Θ + 1) :=
        mul_le_mul hκ (by linarith) (by positivity) (by linarith)
      have h2 : Θ * (Θ + 1) ≤ Θ ^ (3 : ℕ) := by
        rw [pow_succ, pow_two]
        nlinarith [hS.hundred_le_theta]
      linarith
    linarith
  have hE := complex_period_condition.invariant_pair_estimate (w := w) (Φ := Fin κ) (r := m) (Q := fun _ => q)
    (Q' := fun _ => 2 ^ e) hS.exists_small_power_specialization v h_loc_23247 0 (bounded_weighted_family_estimate v) hρ (g := fun α => a α.1) (fun α => J₀ α.1) hQ' exh_100 hnm
  refine ExtendedRiemannHypothesis_1.CutOutInWeight_1.FiniteTypeMeasure_2.finite_index_bounds_mono hE ?_
  have hϖ : (0 : ℝ) < (nonnegative_scale_2 h : ℝ) := by
    simp only [nonnegative_scale_2, Real.coe_toNNReal _ (by positivity : (0 : ℝ) ≤ 2 / 5 * h)]
    positivity
  have h_le_1469 : (1 : ℝ) ≤ κ := by
    have : 1 ≤ κ := by
      rw [hS.kappa_eq_ceil_inv_sq]
      exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by have := hS.ε_pos; positivity)).ne'
    exact_mod_cast this
  rw [le_div_iff₀ hϖ]
  push_cast
  have hc1 : (nonnegative_scale_2 h : ℝ) * sc.G ^ 2 ≤ (⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.le_ceil _
  have hc0 : (0 : ℝ) ≤ (⌈(nonnegative_scale_2 h : ℝ) * sc.G ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

end ExtendedRiemannHypothesis_1.Base.FiniteWeightBounds
