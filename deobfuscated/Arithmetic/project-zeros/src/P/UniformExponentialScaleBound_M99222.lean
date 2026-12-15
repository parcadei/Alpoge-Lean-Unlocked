module

public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.ResidueMeasureOfGalois_M86618

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.SignedPairingIdentities

open Classical

theorem uniform_exponential_scale_bound (differential_continuity_condition_35 eq_zero_of_forall_lie_eq_zero : ℕ) : ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ c₀ : ℕ, ∀ C : ℝ, C₀ ≤ C → ∀ c : ℕ, c₀ ≤ c →
    ∀ (T ε₁ : ℝ) (κ r q₁ q' : ℕ), 100 ≤ T → 0 < ε₁ → ε₁ ≤ 1 / 10 → 1 ≤ r → 1 ≤ κ → 1 ≤ q₁ →
    (q₁ : ℝ) * C ^ (2 * r) * ((κ * r : ℕ) : ℝ) ^ (2 * C) * T ^ (2 * c) ≤ q' → (C / ε₁) ^ (2 * r) * T ^ c ≤ q₁ →
    ∃ N : ℕ, 1 ≤ N ∧ (N : ℝ) ≤ q' ∧ ((differential_continuity_condition_35 : ℝ) / ε₁) ^ (2 * r) * ((κ : ℝ) * r) ^ differential_continuity_condition_35 * T ^ eq_zero_of_forall_lie_eq_zero ≤ N ∧
      (N : ℝ) * (differential_continuity_condition_35 : ℝ) ^ r * ((κ : ℝ) * r) ^ differential_continuity_condition_35 * T ^ 4 ≤ q' ∧
      (q₁ : ℝ) * (differential_continuity_condition_35 : ℝ) ^ r * ((κ : ℝ) * r) ^ differential_continuity_condition_35 * T ^ eq_zero_of_forall_lie_eq_zero ≤ N ∧ ((differential_continuity_condition_35 : ℝ) / ε₁) ^ r * T ^ eq_zero_of_forall_lie_eq_zero ≤ q₁ := by
  refine ⟨(differential_continuity_condition_35 : ℝ) + 1, by have : (0 : ℝ) ≤ differential_continuity_condition_35 := Nat.cast_nonneg _; linarith, eq_zero_of_forall_lie_eq_zero + 5, ?_⟩
  intro C hC c hc T ε₁ κ r q₁ q' hT hε hε' hr hκ hq₁ hq' h_mem_1130
  have h_loc_1945 : (0 : ℝ) ≤ differential_continuity_condition_35 := Nat.cast_nonneg _
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have integral_finset : (1 : ℝ) ≤ C := by linarith
  have h_loc_20804 : (differential_continuity_condition_35 : ℝ) ≤ C := by linarith
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = max (differential_continuity_condition_35 : ℝ) 1 := ⟨_, rfl⟩
  have hD1 : (1 : ℝ) ≤ D := hD ▸ le_max_right _ _
  have h_le_1179 : D ≤ C := hD ▸ max_le h_loc_20804 integral_finset
  have h_loc_10740 : (differential_continuity_condition_35 : ℝ) ≤ D := hD ▸ le_max_left _ _
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (κ : ℝ) * r := ⟨_, rfl⟩
  have h_le_1469 : (1 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hA1 : (1 : ℝ) ≤ A := hA ▸ one_le_mul_of_one_le_of_one_le h_le_1469 hr1
  have tangent_size_one_of_height_axioms : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq₁
  rw [Nat.cast_mul, ← hA] at hq'
  rw [← hA]
  have h_loc_4257 : (1 : ℝ) ≤ C / ε₁ := by rw [le_div_iff₀ hε]; linarith
  have hme_102 : (1 : ℝ) ≤ T ^ c := one_le_pow₀ pol_110
  have h_le_8026 : T ^ eq_zero_of_forall_lie_eq_zero ≤ T ^ c := pow_le_pow_right₀ pol_110 (by omega)
  have h_loc_10243 : ((differential_continuity_condition_35 : ℝ) / ε₁) ^ r ≤ (C / ε₁) ^ (2 * r) :=
    (pow_le_pow_left₀ (div_nonneg h_loc_1945 hε.le) (div_le_div_of_nonneg_right h_loc_20804 hε.le) r).trans
      (pow_le_pow_right₀ h_loc_4257 (by omega))
  have h_loc_5233 : ((differential_continuity_condition_35 : ℝ) / ε₁) ^ (2 * r) ≤ q₁ :=
    calc ((differential_continuity_condition_35 : ℝ) / ε₁) ^ (2 * r) ≤ (C / ε₁) ^ (2 * r) :=
          pow_le_pow_left₀ (div_nonneg h_loc_1945 hε.le) (div_le_div_of_nonneg_right h_loc_20804 hε.le) _
      _ ≤ (C / ε₁) ^ (2 * r) * T ^ c := le_mul_of_one_le_right (by positivity) hme_102
      _ ≤ q₁ := h_mem_1130
  have h_loc_9630 : (1 : ℝ) ≤ D ^ r := one_le_pow₀ hD1
  have h_loc_10865 : (1 : ℝ) ≤ A ^ differential_continuity_condition_35 := one_le_pow₀ hA1
  have h_loc_14242 : (1 : ℝ) ≤ T ^ eq_zero_of_forall_lie_eq_zero := one_le_pow₀ pol_110
  have h_loc_6554 : (1 : ℝ) ≤ T ^ 4 := one_le_pow₀ pol_110
  have h_loc_16768 : (differential_continuity_condition_35 : ℝ) ^ r ≤ D ^ r := pow_le_pow_left₀ h_loc_1945 h_loc_10740 r
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (q₁ : ℝ) * D ^ r * A ^ differential_continuity_condition_35 * T ^ eq_zero_of_forall_lie_eq_zero := ⟨_, rfl⟩
  have hX1 : (1 : ℝ) ≤ X := hX ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le tangent_size_one_of_height_axioms h_loc_9630) h_loc_10865) h_loc_14242
  have h_loc_24386 : (0 : ℝ) ≤ X := by linarith
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ⌈X⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N, by omega, ?_⟩
  have hNX : X ≤ (N : ℝ) := by rw [hN]; push_cast; linarith [Nat.le_ceil X]
  have size_le_theta_pow : (N : ℝ) ≤ 3 * X := by rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one h_loc_24386]
  obtain ⟨F, hF⟩ : ∃ F : ℝ, F = D ^ r * A ^ differential_continuity_condition_35 * T ^ 4 := ⟨_, rfl⟩
  have dimension_eq : (1 : ℝ) ≤ F := hF ▸ one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h_loc_9630 h_loc_10865) h_loc_6554
  have h_loc_3471 : 3 * X * F ≤ q' := by
    have e1 : 3 * X * F = q₁ * (D ^ r * D ^ r) * (A ^ differential_continuity_condition_35 * A ^ differential_continuity_condition_35) * (3 * (T ^ eq_zero_of_forall_lie_eq_zero * T ^ 4)) := by
      rw [hX, hF]; ring
    have evr_100 : D ^ r * D ^ r ≤ C ^ (2 * r) := by
      rw [← pow_add, two_mul]; exact pow_le_pow_left₀ (by linarith) h_le_1179 _
    have blm_100 : A ^ differential_continuity_condition_35 * A ^ differential_continuity_condition_35 ≤ A ^ (2 * C) := by
      rw [← pow_add, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA1
      push_cast; linarith
    have def_100 : 3 * (T ^ eq_zero_of_forall_lie_eq_zero * T ^ 4) ≤ T ^ (2 * c) := by
      rw [← pow_add]
      calc 3 * T ^ (eq_zero_of_forall_lie_eq_zero + 4) ≤ T * T ^ (eq_zero_of_forall_lie_eq_zero + 4) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = T ^ (eq_zero_of_forall_lie_eq_zero + 5) := by ring
        _ ≤ T ^ (2 * c) := pow_le_pow_right₀ pol_110 (by omega)
    have tan_101 : (0 : ℝ) ≤ q₁ := by linarith
    have h_ne_zero_861 : (0 : ℝ) ≤ A := by linarith
    rw [e1]
    refine le_trans ?_ hq'
    refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left evr_100 tan_101) blm_100 (by positivity)
      (by positivity)) def_100 (by positivity)
      (mul_nonneg (by positivity) (Real.rpow_nonneg h_ne_zero_861 _))
  have h_loc_19417 : (0 : ℝ) ≤ A ^ differential_continuity_condition_35 := by linarith
  have h_loc_446 : (0 : ℝ) ≤ T ^ eq_zero_of_forall_lie_eq_zero := by linarith
  have h_loc_11711 : (0 : ℝ) ≤ T ^ 4 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc (N : ℝ) ≤ 3 * X := size_le_theta_pow
      _ ≤ 3 * X * F := le_mul_of_one_le_right (by linarith) dimension_eq
      _ ≤ q' := h_loc_3471
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_loc_5233.trans (le_mul_of_one_le_right (by linarith) h_loc_9630)) h_loc_19417) h_loc_446
  · calc (N : ℝ) * (differential_continuity_condition_35 : ℝ) ^ r * A ^ differential_continuity_condition_35 * T ^ 4 = N * ((differential_continuity_condition_35 : ℝ) ^ r * A ^ differential_continuity_condition_35 * T ^ 4) := by ring
      _ ≤ 3 * X * F := by
          rw [hF]
          exact mul_le_mul size_le_theta_pow (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_loc_16768 h_loc_19417)
            h_loc_11711) (by positivity) (by linarith)
      _ ≤ q' := h_loc_3471
  · refine le_trans ?_ hNX
    rw [hX]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h_loc_16768 (by linarith)) h_loc_19417) h_loc_446
  · exact le_trans (mul_le_mul h_loc_10243 h_le_8026 h_loc_446 (by positivity)) h_mem_1130

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.NonnegativeLogBounds_1
