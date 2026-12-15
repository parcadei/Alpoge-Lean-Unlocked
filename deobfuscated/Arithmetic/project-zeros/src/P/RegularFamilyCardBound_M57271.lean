module

public import P.PadicPointProximity_M70871
public import P.BaseChangeCompatibility_M95510
public import P.ThresholdFunctionMul_M03383
public import P.PrimeFamilyResidueEstimate_M66960

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds

open com_125 com_125.Field com_125.Field.Quantitative_1 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem prime_weight_family_condition.regular_family_card_bound {w : FlatUltrafilterModel L} {ω : indexed_polynomial_family_parameter_condition} {S G Θ B e : ℝ} {n g : ℕ} (hreg : w.UltrafilterScale ω S G)
    (hg : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (h_loc_13636 : Θ ≤ S) {σ : Type} [Fintype σ]
    (h_loc_12568 : (2 : ℝ) ^ (g + 1) * Fintype.card (σ × (L ≃ₐ[ℚ] L)) ≤ S)
    {q q₁ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] (hq₁ : ∀ α, q₁ α = q α * ⌈S ^ 20⌉₊ ^ (2 * g))
    (h_loc_15316 : w.EncodingSizeBounds ω S n fun i : σ × Fin (2 ^ g) => q i.1) (h_loc_18101 : w.EncodingSizeBounds ω S n q₁)
    (h_loc_15676 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : prime_family_estimate ω S n a)
    (h_mem_2084 : ∀ P ∈ ω.S, ∀ i m μ, (a P i m μ : ℝ) ≤ Θ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_arg_5299 : c₀ ≤ 1)
    (hB : B + g * S ^ 46 ≤ G) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1)
    (h : prime_weight_family_condition w ω S n (fun P i => c₀ • a P i) q₁ B e) :
    prime_weight_family_condition w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
        c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - i.1.2)))
      (fun i => q i.1) ((2 : ℝ) ^ g / Θ * (B + g * S ^ 46)) ((2 : ℝ) ^ g / Θ * (e + 3 * g / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_3767 : (0 : ℝ) ≤ Θ := by linarith
  have h_loc_12998 : (0 : ℝ) < Θ := by linarith
  have h_loc_23704 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_le_5846 : (0 : ℝ) ≤ c₀ := c₀.2
  have h_loc_8933 : (c₀ : ℝ) ≤ 1 := h_arg_5299
  set h_le_1771 : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with h_loc_986
  have h_le_3068 : 0 ≤ h_le_1771 := Nat.cast_nonneg _
  have h_le_6559 : ∀ r : ℕ, (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * h_le_1771 := fun r => by
    rw [h_loc_986]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_le_396 : (2 : ℝ) ^ g ≤ S := by
    refine hg.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have he1 : e + 3 * g / S ≤ 1 := by
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith
  have h3g : (3 * g : ℝ) * S ^ 30 ≤ g * S ^ 46 := by
    have h_le_8235 : 3 * S ^ 30 ≤ S ^ 46 := by
      have h_lt_382 : S ≤ S ^ 16 := le_self_pow₀ hS1 (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈S ^ 20⌉₊ := ⟨_, rfl⟩
  have h_le_3694 : S ^ 20 ≤ c0 := hc0 ▸ Nat.le_ceil _
  have h_le_3207 : 0 < c0 := hc0 ▸ Nat.ceil_pos.2 (by positivity)
  have h_mem_1226 : ∀ α, 0 < q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_ne_zero_983 : ∀ k α, NeZero (q α * c0 ^ k) := fun k α => ⟨(Nat.mul_pos (h_mem_1226 α) (pow_pos h_le_3207 k)).ne'⟩
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_le_4511 : ∀ k ≤ 2 * g, w.EncodingSizeBounds ω S n fun α => q α * c0 ^ k := fun k hk α => by
    have hlo : q α ≤ q α * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos h_le_3207 k)
    have hhi : q α * c0 ^ k ≤ q₁ α := by
      rw [hq₁ α, ← hc0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_3207 hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (h_mem_1226 α).trans_le hlo)
      (by exact_mod_cast hhi)) has_matrix_derivative_at_ratio).trans (h_loc_18101 α).1, fun P hP => ((h_loc_15316 (α, ⟨0, by positivity⟩)).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have h_le_1945 : ∀ k α, ((q α * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q α * c0 ^ (k + 1) : ℕ) : ℝ) := fun k α => by
    push_cast
    have : (0 : ℝ) ≤ q α * c0 ^ k := by positivity
    calc (q α : ℝ) * c0 ^ k * S ^ 20 ≤ q α * c0 ^ k * c0 := mul_le_mul_of_nonneg_left h_le_3694 this
      _ = q α * c0 ^ (k + 1) := by ring
  have h_mem_1354 : ∀ k α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ ((q α * c0 ^ k : ℕ) : ℝ) :=
    fun k α P hP => (h_loc_15676 α P hP).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos h_le_3207 k))
  set A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i => c₀ • a P i with h_arg_14139
  set T : ℝ≥0 := c₀ * Θ.toNNReal with hT
  have h_le_163 : (T : ℝ) ≤ Θ := by
    rw [hT, NNReal.coe_mul, Real.coe_toNNReal _ h_le_3767]
    nlinarith
  have hA : prime_family_estimate ω S n A := by
    refine ⟨fun P hP => ⟨fun i => ((ha.1 P hP).1 i).expansion_const_mul c₀, fun i m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 := (ha.1 P hP).2 i m μ
    have h0 : (0 : ℝ) ≤ a P i m μ := (a P i m μ).2
    show ((c₀ * a P i m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have h_le_675 : ∀ P ∈ ω.S, ∀ i m μ, A P i m μ ≤ T := fun P hP i m μ => by
    have : a P i m μ ≤ Θ.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le h_le_3767]
      exact h_mem_2084 P hP i m μ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have exists_residue_derivation_bounds : ∀ r, r ≤ g → prime_weight_family_condition w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (T / 2 ^ r) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1 * c0 ^ (2 * (g - r)))
      (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      let e0 : σ ≃ σ × Fin (2 ^ 0) := ⟨fun α => (α, ⟨0, by norm_num⟩), Prod.fst, fun _ => rfl, fun x =>
        Prod.ext rfl (Fin.ext (by have := x.2.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp))⟩
      have h0 : prime_weight_family_condition w ω S n A (fun α => q (e0 α).1 * c0 ^ (2 * (g - 0))) B e :=
        NumberFieldVolume_3.prime_weight_family_change_modulus h fun α => by simp [e0, hq₁, hc0]
      have h1 := NumberFieldVolume_3.prime_family_estimate_reindex hA e0 (q' := fun i => q i.1 * c0 ^ (2 * (g - 0))) h0
      refine NumberFieldVolume_3.prime_weight_family_mono (NumberFieldVolume_3.prime_weight_family_congr h1 fun P hP => ?_) (by simp) (by simp)
      funext ⟨⟨α, k⟩, τ⟩ m μ
      have hk : (k : ℕ) = 0 := by
        have := k.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      show A P (α, τ) m μ = linear_functional_bound_of_thresholds (T / 2 ^ 0) (k : ℕ) (A P (α, τ) m μ)
      simp only [linear_functional_bound_of_thresholds, hk, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right (h_le_675 P hP _ m μ)).symm
    | succ r ih =>
      intro hr1
      have height_pair_one : T / 2 ^ r = 2 * (T / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      have ih' := NumberFieldVolume_3.prime_weight_family_congr (ih (by omega)) (b := fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
        linear_functional_bound_of_thresholds (2 * (T / 2 ^ (r + 1))) i.1.2 (A P (i.1.1, i.2) m μ)) fun P _ => by rw [height_pair_one]
      have h_le_1802 : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr1
      have hs : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) = T / 2 ^ r := by
          push_cast
          ring
        rw [h1]
        have : (T : ℝ) / 2 ^ r ≤ T := div_le_self T.2 (one_le_pow₀ (by norm_num))
        linarith
      have hcard : (2 : ℝ) ^ (r + 2) * h_le_1771 ≤ S := by
        have := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ g + 1 by omega)) h_le_3068
        linarith
      have e1 : 2 * (g - r) = (2 * (g - r) - 1) + 1 := by omega
      have e2 : 2 * (g - r) - 1 = 2 * (g - (r + 1)) + 1 := by omega
      have hB' : B + 3 * r * S ^ 30 + S ^ 30 ≤ G := by
        have : (3 * r + 1 : ℝ) * S ^ 30 ≤ 3 * g * S ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ h_loc_23704
          linarith
        nlinarith
      have lie_bracket_eq_zero_of_ne : e + 3 * r / S + 1 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 1) / S ≤ 3 * g / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 1 / S = e + (3 * r + 1) / S := by ring
        linarith
      have h_loc_19368 := NumberFieldVolume_3.prime_family_small_scale_bound hreg hA hs hcard (Q₀ := fun α => q α * c0 ^ (2 * (g - r)))
        (Q₁ := fun α => q α * c0 ^ (2 * (g - r) - 1)) (Q₂ := fun α => q α * c0 ^ (2 * (g - (r + 1))))
        (h_le_4511 _ (by omega)) (h_le_4511 _ (by omega)) (h_le_4511 _ (by omega))
        (fun α => by have := h_le_1945 (2 * (g - r) - 1) α; rwa [← e1] at this)
        (fun α => by have := h_le_1945 (2 * (g - (r + 1))) α; rwa [← e2] at this) (h_mem_1354 _) hB' lie_bracket_eq_zero_of_ne ih'
      refine NumberFieldVolume_3.prime_weight_family_mono h_loc_19368 ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : prime_weight_family_condition w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1) (B + 3 * g * S ^ 30) (e + 3 * g / S) :=
    NumberFieldVolume_3.prime_weight_family_change_modulus (exists_residue_derivation_bounds g le_rfl) fun i => by simp
  set cc : ℝ≥0 := ((2 : ℝ) ^ g / Θ).toNNReal with h_arg_11961
  have hcc : (cc : ℝ) = 2 ^ g / Θ := Real.coe_toNNReal _ (by positivity)
  have h_loc_23282 : (cc : ℝ) ≤ 2 ^ g := by
    rw [hcc]
    exact div_le_self (by positivity) hΘ
  have local_valuation_transfer_of_variable_family : ∀ (j : ℕ) (x : ℝ≥0), cc * linear_functional_bound_of_thresholds (T / 2 ^ g) j (c₀ * x) =
      c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * x / Θ - j)) := fun j x => by
    rw [hT, mul_div_assoc, NumberFieldVolume_3.threshold_function_mul, mul_left_comm, h_arg_11961, threshold_functional_eq_min h_loc_12998 g j x]
  have h_loc_20755 : prime_family_estimate ω S n fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).linear_functional_bound_of_thresholds _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have h1 := NNReal.coe_le_coe.2 (normalized_intersection_le_map (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ))
      have h2 : ((T / 2 ^ g : ℝ≥0) : ℝ) ≤ T := by
        push_cast
        exact div_le_self T.2 (one_le_pow₀ (by norm_num))
      linarith
    · rw [h_le_6559]
      have h2 : (2 : ℝ) ^ (g + 1) * h_le_1771 = 2 * (2 ^ g * h_le_1771) := by ring
      have h0 : (0 : ℝ) ≤ 2 ^ g * h_le_1771 := by positivity
      linarith
  have h_lt_799 : prime_family_estimate ω S n (cc • fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      linear_functional_bound_of_thresholds (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).linear_functional_bound_of_thresholds _ _ |>.expansion_const_mul cc, fun i m μ => ?_⟩,
      h_loc_20755.2.1, hA.2.2⟩
    show ((cc * linear_functional_bound_of_thresholds (T / 2 ^ g) i.1.2 (c₀ * a P (i.1.1, i.2) m μ) : ℝ≥0) : ℝ) ≤ S
    rw [local_valuation_transfer_of_variable_family]
    have h1 : ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    have h0 : (0 : ℝ) ≤ ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [NNReal.coe_mul]
    linarith [mul_le_of_le_one_left h0 h_loc_8933]
  have hce : (cc : ℝ) * (e + 3 * g / S) ≤ 1 := by
    rw [hcc]
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ g / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ g / Θ ≤ 2 ^ g := div_le_self (by positivity) hΘ
      nlinarith
  have hfin := NumberFieldVolume_3.prime_family_estimate_of_le hreg h_loc_20755 (by linarith) h_lt_799 (q := fun i : σ × Fin (2 ^ g) => q i.1) h_loc_15316
    (fun i => h_loc_15676 i.1) (by linarith) he1 hce hH
  refine NumberFieldVolume_3.prime_weight_family_mono (NumberFieldVolume_3.prime_weight_family_congr hfin fun P _ => ?_) ?_ ?_
  · funext i m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact local_valuation_transfer_of_variable_family _ _
  · rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hcc]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds
