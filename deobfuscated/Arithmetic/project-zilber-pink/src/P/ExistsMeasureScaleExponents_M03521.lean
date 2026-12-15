module
public import P.MeasureParameterBounds_M06398

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125

set_option maxHeartbeats 800000 in
theorem exists_measure_scale_exponents (κ : ℕ) (hκ : 10 ≤ κ) :
    ∃ c c' : ℕ, 3 * κ ≤ c ∧ ∀ (m : ℕ) (ℓ : ℝ) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (L : ℕ),
      c' ≤ m → 2 ≤ ℓ → sc.n = 2 * m → sc.Y ≤ 4 * sc.lo → FiniteMeasureScaleBounds c' sc g →
      Real.log sc.Y ≤ ℓ → ℓ ≤ m → ℓ ^ c ≤ m → g.η ≤ ((m : ℝ) ^ c')⁻¹ →
      (m : ℝ) ^ c' ≤ Real.exp (L * g.η) →
      4 * ((m : ℝ) ^ 2 * (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c)) ≤ g.β * Real.exp (g.K * g.η) →
      (m : ℝ) ^ c' ≤ sc.T →
      ∃ (h k : ℕ) (S G : ℝ),
        MeasureParameterBounds κ sc.ω g L m h k ⌊sc.lo⌋₊ ℓ S G (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) ∧
        S ^ 3 ≤ (m : ℝ) ^ c' ∧ sc.τ ≤ local_component_lifting S ∧ sc.e ≤ ((m : ℝ) ^ 30)⁻¹ ∧
        (∀ representation_mem_of_pair : ℕ, sc.Y ^ (2 * m) * (g.β * sc.T) ^ c' ≤ representation_mem_of_pair → Real.log representation_mem_of_pair ≤ m * ℓ ^ 2 →
          polynomial_scale_bound κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) (2 * m) representation_mem_of_pair) ∧
        (∀ q : ℕ, sc.Y * (g.β * sc.T) ^ c' ≤ q → Real.log q ≤ m * ℓ ^ 2 →
          polynomial_scale_bound κ sc.ω m ℓ S (g.β * Real.exp (L * g.η) * (m : ℝ) ^ c) 1 q) := by
  refine ⟨40 * κ + 2, 10 ^ 7 * κ ^ 3, by omega, ?_⟩
  intro m ℓ sc g L commute_adjoin_of_commute_pow h_le_7047 hn h_loc_24559 hR h_loc_3706 h_le_3233 h_cont_3 hη h_loc_5586 htop hT
  obtain ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, hlo, hΛ, hfl, h_loc_5707, h_le_5311⟩ := hR
  set c' := 10 ^ 7 * κ ^ 3 with hc'
  set a := 40 * κ * κ + 40 * κ + 4 with ha
  have valuation_condition_of_analytic_hypotheses : 100 ≤ κ * κ := by nlinarith
  have prime_measure_eq_4 : 1000 ≤ κ * κ * κ := by nlinarith
  have h_loc_19748 : c' = 10 ^ 7 * (κ * κ * κ) := by rw [hc']; ring
  have tangent_size_one_of_height_axioms : (40 * κ + 1) * κ ≤ c' := by rw [h_loc_19748]; nlinarith
  have rat_norm_inv_two_le_one : a + (a + 40 * κ) * κ ≤ c' := by rw [h_loc_19748, ha]; nlinarith
  have hq3 : 2000 * κ * 1000 ≤ c' := by rw [h_loc_19748]; nlinarith
  have hq4 : 40 * κ * 20 ≤ c' := by rw [h_loc_19748]; nlinarith
  have h_le_491 : a + 3 ≤ c' := by nlinarith
  have h_loc_728 : 40 * κ * 3 ≤ c' := by nlinarith
  have h_le_1315 : 40 * κ + 2 + 3 ≤ c' := by nlinarith
  have h_le_6437 : 10 ^ 6 ≤ c' := by rw [h_loc_19748]; nlinarith
  have h_le_3736 : 40 * κ * κ ≤ c' := by rw [h_loc_19748]; nlinarith
  have h_le_607 : 40 * κ + 4 ≤ a := by rw [ha]; nlinarith
  have h_le_4044 : 40 * κ * κ ≤ a := by rw [ha]; nlinarith
  have hmN : 10 ^ 6 ≤ m := le_trans h_le_6437 commute_adjoin_of_commute_pow
  have hm : (10 : ℝ) ^ 6 ≤ m := by exact_mod_cast hmN
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_loc_19295 : (m : ℝ) ≤ (m : ℝ) ^ c' := le_self_pow₀ hm1 (by omega)
  have h_le_4108 : (m : ℝ) ≤ sc.T := h_loc_19295.trans hT
  have h_loc_2600 : ∀ p q : ℕ, p ≤ q → (m : ℝ) ^ p ≤ sc.T ^ q := fun p q hpq =>
    (pow_le_pow_left₀ hm0.le h_le_4108 p).trans (pow_le_pow_right₀ pol_110 hpq)
  have h_mem_894 : ∀ p : ℕ, p ≤ c' → sc.T ^ p ≤ g.β := fun p hp => (pow_le_pow_right₀ pol_110 hp).trans h_loc_22088
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_ne_zero_1056 : (0 : ℝ) < g.β := g.beta_condition
  set B := g.β * sc.T with hB
  have hB1 : (1 : ℝ) ≤ B := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have hB0 : (0 : ℝ) < B := by linarith
  have h_loc_17789 : sc.T ≤ B := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_1496 : (m : ℝ) ≤ B := h_le_4108.trans h_loc_17789
  have h_loc_19980 : ∀ p : ℕ, p ≤ c' → B ^ p ≤ B ^ c' := fun p hp => pow_le_pow_right₀ hB1 hp
  have eva_108 : sc.ω.S.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h0, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P₀, hP₀⟩ := eva_108
  have h_le_6472 : sc.lo ≤ sc.Y := ((sc.exists_computable_growth_exponent P₀ hP₀).1).trans (sc.exists_computable_growth_exponent P₀ hP₀).2
  have hle_130 : 0 < sc.lo := lt_of_lt_of_le (by positivity) hlo
  have h_le_7457 : (c' : ℝ) * Real.log B ≤ ℓ := by
    rw [← Real.log_pow]
    calc Real.log (B ^ c') ≤ Real.log sc.Y := Real.log_le_log (by positivity) (hlo.trans h_le_6472)
      _ ≤ ℓ := h_loc_3706
  have h_le_8750 : 1 ≤ Real.log B := by
    have h1 : Real.exp 1 ≤ B := by linarith [Real.exp_one_lt_d9, sc.hundred_le_thirtieth_power]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log B := Real.log_le_log (Real.exp_pos 1) h1
  have h_loc_18472 : (10 : ℝ) ^ 6 ≤ (c' : ℝ) := by exact_mod_cast h_le_6437
  have h_le_2002 : 200 ≤ ℓ := by
    have := mul_le_mul_of_nonneg_left h_le_8750 (by positivity : (0 : ℝ) ≤ c')
    linarith
  have h_le_6259 : ∀ p : ℕ, p ≤ c' → (p : ℝ) * Real.log B ≤ ℓ := fun p hp =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hp) (by linarith)).trans h_le_7457
  set ev := Real.exp ((L : ℝ) * g.η) with exi_115
  have h_loc_5497 : 0 < ev := Real.exp_pos _
  have h_loc_23123 : (m : ℝ) ^ c' ≤ ev := h_loc_5586
  set wd := g.β * ev * (m : ℝ) ^ (40 * κ + 2) with h_loc_18223
  have h_loc_20383 : 0 < wd := mul_pos (mul_pos h_ne_zero_1056 h_loc_5497) (pow_pos hm0 _)
  have h_loc_9898 : ev ≤ Real.exp (g.K * g.η) := by
    have h1 : (1 : ℝ) ≤ 4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) := by
      have := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := 2) hm1)
        (one_le_pow₀ (n := 40 * κ + 2) hm1)
      linarith
    have h2 : g.β * ev ≤ g.β * Real.exp (g.K * g.η) :=
      calc g.β * ev = g.β * ev * 1 := by ring
        _ ≤ g.β * ev * (4 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 4 * ((m : ℝ) ^ 2 * wd) := by rw [h_loc_18223]; ring
        _ ≤ _ := htop
    exact le_of_mul_le_mul_left h2 h_ne_zero_1056
  have h_le_3620 : ev ≤ sc.T := h_loc_9898.trans h_loc_12435
  have h_loc_5240 : 4 * ((m : ℝ) ^ 2 * wd) ≤ B := htop.trans (mul_le_mul_of_nonneg_left h_loc_12435 h_ne_zero_1056.le)
  set S := (m : ℝ) ^ (40 * κ) with hS
  have hS0 : 0 < S := pow_pos hm0 _
  have h_loc_8925 : (m : ℝ) ≤ S := le_self_pow₀ hm1 (by omega)
  have hSB : S ≤ B ^ (40 * κ) := pow_le_pow_left₀ hm0.le h_le_1496 _
  have hX : 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B ^ (40 * κ + 1) :=
    calc 4 * ((m : ℝ) ^ 2 * wd) * S ≤ B * B ^ (40 * κ) :=
          mul_le_mul h_loc_5240 hSB hS0.le hB0.le
      _ = B ^ (40 * κ + 1) := by ring
  have hXκ : (4 * ((m : ℝ) ^ 2 * wd) * S) ^ κ ≤ B ^ c' := by
    refine (pow_le_pow_left₀ (by positivity) hX κ).trans ?_
    rw [← pow_mul]
    exact h_loc_19980 _ tangent_size_one_of_height_axioms
  have h_le_6265 : Real.log S ≤ ℓ := by
    rw [hS, Real.log_pow]
    refine le_trans ?_ (h_le_6259 (40 * κ) (by omega))
    exact mul_le_mul_of_nonneg_left (Real.log_le_log hm0 h_le_1496) (by positivity)
  set G := B ^ (2000 * κ) with hG
  have h_le_7296 : Real.log G ≤ ℓ := by
    rw [hG, Real.log_pow]
    exact h_le_6259 _ (by omega)
  set k := m ^ a with hk
  have h_loc_23798 : (k : ℝ) = (m : ℝ) ^ a := by rw [hk]; push_cast; ring
  have hA1 : m ^ 6 < 2 ^ (Nat.log 2 (m ^ 6) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hA2 : 2 ^ Nat.log 2 (m ^ 6) ≤ m ^ 6 := Nat.pow_log_le_self 2 (pow_ne_zero _ (by omega))
  have complex_derivative_eq : 2 ^ (Nat.log 2 (m ^ 6) + 1) ≤ 2 * m ^ 6 := by rw [pow_succ]; linarith
  refine ⟨Nat.log 2 (m ^ 6) + 1, k, S, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h_mem_802 : S ^ κ ≤ (k : ℝ) := by
      rw [h_loc_23798, hS, ← pow_mul]
      exact pow_le_pow_right₀ hm1 h_le_4044
    have h_lt_117 : ∀ P ∈ sc.ω.S, (0 : ℝ) < (P : ℝ) := fun P hP =>
      lt_of_lt_of_le hle_130 (sc.exists_computable_growth_exponent P hP).1
    exact
      { ultrafilter_scale_of_bounds := ⟨by linarith, by
            rw [hS, hG, ← pow_mul]
            calc (m : ℝ) ^ (40 * κ * 50) ≤ B ^ (40 * κ * 50) := pow_le_pow_left₀ hm0.le h_le_1496 _
              _ = B ^ (2000 * κ) := by ring,
          h_le_7296.trans (h_le_3233.trans h_loc_8925), by
            rw [hG, ← pow_mul]
            exact (h_loc_19980 _ hq3).trans hΛ⟩
        m_ge := hm
        log_bound_3 := h_le_2002
        log_sum_identity := by
          have h1 : 200 * ℓ ≤ ℓ ^ 2 := by
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right h_le_2002 (by linarith)
          calc (200 * ℓ) ^ κ ≤ (ℓ ^ 2) ^ κ := pow_le_pow_left₀ (by linarith) h1 κ
            _ = ℓ ^ (2 * κ) := by rw [← pow_mul]
            _ ≤ ℓ ^ (40 * κ + 2) := pow_le_pow_right₀ (by linarith) (by omega)
            _ ≤ m := h_cont_3
        kappa_bound := hκ
        bound_refl := le_refl _
        log_estimate_5 := h_le_6265
        logarithmic_upper_bound := h_le_7296
        log_prime_pow_le_sq := fun P hP => (Real.log_le_log (h_lt_117 P hP) (sc.exists_computable_growth_exponent P hP).2).trans h_loc_3706
        thin := by
          intro P hP
          obtain ⟨h1, h2⟩ := h_loc_5707 P hP
          refine ⟨h1, h2.trans ?_⟩
          have hST : S ^ κ ≤ sc.T ^ c' := by
            rw [hS, ← pow_mul]
            exact h_loc_2600 _ _ h_le_3736
          have hinv : (sc.T ^ c')⁻¹ ≤ (S ^ κ)⁻¹ := inv_anti₀ (pow_pos hS0 _) hST
          exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        scale_le := hXκ.trans (hlo.trans hfl.le)
        log_parameter_le := hXκ.trans hΛ
        fourth_pow_le_power := (pow_le_pow_left₀ (by positivity) h_loc_5240 4).trans (pow_le_pow_right₀ hB1 (by omega))
        finite_sum_log_bound := by
          show (S * ev) ^ κ ≤ g.β
          have h1 : S * ev ≤ sc.T ^ (40 * κ + 1) := by
            rw [pow_succ]
            exact mul_le_mul (h_loc_2600 _ _ le_rfl) h_le_3620 h_loc_5497.le (by positivity)
          refine (pow_le_pow_left₀ (by positivity) h1 κ).trans ?_
          rw [← pow_mul]
          exact h_mem_894 _ tangent_size_one_of_height_axioms
        scale_pow_le_current_index_1 := h_mem_802
        log_size_condition := by
          show 2 * ((m : ℝ) * wd) ≤ (k : ℝ) * (g.β * ev)
          rw [h_loc_23798]
          have h1 : 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) ≤ (m : ℝ) ^ a :=
            calc 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 4) := by ring
              _ ≤ (m : ℝ) ^ a := pow_le_pow_right₀ hm1 h_le_607
          calc 2 * ((m : ℝ) * wd) = 2 * ((m : ℝ) * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_loc_18223]; ring
            _ ≤ (m : ℝ) ^ a * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        logarithmic_bound_2 := by
          show 8 * (k : ℝ) * (m : ℝ) ^ 2 ≤ ev
          rw [h_loc_23798]
          calc 8 * (m : ℝ) ^ a * (m : ℝ) ^ 2 ≤ (m : ℝ) * (m : ℝ) ^ a * (m : ℝ) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                  (by positivity)
            _ = (m : ℝ) ^ (a + 3) := by ring
            _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_le_491
            _ ≤ ev := h_loc_23123
        log_sum_identity_1 := by
          show 6 * ((m : ℝ) ^ 2 * wd) ≤ ev * (g.β * ev)
          have h1 : 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) ≤ ev :=
            calc 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2))
                ≤ (m : ℝ) * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = (m : ℝ) ^ (40 * κ + 2 + 3) := by ring
              _ ≤ (m : ℝ) ^ c' := pow_le_pow_right₀ hm1 h_le_1315
              _ ≤ ev := h_loc_23123
          calc 6 * ((m : ℝ) ^ 2 * wd) = 6 * ((m : ℝ) ^ 2 * (m : ℝ) ^ (40 * κ + 2)) * (g.β * ev) := by
                rw [h_loc_18223]; ring
            _ ≤ ev * (g.β * ev) := mul_le_mul_of_nonneg_right h1 (by positivity)
        log_scale_condition_1 := by
          show (k : ℝ) * ((k : ℝ) * S) ^ κ ≤ g.β
          rw [h_loc_23798, hS]
          calc (m : ℝ) ^ a * ((m : ℝ) ^ a * (m : ℝ) ^ (40 * κ)) ^ κ
              = (m : ℝ) ^ (a + (a + 40 * κ) * κ) := by ring
            _ ≤ sc.T ^ (a + (a + 40 * κ) * κ) := h_loc_2600 _ _ le_rfl
            _ ≤ g.β := h_mem_894 _ rat_norm_inv_two_le_one
        half_le_step := le_refl _
        top_le := htop
        scale_eq_4 := hη.trans (inv_anti₀ (pow_pos hm0 _) (pow_le_pow_right₀ hm1 (by omega)))
        le_auxiliary_bound := by exact_mod_cast hA1.le
        generated_subring_le := by exact_mod_cast complex_derivative_eq
        length_pos_1 := by
          rcases Nat.eq_zero_or_pos L with h0 | h0
          · exfalso
            have h1 : ev = 1 := by rw [exi_115, h0]; simp
            have h2 : (m : ℝ) ≤ 1 := h_loc_19295.trans (h_loc_23123.trans h1.le)
            linarith
          · exact h0 }
  · rw [hS, ← pow_mul]
    exact pow_le_pow_right₀ hm1 h_loc_728
  · show sc.τ ≤ S⁻¹ ^ 20
    have he0 := sc.ramification_index_pos
    have h_loc_6344 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one adj_101]
      linarith [sc.linear_count_le_log_cube, (div_le_one adj_101).mpr pol_110, one_div sc.T]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
      _ ≤ sc.e / sc.T := pow_le_of_le_one (by positivity) h_loc_6344 (by norm_num)
      _ ≤ sc.e := div_le_self he0.le pol_110
      _ ≤ (sc.T ^ c')⁻¹ := he
      _ ≤ (S ^ 20)⁻¹ := by
          refine inv_anti₀ (by positivity) ?_
          rw [hS, ← pow_mul]
          exact h_loc_2600 _ _ hq4
      _ = S⁻¹ ^ 20 := by rw [inv_pow]
  · exact he.trans (inv_anti₀ (by positivity) (h_loc_2600 _ _ (by omega)))
  · intro representation_mem_of_pair hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_loc_19448 := (sc.exists_computable_growth_exponent P hP).2
    have hP0 : (0 : ℝ) ≤ (P : ℝ) := by positivity
    refine le_trans ?_ hq
    exact mul_le_mul (pow_le_pow_left₀ hP0 h_loc_19448 _) hXκ (by positivity)
      (pow_nonneg (by linarith [hle_130, h_le_6472]) _)
  · intro q hq hlq
    refine ⟨fun P hP => ?_, hlq⟩
    have h_loc_19448 := (sc.exists_computable_growth_exponent P hP).2
    refine le_trans ?_ hq
    rw [pow_one]
    exact mul_le_mul h_loc_19448 hXκ (by positivity) (by linarith [hle_130])

end com_125
