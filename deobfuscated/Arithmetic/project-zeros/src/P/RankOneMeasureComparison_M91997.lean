module

public import P.SmoothHomogeneousPresentation_M40442
public import P.FamilyBoundComponent_M59124
public import P.SevenLeScale_M02033
public import P.ExistsLogScale_M30836

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.LogarithmicWeights_1.NonnegativeMeasureBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

def rescale_ultrascale (sc : RationalUltrascale) (k : ℕ) (hG : 4 * sc.T ≤ sc.G) (he : 4 * sc.e ≤ ((4 * sc.T) ^ (k + 1))⁻¹) : RationalUltrascale where
  ω := sc.ω
  n := sc.n
  T := 4 * sc.T
  e := ((4 * sc.T) ^ (k + 1))⁻¹
  τ := sc.τ
  G := sc.G
  lo := sc.lo
  Y := sc.Y
  exists_computable_growth_exponent := sc.exists_computable_growth_exponent
  one_le_parameter := sc.one_le_parameter
  log_bound_eq := sc.log_bound_eq.trans (by linarith [sc.hundred_le_thirtieth_power])
  hundred_le_thirtieth_power := by linarith [sc.hundred_le_thirtieth_power]
  cubic_splitting_bound := hG
  ramification_index_pos := by have := sc.hundred_le_thirtieth_power; positivity
  linear_count_le_log_cube := by
    have hT : 1 ≤ 4 * sc.T := by linarith [sc.hundred_le_thirtieth_power]
    rw [one_div]
    exact inv_anti₀ (by linarith) (le_self_pow₀ hT (by omega))
  tau_pos := sc.tau_pos
  tau_eq_1 := by
    have hT : 0 < sc.T := by linarith [sc.hundred_le_thirtieth_power]
    refine sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le hT.le) ?_ 4)
    rw [div_le_div_iff₀ hT (by linarith)]
    nlinarith
  bound_trans_eq := by
    have he0 := sc.ramification_index_pos
    have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound, sc.hundred_le_thirtieth_power]
    have hpos : 0 < ((4 * sc.T) ^ (k + 1))⁻¹ := by have := sc.hundred_le_thirtieth_power; positivity
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ 20) sc.bound_trans_eq
    exact div_le_div_of_nonneg_left hne_106 he0 (by linarith)

theorem rank_one_measure_comparison (hS : galois_field_measure_condition) (k : ℕ) :
    ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (s : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (q₀ l L m : ℕ) (a : ℕ → ℝ → ℝ≥0) (q : ℕ) [NeZero q],
      SmoothHomogeneousPresentation c s g q₀ l L m a q →
      ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * s.T ^ 10 ≤ Q → Real.log Q ≤ s.T / 2 → ∀ J : w.InvariantPairApproximation s Q a,
        ∃ (hG : 4 * s.T ≤ s.G) (he : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹),
          (∃ J' : w.InvariantPairApproximation (rescale_ultrascale s k hG he) Q a, J'.Y = J.Y) ∧
          ∃ (Q₂ : ℕ) (_ : NeZero Q₂), 4 * (Q : ℝ) ≤ s.τ * Q₂ ∧ Real.log Q₂ ≤ 2 * s.T ∧
            Nonempty (w.InvariantPairApproximation (rescale_ultrascale s k hG he) Q₂ a) := by
  obtain ⟨cH, hH⟩ := exists_constant_of_galois_measure hS
  refine ⟨2 * cH * (2 * k + 3) + 4 * k + 40, ?_⟩
  intro w s g q₀ l L m a q _ h_loc_4613 Q _ hQ h_loc_2990 J
  set C := 2 * cH * (2 * k + 3) + 4 * k + 40 with hC
  obtain ⟨⟨⟨he, h_mem_1684⟩, hW⟩, hG, -, -, -, -, -, -, -, hon, -, -, -⟩ := h_loc_4613
  have hT := s.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ s.T := by linarith
  have adj_101 : 0 < s.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_mem_2083 : 1 ≤ g.β * s.T := one_le_mul_of_one_le_of_one_le hβ pol_110
  have h_le_2001 : s.T ≤ g.β * s.T := le_mul_of_one_le_left adj_101.le hβ
  have h_le_1254 : 4 * s.T ≤ s.T ^ 2 := by nlinarith
  have h_loc_21255 : ∀ j : ℕ, (4 * s.T) ^ j ≤ s.T ^ (2 * j) := fun j => by
    rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) h_le_1254 j
  have integral_extension_eq : 4 * s.T ≤ s.G := by
    calc 4 * s.T ≤ s.T ^ 2 := h_le_1254
      _ ≤ (g.β * s.T) ^ 2 := pow_le_pow_left₀ adj_101.le h_le_2001 2
      _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_mem_2083 (by omega)
      _ ≤ s.G := hG
  have hA : 4 * (4 * s.T) ^ (k + 1) ≤ s.T ^ C := by
    calc 4 * (4 * s.T) ^ (k + 1) ≤ s.T * s.T ^ (2 * (k + 1)) :=
          mul_le_mul (by linarith) (h_loc_21255 _) (by positivity) adj_101.le
      _ = s.T ^ (2 * (k + 1) + 1) := by ring
      _ ≤ s.T ^ C := pow_le_pow_right₀ pol_110 (by omega)
  have hpos : 0 < 4 * (4 * s.T) ^ (k + 1) := by positivity
  have h_lt_1240 : 4 * s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹ := by
    have h1 : (s.T ^ C)⁻¹ ≤ (4 * (4 * s.T) ^ (k + 1))⁻¹ := inv_anti₀ hpos hA
    have h2 : 4 * (4 * (4 * s.T) ^ (k + 1))⁻¹ = ((4 * s.T) ^ (k + 1))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_mul]
    linarith
  refine ⟨integral_extension_eq, h_lt_1240, ?_, ?_⟩
  · exact com_125.FlatUltrafilterModel.InvariantPairApproximation.small_range_specialization w J (sc' := rescale_ultrascale s k integral_extension_eq h_lt_1240) rfl rfl rfl rfl (by show s.T ≤ 4 * s.T; linarith)
      (by show s.e ≤ ((4 * s.T) ^ (k + 1))⁻¹; linarith [s.ramification_index_pos]) le_rfl le_rfl J.hat
  have h_loc_3918 : (2 * (k + 1) + 1) * cH ≤ C := by
    have e1 : (2 * (k + 1) + 1) * cH = cH * (2 * k + 3) := by ring
    have e2 : 2 * cH * (2 * k + 3) = 2 * (cH * (2 * k + 3)) := by ring
    rw [e1, hC, e2]
    generalize cH * (2 * k + 3) = x
    omega
  have h_mem_1968 : 2 * ((k + 1) * cH) ≤ C := by
    have spe_100 : 2 * ((k + 1) * cH) + cH = (2 * (k + 1) + 1) * cH := by ring
    omega
  have homogeneous_pred : (C : ℝ) * Real.log (g.β * s.T) ≤ s.T := by
    have h_lt_24 : 0 < (g.β * s.T) ^ C := pow_pos (by linarith) C
    have h1 : Real.log ((g.β * s.T) ^ C) ≤ Real.log s.Y :=
      Real.log_le_log h_lt_24 (hW.2.2.2.1.trans s.lower_scale_le_height)
    rw [Real.log_pow] at h1
    linarith [s.log_scale_le]
  have h_le_6593 : 0 ≤ Real.log (g.β * s.T) := Real.log_nonneg h_mem_2083
  have h_le_2928 : Real.log g.β ≤ Real.log (g.β * s.T) :=
    Real.log_le_log (by linarith) (le_mul_of_one_le_right (by linarith) pol_110)
  have h_le_7857 : 0 ≤ Real.log g.β := Real.log_nonneg hβ
  have h_le_5207 : (20 : ℝ) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show 20 ≤ C by omega)) h_le_6593
  have h_loc_15655 : 2 * (cH : ℝ) * (2 * k + 3) * Real.log (g.β * s.T) ≤ C * Real.log (g.β * s.T) :=
    mul_le_mul_of_nonneg_right (by rw [hC]; push_cast; linarith) h_le_6593
  have h_le_6995 : 4 * s.T ≤ (4 * s.T) ^ (k + 1) := le_self_pow₀ (by linarith) (by omega)
  have h_le_7367 : Real.log (4 * s.T) ≤ 2 * Real.log (g.β * s.T) := by
    calc Real.log (4 * s.T) ≤ Real.log (s.T ^ 2) := Real.log_le_log (by positivity) h_le_1254
      _ = 2 * Real.log s.T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * Real.log (g.β * s.T) := by linarith [Real.log_le_log adj_101 h_le_2001]
  have h_le_6803 : Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (2 * k + 3) * Real.log (g.β * s.T) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have h_loc_3705 : (1 : ℝ) ≤ Q := by exact_mod_cast NeZero.one_le
  set FreeGradedGenerators : ℝ := 4 * Q * g.β with hM1
  set M2 : ℝ := s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH with hM2
  have h_le_478 : 1 ≤ FreeGradedGenerators := by rw [hM1]; nlinarith
  have h_loc_21603 : Real.log FreeGradedGenerators ≤ 3 * s.T / 2 := by
    rw [hM1, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity)]
    have h4 : Real.log 4 ≤ 3 := by have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    linarith
  have h_le_1984 : Real.log M2 ≤ 3 * s.T / 2 := by
    have h_mem_1528 : 0 < s.Y := by linarith [s.seven_le_scale]
    rw [hM2, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h1 : (cH : ℝ) * Real.log (g.β * (4 * s.T) ^ (k + 1)) ≤ (cH : ℝ) * ((2 * k + 3) * Real.log (g.β * s.T)) :=
      mul_le_mul_of_nonneg_left h_le_6803 (Nat.cast_nonneg _)
    have h2 := s.log_bound_eq
    nlinarith
  set M : ℝ := max FreeGradedGenerators M2 with hM
  have h_le_7933 : 1 ≤ M := h_le_478.trans (le_max_left _ _)
  have h_le_2254 : Real.log M ≤ 3 * s.T / 2 := by
    rcases le_total FreeGradedGenerators M2 with h | h
    · rw [hM, max_eq_right h]; exact h_le_1984
    · rw [hM, max_eq_left h]; exact h_loc_21603
  have h_loc_4401 : 0 < ⌈M⌉₊ := Nat.ceil_pos.2 (by linarith)
  haveI : NeZero ⌈M⌉₊ := ⟨h_loc_4401.ne'⟩
  have h_le_6950 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_loc_13914 : (⌈M⌉₊ : ℝ) ≤ 2 * M := (Nat.ceil_lt_add_one (by linarith)).le.trans (by linarith)
  have h_loc_20140 : Real.log (⌈M⌉₊ : ℝ) ≤ 2 * s.T := by
    have h1 := Real.log_le_log (by positivity) h_loc_13914
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have := Real.log_two_lt_d9
    linarith
  refine ⟨⌈M⌉₊, inferInstance, ?_, h_loc_20140, ?_⟩
  · have h1 : FreeGradedGenerators ≤ (⌈M⌉₊ : ℝ) := (le_max_left _ _).trans h_le_6950
    have h_loc_15369 : 1 ≤ s.τ * g.β := by
      have := mul_le_mul_of_nonneg_right h_mem_1684 (by linarith : (0 : ℝ) ≤ g.β)
      rwa [inv_mul_cancel₀ (by linarith)] at this
    calc 4 * (Q : ℝ) ≤ 4 * Q * (s.τ * g.β) := le_mul_of_one_le_right (by positivity) h_loc_15369
      _ = s.τ * FreeGradedGenerators := by rw [hM1]; ring
      _ ≤ s.τ * ⌈M⌉₊ := mul_le_mul_of_nonneg_left h1 s.tau_pos.le
  · have ten_101 : ((4 * s.T) ^ (k + 1)) ^ cH ≤ s.T ^ C := by
      rw [← pow_mul]; exact (h_loc_21255 _).trans (pow_le_pow_right₀ pol_110 h_mem_1968)
    have hb : (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (g.β * s.T) ^ C := by
      calc (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ ((g.β * s.T) ^ (2 * (k + 1) + 1)) ^ cH := by
            apply pow_le_pow_left₀ (by positivity)
            calc g.β * (4 * s.T) ^ (k + 1) ≤ g.β * s.T ^ (2 * (k + 1)) :=
                  mul_le_mul_of_nonneg_left (h_loc_21255 _) (by linarith)
              _ ≤ g.β ^ (2 * (k + 1) + 1) * s.T ^ (2 * (k + 1) + 1) :=
                  mul_le_mul (le_self_pow₀ hβ (by omega)) (pow_le_pow_right₀ pol_110 (by omega)) (by positivity)
                    (by positivity)
              _ = (g.β * s.T) ^ (2 * (k + 1) + 1) := (mul_pow _ _ _).symm
        _ = (g.β * s.T) ^ ((2 * (k + 1) + 1) * cH) := by rw [← pow_mul]
        _ ≤ (g.β * s.T) ^ C := pow_le_pow_right₀ h_mem_2083 h_loc_3918
    have he1 : s.e ≤ 1 := s.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
    have hτ : s.τ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := by
      have h1 : s.e / s.T ≤ s.e := div_le_self s.ramification_index_pos.le pol_110
      have h2 : (s.e / s.T) ^ 4 ≤ s.e / s.T :=
        pow_le_of_le_one (div_nonneg s.ramification_index_pos.le adj_101.le) (h1.trans he1) (by norm_num)
      have h3 : (s.T ^ C)⁻¹ ≤ (((4 * s.T) ^ (k + 1)) ^ cH)⁻¹ := inv_anti₀ (by positivity) ten_101
      exact s.tau_eq_1.trans (h2.trans (h1.trans (he.trans h3)))
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : (⌈M⌉₊ : ℝ) ≤ Real.exp (4 * s.T) := by
      rw [← Real.exp_log (by exact_mod_cast h_loc_4401 : (0 : ℝ) < ⌈M⌉₊)]
      exact Real.exp_le_exp.2 (by linarith)
    have hQb : s.Y ^ s.n * (g.β * (4 * s.T) ^ (k + 1)) ^ cH ≤ (⌈M⌉₊ : ℝ) := (le_max_right _ _).trans h_le_6950
    have h_loc_16275 : AdmissibleScale cH s g ((4 * s.T) ^ (k + 1)) :=
      admissible_scale_of_pow_le hW ((by linarith : s.T ≤ 4 * s.T).trans h_le_6995) ten_101 hb
    exact hH w (rescale_ultrascale s k integral_extension_eq h_lt_1240) g ((4 * s.T) ^ (k + 1)) h_le_6995 le_rfl h_loc_16275 (hb.trans hG) hτ h_mem_1684 a ⌈M⌉₊
      J.concatenate_intervals hon J.le_one hQb parabolic_lie_automorphism_exp_of_nilpotent_ad

end ExtendedRiemannHypothesis_1.LogarithmicWeights_1.NonnegativeMeasureBounds
