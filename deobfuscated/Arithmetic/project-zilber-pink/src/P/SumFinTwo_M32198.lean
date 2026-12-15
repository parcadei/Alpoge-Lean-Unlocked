module
public import P.LocalExponentSumSubCorrection_M52190
import P.ProfileComparisonSelfLe_M45505
import P.RationalUltrascale_M24752
import P.SevenLeScale_M02033
import P.FamilyBoundComponent_M59124
import P.ValuationMatrixNormLeSqrt_M12812
import P.FiniteWeightedFiberBound_M01786
import P.ExistsUniformWeightPowerBound_M38826
import P.BilinearFormLowerBound_M15707
import P.IndependentPairApproximation_M17583
import P.UniformizationPairInterchange_M15800
import P.DistMidSqLe_M89966
import P.ConcatenateIntervalsBound_M60849
import P.FullTruncationEqProfile_M10489
import P.EntropyDivLeLogModulus_M82334
import P.DistanceOfApproxAdditivity_M18643

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NNReal BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.MetricCone

theorem sum_fin_two_1 {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] (u : Fin 2 → X) :
    prime_power_fiber_scaling_finset_sum Finset.univ u = u 0 ⊞₂ u 1 := by
  unfold prime_power_fiber_scaling_finset_sum
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp (show (Finset.univ : Finset (Fin 2)).toList.length = 2 by simp)
  have hnd : (Finset.univ : Finset (Fin 2)).toList.Nodup := Finset.nodup_toList _
  rw [hab] at hnd ⊢
  simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, box_zero_eq_top]
  have eva_108 : a ≠ b := by simpa using hnd
  fin_cases a <;> fin_cases b <;> simp_all [binary_sum_comm]

theorem FlatUltrafilterModel.InvariantPairApproximation.exists_invariant_approx_same_scale (w : FlatUltrafilterModel) {sc : RationalUltrascale} {q : ℕ} [NeZero q] {a a' : ℕ → ℝ → ℝ≥0} (h : a = a')
    (J : w.InvariantPairApproximation sc q a) : ∃ J' : w.InvariantPairApproximation sc q a', J'.Y = J.Y := by
  subst h
  exact ⟨J, rfl⟩

theorem Loc.comp' {Γ Δ : Type} {Z : characteristic_locus → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (fun ω => f (Z ω)) := by
  obtain ⟨I, hI⟩ := h
  exact ⟨I, fun x y hxy => by simp only [hI hxy]⟩

theorem common_period_prime_bound (cH cF m c : ℕ) (h_arg_5314 : m = 20 * cF + 60)
    (h_arg_12545 : c = 1000 * (m + 1) * (cH + 1) * (cF + 1)) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (h_loc_2028 : FiniteMeasureScaleBounds c sc g)
    (q₀ : Nat.Primes) (hq₀ : (q₀ : ℝ) ≤ sc.T) (L : ℕ) (exists_common_period_mod_ideal : Tow_100 g L) (iA is_term_binary_apply : ℕ) (hK : g.K ≤ 2 * L)
    (h_loc_5586 : Real.exp (L * g.η) ≤ q₀ * (1 - 1 / sc.T)) (h_loc_11844 : L ≤ iA) (h_loc_1265 : iA ≤ is_term_binary_apply) (htA : is_term_binary_apply ≤ g.K)
    (h_finite_124 : ∀ i, iA ≤ i → i < is_term_binary_apply → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 1) (h_ne_zero_900 : ∀ i, is_term_binary_apply ≤ i → exists_common_period_mod_ideal.exists_common_period_mod_ideal i = 0) (h_arg_7329 : exists_common_period_mod_ideal.n ≤ sc.n)
    (n' b k : ℕ) (z : ℝ) (hn' : exists_common_period_mod_ideal.n ≤ n') (hk : n' + b ≤ k) (hb : sc.T ^ c ≤ (q₀ : ℝ) ^ b)
    (h_arg_3414 : sc.Y * (g.β * sc.T) ^ c ≤ (q₀ : ℝ) ^ n') (h_loc_22265 : k * Real.log q₀ ≤ z) (h_loc_16434 : z ≤ sc.T)
    (add_le_pow_add_succ representation_mem_of_pair : ℕ) [NeZero add_le_pow_add_succ] [NeZero representation_mem_of_pair] (hlo_100 : add_le_pow_add_succ = (q₀ : ℕ) ^ (n' + b)) (h_loc_18040 : representation_mem_of_pair = (q₀ : ℕ) ^ k)
    (height_bound_scaled_monomial : sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 1)) ≤ representation_mem_of_pair) :
    ((100 : ℝ) ≤ sc.T) ∧
    ((1 : ℝ) ≤ sc.T) ∧
    ((0 : ℝ) < sc.T) ∧
    (0 < g.β) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c) ∧
    (1 ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c) ∧
    (∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c) ∧
    (m ≤ c) ∧
    (m * cH ≤ c) ∧
    ((1 : ℝ) ≤ g.β) ∧
    ((1 : ℝ) ≤ g.β * sc.T) ∧
    (sc.T ≤ g.β * sc.T) ∧
    (g.β ≤ g.β * sc.T) ∧
    (∀ {a b : ℕ}, a ≤ b → sc.T ^ a ≤ sc.T ^ b) ∧
    (∀ {a b : ℕ}, a ≤ b → (g.β * sc.T) ^ a ≤ (g.β * sc.T) ^ b) ∧
    (∀ {a : ℕ}, a ≤ c → sc.T ^ a ≤ g.β) ∧
    (sc.lo ≤ sc.Y) ∧
    (Real.log sc.Y ≤ sc.T) ∧
    (Real.log g.β ≤ sc.T) ∧
    (0 < sc.e) ∧
    (sc.T ≤ sc.G) ∧
    (1 ≤ m) ∧
    (60 ≤ m) ∧
    (20 * cF + 60 ≤ m) ∧
    (0 < (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ sc.T ^ m) ∧
    (sc.e ≤ (sc.T ^ m)⁻¹) ∧
    (sc.T ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((1 : ℝ) ≤ (max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    ((7 : ℝ) ≤ sc.Y) ∧
    ((1 : ℝ) ≤ sc.Y) ∧
    ((sc.n : ℝ) ≤ sc.T) ∧
    ((representation_mem_of_pair : ℝ) = (q₀ : ℝ) ^ k) ∧
    ((1 : ℝ) ≤ (q₀ : ℝ)) ∧
    (Real.log representation_mem_of_pair ≤ sc.T) ∧
    ((0 : ℝ) < representation_mem_of_pair) ∧
    ((representation_mem_of_pair : ℝ) ≤ Real.exp sc.T) ∧
    (sc.Y ≤ sc.Y ^ sc.n) ∧
    (∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * sc.T) ^ a ≤ representation_mem_of_pair) ∧
    ((10 : ℝ) ^ 6 ≤ sc.T ^ 3) ∧
    (∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * sc.T ^ j ≤ sc.T ^ p) ∧
    (∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (sc.T ^ p)⁻¹ → C * x * sc.T ^ j ≤ 1) ∧
    (sc.T ≤ sc.Y) ∧
    ((g.K : ℝ) * g.η ≤ Real.log sc.T) ∧
    ((sc.n : ℝ) * (g.K * g.η) ≤ sc.T) ∧
    ((g.K : ℝ) * g.η ≤ sc.T) ∧
    (g.β * sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    (sc.T ^ m ≤ (g.β * sc.T) ^ m) ∧
    ((g.β * sc.T ^ m) ^ cH ≤ (g.β * sc.T) ^ (m * cH)) ∧
    (sc.e * sc.T ^ m ≤ 1) ∧
    (m + 22 ≤ c) ∧
    ((1 : ℝ) ≤ sc.T ^ 22) ∧
    ((sc.T ^ 22 * ((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m)) ^ 20 ≤ sc.ω.Λ) ∧
    (((max sc.G ((g.β * sc.T ^ m) ^ cH)) * sc.T ^ m) ^ 20 ≤ sc.ω.Λ) ∧
    (g.β⁻¹ ≤ ((sc.T ^ m)⁻¹ / sc.T) ^ 4) ∧
    ((sc.T ^ m) ^ cH ≤ g.β) ∧
    ((g.β * sc.T) ^ (m * cH) ≤ (g.β * sc.T) ^ c) ∧
    (∀ {ζ : ℝ}, (sc.T ^ c)⁻¹ ≤ ζ → sc.ω.complex_realization_condition ⌊sc.lo⌋₊ ζ) ∧
    (nonnegative_function_family_bound 1 (g.ball_pair_weight iA is_term_binary_apply)) ∧
    (g.is_ball_bound (g.ball_pair_weight iA is_term_binary_apply)) ∧
    (∀ m μ, g.ball_pair_weight iA is_term_binary_apply m μ ≤ 1) ∧
    (10 * g.β ≤ (g.β * sc.T) ^ c) ∧
    ((10 : ℝ) ≤ sc.T ^ c) ∧
    (10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n') ∧
    ((add_le_pow_add_succ : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b) ∧
    (10 * g.β * sc.Y ≤ add_le_pow_add_succ) ∧
    (sc.T ≤ sc.T ^ 20) ∧
    (sc.T ^ 20 ≤ (10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH))) ∧
    (120 * sc.T ^ 20 ≤ sc.T ^ m) ∧
    ((120 * (sc.T ^ m)⁻¹) ≤ 1 / sc.T ^ 20) ∧
    (g.β⁻¹ ≤ ((120 * (sc.T ^ m)⁻¹) / sc.T ^ 20) ^ 4) ∧
    (((10 ^ 6 * sc.T ^ 20 * max sc.G ((g.β * sc.T ^ m) ^ cH)) / (120 * (sc.T ^ m)⁻¹)) ^ 20 ≤ sc.ω.Λ) := by
  set T := sc.T with h_arg_14208
  set common_divisor_coordinates : ℝ := (T ^ m)⁻¹ with h_le_7546
  set HolomorphicTransformationLaw : ℝ := max sc.G ((g.β * T ^ m) ^ cH) with h_loc_23757
  have h_loc_15467 := h_loc_2028
  obtain ⟨⟨he, h_loc_15369⟩, h_le_363, h_loc_12435, h_loc_22088, h_loc_5345, h_le_5375, h_arg_13355, h_loc_5707, h_le_5311⟩ := h_loc_15467
  have h_loc_22210 : (100 : ℝ) ≤ T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ T := by linarith
  have adj_101 : (0 : ℝ) < T := by linarith
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have hce : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) * (cH + 1) → a ≤ c := by
    intro a ha
    rw [h_arg_12545]
    exact ha.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hc1 : 1 ≤ c := hce (Nat.one_le_iff_ne_zero.mpr (by positivity))
  have h_le_4144 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a * (cH + 1) ≤ c := fun ha => hce (Nat.mul_le_mul_right _ ha)
  have h_le_100 : ∀ {a : ℕ}, a ≤ 1000 * (m + 1) → a ≤ c :=
    fun ha => (Nat.le_mul_of_pos_right _ (Nat.succ_pos cH)).trans (h_le_4144 ha)
  have parabolic_automorphism_and_mul_inv : m ≤ c := h_le_100 (by omega)
  have h_le_8440 : m * cH ≤ c := (Nat.mul_le_mul_left m (Nat.le_succ cH)).trans (h_le_4144 (by omega))
  have h_le_1699 : (1 : ℝ) ≤ g.β := le_trans (one_le_pow₀ pol_110) h_loc_22088
  have hX1 : (1 : ℝ) ≤ g.β * T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_169 : T ≤ g.β * T := le_mul_of_one_le_left adj_101.le h_le_1699
  have h_le_1416 : g.β ≤ g.β * T := le_mul_of_one_le_right h_ne_zero_1056.le pol_110
  have h_loc_7910 : ∀ {a b : ℕ}, a ≤ b → T ^ a ≤ T ^ b := fun h => pow_le_pow_right₀ pol_110 h
  have h_loc_17965 : ∀ {a b : ℕ}, a ≤ b → (g.β * T) ^ a ≤ (g.β * T) ^ b := fun h => pow_le_pow_right₀ hX1 h
  have h_loc_19541 : ∀ {a : ℕ}, a ≤ c → T ^ a ≤ g.β := fun h => (h_loc_7910 h).trans h_loc_22088
  have h_le_6472 : sc.lo ≤ sc.Y := sc.lower_scale_le_height
  have h_le_2651 : Real.log sc.Y ≤ T := sc.log_scale_le
  have h_le_2928 : Real.log g.β ≤ T := log_beta_le_scale hc1 h_loc_2028
  have he0 : 0 < sc.e := sc.ramification_index_pos
  have h_loc_5913 : T ≤ sc.G := sc.cubic_splitting_bound
  have hm1 : 1 ≤ m := by omega
  have h_le_1337 : 60 ≤ m := by omega
  have definable_is_homogeneous : 20 * cF + 60 ≤ m := by omega
  have h_lt_813 : 0 < common_divisor_coordinates := by simp only [h_le_7546]; positivity
  have hTm : T ≤ T ^ m := by simpa using h_loc_7910 hm1
  have hee : sc.e ≤ common_divisor_coordinates := he.trans (by simp only [h_le_7546]; exact inv_anti₀ (by positivity) (h_loc_7910 parabolic_automorphism_and_mul_inv))
  have h_le_1370 : T ≤ HolomorphicTransformationLaw := le_max_of_le_left h_loc_5913
  have h_le_2057 : (1 : ℝ) ≤ HolomorphicTransformationLaw := le_trans pol_110 h_le_1370
  have h_lt_228 : (7 : ℝ) ≤ sc.Y := sc.seven_le_scale
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := by linarith
  have h_le_4595 : (sc.n : ℝ) ≤ T := sc.scale_index_le
  have h_loc_18192 : (representation_mem_of_pair : ℝ) = (q₀ : ℝ) ^ k := by rw [h_loc_18040]; push_cast; ring
  have h_le_4740 : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast q₀.2.one_lt.le
  have h_le_1475 : Real.log representation_mem_of_pair ≤ T := by
    rw [h_loc_18192, Real.log_pow]
    exact h_loc_22265.trans h_loc_16434
  have h_loc_25220 : (0 : ℝ) < representation_mem_of_pair := by rw [h_loc_18192]; positivity
  have h_loc_13399 : (representation_mem_of_pair : ℝ) ≤ Real.exp T := by
    rw [← Real.exp_log h_loc_25220]; exact Real.exp_le_exp.mpr h_le_1475
  have h_loc_13118 : sc.Y ≤ sc.Y ^ sc.n := by
    simpa using pow_le_pow_right₀ h_le_6454 sc.one_le_parameter
  have h_loc_24628 : ∀ {a : ℕ}, a ≤ c → sc.Y * (g.β * T) ^ a ≤ representation_mem_of_pair := by
    intro a ha
    refine le_trans ?_ height_bound_scaled_monomial
    have h1 : (g.β * T) ^ a ≤ (g.β * T) ^ (c * (sc.n + 1)) :=
      h_loc_17965 (ha.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    exact mul_le_mul h_loc_13118 h1 (by positivity) (by positivity)
  have combined_bound_eq : (10 : ℝ) ^ 6 ≤ T ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ T ^ 3 := pow_le_pow_left₀ (by norm_num) h_loc_22210 3
  have h_loc_15676 : ∀ {j p : ℕ} {C : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → C * T ^ j ≤ T ^ p := by
    intro j p C h_le_639 hC
    calc C * T ^ j ≤ T ^ 3 * T ^ j := mul_le_mul_of_nonneg_right (hC.trans combined_bound_eq) (by positivity)
      _ = T ^ (j + 3) := by ring
      _ ≤ T ^ p := h_loc_7910 h_le_639
  have h_loc_9445 : ∀ {j p : ℕ} {C x : ℝ}, j + 3 ≤ p → C ≤ 10 ^ 6 → 0 ≤ C → 0 ≤ x → x ≤ (T ^ p)⁻¹ →
      C * x * T ^ j ≤ 1 := by
    intro j p C x h_le_639 hC analytic_geometry hx0 hx
    have h1 := h_loc_15676 h_le_639 hC
    have h_mem_894 : 0 < T ^ p := by positivity
    calc C * x * T ^ j = x * (C * T ^ j) := by ring
      _ ≤ (T ^ p)⁻¹ * T ^ p := mul_le_mul hx h1 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ h_mem_894.ne'
  have hTY : T ≤ sc.Y := h_le_169.trans ((by simpa using h_loc_17965 hc1 : g.β * T ≤ (g.β * T) ^ c).trans (h_loc_5345.trans h_le_6472))
  have h_le_8038 : (g.K : ℝ) * g.η ≤ Real.log T := (Real.le_log_iff_exp_le adj_101).mpr h_loc_12435
  have h_loc_3555 : (sc.n : ℝ) * (g.K * g.η) ≤ T := by
    calc (sc.n : ℝ) * (g.K * g.η) ≤ sc.n * Real.log sc.Y :=
          mul_le_mul_of_nonneg_left (h_le_8038.trans (Real.log_le_log adj_101 hTY)) (by positivity)
      _ ≤ T := sc.log_bound_eq
  have h_loc_21628 : (g.K : ℝ) * g.η ≤ T := h_le_8038.trans ((Real.log_le_sub_one_of_pos adj_101).trans (by linarith only [adj_101]))
  have h_le_3174 : g.β * T ^ m ≤ (g.β * T) ^ m := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h_le_1699 (by omega)) (by positivity)
  have h_le_1684 : T ^ m ≤ (g.β * T) ^ m := pow_le_pow_left₀ adj_101.le h_le_169 m
  have h_le_5625 : (g.β * T ^ m) ^ cH ≤ (g.β * T) ^ (m * cH) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h_le_3174 cH
  have h_le_2004 : sc.e * T ^ m ≤ 1 := by
    have h := hee
    rw [h_le_7546, le_inv_comm₀ he0 (by positivity)] at h
    calc sc.e * T ^ m ≤ sc.e * sc.e⁻¹ := mul_le_mul_of_nonneg_left h he0.le
      _ = 1 := mul_inv_cancel₀ he0.ne'
  have h_loc_6056 : m + 22 ≤ c := h_le_100 (by omega)
  have h_le_3140 : (1 : ℝ) ≤ T ^ 22 := one_le_pow₀ pol_110
  have h_le_8108 : (T ^ 22 * (HolomorphicTransformationLaw * T ^ m)) ^ 20 ≤ sc.ω.Λ := by
    rcases le_total sc.G ((g.β * T ^ m) ^ cH) with h | h
    · rw [h_loc_23757, max_eq_right h]
      have h_le_5358 : T ^ 22 ≤ (g.β * T) ^ 22 := pow_le_pow_left₀ adj_101.le h_le_169 22
      have parabolic_lie_automorphism_exp_of_nilpotent_ad : 20 * (22 + m * cH + m) ≤ c := by
        have h1 : 22 + m * cH + m ≤ (m + 22) * (cH + 1) := by
          rw [show (m + 22) * (cH + 1) = m * cH + m + 22 * cH + 22 by ring]
          generalize m * cH = x
          omega
        calc 20 * (22 + m * cH + m) ≤ 20 * ((m + 22) * (cH + 1)) := Nat.mul_le_mul_left 20 h1
          _ = (20 * (m + 22)) * (cH + 1) := by ring
          _ ≤ c := h_le_4144 (by omega)
      calc (T ^ 22 * ((g.β * T ^ m) ^ cH * T ^ m)) ^ 20
          ≤ ((g.β * T) ^ 22 * ((g.β * T) ^ (m * cH) * (g.β * T) ^ m)) ^ 20 := by gcongr
        _ = (g.β * T) ^ (20 * (22 + m * cH + m)) := by ring
        _ ≤ (g.β * T) ^ c := h_loc_17965 parabolic_lie_automorphism_exp_of_nilpotent_ad
        _ ≤ sc.ω.Λ := h_le_5375
    · rw [h_loc_23757, max_eq_left h]
      have hne_106 : 0 ≤ sc.G := by linarith only [h_loc_5913, pol_110]
      have h_loc_6344 : sc.e * (T ^ 22 * T ^ m) ≤ 1 := by
        have h1 : T ^ 22 * T ^ m = T ^ (m + 22) := by ring
        rw [h1]
        have h2 : sc.e ≤ (T ^ (m + 22))⁻¹ := he.trans (inv_anti₀ (by positivity) (h_loc_7910 h_loc_6056))
        calc sc.e * T ^ (m + 22) ≤ (T ^ (m + 22))⁻¹ * T ^ (m + 22) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = 1 := inv_mul_cancel₀ (by positivity)
      calc (T ^ 22 * (sc.G * T ^ m)) ^ 20 ≤ (sc.G / sc.e) ^ 20 := by
            gcongr
            rw [le_div_iff₀ he0]
            calc T ^ 22 * (sc.G * T ^ m) * sc.e = sc.G * (sc.e * (T ^ 22 * T ^ m)) := by ring
              _ ≤ sc.G * 1 := mul_le_mul_of_nonneg_left h_loc_6344 hne_106
              _ = sc.G := mul_one _
        _ ≤ sc.ω.Λ := sc.bound_trans_eq
  have h_le_3481 : (HolomorphicTransformationLaw * T ^ m) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_le_8108
    exact pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity) h_le_3140) 20
  have h_cont_91 : g.β⁻¹ ≤ (common_divisor_coordinates / T) ^ 4 := by
    have h : T ^ (4 * (m + 1)) ≤ g.β := h_loc_19541 (h_le_100 (by omega))
    have h_lt_1240 : (common_divisor_coordinates / T) ^ 4 = (T ^ (4 * (m + 1)))⁻¹ := by
      rw [h_le_7546]; field_simp; ring
    rw [h_lt_1240]; exact inv_anti₀ (by positivity) h
  have h_le_3567 : (T ^ m) ^ cH ≤ g.β := by
    rw [← pow_mul]; exact h_loc_19541 h_le_8440
  have h_le_7126 : (g.β * T) ^ (m * cH) ≤ (g.β * T) ^ c := h_loc_17965 h_le_8440
  have h_loc_8423 : ∀ {ζ : ℝ}, (T ^ c)⁻¹ ≤ ζ → sc.ω.complex_realization_condition ⌊sc.lo⌋₊ ζ := by
    intro ζ hζ P hP
    refine ⟨(h_loc_5707 P hP).1, (h_loc_5707 P hP).2.trans ?_⟩
    gcongr
  have h_loc_11234 : nonnegative_function_family_bound 1 (g.ball_pair_weight iA is_term_binary_apply) := by
    rw [← g.concatenate_eq_ball_pair_weight htA]
    refine ValuativeRankOneBounds.concatenate_intervals_bound_1 (n := 1) _ fun i => ?_
    show (if iA ≤ i ∧ i < is_term_binary_apply then 1 else 0) ≤ 1
    split_ifs <;> simp
  have h_loc_23601 : g.is_ball_bound (g.ball_pair_weight iA is_term_binary_apply) := by rw [← g.concatenate_eq_ball_pair_weight htA]; exact ValuativeRankOneBounds.interval_condition_of_affine_relation _
  have h_loc_241 : ∀ m μ, g.ball_pair_weight iA is_term_binary_apply m μ ≤ 1 := by rw [← g.concatenate_eq_ball_pair_weight htA]; exact ValuativeRankOneBounds.concatenate_intervals_le_one _
  have h_le_6134 : 10 * g.β ≤ (g.β * T) ^ c := by
    have h1 : g.β * T ≤ (g.β * T) ^ c := by simpa using h_loc_17965 hc1
    calc 10 * g.β = g.β * 10 := by ring
      _ ≤ g.β * T := mul_le_mul_of_nonneg_left (by linarith only [h_loc_22210]) h_ne_zero_1056.le
      _ ≤ (g.β * T) ^ c := h1
  have h_loc_3922 : (10 : ℝ) ≤ T ^ c := by
    have h1 : T ≤ T ^ c := by simpa using h_loc_7910 hc1
    linarith only [h1, h_loc_22210]
  have h_le_6986 : 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := by
    calc 10 * g.β * sc.Y = sc.Y * (10 * g.β) := by ring
      _ ≤ sc.Y * (g.β * T) ^ c := mul_le_mul_of_nonneg_left h_le_6134 (by positivity)
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_arg_3414
  have h_loc_9751 : (add_le_pow_add_succ : ℝ) = ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := by rw [hlo_100]; push_cast; ring
  have h_le_201 : 10 * g.β * sc.Y ≤ add_le_pow_add_succ := by
    rw [h_loc_9751]
    have hb1 : (1 : ℝ) ≤ ((q₀ : ℕ) : ℝ) ^ b := one_le_pow₀ h_le_4740
    calc 10 * g.β * sc.Y ≤ ((q₀ : ℕ) : ℝ) ^ n' := h_le_6986
      _ ≤ ((q₀ : ℕ) : ℝ) ^ n' * ((q₀ : ℕ) : ℝ) ^ b := le_mul_of_one_le_right (by positivity) hb1
  set e' : ℝ := 120 * common_divisor_coordinates with lie_bracket_eq_zero_of_ne
  set G' : ℝ := 10 ^ 6 * T ^ 20 * HolomorphicTransformationLaw with hG'
  have h_loc_19907 : T ≤ T ^ 20 := by simpa using h_loc_7910 (show 1 ≤ 20 by norm_num)
  have h_le_4424 : T ^ 20 ≤ G' := by
    have h1 : (1 : ℝ) ≤ 10 ^ 6 * HolomorphicTransformationLaw := by
      calc (1 : ℝ) ≤ HolomorphicTransformationLaw := h_le_2057
        _ ≤ 10 ^ 6 * HolomorphicTransformationLaw := le_mul_of_one_le_left (by linarith only [h_le_2057]) (by norm_num)
    calc T ^ 20 = T ^ 20 * 1 := (mul_one _).symm
      _ ≤ T ^ 20 * (10 ^ 6 * HolomorphicTransformationLaw) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = G' := by rw [hG']; ring
  have h_le_1437 : 120 * T ^ 20 ≤ T ^ m := by
    have h1 : T ^ 22 ≤ T ^ m := h_loc_7910 (by omega)
    have h2 : (120 : ℝ) ≤ T ^ 2 := by nlinarith only [h_loc_22210]
    calc 120 * T ^ 20 ≤ T ^ 2 * T ^ 20 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = T ^ 22 := by ring
      _ ≤ T ^ m := h1
  have h_le_4504 : e' ≤ 1 / T ^ 20 := by
    rw [lie_bracket_eq_zero_of_ne, h_le_7546, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [h_le_1437]
  have hτ' : g.β⁻¹ ≤ (e' / T ^ 20) ^ 4 := by
    have h : T ^ (4 * (m + 20)) ≤ g.β := h_loc_19541 (h_le_100 (by omega))
    have h4 : (common_divisor_coordinates / T ^ 20) ^ 4 = (T ^ (4 * (m + 20)))⁻¹ := by rw [h_le_7546]; field_simp; ring
    calc g.β⁻¹ ≤ (T ^ (4 * (m + 20)))⁻¹ := inv_anti₀ (by positivity) h
      _ = (common_divisor_coordinates / T ^ 20) ^ 4 := h4.symm
      _ ≤ (e' / T ^ 20) ^ 4 := by
          gcongr
          rw [lie_bracket_eq_zero_of_ne]; linarith only [h_lt_813]
  have h_loc_20888 : (G' / e') ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_le_8108
    apply pow_le_pow_left₀ (by positivity)
    rw [hG', lie_bracket_eq_zero_of_ne, h_le_7546, div_le_iff₀ (by positivity)]
    have h1 : (10 : ℝ) ^ 6 ≤ 120 * T ^ 2 := by nlinarith only [h_loc_22210]
    calc 10 ^ 6 * T ^ 20 * HolomorphicTransformationLaw ≤ 120 * T ^ 2 * T ^ 20 * HolomorphicTransformationLaw := by gcongr
      _ = T ^ 22 * (HolomorphicTransformationLaw * T ^ m) * (120 * (T ^ m)⁻¹) := by
          field_simp
  exact ⟨h_loc_22210, pol_110, adj_101, h_ne_zero_1056, hce, hc1, h_le_4144, h_le_100, parabolic_automorphism_and_mul_inv, h_le_8440, h_le_1699, hX1, h_le_169, h_le_1416, h_loc_7910, h_loc_17965, h_loc_19541, h_le_6472,
    h_le_2651, h_le_2928, he0, h_loc_5913, hm1, h_le_1337, definable_is_homogeneous, h_lt_813, hTm, hee, h_le_1370, h_le_2057, h_lt_228, h_le_6454, h_le_4595, h_loc_18192, h_le_4740, h_le_1475, h_loc_25220,
    h_loc_13399, h_loc_13118, h_loc_24628, combined_bound_eq, h_loc_15676, h_loc_9445, hTY, h_le_8038, h_loc_3555, h_loc_21628, h_le_3174, h_le_1684, h_le_5625, h_le_2004, h_loc_6056, h_le_3140, h_le_8108,
    h_le_3481, h_cont_91, h_le_3567, h_le_7126, h_loc_8423, h_loc_11234, h_loc_23601, h_loc_241, h_le_6134, h_loc_3922, h_le_6986, h_loc_9751, h_le_201, h_loc_19907, h_le_4424,
    h_le_1437, h_le_4504, hτ', h_loc_20888⟩

end com_125
