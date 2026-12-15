module

public import P.RationalUltrascale_M24752
public import P.LocalExponentSumSubCorrection_M52190
public import P.FamilyBoundComponent_M59124

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.UnipotentFactorBounds

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

theorem mul_pow_pow_le_pow_mul {b u : ℝ} (hb : 1 ≤ b) (hu : 1 ≤ u) {m k c : ℕ} (hm : 1 ≤ m)
    (uniform_intermediate_valuation_condition_1 : m * k ≤ c) : (b * u ^ m) ^ k ≤ (b * u) ^ c := by
  have hbu : 1 ≤ b * u := one_le_mul_of_one_le_of_one_le hb hu
  have hk : k ≤ m * k := by nlinarith
  calc (b * u ^ m) ^ k = b ^ k * u ^ (m * k) := by rw [mul_pow, ← pow_mul]
    _ ≤ b ^ (m * k) * u ^ (m * k) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk) (by positivity)
    _ = (b * u) ^ (m * k) := by rw [mul_pow]
    _ ≤ (b * u) ^ c := pow_le_pow_right₀ hbu uniform_intermediate_valuation_condition_1

theorem complex_realization {ω : indexed_polynomial_family_parameter_condition} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.complex_realization_condition Y ζ) (hζ : ζ ≤ ζ') : ω.complex_realization_condition Y ζ' :=
  fun P hP => ⟨(h P hP).1, (h P hP).2.trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _))⟩

theorem lower_scale_le_height (sc : RationalUltrascale) : sc.lo ≤ sc.Y := by
  obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := sc.ω.sum_fiber_eq_sum_sigma
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  exact (sc.exists_computable_growth_exponent P hP).1.trans (sc.exists_computable_growth_exponent P hP).2

theorem le_exp_half_of_sq_le_exp {x T : ℝ} (hx : 0 ≤ x) (h : x ^ 2 ≤ Real.exp T) : x ≤ Real.exp (T / 2) := by
  have h2 : Real.exp T = Real.exp (T / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h2] at h
  exact (pow_le_pow_iff_left₀ hx (Real.exp_pos _).le (by norm_num)).mp h

theorem exists_refined_ultrascale (hS : galois_field_measure_condition) (cF N : ℕ) (hcF : 1 ≤ cF) (hN : 2 ≤ N) : ∃ c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset),
    FiniteMeasureScaleBounds c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∃ sc' : RationalUltrascale, sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc'.T = sc.T ^ N ∧
      sc'.e = (sc'.T ^ cF)⁻¹ ∧ sc.e ≤ sc'.e ∧ sc'.G = sc.G ∧ sc'.τ = sc.τ ∧ FiniteMeasureScaleBounds cF sc' g ∧
      sc.Y ^ sc.n * (g.β * sc'.T) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2) ∧
      4 * g.β * Real.exp (sc.T / 2) ≤ Real.exp (3 * sc.T / 2) ∧
      ∀ (a : ℕ → ℝ → ℝ≥0) (Q₂ : ℕ) [NeZero Q₂], nonnegative_function_family_bound sc.n a → g.is_ball_bound a → (∀ j μ, a j μ ≤ 1) →
        Real.exp (3 * sc.T / 2) ≤ Q₂ → (Q₂ : ℝ) ≤ Real.exp (2 * sc.T) → Nonempty (w.InvariantPairApproximation sc' Q₂ a) := by
  obtain ⟨cH, hH⟩ := exists_constant_of_galois_measure hS
  have hN1 : 1 ≤ N := by omega
  have hM1 : 1 ≤ N * cF := by nlinarith
  have hNM : N ≤ N * cF := by nlinarith
  have h0 : 0 ≤ N * cF * cH := Nat.zero_le _
  have hcM : N * cF ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hle_103 : N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_le_7257 : N * cF + N ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have hlo_110 : N * (cF * 4) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_mem_1800 : N * cF * cH ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have h_le_386 : N * cF * (cH * 2) ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  have nor_101 : 2 ≤ 4 * (N * cF * (cH + 1)) := by nlinarith
  refine ⟨4 * (N * cF * (cH + 1)), fun w sc g hR hco_100 => ?_⟩
  obtain ⟨⟨he, h_mem_1684⟩, hK, h_loc_12435, h_loc_22088, hlo, hΛ, hfl, h_loc_5707, h_le_5311⟩ := hR
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have h_le_1699 : 1 ≤ g.β := (one_le_pow₀ pol_110).trans h_loc_22088
  have h_loc_8098 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_le_6472 := lower_scale_le_height sc
  have h_le_7130 : (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) ≤ sc.Y := hlo.trans h_le_6472
  have h_le_6454 : 1 ≤ sc.Y := (one_le_pow₀ h_loc_8098).trans h_le_7130
  have h_mem_1528 : 0 < sc.Y := by linarith
  have h_loc_13118 : sc.Y ^ sc.n ≤ Real.exp sc.T := by
    calc sc.Y ^ sc.n = Real.exp (sc.n * Real.log sc.Y) := by
          rw [← Real.log_pow, Real.exp_log (pow_pos h_mem_1528 _)]
      _ ≤ Real.exp sc.T := Real.exp_le_exp.mpr sc.log_bound_eq
  have h_diff_28 : sc.Y ≤ Real.exp sc.T :=
    (le_self_pow₀ h_le_6454 (by have := sc.one_le_parameter; omega)).trans h_loc_13118
  have h_le_3901 : sc.T ≤ sc.T ^ N := le_self_pow₀ pol_110 (by omega)
  have h_le_7053 : sc.T ^ N ≤ sc.T ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ pol_110 hle_103
  have hme_102 : sc.T ^ (4 * (N * cF * (cH + 1))) ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) :=
    pow_le_pow_left₀ adj_101.le (le_mul_of_one_le_left adj_101.le h_le_1699) _
  have h_le_7525 : sc.T ^ N ≤ sc.G := h_le_7053.trans (hme_102.trans hco_100)
  have h_lt_47 : 0 < sc.T ^ N := pow_pos adj_101 N
  have he0 : 0 < ((sc.T ^ N) ^ cF)⁻¹ := inv_pos.mpr (pow_pos h_lt_47 cF)
  have h_le_49 : ((sc.T ^ N) ^ cF)⁻¹ ≤ 1 / sc.T ^ N := by
    rw [one_div]
    exact inv_anti₀ h_lt_47 (le_self_pow₀ (one_le_pow₀ pol_110) (by omega))
  have hee : sc.e ≤ ((sc.T ^ N) ^ cF)⁻¹ := by
    refine he.trans ?_
    rw [← pow_mul]
    exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 hcM)
  have h_loc_6344 : sc.e / sc.T ≤ ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N := by
    have h1 : ((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N = (sc.T ^ (N * cF + N))⁻¹ := by
      rw [div_eq_mul_inv, ← mul_inv, ← pow_mul, ← pow_add]
    rw [h1]
    calc sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
      _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
      _ ≤ (sc.T ^ (N * cF + N))⁻¹ := inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_le_7257)
  have hτ' : sc.τ ≤ (((sc.T ^ N) ^ cF)⁻¹ / sc.T ^ N) ^ 4 :=
    sc.tau_eq_1.trans (pow_le_pow_left₀ (div_nonneg sc.ramification_index_pos.le adj_101.le) h_loc_6344 4)
  have h_loc_20888 : (sc.G / ((sc.T ^ N) ^ cF)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    have hne_106 : 0 ≤ sc.G := by linarith [sc.cubic_splitting_bound]
    refine le_trans ?_ sc.bound_trans_eq
    exact pow_le_pow_left₀ (div_nonneg hne_106 he0.le) (div_le_div_of_nonneg_left hne_106 sc.ramification_index_pos hee) 20
  let sc' : RationalUltrascale :=
    { ω := sc.ω, n := sc.n, T := sc.T ^ N, e := ((sc.T ^ N) ^ cF)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo,
      Y := sc.Y, exists_computable_growth_exponent := sc.exists_computable_growth_exponent, one_le_parameter := sc.one_le_parameter, log_bound_eq := sc.log_bound_eq.trans h_le_3901,
      hundred_le_thirtieth_power := sc.hundred_le_thirtieth_power.trans h_le_3901, cubic_splitting_bound := h_le_7525, ramification_index_pos := he0, linear_count_le_log_cube := h_le_49, tau_pos := sc.tau_pos,
      tau_eq_1 := hτ', bound_trans_eq := h_loc_20888 }
  have polynomial_relation_iff : (sc.T ^ N) ^ cF = sc.T ^ (N * cF) := (pow_mul _ _ _).symm
  have h_le_629 : sc.T ≤ sc.T ^ (N * cF) := le_self_pow₀ pol_110 (by omega)
  have h_loc_23340 : ∀ k : ℕ, N * cF * k ≤ 4 * (N * cF * (cH + 1)) →
      sc.ω.complex_realization_condition ⌊sc.lo⌋₊ ((sc.T ^ (N * cF)) ^ k)⁻¹ := by
    intro k hk
    refine complex_realization h_loc_5707 (inv_anti₀ (pow_pos (pow_pos adj_101 _) _) ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ pol_110 hk
  refine ⟨sc', rfl, rfl, rfl, rfl, rfl, rfl, hee, rfl, rfl, ?_, ?_, ?_, ?_⟩
  ·
    refine ⟨⟨le_rfl, h_mem_1684⟩, hK.trans h_le_3901, h_loc_12435.trans h_le_3901, ?_, ?_, ?_, hfl, ?_, h_le_5311⟩
    · show (sc.T ^ N) ^ cF ≤ g.β
      rw [polynomial_relation_iff]
      exact (pow_le_pow_right₀ pol_110 hcM).trans h_loc_22088
    · exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hN1 hcM).trans hlo
    · exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hN1 hcM).trans hΛ
    · show sc.ω.complex_realization_condition ⌊sc.lo⌋₊ ((sc.T ^ N) ^ cF)⁻¹
      rw [polynomial_relation_iff, ← pow_one (sc.T ^ (N * cF))]
      exact h_loc_23340 1 (by rw [mul_one]; exact hcM)
  ·
    show sc.Y ^ sc.n * (g.β * sc.T ^ N) ^ (cF * (sc.n + 1)) ≤ Real.exp (3 * sc.T / 2)
    have hx0 : 0 ≤ (g.β * sc.T ^ N) ^ cF := by positivity
    have h_le_4468 : ((g.β * sc.T ^ N) ^ cF) ^ 4 ≤ sc.Y := by
      rw [← pow_mul]
      exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hN1 hlo_110).trans h_le_7130
    have hxn : ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp (sc.T / 2) := by
      have h1 : (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4 ≤ Real.exp (sc.T / 2) ^ 4 := by
        calc (((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1)) ^ 4
            = (((g.β * sc.T ^ N) ^ cF) ^ 4) ^ (sc.n + 1) := by ring
          _ ≤ sc.Y ^ (sc.n + 1) := pow_le_pow_left₀ (by positivity) h_le_4468 _
          _ ≤ sc.Y ^ (sc.n * 2) := pow_le_pow_right₀ h_le_6454 (by have := sc.one_le_parameter; omega)
          _ = (sc.Y ^ sc.n) ^ 2 := pow_mul _ _ _
          _ ≤ Real.exp sc.T ^ 2 := pow_le_pow_left₀ (by positivity) h_loc_13118 2
          _ = Real.exp (sc.T / 2) ^ 4 := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
      exact (pow_le_pow_iff_left₀ (by positivity) (Real.exp_pos _).le (by norm_num)).mp h1
    rw [pow_mul]
    calc sc.Y ^ sc.n * ((g.β * sc.T ^ N) ^ cF) ^ (sc.n + 1) ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
          mul_le_mul h_loc_13118 hxn (by positivity) (Real.exp_pos _).le
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
  ·
    have h_loc_2926 : g.β ^ 2 ≤ Real.exp sc.T := by
      calc g.β ^ 2 ≤ (g.β * sc.T) ^ 2 := pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) pol_110) 2
        _ ≤ (g.β * sc.T) ^ (4 * (N * cF * (cH + 1))) := pow_le_pow_right₀ h_loc_8098 nor_101
        _ ≤ Real.exp sc.T := h_le_7130.trans h_diff_28
    have h_loc_3863 := le_exp_half_of_sq_le_exp (by linarith) h_loc_2926
    have h4 : (4 : ℝ) ≤ Real.exp (sc.T / 2) := by
      have := Real.add_one_le_exp (sc.T / 2); linarith [sc.hundred_le_thirtieth_power]
    have h_loc_1940 : 0 ≤ Real.exp (sc.T / 2) := (Real.exp_pos _).le
    calc 4 * g.β * Real.exp (sc.T / 2)
        ≤ Real.exp (sc.T / 2) * Real.exp (sc.T / 2) * Real.exp (sc.T / 2) :=
          mul_le_mul (mul_le_mul h4 h_loc_3863 (by linarith) h_loc_1940) le_rfl h_loc_1940 (mul_nonneg h_loc_1940 h_loc_1940)
      _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  ·
    intro a Q₂ _ hst h_loc_18428 hle h_loc_8283 h_le_947
    have hW : AdmissibleScale cH sc' g (sc.T ^ (N * cF)) := by
      refine ⟨hK.trans h_le_629, h_loc_12435.trans h_le_629, ?_, ?_, ?_, hfl, ?_, h_le_5311⟩
      · rw [← pow_mul]
        exact (pow_le_pow_right₀ pol_110 h_mem_1800).trans h_loc_22088
      · exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hM1 h_mem_1800).trans hlo
      · exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hM1 h_mem_1800).trans hΛ
      · exact h_loc_23340 cH h_mem_1800
    have h_mem_949 : (g.β * sc.T ^ (N * cF)) ^ cH ≤ sc'.G :=
      (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hM1 h_mem_1800).trans hco_100
    have h_loc_3988 : sc'.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
      show sc.τ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹
      have h_le_8340 : 0 ≤ sc.e / sc.T := div_nonneg sc.ramification_index_pos.le adj_101.le
      have h_le_4145 : sc.e / sc.T ≤ sc.e := div_le_self sc.ramification_index_pos.le pol_110
      have he1 : sc.e ≤ 1 := sc.linear_count_le_log_cube.trans (by rw [div_le_one adj_101]; exact pol_110)
      calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.tau_eq_1
        _ ≤ sc.e / sc.T := pow_le_of_le_one h_le_8340 (h_le_4145.trans he1) (by norm_num)
        _ ≤ sc.e := h_le_4145
        _ ≤ (sc.T ^ (4 * (N * cF * (cH + 1))))⁻¹ := he
        _ ≤ ((sc.T ^ (N * cF)) ^ cH)⁻¹ := by
            rw [← pow_mul]
            exact inv_anti₀ (pow_pos adj_101 _) (pow_le_pow_right₀ pol_110 h_mem_1800)
    have height_bound_scaled_monomial : sc'.Y ^ sc'.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂ := by
      show sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Q₂
      have hx2 : ((g.β * sc.T ^ (N * cF)) ^ cH) ^ 2 ≤ Real.exp sc.T := by
        rw [← pow_mul]
        exact (mul_pow_pow_le_pow_mul h_le_1699 pol_110 hM1 h_le_386).trans (h_le_7130.trans h_diff_28)
      have hx := le_exp_half_of_sq_le_exp (by positivity) hx2
      calc sc.Y ^ sc.n * (g.β * sc.T ^ (N * cF)) ^ cH ≤ Real.exp sc.T * Real.exp (sc.T / 2) :=
            mul_le_mul h_loc_13118 hx (by positivity) (Real.exp_pos _).le
        _ = Real.exp (3 * sc.T / 2) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ Q₂ := h_loc_8283
    have hQ : (Q₂ : ℝ) ≤ Real.exp sc'.T := by
      show (Q₂ : ℝ) ≤ Real.exp (sc.T ^ N)
      refine h_le_947.trans (Real.exp_le_exp.mpr ?_)
      calc 2 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.hundred_le_thirtieth_power]
        _ ≤ sc.T ^ N := pow_le_pow_right₀ pol_110 hN
    have h_loc_10516 : sc'.T ≤ sc.T ^ (N * cF) := by
      show sc.T ^ N ≤ sc.T ^ (N * cF)
      exact pow_le_pow_right₀ pol_110 hNM
    have hinv : (sc.T ^ (N * cF))⁻¹ ≤ sc'.e := by
      show (sc.T ^ (N * cF))⁻¹ ≤ ((sc.T ^ N) ^ cF)⁻¹
      rw [polynomial_relation_iff]
    exact hH w sc' g (sc.T ^ (N * cF)) h_loc_10516 hinv hW h_mem_949 h_loc_3988 h_mem_1684 a Q₂ hst h_loc_18428 hle height_bound_scaled_monomial hQ

end ExtendedRiemannHypothesis_1.OppositeUnipotentFactorization.UnipotentFactorBounds
