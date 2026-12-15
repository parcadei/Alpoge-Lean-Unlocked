module

public import P.FiniteBallRegion_M22158
public import P.FiniteBallConditionOfLe_M17259

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.PrimeMeasureTheory

private theorem log_window_index_unique (g : FiniteSetWithZeroAndFinset) {i j : ℕ} {μ : ℝ} (hi : μ ∈ g.tendsto_centered_value_log i) (hj : μ ∈ g.tendsto_centered_value_log j) :
    i = j := by
  simp only [FiniteSetWithZeroAndFinset.tendsto_centered_value_log, Set.mem_Ioc] at hi hj
  have key : ∀ a b : ℕ, a < b → g.β * Real.exp (((a : ℝ) + 1) * g.η) ≤ g.β * Real.exp ((b : ℝ) * g.η) := by
    intro a b hab
    have hab' : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab' g.inv_sq_pos.le))
      g.beta_condition.le
  by_contra eva_108
  rcases Nat.lt_or_gt_of_ne eva_108 with h | h
  · exact absurd (hi.2.trans (key i j h)) (not_le.mpr hj.1)
  · exact absurd (hj.2.trans (key j i h)) (not_le.mpr hi.1)

private theorem ball_region_indicator_bound (g : FiniteSetWithZeroAndFinset) (n m i₀ kl linear_approximation_filter : ℕ) (hmn : m ≤ n) (hK : i₀ + linear_approximation_filter ≤ g.K) :
    nonnegative_function_family_bound n (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) ∧
      g.is_ball_bound (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1)) ∧
      ∀ d μ, Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1) d μ ≤ 1 := by
  classical
  have hle : ∀ μ, (finite_ball_region g i₀ kl linear_approximation_filter).indicator (1 : ℝ → ℝ≥0) μ ≤ 1 := fun μ =>
    Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => zero_le_one)
  have hle' : ∀ d μ, Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1) d μ ≤ 1 := fun d μ => by
    simp only [Cone.pri_103]
    split_ifs
    · exact hle μ
    · exact zero_le_one
  have hmeas : MeasurableSet (finite_ball_region g i₀ kl linear_approximation_filter) := by
    unfold finite_ball_region
    exact Finset.measurableSet_biUnion _ (fun i _ => by unfold FiniteSetWithZeroAndFinset.tendsto_centered_value_log; exact measurableSet_Ioc)
  have key : ∀ i ν, ν ∈ g.tendsto_centered_value_log i →
      (ν ∈ finite_ball_region g i₀ kl linear_approximation_filter ↔ i ∈ Finset.Ico (i₀ - kl) (i₀ + linear_approximation_filter)) := by
    intro i ν hν
    simp only [finite_ball_region, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨j, hj, h_arg_2922⟩
      obtain rfl := log_window_index_unique g hν h_arg_2922
      exact hj
    · intro h
      exact ⟨i, h, hν⟩
  refine ⟨⟨fun d => ?_, ⟨1, hle'⟩, fun d μ => ?_, fun d hd => ?_⟩, ⟨fun d i _ μ hμ μ' hμ' => ?_, fun d μ hμ => ?_⟩,
    hle'⟩
  · simp only [Cone.pri_103]
    split_ifs
    · exact measurable_one.indicator hmeas
    · exact measurable_zero
  · simp only [Cone.pri_103]
    split_ifs with h1 h2
    · exact le_rfl
    · omega
    · simp
    · exact le_rfl
  · simp only [Cone.pri_103]
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  · simp only [Cone.pri_103]
    split_ifs
    · simp only [Set.indicator_apply, key i μ hμ, key i μ' hμ', Pi.one_apply]
    · rfl
  · simp only [Cone.pri_103]
    split_ifs
    · have hnot : μ ∉ finite_ball_region g i₀ kl linear_approximation_filter := by
        intro hb
        simp only [finite_ball_region, Set.mem_iUnion, exists_prop, Finset.mem_Ico] at hb
        obtain ⟨j, ⟨_, hj⟩, h_loc_6509⟩ := hb
        exact hμ j (by omega) h_loc_6509
      simp [hnot]
    · rfl

private theorem geometric_denominator_growth {m : ℕ} {K : ℝ} (hK : 0 ≤ K) (B M : ℕ) (hM1 : 1 ≤ M)
    (hM : ((m : ℝ) + 1) * 6 ^ m * K ≤ M) :
    ExtendedRiemannHypothesis_1.Filter.denominator_growth_condition K (fun i : Fin (m + 1) => B * M ^ (m - (i : ℕ))) := by
  intro i
  dsimp only
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have h_loc_21332 : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  by_cases hi : (i : ℕ) < m
  · obtain ⟨d, hd⟩ : ∃ d, m - (i : ℕ) = d + 1 := ⟨m - (i : ℕ) - 1, by omega⟩
    have h_loc_5629 : ∀ l ∈ Finset.univ.filter (fun l : Fin (m + 1) => i < l),
        ((l : ℕ).choose i : ℝ) * 3 ^ ((l : ℕ) - i) * (((B * M ^ (m - (l : ℕ)) : ℕ) : ℝ)) * K ≤
          6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K := by
      intro l hl
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
      have intermediate_valuation_condition_holds_2 : (i : ℕ) < l := hl
      have hlm : (l : ℕ) ≤ m := Nat.lt_succ_iff.mp l.2
      have h1 : ((l : ℕ).choose i : ℝ) ≤ 2 ^ m := by
        calc ((l : ℕ).choose i : ℝ) ≤ (2 : ℝ) ^ (l : ℕ) := by exact_mod_cast Nat.choose_le_two_pow _ _
          _ ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hlm
      have h2 : (3 : ℝ) ^ ((l : ℕ) - i) ≤ 3 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 : (M : ℝ) ^ (m - (l : ℕ)) ≤ (M : ℝ) ^ d := pow_le_pow_right₀ h_loc_21332 (by omega)
      have abv_100 : (6 : ℝ) ^ m = 2 ^ m * 3 ^ m := by rw [← mul_pow]; norm_num
      push_cast
      rw [abv_100]
      gcongr
    have hcard : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) ≤ m + 1 := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin (m + 1))) (fun l => i < l)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    have s1 := (Finset.sum_le_sum h_loc_5629)
    rw [Finset.sum_const, nsmul_eq_mul] at s1
    have s2 : ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤ (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) := by
      have e : (((B * M ^ (m - (i : ℕ)) : ℕ)) : ℝ) = B * (M : ℝ) ^ d * M := by
        push_cast
        rw [hd, pow_succ, ← mul_assoc]
      rw [e]
      have h_le_2943 : 0 ≤ (B : ℝ) * (M : ℝ) ^ d := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hM h_le_2943]
    have mul_vec_eq_zero_of_det_ne_zero : ((Finset.univ.filter (fun l : Fin (m + 1) => i < l)).card : ℝ) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) ≤
        ((m : ℝ) + 1) * (6 ^ m * ((B : ℝ) * (M : ℝ) ^ d) * K) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    exact s1.trans (mul_vec_eq_zero_of_det_ne_zero.trans s2)
  · have hemp : Finset.univ.filter (fun l : Fin (m + 1) => i < l) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro l _ h
      have h' : (i : ℕ) < l := h
      have := l.2
      omega
    rw [hemp, Finset.sum_empty]
    positivity

private theorem each_le_triple_product {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    a ≤ a * b * c ∧ b ≤ a * b * c ∧ c ≤ a * b * c := by
  have hab : 1 ≤ a * b := one_le_mul_of_one_le_of_one_le ha hb
  refine ⟨?_, ?_, ?_⟩
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_left hb (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc b = 1 * b := (one_mul b).symm
      _ ≤ a * b := mul_le_mul_of_nonneg_right ha (by linarith)
      _ = a * b * 1 := (mul_one _).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_left hc (by linarith)
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ a * b * c := mul_le_mul_of_nonneg_right hab (by linarith)

set_option maxHeartbeats 800000 in
theorem modular_scale_estimate_1 (hH : galois_field_measure_condition) : ∀ c₁ : ℕ, ∃ C c : ℕ, ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), RationalMatrixAlgebraConditions c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl linear_approximation_filter : ℕ),
      CommonModulusApproximation_1 C c sc g ε Θ r κ m N ϖ i₀ kl linear_approximation_filter → sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) / 4 →
      AdmissibleScale c sc g sc.e⁻¹ → (g.β * sc.e⁻¹) ^ c ≤ sc.G → sc.τ ≤ (sc.e⁻¹ ^ c)⁻¹ →
    ∀ valuation_range : ℝ, Real.log valuation_range ≤ Θ ^ 2 →
    ∃ (Q' : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q' i)),
      (∀ i, max 1 valuation_range * (g.β * sc.T) ^ c₁ ≤ Q' i) ∧ (∀ i, sc.T ^ (1 / 2000 : ℝ) ≤ Real.log (Q' i)) ∧
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) ∧ denominator_growth_condition ((g.β * sc.T) ^ c₁) Q' ∧
      Nonempty (∀ i, w.InvariantPairApproximation sc (Q' i) (Cone.pri_103 m ((finite_ball_region g i₀ kl linear_approximation_filter).indicator 1))) ∧
      ∃ R' : ℕ, (ϖ : ℝ) * sc.G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ sc.G ^ 4 := by
  intro c₁
  obtain ⟨cF, hF⟩ := exists_measure_approximation_exponent hH
  refine ⟨0, 4000 * (c₁ + cF + 10), ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl linear_approximation_filter hS h_loc_24771 hW hG hτ valuation_range h_loc_7091
  have hc : cF ≤ 4000 * (c₁ + cF + 10) := by omega
  have adj_101 : (0 : ℝ) < sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have he0 := sc.ramification_index_pos
  have h_loc_17865 : sc.T ≤ sc.e⁻¹ := (le_inv_comm₀ adj_101 he0).2 (by simpa [one_div] using sc.linear_count_le_log_cube)
  have he1 : (1 : ℝ) ≤ sc.e⁻¹ := pol_110.trans h_loc_17865
  have h_le_1248 : AdmissibleScale cF sc g sc.e⁻¹ := AdmissibleScale.finite_ball_condition_of_le hW he1 hc
  obtain ⟨⟨-, h_mem_1684⟩, h_le_8599⟩ := hE.log_terms_le_fractional_powers
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans h_le_8599.2.2.1
  have h_loc_16753 : (1 : ℝ) ≤ g.β * sc.e⁻¹ := one_le_mul_of_one_le_of_one_le h_le_1699 he1
  have h_loc_8098 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_1699 pol_110
  have h_loc_23403 : (g.β * sc.e⁻¹) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_loc_16753 hc).trans hG
  have h_mem_715 : sc.τ ≤ (sc.e⁻¹ ^ cF)⁻¹ :=
    hτ.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ he1 hc))
  obtain ⟨P₀, hP₀⟩ := Finset.nonempty_of_sum_ne_zero (s := sc.ω.S) (f := sc.ω.w)
    (by rw [sc.ω.sum_fiber_eq_sum_sigma]; norm_num)
  have h_le_6472 : sc.lo ≤ sc.Y := (sc.exists_computable_growth_exponent P₀ hP₀).1.trans (sc.exists_computable_growth_exponent P₀ hP₀).2
  have h_le_8735 : (g.β * sc.e⁻¹) ^ cF ≤ sc.lo := (pow_le_pow_right₀ h_loc_16753 hc).trans hW.2.2.2.1
  have h_le_6454 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_loc_16753).trans h_le_8735).trans h_le_6472
  have h_mem_1528 : (0 : ℝ) < sc.Y := by linarith
  have h_le_4983 : g.β ≤ sc.Y := by
    have h1 : g.β ≤ g.β ^ (4000 * (c₁ + cF + 10)) := le_self_pow₀ h_le_1699 (by omega)
    have h2 : g.β ^ (4000 * (c₁ + cF + 10)) ≤ (g.β * sc.T) ^ (4000 * (c₁ + cF + 10)) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) pol_110) _
    exact ((h1.trans h2).trans h_le_8599.2.2.2.1).trans h_le_6472
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 4000 : ℝ) := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; positivity
  have h_loc_23 : sc.T = u ^ (4000 : ℕ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_le_1310 : sc.T ^ (1 / 2000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have h_loc_22993 : sc.T ^ (1 / 1000 : ℝ) = u ^ 4 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul adj_101.le]; norm_num
  have hΘ := hS.hundred_le_theta
  have h_le_999 : Θ ^ (c₁ + cF + 10) ≤ u := by
    have h : (Θ ^ (c₁ + cF + 10)) ^ (4000 : ℕ) ≤ u ^ (4000 : ℕ) := by
      rw [← h_loc_23, ← pow_mul, mul_comm]; exact hS.theta_pow_le_scale
    exact le_of_pow_le_pow_left₀ (by norm_num) hu0.le h
  have h_le_5124 : Θ ≤ u := (le_self_pow₀ (by linarith) (by omega)).trans h_le_999
  have hc0 : (0 : ℝ) ≤ c₁ := Nat.cast_nonneg _
  have h_loc_24 : 10 ^ 6 * ((c₁ : ℝ) + 1) ≤ u := by
    have hb : (c₁ : ℝ) + 1 ≤ 100 ^ c₁ := by
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 99 by norm_num) c₁
      norm_num at this
      linarith
    have h_loc_18083 : (100 : ℝ) ^ (c₁ + cF + 10) ≤ Θ ^ (c₁ + cF + 10) := pow_le_pow_left₀ (by norm_num) hΘ _
    have h2 : (100 : ℝ) ^ c₁ * 100 ^ 10 ≤ 100 ^ (c₁ + cF + 10) := by
      rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (10 : ℝ) ^ 6 * ((c₁ : ℝ) + 1) ≤ 100 ^ c₁ * 100 ^ 10 := by
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 100) c₁]
    linarith
  have hu1 : 1 ≤ u := by linarith
  have h_loc_24055 : (m : ℝ) ≤ u := by
    have h1 : (m : ℝ) ≤ r := by exact_mod_cast hS.index_le_radius
    linarith [hS.r_le]
  have h_loc_3706 : Real.log sc.Y ≤ u := hS.log_scale_bound_1.trans h_le_5124
  have h_le_2928 : Real.log g.β ≤ u := (Real.log_le_log (by linarith) h_le_4983).trans h_loc_3706
  have h_loc_3903 : Real.log sc.T ≤ 4000 * u := by
    rw [h_loc_23, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hu0
    push_cast
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (g.β * sc.T) ^ c₁ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hK]; exact one_le_pow₀ h_loc_8098
  have h_loc_23058 : Real.log K ≤ c₁ * (4001 * u) := by
    rw [hK, Real.log_pow, Real.log_mul (by linarith) (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0
  have hR1 : (1 : ℝ) ≤ max 1 valuation_range := le_max_left _ _
  have h_loc_15062 : Real.log (max 1 valuation_range) ≤ u ^ 2 := by
    have h_le_1350 : Θ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by linarith) h_le_5124 2
    rcases le_or_gt valuation_range 1 with h | h
    · rw [max_eq_left h, Real.log_one]; positivity
    · rw [max_eq_right h.le]; linarith
  obtain ⟨dedekind_weierstrass_of_integrality, submodule_norm_bounds⟩ : ∃ dedekind_weierstrass_of_integrality : ℝ, dedekind_weierstrass_of_integrality = sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF := ⟨_, rfl⟩
  have h_le_7080 : 1 ≤ dedekind_weierstrass_of_integrality := by
    rw [submodule_norm_bounds]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_6454) (one_le_pow₀ h_loc_16753)
  have h_le_6040 : Real.log dedekind_weierstrass_of_integrality ≤ u ^ 4 / 4 + u := by
    rw [submodule_norm_bounds, Real.log_mul (pow_pos h_mem_1528 _).ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h1 : Real.log ((g.β * sc.e⁻¹) ^ cF) ≤ Real.log sc.Y :=
      Real.log_le_log (pow_pos (by linarith) _) (h_le_8735.trans h_le_6472)
    have h2 := h_loc_24771
    rw [h_loc_22993] at h2
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Real.exp (u ^ 2) * (max 1 valuation_range * K) * dedekind_weierstrass_of_integrality := ⟨_, rfl⟩
  have number_field_polynomial_4 : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (by positivity)
  have hRK : 1 ≤ max 1 valuation_range * K := one_le_mul_of_one_le_of_one_le hR1 hK1
  obtain ⟨hXE, h_arg_13327, h_arg_13271⟩ := each_le_triple_product number_field_polynomial_4 hRK h_le_7080
  rw [← hX] at hXE h_arg_13327 h_arg_13271
  have hX1 : 1 ≤ X := number_field_polynomial_4.trans hXE
  have h_le_3053 : Real.log X ≤ u ^ 2 + (u ^ 2 + c₁ * (4001 * u)) + (u ^ 4 / 4 + u) := by
    have h_loc_1940 : 0 < Real.exp (u ^ 2) := Real.exp_pos _
    have h_lt_918 : 0 < max 1 valuation_range * K := by linarith
    rw [hX, Real.log_mul (mul_pos h_loc_1940 h_lt_918).ne' (by linarith : (0 : ℝ) < dedekind_weierstrass_of_integrality).ne',
      Real.log_mul h_loc_1940.ne' h_lt_918.ne', Real.log_exp,
      Real.log_mul (by linarith : (0 : ℝ) < max 1 valuation_range).ne' (by linarith : (0 : ℝ) < K).ne']
    linarith
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = ⌈X⌉₊ := ⟨_, rfl⟩
  have hXB : X ≤ B := by rw [hB]; exact Nat.le_ceil X
  have submodule_independence : (B : ℝ) ≤ 2 * X := by
    rw [hB]; linarith [Nat.ceil_lt_add_one (show 0 ≤ X by linarith)]
  have hB1 : 1 ≤ B := by exact_mod_cast hX1.trans hXB
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈K⌉₊ * ((m + 1) * 6 ^ m) := ⟨_, rfl⟩
  have hKc : K ≤ (⌈K⌉₊ : ℝ) := Nat.le_ceil K
  have h_loc_1801 : (⌈K⌉₊ : ℝ) ≤ 2 * K := by linarith [Nat.ceil_lt_add_one (show 0 ≤ K by linarith)]
  have h_loc_13757 : (M : ℝ) = (⌈K⌉₊ : ℝ) * (((m : ℝ) + 1) * 6 ^ m) := by rw [hM]; push_cast; ring
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hP1 : (1 : ℝ) ≤ ((m : ℝ) + 1) * 6 ^ m :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by norm_num))
  have h_loc_7959 : ((m : ℝ) + 1) * 6 ^ m * K ≤ M := by
    rw [h_loc_13757, mul_comm]; exact mul_le_mul_of_nonneg_right hKc (by linarith)
  have h_loc_5528 : (1 : ℝ) ≤ M := by rw [h_loc_13757]; exact one_le_mul_of_one_le_of_one_le (hK1.trans hKc) hP1
  have hM1 : 1 ≤ M := by exact_mod_cast h_loc_5528
  have h_le_110 : Real.log (((m : ℝ) + 1) * 6 ^ m) ≤ 6 * u := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (m : ℝ) + 1 by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
    linarith [mul_le_mul_of_nonneg_left h2 hm0]
  have h_le_2254 : Real.log M ≤ 1 + c₁ * (4001 * u) + 6 * u := by
    have first_period_eq : (0 : ℝ) < M := by linarith
    have h1 : Real.log M ≤ Real.log (2 * K * (((m : ℝ) + 1) * 6 ^ m)) :=
      Real.log_le_log first_period_eq (by rw [h_loc_13757]; exact mul_le_mul_of_nonneg_right h_loc_1801 (by linarith))
    rw [Real.log_mul (by linarith : (0 : ℝ) < 2 * K).ne' (by linarith : (0 : ℝ) < ((m : ℝ) + 1) * 6 ^ m).ne',
      Real.log_mul (by norm_num) (by linarith : (0 : ℝ) < K).ne'] at h1
    linarith [Real.log_two_lt_d9]
  have h_loc_2990 : ∀ i : Fin (m + 1), Real.log ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ u ^ 4 / 2 := by
    intro i
    have hB0 : (0 : ℝ) < B := by exact_mod_cast hB1
    push_cast
    rw [Real.log_mul hB0.ne' (pow_pos (by linarith) _).ne', Real.log_pow]
    have h_le_7457 : Real.log B ≤ 1 + Real.log X := by
      have h := Real.log_le_log hB0 submodule_independence
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith [Real.log_two_lt_d9]
    have h_le_8833 : 0 ≤ Real.log M := Real.log_nonneg h_loc_5528
    have hmi : ((m - (i : ℕ) : ℕ) : ℝ) ≤ u := by
      have : ((m - (i : ℕ) : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le _ _
      linarith
    have h3 : ((m - (i : ℕ) : ℕ) : ℝ) * Real.log M ≤ u * (1 + c₁ * (4001 * u) + 6 * u) :=
      mul_le_mul hmi h_le_2254 h_le_8833 hu0.le
    have hu2 : u ≤ u ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hu0.le hu1
    have mul_106 : c₁ * u ≤ c₁ * u ^ 2 := by
      rw [sq, ← mul_assoc]; exact le_mul_of_one_le_right (mul_nonneg hc0 hu0.le) hu1
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : 11 + 8002 * (c₁ : ℝ) ≤ u / 100 := by linarith
    have scaled_product_le_scaled_sq : u ^ 2 * (11 + 8002 * (c₁ : ℝ)) ≤ u ^ 2 * (u / 100) :=
      mul_le_mul_of_nonneg_left ad_mul_vec_eq_inclusion_mul_ad_mul_projection (sq_nonneg u)
    have connected_invariant_open_comparison : u ^ 2 * (u / 100) ≤ u ^ 4 / 4 := by
      have := mul_nonneg (pow_nonneg hu0.le 3) (show (0 : ℝ) ≤ u / 4 - 1 / 100 by linarith)
      linarith
    linarith
  have h_le_6969 : u ^ 4 / 2 ≤ sc.T := by
    rw [← h_loc_22993]
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
        _ = sc.T := Real.rpow_one _
    have h2 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    linarith
  have h_lt_421 : ∀ i : Fin (m + 1), (0 : ℝ) < ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact mul_pos (by exact_mod_cast hB1) (pow_pos (by linarith) _)
  have h_loc_19629 : ∀ i : Fin (m + 1), ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) ≤ Real.exp sc.T := by
    intro i
    rw [← Real.exp_log (h_lt_421 i)]
    exact Real.exp_le_exp.mpr ((h_loc_2990 i).trans h_le_6969)
  have h_loc_22689 : ∀ i : Fin (m + 1), (B : ℝ) ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    push_cast
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h_loc_5528)
  have height_bound_scaled_monomial : ∀ i : Fin (m + 1),
      sc.Y ^ sc.n * (g.β * sc.e⁻¹) ^ cF ≤ ((B * M ^ (m - (i : ℕ)) : ℕ) : ℝ) := by
    intro i
    rw [← submodule_norm_bounds]
    exact (h_arg_13271.trans hXB).trans (h_loc_22689 i)
  obtain ⟨hst, hon, hle⟩ := ball_region_indicator_bound g sc.n m i₀ kl linear_approximation_filter (hS.index_le_radius.trans hS.r_le_n) hS.index_add_offset_le
  have h_loc_11407 : ∀ i : Fin (m + 1), NeZero (B * M ^ (m - (i : ℕ))) := fun i =>
    NeZero.of_pos (Nat.mul_pos hB1 (pow_pos hM1 _))
  have hϖ : (ϖ : ℝ) ≤ sc.G := by
    rw [hS.radius_eq_scaled_exp]
    have h1 : Real.exp (i₀ * g.η) ≤ sc.T := by
      refine le_trans (Real.exp_le_exp.mpr ?_) h_le_8599.2.1
      have : (i₀ : ℝ) ≤ g.K := by exact_mod_cast (show i₀ ≤ g.K by have := hS.index_add_offset_le; omega)
      exact mul_le_mul_of_nonneg_right this g.inv_sq_pos.le
    have h2 : g.β * sc.T ≤ sc.G := le_trans (le_self_pow₀ h_loc_8098 (by omega)) hE.exi_138
    have : g.β * Real.exp (i₀ * g.η) ≤ g.β * sc.T := mul_le_mul_of_nonneg_left h1 (by linarith)
    linarith
  rw [← hK]
  refine ⟨fun i => B * M ^ (m - (i : ℕ)), h_loc_11407, fun i => ?_, fun i => ?_, fun i => ?_, ?_, ?_, ?_⟩
  · exact (h_arg_13327.trans hXB).trans (h_loc_22689 i)
  · rw [h_le_1310, ← Real.log_exp (u ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) ((hXE.trans hXB).trans (h_loc_22689 i))
  · rw [h_loc_22993]
    exact h_loc_2990 i
  · exact geometric_denominator_growth (by linarith) B M hM1 h_loc_7959
  · exact ⟨fun i => by
      haveI := h_loc_11407 i
      exact (hF w sc g sc.e⁻¹ h_loc_17865 (by rw [inv_inv]) h_le_1248 h_loc_23403 h_mem_715 h_mem_1684 _ _ hst hon hle (height_bound_scaled_monomial i) (h_loc_19629 i)).some⟩
  · refine ⟨⌈(ϖ : ℝ) * sc.G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
    have h0 : 0 ≤ (ϖ : ℝ) * sc.G ^ 2 := by positivity
    have hc' := Nat.ceil_lt_add_one h0
    have h_le_50 : 100 ≤ sc.G := by linarith [sc.cubic_splitting_bound, sc.hundred_le_thirtieth_power]
    have h3 : (ϖ : ℝ) * sc.G ^ 2 ≤ sc.G ^ 3 := by
      linarith [mul_le_mul_of_nonneg_right hϖ (sq_nonneg sc.G)]
    have h4 : sc.G ^ 3 + 1 ≤ sc.G ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ sc.G - 1 by linarith)
        (pow_nonneg (by linarith : (0 : ℝ) ≤ sc.G) 3), one_le_pow₀ (n := 3) (by linarith : (1 : ℝ) ≤ sc.G)]
    linarith

end ExtendedRiemannHypothesis_1.Filter.ExceptionalIntervals
