module
public import P.UltrascaleParameterBounds_M71440
public import P.ResidueDerivationData_M92805
public import P.UltrascalePowerBounds_M06661
public import P.GaloisFieldMeasure_M55327
public import P.NumberFieldApproximationData_M04769
public import P.UltrascaleSizeUpperBound_M17051

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility ExtendedRiemannHypothesis_1.matrix_sequence_bound_1 ExtendedRiemannHypothesis_1.Filter

open Classical

private theorem affine_relation_at_integer_scale {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hg : residue_family_bound η m g) (a : σ₀) :
    (RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).AffineRelationSystem m 0 (integer_scale η) := by
  refine ⟨fun k i j hij => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | omega
  · simp only [RootEnumerationCertificate.exists_refined_invariant_approximation]
    split_ifs <;> simp
  · have h1 : ¬ j < g a k := not_lt.2 (le_trans (hg.1 a k) hj)
    simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h1]
  · have hj : j < g a k := by
      by_contra h1
      exact eva_108 (by simp [RootEnumerationCertificate.exists_refined_invariant_approximation, h1])
    obtain ⟨h_loc_16506, h_loc_17678⟩ := hg.2 a k (by omega)
    constructor
    · by_contra hk
      have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
      have hneg : (k : ℝ) * η < 0 := by nlinarith
      have := Real.exp_lt_exp.2 hneg
      rw [Real.exp_zero] at this
      linarith
    · have hle : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [Real.le_log_iff_exp_le (by norm_num)]
        exact h_loc_17678
      have hlt : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      have hk : (k : ℝ) < Real.log 1.8 / η := by
        rw [lt_div_iff₀ hη]
        nlinarith
      exact Int.lt_ceil.2 hk

theorem finite_affine_approximation (hH : galois_field_measure_condition) : ∃ h_arg_3977 : ℕ, ∀ ce : ℕ, h_arg_3977 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : FlatUltrafilterModel) (sc : RationalUltrascale) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) (U : ℝ),
    FiniteEntropy_1.UltrascalePowerBounds ce c B x sc h → UltrascaleParameterBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → residue_family_bound η m g → Real.log q ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 → prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc →
    ∀ Q₀ : ℕ, (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∃ (Q₁ : ℕ) (_ : NeZero Q₁), (q : ℝ) * sc.T ^ 10 ≤ Q₁ ∧ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ ∧
      3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ ∧ Real.log Q₁ ≤ U ∧
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) ∧
      Nonempty (∀ a : σ₀, w.InvariantPairApproximation sc Q₁ ((RootEnumerationCertificate.exists_refined_invariant_approximation (g a)).concatenate_intervals h η)) := by
  obtain ⟨h_arg_3977, hce⟩ := ResidueWeights_2.FiniteWeightSum.ultrascale_size_upper_bound hH
  refine ⟨h_arg_3977, fun ce h_le_1497 => ?_⟩
  obtain ⟨c₁, hc₁⟩ := hce ce h_le_1497
  refine ⟨4, fun C hC => ⟨max c₁ 2000, fun c hc => ?_⟩⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' U h_loc_24702 h_loc_22189 hr1 hrm hmn hlo_138 hq hq' dedekind_valuation double_le_scaled_pow h_loc_22471 Q₀ h_monic_37 h_arg_9779 h_le_8665
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have nor_101 : 2000 ≤ c := le_trans (le_max_right _ _) hc
  have h_loc_6327 : (2000 : ℝ) ≤ c := by exact_mod_cast nor_101
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_thirtieth_power]
  have h_loc_18580 : 0 < sc.T := by linarith
  have coefficient_norm_4 : 1 ≤ Real.log sc.T := by
    rw [Real.le_log_iff_exp_le h_loc_18580]
    have := Real.exp_one_lt_d9
    linarith [sc.hundred_le_thirtieth_power]
  have h_le_3732 : 1 ≤ h := le_trans (one_le_pow₀ pol_110) h_loc_24702.scale_pow_le_2
  have h_loc_7722 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_le_3732 pol_110
  have h_le_6454 : 1 ≤ sc.Y := by
    have eva_108 : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := sc.ω.sum_fiber_eq_sum_sigma
      rw [hS, Finset.sum_empty] at h1
      norm_num at h1
    obtain ⟨P, hP⟩ := eva_108
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast sc.ω.seven_le_mem P hP
    have h_loc_19448 := (sc.exists_computable_growth_exponent P hP).2
    have : ((P : ℕ) : ℝ) ≤ sc.Y := h_loc_19448
    linarith
  have h_loc_17531 : (1 : ℝ) ≤ q' :=
    le_trans (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_6454) (one_le_pow₀ h_loc_7722)) hq'
  have h_ne_zero_1243 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ pol_110
  have h_loc_15957 : (1 : ℝ) ≤ Q₀ := le_trans (one_le_mul_of_one_le_of_one_le h_loc_17531 h_ne_zero_1243) h_monic_37
  have h_lt_460 : (0 : ℝ) < Q₀ := by linarith
  have h_le_8335 : 10 * Real.log sc.T ≤ Real.log Q₀ := by
    have h1 := Real.log_le_log (by positivity) h_monic_37
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 := Real.log_nonneg h_loc_17531
    push_cast at h1
    linarith
  have form_nonneg_of_mem : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast h_loc_22189.measure_eq_of_bound
  have h_le_1542 : 4 * (sc.n : ℝ) ≤ C * sc.n := mul_le_mul_of_nonneg_right hC form_nonneg_of_mem
  have extension_size_le : 2000 * Real.log sc.T ≤ c * Real.log sc.T := mul_le_mul_of_nonneg_right h_loc_6327 (by linarith)
  have h_loc_21316 : 2005 * Real.log sc.T ≤ U := by linarith
  have hΘ : Θ ≤ U / 10 := by
    have h_le_5806 : (1 : ℝ) ≤ Θ := by linarith [h_loc_22189.ge]
    have exc_101 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    have htT : (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) = sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_18580.le]
      norm_num
    have ten_101 : (Θ ^ 2) ^ (1000 : ℕ) ≤ (sc.T ^ (1 / 1000 : ℝ)) ^ (1000 : ℕ) := by
      rw [htT, ← pow_mul]
      exact le_trans (pow_le_pow_right₀ h_le_5806 nor_101) h_loc_22189.pow_le
    have hsq : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num) exc_101 ten_101
    have h_loc_18083 : 100 * Θ ≤ Θ ^ 2 := by nlinarith [h_loc_22189.ge]
    linarith
  have dimension_eq : (1 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])) h_ne_zero_1243
  have h_loc_24222 : (Q₀ : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by
    have e : (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = (Q₀ : ℝ) * (3 ^ r * ((r : ℝ) + 1) * sc.T ^ 10) := by ring
    rw [e]
    exact le_mul_of_one_le_right h_lt_460.le dimension_eq
  have hb1 : (1 : ℝ) ≤ (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := le_trans h_loc_15957 h_loc_24222
  have hM1 : (1 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := le_trans hb1 (le_max_right _ _)
  have h_loc_10337 : max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := Nat.le_ceil _
  have hcM : (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ 2 * max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by
    have := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
    linarith
  have hcpos : (0 : ℝ) < (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by linarith
  have h_loc_16624 : Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) + Real.log 2 ≤ U := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have h3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    have hr1 : Real.log ((r : ℝ) + 1) ≤ r := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (r : ℝ) + 1)
      linarith
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have h_le_3972 : (r : ℝ) * Real.log 3 ≤ r * 2 := mul_le_mul_of_nonneg_left h3 hr0
    push_cast
    linarith
  have h_lt_80 : 0 < q → Real.log ((q : ℝ) * sc.T ^ 10) + Real.log 2 ≤ U := by
    intro tan_101
    have h_ne_zero_449 : (0 : ℝ) < q := by exact_mod_cast tan_101
    rw [Real.log_mul h_ne_zero_449.ne' (by positivity), Real.log_pow]
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    push_cast
    linarith
  have h_le_2254 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ U := by
    have h1 : Real.log (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) ≤ Real.log 2 + Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) := by
      rw [← Real.log_mul (by norm_num) (by linarith)]
      exact Real.log_le_log hcpos hcM
    rcases le_total ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) with hab | hab
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) := by rw [max_eq_right hab]
      linarith
    · have hm : Real.log (max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)) = Real.log ((q : ℝ) * sc.T ^ 10) := by rw [max_eq_left hab]
      have tan_101 : 0 < q := by
        rcases Nat.eq_zero_or_pos q with h0 | h0
        · rw [h0] at hab
          simp at hab
          linarith
        · exact h0
      linarith [h_lt_80 tan_101]
  have h_loc_1970 : (Q₀ : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := le_trans h_loc_24222 (le_trans (le_max_right _ _) h_loc_10337)
  have h_le_3025 : Real.log Q₀ ≤ U := by linarith
  have htT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le pol_110 (by norm_num)
      _ = sc.T := Real.rpow_one _
  haveI eva_108 : NeZero ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ := ⟨by
    intro h0
    rw [h0] at hcpos
    simp at hcpos⟩
  have h_le_5584 : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ (q' : ℝ) := by
    refine le_trans ?_ hq'
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h_le_6454 (by omega)) (by positivity)
  have h_loc_3354 : (q' : ℝ) ≤ (⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ : ℝ) := by
    have : (q' : ℝ) ≤ (q' : ℝ) * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) h_ne_zero_1243
    linarith
  have h_cont_47 := hc₁ c hc1 Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' h_loc_24702 h_loc_22189 hmn h_le_5584
  refine ⟨⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊, eva_108, le_trans (le_max_left _ _) h_loc_10337, le_trans (le_max_right _ _) h_loc_10337,
    le_trans h_arg_9779 (Real.log_le_log h_lt_460 h_loc_1970), h_le_2254, by linarith,
    ⟨fun a => Classical.choice ((h_cont_47 (RootEnumerationCertificate.exists_refined_invariant_approximation (g a)) (affine_relation_at_integer_scale h_loc_22189.coeff_gap_sub_one hlo_138 a)).2
      ⌈max ((q : ℝ) * sc.T ^ 10) ((Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10)⌉₊ h_loc_3354 (by linarith))⟩⟩

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.FiniteWeights_3
