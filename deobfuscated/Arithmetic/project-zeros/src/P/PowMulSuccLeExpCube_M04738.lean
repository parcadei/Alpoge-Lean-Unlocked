module
public import P.BilinearOperationBound_M26065
public import P.BallWeightLeOne_M70384
public import P.UltrascaleProfileEstimate_M07908
public import P.AdmissibleScaleOfLe_M09968
public import P.FamilyBoundComponent_M47793

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.Full_1.FiniteMeasureLowerBounds
open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone Had_100 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.Filter ExtendedRiemannHypothesis_1.Full_1 ExtendedRiemannHypothesis_1.Full_1.PrimeDensity_9

theorem nonnegative_family_bound_zero_2 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => by simp⟩, fun _ _ => by simp, fun _ _ => rfl⟩

theorem is_ball_bound_zero_1 (g : FiniteSetWithZeroAndFinset) : g.is_ball_bound (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem is_ball_bound_weight_sequence (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) : g.is_ball_bound (ball_weight_sequence g f) := by
  refine ⟨fun m i₀ _ μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · unfold ball_weight_sequence
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · by_cases hi : i = i₀
      · subst hi
        rw [Set.indicator_of_mem hμ, Set.indicator_of_mem hμ']
        rfl
      · rw [Set.indicator_of_notMem (fun h => hi (com_125.MeasuredFinset.interval_index_unique_1 g h hμ)),
          Set.indicator_of_notMem (fun h => hi (com_125.MeasuredFinset.interval_index_unique_1 g h hμ'))]
    · rfl
  · unfold ball_weight_sequence
    refine Finset.sum_eq_zero fun i hi => ?_
    split_ifs
    · exact Set.indicator_of_notMem (hμ i (Finset.mem_range.1 hi)) _
    · rfl

theorem conditional_ball_weight_bound (g : FiniteSetWithZeroAndFinset) (f : ℕ → ℕ) {n : ℕ} (pairing_neg_left : ∀ i, f i ≤ n) (p : Prop) [Decidable p] :
    nonnegative_function_family_bound n (if p then (0 : ℕ → ℝ → ℝ≥0) else ball_weight_sequence g f) ∧
      g.is_ball_bound (if p then (0 : ℕ → ℝ → ℝ≥0) else ball_weight_sequence g f) ∧
      ∀ m μ, (if p then (0 : ℕ → ℝ → ℝ≥0) else ball_weight_sequence g f) m μ ≤ 1 := by
  split_ifs
  · exact ⟨nonnegative_family_bound_zero_2 n, is_ball_bound_zero_1 g, fun _ _ => by simp⟩
  · exact ⟨ball_weight_sequence_bound_1 g pairing_neg_left, is_ball_bound_weight_sequence g f, ball_weight_le_one g f⟩

theorem mul_three_le_mul_three {a b c a' b' c' : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h1 : a ≤ a') (h2 : b ≤ b')
    (h3 : c ≤ c') : a * b * c ≤ a' * b' * c' :=
  mul_le_mul (mul_le_mul h1 h2 hb (ha.trans h1)) h3 hc (mul_nonneg (ha.trans h1) (hb.trans h2))

theorem exists_nat_between_powers {x E : ℝ} {k : ℕ} (hx : 1 ≤ x) (hE : 2 ≤ E) (h : x ≤ E ^ k) :
    ∃ m : ℕ, 0 < m ∧ x ≤ m ∧ (m : ℝ) ≤ E ^ (k + 1) := by
  refine ⟨⌈x⌉₊, Nat.ceil_pos.mpr (by linarith), Nat.le_ceil x, ?_⟩
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ x by linarith)
  have h_loc_8860 : 0 ≤ E ^ k := pow_nonneg (by linarith) k
  calc (⌈x⌉₊ : ℝ) ≤ 2 * x := by linarith
    _ ≤ E * E ^ k := mul_le_mul hE h (by linarith) (by linarith)
    _ = E ^ (k + 1) := by ring

theorem log_le_mul_of_le_pow {m : ℕ} {Θ E : ℝ} {K : ℕ} (hE : E = Real.exp Θ) (hm : 0 < m) (h : (m : ℝ) ≤ E ^ K) :
    Real.log m ≤ K * Θ := by
  subst hE
  have := Real.log_le_log (by exact_mod_cast hm) h
  rwa [Real.log_pow, Real.log_exp] at this

theorem pow_mul_succ_le_exp_cube {r : ℕ} {Θ E : ℝ} (hr : (r : ℝ) ≤ Θ) (hE : E = Real.exp Θ) :
    (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := by
  subst hE
  have h2 : (r : ℝ) + 1 ≤ 2 ^ r := by
    have := Nat.lt_iff_add_one_le.mp (Nat.lt_two_pow_self (n := r))
    exact_mod_cast this
  have abv_100 : (6 : ℝ) ≤ Real.exp 3 := by
    have h1 := Real.add_one_le_exp (1 : ℝ)
    have h3 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
    have h_loc_9582 : (2 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    rw [h3]
    norm_num at h_loc_9582
    linarith
  calc (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ 3 ^ r * 2 ^ r := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 6 ^ r := by rw [← mul_pow]; norm_num
    _ ≤ Real.exp 3 ^ r := pow_le_pow_left₀ (by norm_num) abv_100 r
    _ = Real.exp (r * 3) := (Real.exp_nat_mul 3 r).symm
    _ ≤ Real.exp (3 * Θ) := Real.exp_le_exp.mpr (by linarith)
    _ = Real.exp Θ ^ 3 := by rw [← Real.exp_nat_mul]; norm_num

theorem modular_scale_estimate_1 (h_mem_412 : com_125.galois_field_measure_condition) : ∀ ce : ℕ, ∃ c K : ℕ, 1 ≤ K ∧
    ∀ (w : com_125.FlatUltrafilterModel) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), g.β⁻¹ ≤ sc.τ → AdmissibleScale c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G →
    prime_power_residue_family_condition.modular_divisibility_data_condition_1 sc → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
    ∃ (q' q Q' Q q₀ : ℕ) (_ : NeZero q') (_ : NeZero q) (_ : NeZero Q') (_ : NeZero Q) (_ : NeZero q₀),
      10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' ∧
      (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q ∧
      (q' : ℝ) * sc.T ^ 10 ≤ Q' ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q ∧
      (Q' : ℝ) * sc.T ≤ sc.τ * q₀ ∧
      Real.log q' ≤ K * Θ ∧ Real.log q ≤ K * Θ ∧ Real.log Q' ≤ K * Θ ∧ Real.log Q ≤ K * Θ ∧
      Real.log q₀ ≤ K * Θ ∧
      Nonempty (w.InvariantPairApproximation sc q (ball_weight_sequence g f)) ∧
      Nonempty (∀ α, w.InvariantPairApproximation sc Q (finite_ball_profile_2 g f r k α)) ∧
      Nonempty (∀ α, w.InvariantPairApproximation sc Q (indexed_ball_profile g f r (r - k) α)) ∧
      Nonempty (∀ α, w.InvariantPairApproximation sc q₀ (finite_ball_weights r k g f α)) := by
  intro ce
  obtain ⟨cF, hF⟩ := ExtendedRiemannHypothesis_1.ScaledFiltrationCompatibility.FinitePartition_3.ultrascale_profile_estimate h_mem_412 ce
  refine ⟨cF + 31, cF + 30, by omega, ?_⟩
  intro w sc g h_mem_1684 hW hG h_arg_4650 he Θ r k hr hk h_arg_11817 h_loc_3961 hΘ h_loc_18456 h_loc_24771 h_mem_2083 f hf
  have h_loc_22210 : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have adj_101 : (0 : ℝ) < sc.T := by linarith
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_le_4907 : 0 < sc.τ := sc.tau_pos
  have hτi : 0 ≤ sc.τ⁻¹ := inv_nonneg.mpr h_le_4907.le
  have h_le_1699 : (1 : ℝ) ≤ g.β := (one_le_pow₀ pol_110).trans hW.2.2.1
  have h_ne_zero_1056 : 0 < g.β := g.beta_condition
  have hB1 : (1 : ℝ) ≤ g.β * sc.T := by nlinarith
  have hB0 : 0 < g.β * sc.T := by linarith
  obtain ⟨E, h_loc_18443⟩ : ∃ E : ℝ, E = Real.exp Θ := ⟨_, rfl⟩
  have hE : Θ + 1 ≤ E := by rw [h_loc_18443]; exact Real.add_one_le_exp Θ
  have double_block_equiv_1 : (2 : ℝ) ≤ E := by linarith
  have number_field_polynomial_4 : (1 : ℝ) ≤ E := by linarith
  have h_loc_1940 : (0 : ℝ) ≤ E := by linarith
  have h_loc_16582 : ∀ a b : ℕ, a ≤ b → E ^ a ≤ E ^ b := fun a b h => pow_le_pow_right₀ number_field_polynomial_4 h
  have h_loc_8860 : ∀ a : ℕ, 1 ≤ E ^ a := fun a => one_le_pow₀ number_field_polynomial_4
  have h_loc_14001 : g.β * sc.T ≤ E := by rw [h_loc_18443]; exact (Real.log_le_iff_le_exp hB0).mp h_mem_2083
  have h_ne_zero_976 : sc.T ≤ E := by nlinarith
  have h_le_3157 : sc.τ⁻¹ ≤ E := ((inv_le_comm₀ h_le_4907 h_ne_zero_1056).mpr h_mem_1684).trans (by nlinarith)
  have hYE : sc.Y ^ sc.n ≤ E := by
    rcases le_or_gt (sc.Y ^ sc.n) 0 with h | h
    · linarith
    · rw [h_loc_18443]
      refine (Real.log_le_iff_le_exp h).mp ?_
      rw [Real.log_pow]
      exact h_loc_24771
  have h_ne_zero_1243 : sc.T ^ 10 ≤ E ^ 10 := pow_le_pow_left₀ adj_101.le h_ne_zero_976 10
  have h_le_1263 : 0 ≤ sc.T ^ 10 := pow_nonneg adj_101.le 10
  have hD : (3 : ℝ) ^ r * ((r : ℝ) + 1) ≤ E ^ 3 := pow_mul_succ_le_exp_cube h_loc_3961 h_loc_18443
  have h_exists_127 : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) := by positivity
  have hA : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E ^ (cF + 1) := by
    have h1 : (g.β * sc.T) ^ cF ≤ E ^ cF := pow_le_pow_left₀ hB0.le h_loc_14001 cF
    calc sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ E * E ^ cF :=
          (mul_le_mul_of_nonneg_right hYE (pow_nonneg hB0.le cF)).trans (mul_le_mul_of_nonneg_left h1 h_loc_1940)
      _ = E ^ (cF + 1) := by ring
  have hx1 : max (10 * sc.Y ^ sc.n * sc.T / sc.τ) 1 ≤ E ^ 4 := by
    refine max_le ?_ (h_loc_8860 4)
    rw [div_eq_mul_inv]
    have h1 : 10 * sc.Y ^ sc.n ≤ E * E := by
      nlinarith [mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ E by linarith) h_loc_1940]
    calc 10 * sc.Y ^ sc.n * sc.T * sc.τ⁻¹ ≤ (E * E) * sc.T * sc.τ⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 adj_101.le) hτi
      _ ≤ (E * E) * E * E := mul_three_le_mul_three (mul_nonneg h_loc_1940 h_loc_1940) adj_101.le hτi le_rfl h_ne_zero_976 h_le_3157
      _ = E ^ 4 := by ring
  obtain ⟨q', h_ne_zero_1227, h_arg_5114, h_arg_8423⟩ := exists_nat_between_powers (le_max_right _ _) double_block_equiv_1 hx1
  have h_loc_21727 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have h1 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' := by
    have h := le_trans (le_max_left _ _) h_arg_5114
    rw [div_le_iff₀ h_le_4907] at h
    linarith
  have hx2 : max (max ((q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤
      E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_loc_16582 _ _ (by omega)))) (h_loc_8860 _)
    calc (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
      _ ≤ E ^ (4 + 1) * E ^ 3 * E ^ 10 := mul_three_le_mul_three h_loc_21727 h_exists_127 h_le_1263 h_arg_8423 hD h_ne_zero_1243
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_loc_16582 _ _ (by omega)
  obtain ⟨q, tan_101, h_loc_6467, h_loc_22238⟩ := exists_nat_between_powers (le_max_right _ _) double_block_equiv_1 hx2
  have h2 : (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_loc_6467
  have h_le_5948 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_loc_6467
  have hx3 : max ((q' : ℝ) * sc.T ^ 10) 1 ≤ E ^ 15 := by
    refine max_le ?_ (h_loc_8860 _)
    calc (q' : ℝ) * sc.T ^ 10 ≤ E ^ (4 + 1) * E ^ 10 := mul_le_mul h_arg_8423 h_ne_zero_1243 h_le_1263 (pow_nonneg h_loc_1940 _)
      _ = E ^ 15 := by ring
  obtain ⟨Q', h_loc_24509, h_arg_12136, h_arg_5752⟩ := exists_nat_between_powers (le_max_right _ _) double_block_equiv_1 hx3
  have h_loc_5197 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have h3 : (q' : ℝ) * sc.T ^ 10 ≤ Q' := le_trans (le_max_left _ _) h_arg_12136
  have h_le_4468 : max (max (max ((q : ℝ) * sc.T ^ 10) ((Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10))
      (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 29) := by
    refine max_le (max_le (max_le ?_ ?_) (hA.trans (h_loc_16582 _ _ (by omega)))) (h_loc_8860 _)
    · calc (q : ℝ) * sc.T ^ 10 ≤ E ^ (cF + 18 + 1) * E ^ 10 :=
            mul_le_mul h_loc_22238 h_ne_zero_1243 h_le_1263 (pow_nonneg h_loc_1940 _)
        _ = E ^ (cF + 29) := by ring
    · calc (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 = Q' * (3 ^ r * (r + 1)) * sc.T ^ 10 := by ring
        _ ≤ E ^ (15 + 1) * E ^ 3 * E ^ 10 := mul_three_le_mul_three h_loc_5197 h_exists_127 h_le_1263 h_arg_5752 hD h_ne_zero_1243
        _ = E ^ 29 := by ring
        _ ≤ E ^ (cF + 29) := h_loc_16582 _ _ (by omega)
  obtain ⟨Q, h_ne_zero_368, hQx, h_loc_379⟩ := exists_nat_between_powers (le_max_right _ _) double_block_equiv_1 h_le_4468
  have h4 : (q : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h5 : (Q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hQx
  have h_loc_19459 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ Q :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hQx
  have h_loc_6051 : max (max ((Q' : ℝ) * sc.T / sc.τ) (sc.Y ^ sc.n * (g.β * sc.T) ^ cF)) 1 ≤ E ^ (cF + 18) := by
    refine max_le (max_le ?_ (hA.trans (h_loc_16582 _ _ (by omega)))) (h_loc_8860 _)
    rw [div_eq_mul_inv]
    calc (Q' : ℝ) * sc.T * sc.τ⁻¹ ≤ E ^ (15 + 1) * E * E := mul_three_le_mul_three h_loc_5197 adj_101.le hτi h_arg_5752 h_ne_zero_976 h_le_3157
      _ = E ^ 18 := by ring
      _ ≤ E ^ (cF + 18) := h_loc_16582 _ _ (by omega)
  obtain ⟨q₀, h_ne_157, h_le_6808, h_arg_8045⟩ := exists_nat_between_powers (le_max_right _ _) double_block_equiv_1 h_loc_6051
  have abv_100 : (Q' : ℝ) * sc.T ≤ sc.τ * q₀ := by
    have h := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h_le_6808
    rw [div_le_iff₀ h_le_4907] at h
    linarith
  have h_le_6145 : sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ q₀ :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h_le_6808
  have level_ne_one : Real.log q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_mul_of_le_pow h_loc_18443 h_ne_zero_1227 (h_arg_8423.trans (h_loc_16582 _ _ (by omega)))
  have exc_100 : Real.log q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_mul_of_le_pow h_loc_18443 tan_101 (h_loc_22238.trans (h_loc_16582 _ _ (by omega)))
  have h_loc_12444 : Real.log Q' ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_mul_of_le_pow h_loc_18443 h_loc_24509 (h_arg_5752.trans (h_loc_16582 _ _ (by omega)))
  have h_lt_43 : Real.log Q ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_mul_of_le_pow h_loc_18443 h_ne_zero_368 (h_loc_379.trans (h_loc_16582 _ _ (by omega)))
  have h_mem_945 : Real.log q₀ ≤ ((cF + 30 : ℕ) : ℝ) * Θ :=
    log_le_mul_of_le_pow h_loc_18443 h_ne_157 (h_arg_8045.trans (h_loc_16582 _ _ (by omega)))
  have h_le_363 : ((cF + 30 : ℕ) : ℝ) * Θ ≤ sc.T := by
    have hK : ((cF + 30 : ℕ) : ℝ) ≤ Θ ^ (cF + 30) := by
      have h2p : ((cF + 30 : ℕ) : ℝ) ≤ 2 ^ (cF + 30) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := cF + 30)).le
      exact h2p.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
    calc ((cF + 30 : ℕ) : ℝ) * Θ ≤ Θ ^ (cF + 30) * Θ := mul_le_mul_of_nonneg_right hK (by linarith)
      _ = Θ ^ (cF + 31) := by ring
      _ ≤ sc.T := h_loc_18456
  have h_cont_42 : AdmissibleScale cF sc g sc.T := com_125.LogarithmicSums_1.admissible_scale_of_le hW (by omega)
  have hco_100 : (g.β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ hB1 (by omega)).trans hG
  have blo_104 : ∀ (b : ℕ → ℝ → ℝ≥0) (m : ℕ) [NeZero m], nonnegative_function_family_bound sc.n b → g.is_ball_bound b → (∀ j μ, b j μ ≤ 1) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ cF ≤ m → Real.log m ≤ ((cF + 30 : ℕ) : ℝ) * Θ →
      Nonempty (w.InvariantPairApproximation sc m b) :=
    fun b m _ hb h_mem_1067 hle hm hl => hF w sc g h_cont_42 hco_100 he h_mem_1684 b m hb h_mem_1067 hle hm (hl.trans h_le_363)
  haveI : NeZero q := ⟨tan_101.ne'⟩
  haveI : NeZero Q := ⟨h_ne_zero_368.ne'⟩
  haveI : NeZero q₀ := ⟨h_ne_157.ne'⟩
  refine ⟨q', q, Q', Q, q₀, ⟨h_ne_zero_1227.ne'⟩, inferInstance, ⟨h_loc_24509.ne'⟩, inferInstance, inferInstance,
    h1, h2, h3, h4, h5, abv_100, level_ne_one, exc_100, h_loc_12444, h_lt_43, h_mem_945,
    blo_104 _ q (ball_weight_sequence_bound_1 g hf) (is_ball_bound_weight_sequence g f) (ball_weight_le_one g f) h_le_5948 exc_100, ?_, ?_, ?_⟩
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := conditional_ball_weight_bound g f hf ((α.2 : ℕ) < k)
    exact blo_104 (finite_ball_profile_2 g f r k α) Q hs ho hl h_loc_19459 h_lt_43
  · refine ⟨fun α => Classical.choice ?_⟩
    obtain ⟨hs, ho, hl⟩ := conditional_ball_weight_bound g f hf (r - k < (α.2 : ℕ))
    exact blo_104 (indexed_ball_profile g f r (r - k) α) Q hs ho hl h_loc_19459 h_lt_43
  · exact ⟨fun α => Classical.choice (blo_104 (finite_ball_weights r k g f α) q₀ (indexed_ball_family_bound k g hf α)
      (is_ball_bound_coordinate r k g f α) (indexed_ball_weight_le_one hr hk g f α) h_le_6145 h_mem_945)⟩

end ExtendedRiemannHypothesis_1.Full_1.FiniteMeasureLowerBounds
