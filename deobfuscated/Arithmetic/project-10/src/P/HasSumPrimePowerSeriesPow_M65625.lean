module
public import P.ModularMatrix_M26446
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.Analysis.PSeries

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm

namespace countable_homogeneous_zero_sets

open ArithmeticFunction EisensteinSeries ModularForm
open scoped ArithmeticFunction.sigma Nat

def integer_power_term (k : ℕ) (A : ℤ) (n : ℕ) : ℤ := if n = 0 then 1 else A * σ k n

def prime_power_series (k : ℕ) (A : ℤ) : PowerSeries ℤ := PowerSeries.mk (integer_power_term k A)

noncomputable def analytic_series_term (k : ℕ) (A : ℤ) (q : ℂ) : ℂ := ∑' n, (integer_power_term k A n : ℂ) * q ^ n

theorem sigma_le_two_mul_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) : (σ k n : ℝ) ≤ 2 * (n : ℝ) ^ k := by
  rw [sigma_apply, ← Nat.sum_div_divisors]
  push_cast
  calc ∑ d ∈ n.divisors, ((n / d : ℕ) : ℝ) ^ k
      ≤ ∑ d ∈ n.divisors, (n : ℝ) ^ k * ((d : ℝ) ^ 2)⁻¹ := by
        refine Finset.sum_le_sum fun d hd => ?_
        have has_matrix_derivative_at_ratio : 0 < d := Nat.pos_of_mem_divisors hd
        have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast has_matrix_derivative_at_ratio
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) (by positivity), div_pow, div_eq_mul_inv]
        gcongr
    _ = (n : ℝ) ^ k * ∑ d ∈ n.divisors, ((d : ℝ) ^ 2)⁻¹ := by rw [Finset.mul_sum]
    _ ≤ (n : ℝ) ^ k * 2 := by
        gcongr
        calc ∑ d ∈ n.divisors, ((d : ℝ) ^ 2)⁻¹ ≤ ∑ d ∈ Finset.Ioo 0 (n + 1), ((d : ℝ) ^ 2)⁻¹ := by
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_)
                fun _ _ _ => by positivity
              exact Finset.mem_Ioo.2 ⟨Nat.pos_of_mem_divisors hd,
                Nat.lt_succ_of_le (Nat.divisor_le hd)⟩
          _ ≤ 2 / ((0 : ℕ) + 1 : ℝ) := sum_Ioo_inv_sq_le 0 (n + 1)
          _ = 2 := by norm_num
    _ = 2 * (n : ℝ) ^ k := mul_comm _ _

theorem norm_analytic_coeff_le {k : ℕ} (hk : 2 ≤ k) (A : ℤ) (n : ℕ) :
    ‖(integer_power_term k A n : ℂ)‖ ≤ (2 * |(A : ℝ)| + 1) * k ! * (n + k).choose k := by
  have ten_101 : (n : ℝ) ^ k ≤ k ! * (n + k).choose k := by
    have h1 := Nat.pow_sub_le_descFactorial (n + k) k
    rw [show n + k + 1 - k = n + 1 by omega, Nat.descFactorial_eq_factorial_mul_choose] at h1
    exact_mod_cast (Nat.pow_le_pow_left (Nat.le_succ n) k).trans h1
  have hc : (1 : ℝ) ≤ k ! * (n + k).choose k := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos k) (Nat.choose_pos (by omega))
  have hA := abs_nonneg (A : ℝ)
  rw [Complex.norm_intCast]
  unfold integer_power_term
  split_ifs with hn
  · simp only [Int.cast_one, abs_one]
    nlinarith
  · push_cast
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ σ k n)]
    calc |(A : ℝ)| * σ k n ≤ |(A : ℝ)| * (2 * (n : ℝ) ^ k) := by
          gcongr; exact sigma_le_two_mul_pow hk n
      _ ≤ |(A : ℝ)| * (2 * (k ! * (n + k).choose k)) := by gcongr
      _ ≤ (2 * |(A : ℝ)| + 1) * k ! * (n + k).choose k := by nlinarith

theorem summable_norm_poly_q_series {k : ℕ} (hk : 2 ≤ k) (A : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun n => ‖(integer_power_term k A n : ℂ) * q ^ n‖ := by
  have hr : ‖‖q‖‖ < 1 := by rwa [norm_norm]
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_choose_mul_geometric_of_norm_lt_one k hr).mul_left ((2 * |(A : ℝ)| + 1) * k !))
  rw [norm_mul, norm_pow, ← mul_assoc]
  gcongr
  exact norm_analytic_coeff_le hk A n

theorem norm_analytic_series_le_factorial_div {k : ℕ} (hk : 2 ≤ k) (A : ℤ) {q : ℂ} (hq : ‖q‖ < 1) :
    ‖analytic_series_term k A q‖ ≤ (2 * |(A : ℝ)| + 1) * k ! / (1 - ‖q‖) ^ (k + 1) := by
  have hr : ‖‖q‖‖ < 1 := by rwa [norm_norm]
  calc ‖analytic_series_term k A q‖ ≤ ∑' n, ‖(integer_power_term k A n : ℂ) * q ^ n‖ :=
        norm_tsum_le_tsum_norm (summable_norm_poly_q_series hk A hq)
    _ ≤ ∑' n : ℕ, (2 * |(A : ℝ)| + 1) * k ! * ((n + k).choose k * ‖q‖ ^ n) := by
        refine Summable.tsum_le_tsum (fun n => ?_) (summable_norm_poly_q_series hk A hq)
          ((summable_choose_mul_geometric_of_norm_lt_one k hr).mul_left _)
        rw [norm_mul, norm_pow, ← mul_assoc]
        gcongr
        exact norm_analytic_coeff_le hk A n
    _ = _ := by rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one k hr]; ring

theorem half_le_one_sub_exp_neg_two_pi_mul {Y : ℝ} (hY : 0 < Y) (h_le_6454 : Y ≤ 1) : Y / 2 ≤ 1 - exp (-2 * π * Y) := by
  set x := 2 * π * Y with hx
  have hx0 : 0 < x := by positivity
  have he : exp (-2 * π * Y) * (1 + x) ≤ 1 := by
    calc exp (-2 * π * Y) * (1 + x) ≤ exp (-2 * π * Y) * exp x := by
          gcongr; linarith [add_one_le_exp x]
      _ = 1 := by rw [← exp_add, hx]; ring_nf; exact exp_zero
  have h1 : Y / 2 * (1 + x) ≤ x := by
    nlinarith [pi_gt_three, mul_nonneg (sub_nonneg.2 h_le_6454) hY.le, mul_pos pi_pos hY]
  have h2 : 0 < 1 + x := by linarith
  nlinarith

theorem norm_q_series_pow_le {k : ℕ} (hk : 2 ≤ k) (A : ℤ) {m : ℕ} (global_bound_of_local_estimates_1 : (k + 1) * m = 12)
    {Y : ℝ} (hY : 0 < Y) (h_le_6454 : Y ≤ 1) {q : ℂ} (hq : ‖q‖ ≤ exp (-2 * π * Y)) :
    ‖analytic_series_term k A q ^ m‖ ≤ ((2 * |(A : ℝ)| + 1) * k ! * 2 ^ (k + 1)) ^ m / Y ^ 12 := by
  have h_le_5311 : Y / 2 ≤ 1 - ‖q‖ := by linarith [half_le_one_sub_exp_neg_two_pi_mul hY h_le_6454]
  have tangent_size_one_of_height_axioms : ‖q‖ < 1 := by linarith
  have hB : 0 ≤ (2 * |(A : ℝ)| + 1) * k ! := by positivity
  have h := norm_analytic_series_le_factorial_div hk A tangent_size_one_of_height_axioms
  have h' : ‖analytic_series_term k A q‖ ≤ (2 * |(A : ℝ)| + 1) * k ! * 2 ^ (k + 1) / Y ^ (k + 1) := by
    refine h.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 * |(A : ℝ)| + 1) * k ! * Y ^ (k + 1)
        = (2 * |(A : ℝ)| + 1) * k ! * 2 ^ (k + 1) * (Y / 2) ^ (k + 1) := by
          rw [div_pow]; field_simp
      _ ≤ (2 * |(A : ℝ)| + 1) * k ! * 2 ^ (k + 1) * (1 - ‖q‖) ^ (k + 1) := by gcongr
  rw [norm_pow, ← global_bound_of_local_estimates_1, pow_mul, ← div_pow]
  gcongr

theorem summable_and_has_sum_power_series_mul {P Q : PowerSeries ℂ} {q : ℂ}
    (hP : Summable fun n => ‖PowerSeries.coeff n P * q ^ n‖)
    (hQ : Summable fun n => ‖PowerSeries.coeff n Q * q ^ n‖) :
    (Summable fun n => ‖PowerSeries.coeff n (P * Q) * q ^ n‖) ∧
      HasSum (fun n => PowerSeries.coeff n (P * Q) * q ^ n)
        ((∑' n, PowerSeries.coeff n P * q ^ n) * ∑' n, PowerSeries.coeff n Q * q ^ n) := by
  have key : ∀ n, PowerSeries.coeff n (P * Q) * q ^ n =
      ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n,
        (PowerSeries.coeff kl.1 P * q ^ kl.1) * (PowerSeries.coeff kl.2 Q * q ^ kl.2) := by
    intro n
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl exists_compatible_local_transform => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at exists_compatible_local_transform
    rw [← exists_compatible_local_transform, pow_add]
    ring
  set f : ℕ → ℂ := fun n => PowerSeries.coeff n P * q ^ n
  set g : ℕ → ℂ := fun n => PowerSeries.coeff n Q * q ^ n
  have e : (fun n => PowerSeries.coeff n (P * Q) * q ^ n) =
      fun n => ∑ kl ∈ Finset.HasAntidiagonal.antidiagonal n, f kl.1 * g kl.2 := funext key
  have hs := summable_norm_sum_mul_antidiagonal_of_summable_norm (f := f) (g := g) hP hQ
  refine ⟨by convert hs using 3 with n; exact key n, ?_⟩
  rw [e, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (f := f) (g := g) hP hQ]
  exact hs.of_norm.hasSum

theorem summable_and_has_sum_power_series_pow {P : PowerSeries ℂ} {q : ℂ}
    (hP : Summable fun n => ‖PowerSeries.coeff n P * q ^ n‖) (m : ℕ) :
    (Summable fun n => ‖PowerSeries.coeff n (P ^ m) * q ^ n‖) ∧
      HasSum (fun n => PowerSeries.coeff n (P ^ m) * q ^ n)
        ((∑' n, PowerSeries.coeff n P * q ^ n) ^ m) := by
  induction m with
  | zero =>
    have h : ∀ n, PowerSeries.coeff n (P ^ 0) * q ^ n = if n = 0 then 1 else 0 := by
      intro n
      rw [pow_zero, PowerSeries.coeff_one]
      split_ifs with hn <;> simp [hn]
    simp_rw [h, pow_zero]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun n hn => ?_, hasSum_ite_eq 0 1⟩
    simp only [Finset.mem_singleton] at hn
    simp [hn]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := summable_and_has_sum_power_series_mul ih.1 hP
    rw [ih.2.tsum_eq] at h2
    rw [pow_succ, pow_succ]
    exact ⟨h1, h2⟩

theorem has_sum_prime_power_series_pow {k : ℕ} (hk : 2 ≤ k) (A : ℤ) (m : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n => ((PowerSeries.coeff n (prime_power_series k A ^ m) : ℤ) : ℂ) * q ^ n)
      (analytic_series_term k A q ^ m) := by
  have hP : PowerSeries.map (Int.castRingHom ℂ) (prime_power_series k A) =
      PowerSeries.mk fun n => (integer_power_term k A n : ℂ) := by
    ext n
    simp [prime_power_series]
  have h := (summable_and_has_sum_power_series_pow (P := PowerSeries.mk fun n => (integer_power_term k A n : ℂ)) (q := q)
    (by simpa using summable_norm_poly_q_series hk A hq) m).2
  simp only [PowerSeries.coeff_mk] at h
  convert h using 2 with n
  · rw [← hP, ← map_pow, PowerSeries.coeff_map]
    rfl
  · rfl

theorem constant_coeff_prime_series_pow (k : ℕ) (A : ℤ) (m : ℕ) :
    PowerSeries.coeff 0 (prime_power_series k A ^ m) = 1 := by
  simp [PowerSeries.coeff_zero_eq_constantCoeff, prime_power_series, integer_power_term]

theorem q_series_eq_eisenstein_four (τ : ℍ) : analytic_series_term 3 240 (Function.Periodic.qParam 1 τ) = E₄ τ := by
  have h := ModularForm.hasSum_qExpansion E₄ one_pos one_mem_strictPeriods_SL τ
  have hc : ∀ m, (qExpansion 1 E₄).coeff m = integer_power_term 3 240 m := by
    intro m
    rw [E_qExpansion_coeff _ ⟨2, rfl⟩]
    unfold integer_power_term
    split_ifs <;> norm_num [show bernoulli 4 = -1 / 30 by decide +kernel]
  simp_rw [hc] at h
  exact h.tsum_eq

theorem q_series_eq_eisenstein_six (τ : ℍ) : analytic_series_term 5 (-504) (Function.Periodic.qParam 1 τ) = E₆ τ := by
  have h := ModularForm.hasSum_qExpansion E₆ one_pos one_mem_strictPeriods_SL τ
  have hc : ∀ m, (qExpansion 1 E₆).coeff m = integer_power_term 5 (-504) m := by
    intro m
    rw [E_qExpansion_coeff _ ⟨3, rfl⟩]
    unfold integer_power_term
    split_ifs <;> norm_num [show bernoulli 6 = 1 / 42 by decide +kernel]
  simp_rw [hc] at h
  exact h.tsum_eq

theorem modular_form_transform_1 {k : ℕ} (f : ModularForm 𝒮ℒ k) (γ : SL(2, ℤ)) (τ : ℍ) :
    f (γ • τ) = ((γ 1 0 : ℤ) * (τ : ℂ) + (γ 1 1 : ℤ)) ^ k * f τ := by
  have : SlashInvariantFormClass (ModularForm 𝒮ℒ k) Γ(1) k := Gamma_one_coe_eq_SL ▸ inferInstance
  rw [SlashInvariantForm.slash_action_eqn_SL'' f (mem_Gamma_one γ) τ, zpow_natCast]
  congr 2

theorem countable_zeros_in_unit_disk {a : ℕ → ℂ} {g : ℂ → ℂ} (ha : a ≠ 0)
    (hg : ∀ q : ℂ, ‖q‖ < 1 → HasSum (fun n => a n * q ^ n) (g q)) :
    {q : ℂ | ‖q‖ < 1 ∧ g q = 0}.Countable := by
  have hU : Metric.eball (0 : ℂ) 1 = Metric.ball 0 1 := by
    simpa using Metric.eball_coe (x := (0 : ℂ)) (ε := 1)
  have hps : HasFPowerSeriesOnBall g (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
    refine ⟨?_, one_pos, fun {y} hy => ?_⟩
    · refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
      have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
      refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
      have h := (hg r (by simpa using hr1)).summable.tendsto_atTop_zero.norm
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow] using h
    · have hy1 : ‖y‖ < 1 := by
        rw [hU] at hy
        simpa using hy
      simpa [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using hg y hy1
  have han : AnalyticOnNhd ℂ g (Metric.ball 0 1) := hU ▸ hps.analyticOnNhd
  rcases han.eqOn_zero_or_eventually_ne_zero_of_preconnected (convex_ball 0 1).isPreconnected
    with h | h
  · refine absurd ?_ ha
    have h0 : g =ᶠ[nhds 0] 0 := Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds 0 one_pos) h
    exact (FormalMultilinearSeries.ofScalars_series_eq_zero ℂ).1
      (hps.hasFPowerSeriesAt.eq_zero_of_eventually h0)
  · have hd := isDiscrete_of_codiscreteWithin (s := {z | g z = 0}) (U := Metric.ball 0 1) h
    refine Set.Countable.mono ?_
      ((HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete hd)
    rintro q ⟨hq, hgq⟩
    exact ⟨hgq, by simpa using hq⟩

theorem coeff_one_prime_power_series_pow (k : ℕ) (A : ℤ) (m : ℕ) :
    PowerSeries.coeff 1 (prime_power_series k A ^ m) = m * A := by
  induction m with
  | zero => simp [PowerSeries.coeff_one]
  | succ m ih =>
    have h0 : PowerSeries.constantCoeff (prime_power_series k A) = 1 := by simp [prime_power_series, integer_power_term]
    have h_loc_5171 : PowerSeries.constantCoeff (prime_power_series k A ^ m) = 1 := by simp [h0]
    have h1 : PowerSeries.coeff 1 (prime_power_series k A) = A := by simp [prime_power_series, integer_power_term, sigma_apply]
    rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
    simp [ih, h0, h_loc_5171, h1]
    ring

theorem countable_polynomial_zero_preimage {u0 u1 : ℂ → ℂ} (h1 : {q : ℂ | ‖q‖ < 1 ∧ u1 q = 0}.Countable)
    (hei_103 : ∀ r : ℂ, {q : ℂ | ‖q‖ < 1 ∧ u0 q - r * u1 q = 0}.Countable) (D : ℕ)
    (c : Fin (D + 1) → ℂ) (hc : c ≠ 0) :
    {q : ℂ | ‖q‖ < 1 ∧ ∑ k, c k * u0 q ^ (k : ℕ) * u1 q ^ (D - k) = 0}.Countable := by
  set P : Polynomial ℂ := ∑ k : Fin (D + 1), Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)
  have hP : P ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    intro h
    apply hj
    have := congrArg (fun p : Polynomial ℂ => p.coeff (j : ℕ)) h
    simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj] using this
  refine (h1.union ((P.roots.toFinset.countable_toSet).biUnion fun r _ => hei_103 r)).mono ?_
  rintro q ⟨hq, hsum⟩
  by_cases hu : u1 q = 0
  · exact Or.inl ⟨hq, hu⟩
  right
  have heval : P.eval (u0 q / u1 q) = 0 := by
    have complex_function_pairing : ∑ k : Fin (D + 1), c k * u0 q ^ (k : ℕ) * u1 q ^ (D - k) =
        u1 q ^ D * P.eval (u0 q / u1 q) := by
      simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hD : u1 q ^ D = u1 q ^ (D - k) * u1 q ^ (k : ℕ) := by
        rw [← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 k.2)]
      rw [hD, div_pow]
      field_simp
    rw [complex_function_pairing] at hsum
    exact (mul_eq_zero.1 hsum).resolve_left (pow_ne_zero _ hu)
  simp only [Set.mem_iUnion, Finset.mem_coe, Multiset.mem_toFinset]
  refine ⟨u0 q / u1 q, (Polynomial.mem_roots hP).2 heval, hq, ?_⟩
  rw [div_mul_cancel₀ _ hu, sub_self]

end countable_homogeneous_zero_sets

open countable_homogeneous_zero_sets EisensteinSeries ModularForm

theorem homogeneous_zero_sets_countable : countable_homogeneous_zero_sets := by
  refine ⟨46176 ^ 3 + 7749120 ^ 2,
    ![fun q => analytic_series_term 3 240 q ^ 3, fun q => analytic_series_term 5 (-504) q ^ 2],
    ![fun n => PowerSeries.coeff n (prime_power_series 3 240 ^ 3),
      fun n => PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2)], ?_, ?_, ?_, ?_⟩
  · intro i q hq
    fin_cases i
    · exact has_sum_prime_power_series_pow (k := 3) (by norm_num) 240 3 hq
    · exact has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq
  · intro i γ τ
    fin_cases i
    · show analytic_series_term 3 240 _ ^ 3 = _ * analytic_series_term 3 240 _ ^ 3
      rw [q_series_eq_eisenstein_four, q_series_eq_eisenstein_four, modular_form_transform_1 E₄ γ τ]
      ring
    · show analytic_series_term 5 (-504) _ ^ 2 = _ * analytic_series_term 5 (-504) _ ^ 2
      rw [q_series_eq_eisenstein_six, q_series_eq_eisenstein_six, modular_form_transform_1 E₆ γ τ]
      ring
  · intro i Y hY h_le_6454 q hq
    fin_cases i
    · refine (norm_q_series_pow_le (k := 3) (by norm_num) 240 (m := 3) (by norm_num) hY h_le_6454
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      norm_num [Nat.factorial]
    · refine (norm_q_series_pow_le (k := 5) (by norm_num) (-504) (m := 2) (by norm_num) hY h_le_6454
        hq).trans (div_le_div_of_nonneg_right ?_ (by positivity))
      norm_num [Nat.factorial]
  · intro D c hc
    refine countable_polynomial_zero_preimage (u0 := fun q => analytic_series_term 3 240 q ^ 3)
      (u1 := fun q => analytic_series_term 5 (-504) q ^ 2) ?_ (fun r => ?_) D c hc
    · refine countable_zeros_in_unit_disk
        (a := fun n => ((PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2) : ℤ) : ℂ))
        (fun h => ?_) fun q hq => has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq
      have h0 := congrFun h 0
      simp [constant_coeff_prime_series_pow] at h0
    · refine countable_zeros_in_unit_disk
        (a := fun n => ((PowerSeries.coeff n (prime_power_series 3 240 ^ 3) : ℤ) : ℂ) -
          r * ((PowerSeries.coeff n (prime_power_series 5 (-504) ^ 2) : ℤ) : ℂ)) (fun h => ?_) fun q hq => ?_
      · have h0 := congrFun h 0
        have h1 := congrFun h 1
        simp only [constant_coeff_prime_series_pow, coeff_one_prime_power_series_pow, Pi.zero_apply] at h0 h1
        push_cast at h0 h1
        have hr : r = 1 := by linear_combination -h0
        rw [hr] at h1
        norm_num at h1
      · convert (has_sum_prime_power_series_pow (k := 3) (by norm_num) 240 3 hq).sub
          ((has_sum_prime_power_series_pow (k := 5) (by norm_num) (-504) 2 hq).mul_left r) using 1
        ext n
        ring

end Corollaries_1
