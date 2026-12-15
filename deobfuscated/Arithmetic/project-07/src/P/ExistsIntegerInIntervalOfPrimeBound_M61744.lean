module
public import P.LogFractionLeTelescope_M96758
public import P.NormProductIntervalBound_M62803
public import P.NormSubHouseBounds_M51780
public import P.LogGrowthOfQuadraticThreshold_M33539

@[expose] public section

open scoped NumberField

open Module NumberField

variable {K : Type*} [Field K] [NumberField K]

theorem exists_integer_in_interval_of_prime_bound (θ : 𝓞 K) {B : ℝ} (hθ : house (θ : K) ≤ B)
    {S : Finset ℕ} (hS : ∀ l ∈ S, l.Prime) {S₀ : ℝ} (h_loc_5334 : 1 ≤ S₀)
    (hsum : ∑ l ∈ S, Real.log l ≤ S₀) {N : ℕ} (hB : 2 * B ≤ N)
    (hN : 1000 * finrank ℚ K * S₀ ^ 2 ≤ N) :
    ∃ n ∈ Finset.Ioc (N : ℤ) (2 * N), ∃ l, l.Prime ∧ l ∉ S ∧
      l ∣ (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs := by
  classical
  set d := finrank ℚ K
  have exists_normalized_moment_derivative : (1 : ℝ) ≤ d := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ K)
  have h_loc_12049 : (1000 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ d * S₀ ^ 2 := by nlinarith
    nlinarith
  have lie_103 : (0 : ℝ) < N := by linarith
  by_contra hcon
  push Not at hcon
  set M : ℤ → ℕ := fun n => (Algebra.norm ℤ ((n : 𝓞 K) - θ)).natAbs with hM
  set I := Finset.Ioc (N : ℤ) (2 * N) with hI
  have h_loc_17187 : ∀ n : ℤ, (M n : ℝ) = |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| := by
    intro n
    simp [hM, Nat.cast_natAbs, Int.cast_abs]
  have hpos : ∀ n ∈ I, 0 < (M n : ℝ) := by
    intro n hn
    rw [h_loc_17187]
    exact lt_of_lt_of_le (by positivity) (norm_sub_house_bounds θ hθ hB hn).1
  have hei_109 : ∀ n ∈ I, d * Real.log (N / 2) ≤ Real.log (M n) := by
    intro n hn
    rw [← Real.log_pow, h_loc_17187]
    exact Real.log_le_log (by positivity) (norm_sub_house_bounds θ hθ hB hn).1
  have height_linear_forms_le : ∀ n ∈ I, Real.log |(Algebra.norm ℤ ((n : 𝓞 K) - θ) : ℝ)| ≤ d * Real.log (3 * N) := by
    intro n hn
    rw [← Real.log_pow, ← h_loc_17187]
    exact Real.log_le_log (hpos n hn) (by rw [h_loc_17187]; exact (norm_sub_house_bounds θ hθ hB hn).2)
  have eva_108 : ∀ n ∈ I, Algebra.norm ℤ ((n : 𝓞 K) - θ) ≠ 0 := by
    intro n hn h0
    have := hpos n hn
    simp [hM, h0] at this
  have hloc : ∀ n ∈ I, Real.log (M n) = ∑ l ∈ S, (padicValNat l (M n) : ℝ) * Real.log l := by
    intro n hn
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine Finset.sum_subset ?_ ?_ |>.trans (Finset.sum_congr rfl ?_)
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      by_contra hpS
      exact hcon n hn p hp.1 hpS hp.2.1
    · intro p _ hp
      rw [Finsupp.notMem_support_iff] at hp
      simp [hp]
    · intro p hp
      rw [Nat.factorization_def _ (hS p hp)]
  have hcard : (S.card : ℝ) ≤ 2 * S₀ := by
    have exc_100 : ∀ l ∈ S, Real.log 2 ≤ Real.log l := fun l hl =>
      Real.log_le_log (by norm_num) (by exact_mod_cast (hS l hl).two_le)
    have h1 : (S.card : ℝ) * Real.log 2 ≤ S₀ := by
      have := Finset.card_nsmul_le_sum S (fun l => Real.log (l : ℝ)) (Real.log 2) exc_100
      rw [nsmul_eq_mul] at this
      linarith
    have := Real.log_two_gt_d9
    have h0 : (0 : ℝ) ≤ S.card := by positivity
    nlinarith
  have hI' : I = Finset.Ioc (N : ℤ) ((N : ℤ) + (N : ℕ)) := by rw [hI, two_mul]
  have hlocal : ∀ l ∈ S, (∑ n ∈ I, (padicValNat l (M n) : ℝ)) * Real.log l ≤
      d * N * Real.log l / ((l : ℝ) - 1) + d * (d * Real.log (3 * N)) := by
    intro l hl
    rw [hI'] at eva_108 height_linear_forms_le ⊢
    exact norm_product_interval_bound θ (hS l hl) (N : ℤ) N
      (by have : (0 : ℝ) ≤ Real.log (3 * N) := Real.log_nonneg (by linarith); positivity) eva_108 height_linear_forms_le
  have h_loc_7700 : ∑ n ∈ I, Real.log (M n) ≤
      d * N * (Real.log S₀ + 6) + 2 * S₀ * d ^ 2 * Real.log (3 * N) := by
    rw [Finset.sum_congr rfl hloc, Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    refine (Finset.sum_le_sum hlocal).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ l ∈ S, d * N * Real.log l / ((l : ℝ) - 1) =
        d * N * ∑ l ∈ S, Real.log l / ((l : ℝ) - 1) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [h1]
    have h2 := sum_log_prime_div_pred_le hS h_loc_5334 hsum
    have hL : (0 : ℝ) ≤ Real.log (3 * N) := Real.log_nonneg (by linarith)
    have h3 : (S.card : ℝ) * (d * (d * Real.log (3 * N))) ≤ 2 * S₀ * d ^ 2 * Real.log (3 * N) := by
      have : 0 ≤ d * (d * Real.log (3 * N)) := by positivity
      nlinarith
    have h4 : (d : ℝ) * N * ∑ l ∈ S, Real.log l / ((l : ℝ) - 1) ≤ d * N * (Real.log S₀ + 6) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith
  have h_loc_8007 : I.card = N := by
    rw [hI, Int.card_Ioc]
    omega
  have h_loc_20391 : d * N * Real.log (N / 2) ≤ ∑ n ∈ I, Real.log (M n) := by
    have := Finset.card_nsmul_le_sum I (fun n => Real.log (M n)) _ hei_109
    rw [nsmul_eq_mul, h_loc_8007] at this
    linarith
  have hlt := log_growth_of_quadratic_threshold exists_normalized_moment_derivative h_loc_5334 hN
  linarith
