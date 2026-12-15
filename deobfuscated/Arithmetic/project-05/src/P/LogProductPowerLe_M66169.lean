module
public import P.PowTwoPrimeLogCutoffBound_M92472

@[expose] public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 w_arith.FiniteIndexFilters Finset

namespace fibonacci_threshold_of_log_bound

private lemma prime_bound_dvd (m : ℕ) : prime_bound_1 m ∣ m :=
  prod_primes_dvd m (fun _ hp => (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1).prime)
    fun _ hp => Nat.dvd_of_mem_primeFactors (mem_filter.1 hp).1

private lemma one_lt_golden_ratio : (1 : ℝ) < (1 + Real.sqrt 5) / 2 := by
  have : (1 : ℝ) < Real.sqrt 5 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma fibonacci_product_le_golden_ratio_rpow (h_loc_18681 : prime_residue_condition) (n : ℕ) :
    ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) ≤
      ((1 + Real.sqrt 5) / 2) ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  have exists_square_parameter_configuration : ∀ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) ≤ φ ^ (n / l) := fun l hl => by
    have hlo_200 : 0 < l := Nat.pos_of_mem_primeFactors hl
    have hle : l ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (by rintro rfl; simp at hl))
      (Nat.dvd_of_mem_primeFactors hl)
    exact (h_loc_18681 (n / l) (Nat.div_pos hle hlo_200)).2
  calc ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ)
      = ∏ l ∈ n.primeFactors, (Nat.fib (n / l) : ℝ) := by push_cast; rfl
    _ ≤ ∏ l ∈ n.primeFactors, φ ^ (n / l) :=
        prod_le_prod₀ (fun _ _ => by positivity) exists_square_parameter_configuration
    _ = φ ^ (∑ l ∈ n.primeFactors, n / l) := prod_pow_eq_pow_sum _ _ _
    _ = φ ^ ((∑ l ∈ n.primeFactors, n / l : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ φ ^ ((n : ℝ) * ∑ l ∈ n.primeFactors, (1 / l : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le hφ.le
        rw [Nat.cast_sum, mul_sum]
        refine sum_le_sum fun l _ => ?_
        rw [mul_one_div]
        exact Nat.cast_div_le

private lemma fibonacci_log_bound_of_quotient_bound (h_loc_22401 : fib_simple_prime_part_product_bound) (h_loc_18681 : prime_residue_condition)
    {C : ℝ} (integral_finset : 1 ≤ C) {n : ℕ} (hn : 1 ≤ n) (hno : ∀ p : ℕ, ¬ prime_residue_condition_16 p n)
    (ten_101 : ((Nat.fib n / prime_bound_1 (Nat.fib n) : ℕ) : ℝ) ≤ C * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ)) :
    15 / 16 * ((n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) - Real.log 3) ≤
      (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log ((1 + Real.sqrt 5) / 2) +
        Real.log C := by
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  set S := ∑ l ∈ n.primeFactors, (1 / l : ℝ)
  set F := (Nat.fib n : ℝ)
  have dimension_eq : 1 ≤ F := by
    have h : 1 ≤ Nat.fib n := Nat.fib_pos.2 hn
    show (1 : ℝ) ≤ (Nat.fib n : ℝ)
    exact_mod_cast h
  have hF0 : 0 < F := by linarith
  have analytic_geometry : 0 < C := by linarith
  have hsplit : F = (prime_bound_1 (Nat.fib n) : ℝ) *
      ((Nat.fib n / prime_bound_1 (Nat.fib n) : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' (prime_bound_dvd _)]
  have h_loc_1940 : (prime_bound_1 (Nat.fib n) : ℝ) ≤
      ((∏ l ∈ n.primeFactors, Nat.fib (n / l) : ℕ) : ℝ) := by
    exact_mod_cast h_loc_22401 n hn hno
  have hE : (prime_bound_1 (Nat.fib n) : ℝ) ≤ φ ^ ((n : ℝ) * S) :=
    h_loc_1940.trans (fibonacci_product_le_golden_ratio_rpow h_loc_18681 n)
  have height_linear_forms_le : F ≤ φ ^ ((n : ℝ) * S) * (C * F ^ (1 / 16 : ℝ)) := by
    rw [hsplit] at ten_101 ⊢
    exact mul_le_mul hE ten_101 (Nat.cast_nonneg _) (by positivity)
  have h_le_2218 : Real.log F ≤ (n : ℝ) * S * Real.log φ + Real.log C +
      1 / 16 * Real.log F := by
    have h := Real.log_le_log hF0 height_linear_forms_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul analytic_geometry.ne' (by positivity),
      Real.log_rpow (by linarith) _, Real.log_rpow hF0 _] at h
    linarith
  have h_loc_17336 : (n : ℝ) * Real.log φ ≤ Real.log 3 + Real.log F := by
    have h := Real.log_le_log (by positivity) (h_loc_18681 n hn).1
    rw [Real.log_pow, Real.log_mul (by norm_num) hF0.ne'] at h
    exact h
  linarith

private lemma three_halves_le_golden_ratio : (3 / 2 : ℝ) ≤ (1 + Real.sqrt 5) / 2 := by
  have : (2 : ℝ) ≤ Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  linarith

private lemma one_third_le_log_golden_ratio : (1 / 3 : ℝ) ≤ Real.log ((1 + Real.sqrt 5) / 2) := by
  have hφ := three_halves_le_golden_ratio
  have h := Real.one_sub_inv_le_log_of_pos (x := (1 + Real.sqrt 5) / 2) (by linarith)
  have hinv : ((1 + Real.sqrt 5) / 2)⁻¹ ≤ 2 / 3 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  linarith

private lemma log_product_power_le (C : ℕ) {n : ℕ} (hn : 48 * C + 101 ≤ n) :
    16 * (Real.log (max (C : ℝ) 1) + Real.log 3) ≤
      (n : ℝ) * Real.log ((1 + Real.sqrt 5) / 2) := by
  have hL := one_third_le_log_golden_ratio
  have analytic_geometry : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have h_le_8701 : Real.log (max (C : ℝ) 1) ≤ C := by
    have := Real.log_le_sub_one_of_pos (x := max (C : ℝ) 1) (by positivity)
    have : max (C : ℝ) 1 ≤ C + 1 := max_le (by linarith) (by linarith)
    linarith
  have h_le_2791 : Real.log 3 ≤ 2 := by
    have := Real.log_le_sub_one_of_pos (x := (3 : ℝ)) (by norm_num)
    linarith
  have hn' : 48 * (C : ℝ) + 101 ≤ n := by exact_mod_cast hn
  have form_nonneg_of_mem : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end fibonacci_threshold_of_log_bound

open fibonacci_threshold_of_log_bound in
theorem fibonacci_threshold_from_log_estimate : fibonacci_threshold_of_log_bound := by
  intro C₀ hC₀ h_loc_22401 h_loc_18314 h_loc_18681 N hN
  set C := max (C₀ : ℝ) 1
  have integral_finset : 1 ≤ C := le_max_right _ _
  have hφ := one_lt_golden_ratio
  set φ := (1 + Real.sqrt 5) / 2
  have hL : 0 < Real.log φ := Real.log_pos hφ
  set M := 48 * C₀ + 101
  set good := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n}
  set reduction_of_canonical_height_hypotheses := {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ)}
  set small := Set.Icc 1 M
  have h_loc_16619 : ∀ n : ℕ, M < n → (∀ p : ℕ, ¬ prime_residue_condition_16 p n) →
      (7 / 8 : ℝ) ≤ ∑ l ∈ n.primeFactors, (1 / l : ℝ) := fun n h_le_6398 hno => by
    have hn : 1 ≤ n := by omega
    have hb := fibonacci_log_bound_of_quotient_bound h_loc_22401 h_loc_18681 integral_finset hn hno
      ((hC₀ n hn).trans (by gcongr; exact le_max_left _ _))
    have four_mul_sq_le_size : 16 * (Real.log C + Real.log 3) ≤ n * Real.log φ := log_product_power_le C₀ h_le_6398.le
    have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have form_nonneg_of_mem : (0 : ℝ) < n := by exact_mod_cast hn
    by_contra hS
    push Not at hS
    have : (n : ℝ) * (∑ l ∈ n.primeFactors, (1 / l : ℝ)) * Real.log φ <
        n * (7 / 8) * Real.log φ := by gcongr
    nlinarith
  have hcover : Set.Icc 1 N ⊆ good ∪ reduction_of_canonical_height_hypotheses ∪ small := fun n hn => by
    obtain ⟨hn1, hnN⟩ := hn
    by_cases h_le_6398 : n ≤ M
    · exact Or.inr ⟨hn1, h_le_6398⟩
    by_cases hg : ∃ p : ℕ, p ≠ 2 ∧ p ≠ 5 ∧ prime_residue_condition_16 p n
    · exact Or.inl (Or.inl ⟨hn1, hnN, hg⟩)
    refine Or.inl (Or.inr ⟨hn1, hnN, h_loc_16619 n (by omega) fun p hp => ?_⟩)
    have h5 : 5 ≤ M := by omega
    by_cases hp2 : p = 2
    · subst hp2
      exact hp.2.2.2 3 (by norm_num) (by omega) (by decide)
    by_cases five_le_prime_1 : p = 5
    · subst five_le_prime_1
      exact hp.2.2.2 5 (by norm_num) (by omega) (by decide)
    exact hg ⟨p, hp2, five_le_prime_1, hp⟩
  have hfin : (good ∪ reduction_of_canonical_height_hypotheses ∪ small).Finite :=
    (((Set.finite_Iic N).subset fun n hn => hn.2.1).union
      ((Set.finite_Iic N).subset fun n hn => hn.2.1)).union (Set.finite_Icc 1 M)
  have h_loc_14752 : ∀ K : ℕ, (Set.Icc 1 K).ncard = K := fun K => by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
  have cross_ratio_height_mono : (N : ℝ) ≤ good.ncard + reduction_of_canonical_height_hypotheses.ncard + M := by
    have h1 := Set.ncard_le_ncard hcover hfin
    have h2 := Set.ncard_union_le (good ∪ reduction_of_canonical_height_hypotheses) small
    have h3 := Set.ncard_union_le good reduction_of_canonical_height_hypotheses
    rw [h_loc_14752] at h1
    rw [h_loc_14752] at h2
    have h : N ≤ good.ncard + reduction_of_canonical_height_hypotheses.ncard + M := by omega
    exact_mod_cast h
  have h_loc_9509 : (reduction_of_canonical_height_hypotheses.ncard : ℝ) ≤ 16 / 21 * N := h_loc_18314 N
  have hNM : (27 * M : ℝ) ≤ N := by
    have : 27 * M ≤ N := hN
    exact_mod_cast this
  linarith

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
