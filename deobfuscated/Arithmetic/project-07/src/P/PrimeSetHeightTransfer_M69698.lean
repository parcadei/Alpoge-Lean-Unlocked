module
public import P.FiniteValuationNeOne_M65571
public import P.RealCastFinrankRatPos_M73797

@[expose] public section

namespace normalized_j_radical_bound

open NumberField IsDedekindDomain Real Module AbcStatement_1

variable {F : Type} [Field F] [NumberField F]

theorem number_field_estimate_of_etale_solution {d : ℕ} {ε A : ℝ} (h : EtaleSolution d ε A) (hd : finrank ℚ F = d) :
    number_field_estimate F (1 + ε) (A * (1 + log |(discr F : ℝ)|)) :=
  fun x hx0 hx1 => h F hd x hx0 hx1

theorem prime_set_height_transfer {κ c : ℝ} (habc : number_field_estimate F κ c) (hκ : 0 ≤ κ) {j : F} (hj0 : j ≠ 0)
    (hj1 : j ≠ 1728) {n M : ℕ} (abv_100 : 6 ∣ n) (hn : n ≠ 0) (hM : 0 < M) {η : ℝ}
    (hE : prime_set_height (exceptional_primes_1 n j) + prime_set_height (bounded_exceptional_primes n M j) ≤ η * (ht j + 1))
    (hθ : κ * (5 / 6 + 1 / M + η) < 1) :
    ht j ≤ (κ * (log n + η + 2 * log 1728) + c + log 1728) / (1 - κ * (5 / 6 + 1 / M + η)) := by
  set x : F := j / 1728 with h_arg_1444
  have h1728 : (1728 : F) ≠ 0 := by norm_num
  have hx0 : x ≠ 0 := div_ne_zero hj0 h1728
  have hx1 : x ≠ 1 := by
    intro h
    apply hj1
    rw [h_arg_1444, div_eq_one_iff_eq h1728] at h
    exact h
  have h1 := habc x hx0 hx1
  have h2 := height_le_prime_heights_add_log hj0 hj1 abv_100 hn hM
  have h3 : ht j ≤ ht x + log 1728 := by
    have := height_le_height_div_add_log j (n := 1728) (by norm_num)
    simpa using this
  have h_loc_10794 : 0 < 1 - κ * (5 / 6 + 1 / M + η) := by linarith
  rw [le_div_iff₀ h_loc_10794]
  nlinarith [mul_le_mul_of_nonneg_left h2 hκ, mul_le_mul_of_nonneg_left hE hκ]

noncomputable def growth_cutoff_1 (κ : ℝ) : ℕ := ⌈36 * κ / (6 - 5 * κ)⌉₊ + 1

theorem exists_positive_scale_estimate {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ < 6 / 5) :
    0 < growth_cutoff_1 κ ∧
      κ * (5 / 6 + 1 / growth_cutoff_1 κ + 2 / growth_cutoff_1 κ) ≤ 1 - (6 - 5 * κ) / 12 := by
  have hpos : 0 < 6 - 5 * κ := by linarith
  have hM : 36 * κ / (6 - 5 * κ) < (growth_cutoff_1 κ : ℝ) := by
    unfold growth_cutoff_1
    push_cast
    linarith [Nat.le_ceil (36 * κ / (6 - 5 * κ))]
  have h_lt_1269 : (0 : ℝ) < growth_cutoff_1 κ :=
    lt_of_le_of_lt (div_nonneg (by linarith) hpos.le) hM
  refine ⟨by exact_mod_cast h_lt_1269, ?_⟩
  have hlt : 36 * κ < growth_cutoff_1 κ * (6 - 5 * κ) := by rwa [div_lt_iff₀ hpos] at hM
  have key : 3 * κ / growth_cutoff_1 κ < (6 - 5 * κ) / 12 := by
    rw [div_lt_div_iff₀ h_lt_1269 (by norm_num)]
    nlinarith
  have e : κ * (5 / 6 + 1 / (growth_cutoff_1 κ : ℝ) + 2 / growth_cutoff_1 κ) =
      5 * κ / 6 + 3 * κ / growth_cutoff_1 κ := by ring
  rw [e]
  linarith

end normalized_j_radical_bound
