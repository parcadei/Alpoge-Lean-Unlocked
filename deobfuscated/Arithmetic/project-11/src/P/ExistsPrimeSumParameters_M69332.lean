import P.AbsPowerBound_M23956
import P.OneLeLogThree_M65090

namespace ExplicitBounds_1

def max_with_floor_ten (M n : ℕ) : ℕ := max (max n 10) M

def exponential_cutoff (M n : ℕ) : ℕ := 17 * 1755 ^ n + max_with_floor_ten M n + 5

def growth_index_3 (n : ℕ) : ℕ := 1729 * 2 ^ n

def log_growth_bound (M n : ℕ) : ℕ :=
  max (exponential_cutoff M n * growth_index_3 n) (10 * ((n + 4) * 10 + 21))

def scaled_growth_index (M n : ℕ) : ℕ :=
  log_growth_bound M n + 10 * (exponential_cutoff M n + 30) +
    exponential_cutoff M n * growth_index_3 n

def exponential_growth_bound (M n : ℕ) : ℕ :=
  scaled_growth_index M n ^ 2 + 10 ^ 6 * (max_with_floor_ten M n + 1) ^ 3 + log_growth_bound M n +
    11 * n + 20 + 10 ^ 30

def logarithmic_growth_index (M n : ℕ) : ℕ := 3 ^ exponential_growth_bound M n

theorem exists_prime_sum_parameters (M n : ℕ) (J : ℝ) (blo_104 : (logarithmic_growth_index M n : ℝ) ≤ J) :
    prime_sum_constant_4 ≤ Real.log J ∧ 10 ^ 6 * ((max_with_floor_ten M n : ℝ) + 1) ^ 3 ≤ Real.log J ∧
    Real.log J ^ (exponential_cutoff M n * growth_index_3 n) ≤ J ∧
    ∀ c₀ : ℝ, c₀ ≤ M →
      PrimeSumParameters_2 n (exponential_cutoff M n) (log_growth_bound M n) c₀ J (Real.log J) := by
  set t := Real.log J
  have h_le_547 : (3 : ℝ) ^ exponential_growth_bound M n ≤ J := by
    rw [logarithmic_growth_index, Nat.cast_pow, Nat.cast_ofNat] at blo_104
    exact blo_104
  have hJ₀ : 0 < J := lt_of_lt_of_le (by positivity) h_le_547
  have hR : (exponential_growth_bound M n : ℝ) ≤ t := by
    have h := Real.log_le_log (by positivity) h_le_547
    rw [Real.log_pow] at h
    nlinarith [one_le_log_three, (exponential_growth_bound M n).cast_nonneg (α := ℝ)]
  simp only [exponential_growth_bound, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_one] at hR
  have hn := n.cast_nonneg (α := ℝ)
  have hC := (log_growth_bound M n).cast_nonneg (α := ℝ)
  have hK : (0 : ℝ) ≤ (scaled_growth_index M n : ℝ) ^ 2 := by positivity
  have hm : (max_with_floor_ten M n : ℝ) + 1 ≤ (max_with_floor_ten M n + 1) ^ 3 :=
    le_self_pow₀ (by linarith [(max_with_floor_ten M n).cast_nonneg (α := ℝ)]) (by norm_num)
  have ht : (10 : ℝ) ^ 30 ≤ t := by linarith
  have ten_101 : ∀ a ≤ scaled_growth_index M n, t ^ a ≤ J := fun a ha =>
    (pow_le_pow_right₀ (by linarith) ha).trans <|
      (pow_le_exp_of_four_mul_sq_le t _ (by linarith)).trans_eq (Real.exp_log hJ₀)
  have hsum : scaled_growth_index M n = log_growth_bound M n +
      10 * (exponential_cutoff M n + 30) + exponential_cutoff M n * growth_index_3 n := rfl
  refine ⟨ht, by linarith, ten_101 _ (by omega), fun c₀ hc₀ => ?_⟩
  have h_loc_12177 : (20 : ℝ) ≤ J := by
    have h := Real.add_one_le_exp t
    rw [Real.exp_log hJ₀] at h
    linarith
  have hb : 20 ≤ exponential_cutoff M n := by
    have : 10 ≤ max_with_floor_ten M n := le_trans (le_max_right n 10) (le_max_left _ _)
    have : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    unfold exponential_cutoff
    omega
  have hM : (M : ℝ) ≤ max_with_floor_ten M n := by exact_mod_cast le_max_right _ _
  have ht₂ : t ≤ t ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
  exact ⟨le_rfl, h_loc_12177, hb, ⟨by linarith, by linarith, by linarith⟩, ten_101 _ (by omega),
    ten_101 _ (by omega)⟩

end ExplicitBounds_1
