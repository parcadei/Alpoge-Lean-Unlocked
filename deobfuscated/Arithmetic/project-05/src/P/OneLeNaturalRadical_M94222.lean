module
public import P.IntegerPolynomialBoundCondition_M80389
public import P.RealPolynomialCondition_M48449
public import Mathlib.Algebra.CubicDiscriminant

@[expose] public section

namespace Corollaries_1

open Real Polynomial AbcStatement_1 NumberField

def polynomial_range_condition (E X₀ : ℕ) : Prop :=
  ∀ x : ℝ, (X₀ : ℝ) ≤ x → ∀ m₁ m₂ m₃ : ℕ, x ≤ m₁ → m₁ < m₂ → m₂ < m₃ →
    (m₃ : ℝ) ≤ x + x ^ (1 / ((E : ℝ) + 1)) →
      ¬ (integer_ideal_condition (m₁ : ℤ) ∧ integer_ideal_condition (m₂ : ℤ) ∧ integer_ideal_condition (m₃ : ℤ))

def uniform_polynomial_cutoff (M : ℕ → ℕ → ℕ) : ℕ := 16 * M 3 3 + 15

def cubic_discriminant_bound (M : ℕ → ℕ → ℕ) : ℕ := 2 ^ 16 * 3 ^ (8 * M 3 3)

private lemma integer_ideal_mul {x y : ℤ} (hx : integer_ideal_condition x) (hy : integer_ideal_condition y) :
    integer_ideal_condition (x * y) := by
  intro p hp hd
  rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hd with h | h
  · exact (hx p hp h).mul_right y
  · exact (hy p hp h).mul_left x

private lemma one_le_natural_radical (m : ℕ) : 1 ≤ naturalRadical_1 m :=
  Finset.one_le_prod fun _ hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le

private lemma radical_sq_le_of_small_simple_primes {x : ℤ} (hx0 : x ≠ 0) (hx : integer_ideal_condition x) :
    naturalRadical_1 x.natAbs ^ 2 ≤ x.natAbs := by
  have hn : x.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hx0
  unfold naturalRadical_1
  rw [← Finset.prod_pow]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn]
  rw [Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_le_prod fun p hp => Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hd : (p : ℤ) ∣ x := Int.natCast_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)
  have h2 : p ^ 2 ∣ x.natAbs := Int.natCast_dvd.mp (by exact_mod_cast hx p hpr hd)
  exact (hpr.pow_dvd_iff_le_factorization hn).mp h2

private noncomputable def integer_pair_polynomial (a b : ℤ) : ℤ[X] := (⟨1, a + b, a * b, 0⟩ : Cubic ℤ).toPoly

private lemma shifted_cubic_nat_degree (a b : ℤ) : (integer_pair_polynomial a b).natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero one_ne_zero

private lemma eval_shifted_cubic (a b m : ℤ) : (integer_pair_polynomial a b).eval m = m * (m + a) * (m + b) := by
  simp [integer_pair_polynomial, Cubic.toPoly]
  ring

private lemma differential_exactness_one (f : ℤ[X]) (m : ℤ) : differential_exactness f m 1 = f.eval m := by
  rw [differential_exactness, eval_eq_sum_range]
  simp

private lemma shifted_cubic_separable {a b : ℤ} (ha : 0 < a) (hab : a < b) :
    ((integer_pair_polynomial a b).map (Int.castRingHom ℚ)).Separable := by
  have h : (integer_pair_polynomial a b).map (Int.castRingHom ℚ) =
      ∏ i : Fin 3, (X - C (![0, -(a : ℚ), -(b : ℚ)] i)) := by
    simp [integer_pair_polynomial, Cubic.toPoly, Fin.prod_univ_three]
    ring
  have ha' : (0 : ℚ) < a := by exact_mod_cast ha
  have hab' : (a : ℚ) < b := by exact_mod_cast hab
  rw [h, separable_prod_X_sub_C_iff]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

private lemma abs_coeff_shifted_cubic_le {a b : ℤ} (ha : 0 < a) (hab : a < b) (i : ℕ) :
    |(integer_pair_polynomial a b).coeff i| ≤ 2 * b ^ 2 := by
  have hb1 : 1 ≤ b := by omega
  rcases i with _ | _ | _ | _ | i
  · rw [integer_pair_polynomial, Cubic.coeff_eq_d]
    simp
    positivity
  · rw [integer_pair_polynomial, Cubic.coeff_eq_c]
    dsimp only
    rw [abs_of_pos (mul_pos ha (by omega))]
    nlinarith
  · rw [integer_pair_polynomial, Cubic.coeff_eq_b]
    dsimp only
    rw [abs_of_pos (by omega)]
    nlinarith
  · rw [integer_pair_polynomial, Cubic.coeff_eq_a]
    simp
    nlinarith
  · rw [integer_pair_polynomial, Cubic.coeff_eq_zero (by omega)]
    simp
    positivity

theorem number_field_polynomial_bounds_of_integer_bound {M : ℕ → ℕ → ℕ} (h : integer_polynomial_bound_condition M) :
    polynomial_range_condition (uniform_polynomial_cutoff M) (cubic_discriminant_bound M) := by
  intro x hx m₁ m₂ m₃ hx1 h12 h23 h3 ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩
  set A : ℕ := M 3 3 with h_arg_14139
  have hE : ((uniform_polynomial_cutoff M : ℕ) : ℝ) + 1 = 16 * ((A : ℝ) + 1) := by
    simp only [uniform_polynomial_cutoff, h_arg_14139]
    push_cast
    ring
  set η : ℝ := 1 / ((uniform_polynomial_cutoff M : ℝ) + 1) with hη
  have h_ne_zero_861 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have hlt_103 : 0 < η := by rw [hη, hE]; positivity
  have h_loc_7252 : η * (16 * ((A : ℝ) + 1)) = 1 := by rw [hη, hE]; field_simp
  have h_le_3447 : η ≤ 1 := by nlinarith
  have h_loc_6938 : (A : ℝ) * η ≤ 1 / 16 := by nlinarith
  have h_loc_5194 : 0 < log 2 := log_pos (by norm_num)
  have h_le_5866 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have h_loc_24386 : 0 < cubic_discriminant_bound M := by unfold cubic_discriminant_bound; positivity
  have hX1 : (1 : ℝ) ≤ cubic_discriminant_bound M := by exact_mod_cast h_loc_24386
  have h_le_3053 : log (cubic_discriminant_bound M : ℝ) = 16 * log 2 + 8 * A * log 3 := by
    simp only [cubic_discriminant_bound, h_arg_14139]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, log_mul (by positivity) (by positivity), log_pow,
      log_pow]
    push_cast
    ring
  have hx0 : 0 < x := by linarith
  have h_le_1513 : 1 ≤ x := by linarith
  set t : ℝ := (m₁ : ℝ) with ht
  have mem_base_of_mem_dvr_localizations : 1 ≤ t := by linarith
  have hm₁ : 0 < m₁ := by exact_mod_cast (show (0 : ℝ) < m₁ by linarith)
  have h_loc_17291 : (m₁ : ℝ) < m₂ := by exact_mod_cast h12
  have h_loc_18508 : (m₂ : ℝ) < m₃ := by exact_mod_cast h23
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = x ^ η := ⟨_, rfl⟩
  have hy1 : 1 ≤ y := hy ▸ one_le_rpow h_le_1513 hlt_103.le
  have hyx : y ≤ x := by
    have := rpow_le_rpow_of_exponent_le h_le_1513 h_le_3447
    rwa [rpow_one, ← hy] at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = (m₂ : ℤ) - m₁ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = (m₃ : ℤ) - m₁ := ⟨_, rfl⟩
  have ha0 : 0 < a := by omega
  have hab : a < b := by omega
  have hby : (b : ℝ) ≤ y := by
    rw [hb]
    push_cast
    linarith
  set H : ℕ := 2 * (m₃ - m₁) ^ 2 with h_arg_11003
  have h_loc_24104 : (H : ℤ) = 2 * b ^ 2 := by
    rw [h_arg_11003, hb]
    push_cast [Nat.cast_sub (show m₁ ≤ m₃ by omega)]
    ring
  have hle_122 : 2 ≤ H := by rw [h_arg_11003]; nlinarith [show 1 ≤ m₃ - m₁ by omega]
  have h_mem_1209 : (H : ℝ) ≤ 2 * y ^ 2 := by
    have h_loc_19992 : (H : ℝ) = 2 * (b : ℝ) ^ 2 := by exact_mod_cast h_loc_24104
    have analytic_polynomial_condition_of_special_linear : (0 : ℝ) ≤ b := by exact_mod_cast (show (0 : ℤ) ≤ b by omega)
    rw [h_loc_19992]
    nlinarith
  have h_ne_zero_173 : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hN : 1 * differential_exactness (integer_pair_polynomial a b) m₁ 1 = ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    rw [one_mul, differential_exactness_one, eval_shifted_cubic, ha, hb]
    push_cast
    ring
  have lie_103 : m₁ * m₂ * m₃ ≠ 0 := (Nat.mul_pos (Nat.mul_pos hm₁ (by omega)) (by omega)).ne'
  have key := h (integer_pair_polynomial a b) (shifted_cubic_separable ha0 hab) H 3 hle_122
    (fun i => h_loc_24104 ▸ abs_coeff_shifted_cubic_le ha0 hab i) m₁ 1 isCoprime_one_right
    (by rw [hN]; exact_mod_cast lie_103)
  rw [hN, Int.natAbs_natCast, shifted_cubic_nat_degree] at key
  have hmax : max |((m₁ : ℤ) : ℝ)| |((1 : ℤ) : ℝ)| = t := by
    simp only [Int.cast_natCast, Int.cast_one, abs_one]
    rw [abs_of_pos (by linarith), max_eq_left mem_base_of_mem_dvr_localizations]
  rw [hmax, show ((3 : ℕ) : ℝ) - 1 - 1 / ((3 : ℕ) + 1) = 7 / 4 by norm_num] at key
  set R : ℝ := (naturalRadical_1 (m₁ * m₂ * m₃) : ℝ) with hR
  have hR1 : 1 ≤ R := by
    have := one_le_natural_radical (m₁ * m₂ * m₃)
    rw [hR]
    exact_mod_cast this
  have ten_101 : integer_ideal_condition ((m₁ * m₂ * m₃ : ℕ) : ℤ) := by
    push_cast
    exact integer_ideal_mul (integer_ideal_mul p1 p2) projection_eq_of_bracket_eq_zero
  have hsq := radical_sq_le_of_small_simple_primes (by exact_mod_cast lie_103) ten_101
  rw [Int.natAbs_natCast] at hsq
  have h_le_1978 : R ^ 2 ≤ t * m₂ * m₃ := by
    rw [hR, ht]
    exact_mod_cast hsq
  have h_loc_22255 : (m₃ : ℝ) ≤ 2 * t := by linarith
  have h_le_6046 : (m₂ : ℝ) * m₃ ≤ (2 * t) * (2 * t) :=
    mul_le_mul (by linarith) h_loc_22255 (by positivity) (by positivity)
  have h_le_8852 : R ^ 2 ≤ 8 * t ^ 3 := by nlinarith
  set L := log t with hL
  have hxL : log x ≤ L := log_le_log hx0 hx1
  have h_lt_325 : 16 * log 2 + 8 * A * log 3 ≤ L := by
    have := log_le_log (by positivity) hx
    rw [h_le_3053] at this
    linarith
  have h1 : 7 / 4 * L ≤ A * log H + log R := by
    have := log_le_log (by positivity) key
    rwa [log_rpow (by linarith), log_mul (by positivity) (by positivity), log_pow] at this
  have h3 : log H ≤ log 2 + 2 * (η * log x) := by
    have := log_le_log h_ne_zero_173 h_mem_1209
    rwa [log_mul (by norm_num) (by positivity), log_pow, hy, log_rpow hx0] at this
  have h2 : A * log H ≤ A * (log 2 + 2 * (η * log x)) := mul_le_mul_of_nonneg_left h3 h_ne_zero_861
  have h5 : A * (η * log x) ≤ A * (η * L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxL hlt_103.le) h_ne_zero_861
  have abv_100 : 2 * log R ≤ log 8 + 3 * L := by
    have := log_le_log (by positivity) h_le_8852
    rwa [log_pow, log_mul (by norm_num) (by positivity), log_pow] at this
  have h_loc_9582 : log 8 = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]
    norm_num
  have h7 : A * (η * L) ≤ L / 16 := by
    have := mul_le_mul_of_nonneg_right h_loc_6938 (show 0 ≤ L from log_nonneg mem_base_of_mem_dvr_localizations)
    linarith only [this]
  have h_loc_102 : A * log 2 ≤ A * log 3 := mul_le_mul_of_nonneg_left h_le_5866 h_ne_zero_861
  linarith only [h1, h2, h5, abv_100, h7, h_loc_9582, h_loc_102, h_lt_325, h_loc_5194]

theorem number_field_polynomial_bounds_mono {M M' : ℕ → ℕ → ℕ} (hMM' : ∀ q n, M q n ≤ M' q n) :
    uniform_polynomial_cutoff M ≤ uniform_polynomial_cutoff M' ∧
      cubic_discriminant_bound M ≤ cubic_discriminant_bound M' := by
  have h := hMM' 3 3
  refine ⟨by unfold uniform_polynomial_cutoff; omega, ?_⟩
  unfold cubic_discriminant_bound
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem real_polynomial_estimate_of_field_bound {E X₀ : ℕ}
    (h : polynomial_range_condition E X₀) : real_polynomial_condition_1 :=
  ⟨1 / ((E : ℝ) + 1), by positivity, X₀, h⟩

end Corollaries_1
