import P.IntegralMatrixWitness_M04338

section

namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints

private lemma twice_add_two_le_pow (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma twice_mul_le_pow {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := twice_add_two_le_pow n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma iterate_product_le_iterate {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have h_mem_2362 : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left h_mem_2362 E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (twice_mul_le_pow hc hE)

private lemma growth_bound_monotone (a : ℕ) : Monotone (power_growth_bound a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma seven_le_square_add_ten (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma one_le_iterate_growth (a i b : ℕ) : 1 ≤ (power_growth_bound a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma growth_add_le_pow (a b Q : ℕ) : power_growth_bound a (b + Q) ≤ (Q + 2) ^ power_growth_bound a b := by
  unfold power_growth_bound
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (iterate_product_le_iterate (by omega) (by omega) (by omega) (seven_le_square_add_ten a))

private lemma growth_le_pow_of_le_pow (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    power_growth_bound a x ≤ y ^ power_growth_bound a M := by
  have h_mem_436 : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc power_growth_bound a x ≤ power_growth_bound a (y ^ M) := growth_bound_monotone a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ power_growth_bound a M := iterate_product_le_iterate hy (by omega) (by omega) (seven_le_square_add_ten a)

theorem iterated_number_field_polynomial_condition : number_field_polynomial_condition_68 := by
  intro a i b Q
  induction i with
  | zero => simpa using growth_add_le_pow a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (power_growth_bound a) (i + 1) b]
    exact growth_le_pow_of_le_pow a (by omega) (one_le_iterate_growth a i b) ih

end ExplicitBounds_1.NumberFieldPolynomials_7.FiltrationBreakpoints
