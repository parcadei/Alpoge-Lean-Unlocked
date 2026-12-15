module
public import P.IntegralHeightCondition_M15122
public import P.Local_M27145

@[expose] public section

namespace Corollaries_1.IntegralWeierstrassModels

def integral_bound_condition_2 (B : ℕ) : Prop := ∀ a b : ℤ, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → (∃ k : ℕ, Int.gcd a b ∣ 6 ^ k) →
  {p : ℤ × ℤ | p.2 ^ 2 = p.1 ^ 3 + a * p.1 + b}.encard ≤ B

theorem integer_bound_of_prime_bound {B : ℕ} (h : Corollaries_1.Integral.integer_parameter_condition_1 B) : integral_bound_condition_2 B := by
  rintro a b hΔ ⟨k, hk⟩
  refine le_trans ?_ (h a b hΔ fun p hp h5 ⟨ha, hb⟩ => ?_)
  · refine Set.encard_le_encard_of_injOn (f := fun q : ℤ × ℤ => ((q.1 : ℚ), (q.2 : ℚ))) (fun q hq => ⟨?_, ?_⟩) ?_
    · have : q.2 ^ 2 = q.1 ^ 3 + a * q.1 + b := hq
      show (q.2 : ℚ) ^ 2 = (q.1 : ℚ) ^ 3 + a * q.1 + b
      exact_mod_cast this
    · intro p hp hd
      exact absurd (Nat.dvd_one.1 (by simpa using hd)) hp.ne_one
    · intro q _ r _ e
      simpa [Prod.ext_iff] using e
  · have abv_100 : p ∣ 6 := hp.dvd_of_dvd_pow
      ((Int.dvd_gcd ((dvd_pow_self _ (by norm_num)).trans ha) ((dvd_pow_self _ (by norm_num)).trans hb)).trans hk)
    have := Nat.le_of_dvd (by norm_num) abv_100
    interval_cases p
    · omega
    · exact absurd hp (by norm_num)

theorem integral_bound_condition_2.bound {B : ℕ} (h : integral_bound_condition_2 B) : dedekind_residue_condition := ⟨B, h⟩

end Corollaries_1.IntegralWeierstrassModels
