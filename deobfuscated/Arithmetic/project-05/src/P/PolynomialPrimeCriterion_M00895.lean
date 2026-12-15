module
public import P.PrimeBound_M29757

public section

namespace Corollaries_1

open AbcStatement_1

variable {ε K : ℝ}

private theorem integer_abc_inequality (h : NaturalInequalityAt_1 ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (hu : 0 < u) (wed_100 : 0 < v) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (integer_prime_index (u * v * w) : ℝ) ^ (1 + ε) := by
  lift u to ℕ using hu.le
  lift v to ℕ using wed_100.le
  obtain rfl : w = -((u + v : ℕ) : ℤ) := by push_cast; linarith
  have hcop : u.Coprime v := by
    rwa [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] at huv
  have hmax : max |(u : ℤ)| (max |(v : ℤ)| |-((u + v : ℕ) : ℤ)|) = ((u + v : ℕ) : ℤ) := by
    simp only [abs_neg, Nat.abs_cast]
    omega
  have h_loc_1568 : integer_prime_index ((u : ℤ) * v * -((u + v : ℕ) : ℤ)) = naturalRadical_1 (u * v * (u + v)) := by
    rw [integer_prime_index, show (u : ℤ) * v * -((u + v : ℕ) : ℤ) = -((u * v * (u + v) : ℕ) : ℤ) by
      push_cast; ring, Int.natAbs_neg, Int.natAbs_natCast]
  rw [hmax, h_loc_1568]
  exact_mod_cast h u v (u + v) (by exact_mod_cast hu) (by exact_mod_cast wed_100) hcop rfl

private theorem integer_abc_of_natural (h : NaturalInequalityAt_1 ε K) {u v w : ℤ} (hs : u + v + w = 0)
    (h_loc_25190 : (0 < u ∧ 0 < v) ∨ (u < 0 ∧ v < 0)) (huv : IsCoprime u v) :
    ((max |u| (max |v| |w|) : ℤ) : ℝ) ≤ K * (integer_prime_index (u * v * w) : ℝ) ^ (1 + ε) := by
  rcases h_loc_25190 with ⟨hu, wed_100⟩ | ⟨hu, wed_100⟩
  · exact integer_abc_inequality h hs hu wed_100 huv
  · have := integer_abc_inequality h (u := -u) (v := -v) (w := -w) (by linarith) (by linarith)
      (by linarith) huv.neg_neg
    rwa [abs_neg, abs_neg, abs_neg, show -u * -v * -w = -(u * v * w) by ring, integer_prime_index,
      Int.natAbs_neg, ← integer_prime_index] at this

private theorem coprime_of_sum_eq_zero {u v w : ℤ} (hs : u + v + w = 0)
    (huv : IsCoprime u v) : IsCoprime u w := by
  obtain ⟨x, y, hxy⟩ := huv
  exact ⟨x - y, -y, by linear_combination hxy - y * hs⟩

private theorem abc_radical_bound (h : NaturalInequalityAt_1 ε K) {a b c : ℤ} (hs : a + b + c = 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hab : IsCoprime a b) :
    ((max |a| (max |b| |c|) : ℤ) : ℝ) ≤ K * (integer_prime_index (a * b * c) : ℝ) ^ (1 + ε) := by
  have hac : IsCoprime a c := coprime_of_sum_eq_zero hs hab
  have hbc : IsCoprime b c := coprime_of_sum_eq_zero (by linarith) hab.symm
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · exact integer_abc_of_natural h hs (.inr ⟨ha, hb⟩) hab
  · rcases hc.lt_or_gt with hc | hc
    · have := integer_abc_of_natural h (u := a) (v := c) (w := b) (by linarith)
        (.inr ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
    · have := integer_abc_of_natural h (u := b) (v := c) (w := a) (by linarith)
        (.inl ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
  · rcases hc.lt_or_gt with hc | hc
    · have := integer_abc_of_natural h (u := b) (v := c) (w := a) (by linarith)
        (.inr ⟨hb, hc⟩) hbc
      rwa [max_comm |c|, max_left_comm, show b * c * a = a * b * c by ring] at this
    · have := integer_abc_of_natural h (u := a) (v := c) (w := b) (by linarith)
        (.inl ⟨ha, hc⟩) hac
      rwa [max_comm |c|, mul_right_comm] at this
  · exact integer_abc_of_natural h hs (.inl ⟨ha, hb⟩) hab

theorem polynomial_prime_criterion : prime_growth_of_positive_epsilon_inequality := by
  intro _ ε K _ h a b c hs ha hb hc
  set g := Int.gcd a b with hg
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_left b ha
  have mem_bot_of_is_algebraic : (g : ℤ) ∣ c := by
    rw [show c = -(a + b) by linarith]
    exact (dvd_add (Int.gcd_dvd_left a b) (Int.gcd_dvd_right a b)).neg_right
  have ha' := Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)
  have hb' := Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)
  have hc' := Int.mul_ediv_cancel' mem_bot_of_is_algebraic
  rw [← hg] at ha' hb'
  set a' := a / (g : ℤ)
  set b' := b / (g : ℤ)
  set c' := c / (g : ℤ)
  have h_ne_zero_260 : (0 : ℤ) < g := by exact_mod_cast hg0
  have hs' : a' + b' + c' = 0 := by
    have : (g : ℤ) * (a' + b' + c') = 0 := by linear_combination ha' + hb' + hc' + hs
    exact (mul_eq_zero.mp this).resolve_left h_ne_zero_260.ne'
  have hcop : IsCoprime a' b' :=
    Int.isCoprime_iff_gcd_eq_one.mpr (Int.gcd_ediv_gcd_ediv_gcd hg0)
  have key := abc_radical_bound h hs' (right_ne_zero_of_mul (ha'.symm ▸ ha))
    (right_ne_zero_of_mul (hb'.symm ▸ hb)) (right_ne_zero_of_mul (hc'.symm ▸ hc)) hcop
  have hmax : max |a| (max |b| |c|) = g * max |a'| (max |b'| |c'|) := by
    rw [← ha', ← hb', ← hc', abs_mul, abs_mul, abs_mul, abs_of_pos h_ne_zero_260,
      mul_max_of_nonneg _ _ h_ne_zero_260.le, mul_max_of_nonneg _ _ h_ne_zero_260.le]
  rw [hmax, Int.cast_mul, Int.cast_natCast, mul_comm K, mul_assoc]
  exact mul_le_mul_of_nonneg_left key (by positivity)

end Corollaries_1
