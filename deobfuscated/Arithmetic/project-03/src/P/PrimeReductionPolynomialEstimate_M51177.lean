module
public import P.NumberFieldCoordinateCondition_M82179

@[expose] public section

namespace w_arith.Roth_1.Subspace_1

private theorem dvd_pow_mul_pow_factorial_sub_one (q : ℤ) (F n t : ℕ) (hFn : F ≤ n) :
    ∀ m : ℕ, m ≠ 0 → m ≤ F → (m : ℤ) ∣ q ^ n * (q ^ (t * F.factorial) - 1) := by
  intro m
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => intro h; exact absurd rfl h
  | one => intro _ _; exact_mod_cast one_dvd _
  | prime_pow p k hp hk =>
    intro _ hpk
    have h_loc_22801 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    by_cases hpq : (p : ℤ) ∣ q
    · have analytic_bound_of_normalizer_reduction : k ≤ n := ((Nat.lt_pow_self hp.one_lt).le.trans hpk).trans hFn
      apply Dvd.dvd.mul_right
      push_cast
      exact (pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q analytic_bound_of_normalizer_reduction)
    · have hcop : IsCoprime q ((p ^ k : ℕ) : ℤ) := by
        push_cast
        exact ((h_loc_22801.coprime_iff_not_dvd.mpr hpq).pow_left).symm
      have h_le_3987 : (p ^ k).totient ∣ t * F.factorial :=
        (Nat.dvd_factorial (Nat.totient_pos.mpr (pow_pos hp.pos k))
          ((Nat.totient_le _).trans hpk)).mul_left t
      obtain ⟨c, hc⟩ := h_le_3987
      have hunit : IsUnit (q : ZMod (p ^ k)) := by
        obtain ⟨a, b, hab⟩ := hcop
        have h := congrArg (Int.cast : ℤ → ZMod (p ^ k)) hab
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
          add_zero, Int.cast_one] at h
        exact isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm]; exact h⟩
      have ten_101 : (q : ZMod (p ^ k)) ^ (p ^ k).totient = 1 := by
        have h := ZMod.pow_totient hunit.unit
        rw [Units.ext_iff, Units.val_pow_eq_pow_val, IsUnit.unit_spec, Units.val_one] at h
        exact h
      have orbit_height : ((p ^ k : ℕ) : ℤ) ∣ q ^ (t * F.factorial) - 1 := by
        rw [← CharP.intCast_eq_zero_iff (ZMod (p ^ k)) (p ^ k), hc, pow_mul]
        push_cast
        rw [ten_101, one_pow, sub_self]
      exact Dvd.dvd.mul_left orbit_height _
  | coprime a b ha hb hab iha ihb =>
    intro _ h_loc_2473
    have ha0 : a ≠ 0 := by omega
    have analytic_polynomial_condition_of_special_linear : b ≠ 0 := by omega
    have haF : a ≤ F := (Nat.le_mul_of_pos_right a (by omega)).trans h_loc_2473
    have hbF : b ≤ F := (Nat.le_mul_of_pos_left b (by omega)).trans h_loc_2473
    push_cast
    exact (Nat.isCoprime_iff_coprime.mpr hab).mul_dvd (iha ha0 haF) (ihb analytic_polynomial_condition_of_special_linear hbF)

theorem prime_reduction_polynomial_estimate : polynomial_condition_over_number_fields := by
  intro q M F hM coordinate_polynomial_5 n t hFn
  have log_height_nat_cast_le_finrank_mul : M.natAbs ≤ F := by
    rw [Int.abs_eq_natAbs] at coordinate_polynomial_5
    exact_mod_cast coordinate_polynomial_5
  have key := dvd_pow_mul_pow_factorial_sub_one q F n t hFn M.natAbs (Int.natAbs_ne_zero.mpr hM)
    log_height_nat_cast_le_finrank_mul
  rw [Int.natCast_dvd] at key
  have heq : q ^ (n + t * F.factorial) - q ^ n = q ^ n * (q ^ (t * F.factorial) - 1) := by
    ring
  rw [heq]
  exact Int.natAbs_dvd_natAbs.mp key

end w_arith.Roth_1.Subspace_1
