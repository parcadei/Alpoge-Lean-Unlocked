module
public import P.PrimeEstimateOfTableBound_M18976

public section

namespace w_arith.FiniteIndexFilters.ExplicitInequalities_1

open AbcStatement_1 Corollaries_1 Polynomial w_arith.FiniteIndexFilters

namespace prime_sieve_bound_transfer

private theorem pow_eq_rpow_mul_rpow {x : ℝ} (hx : 0 < x) (d : ℕ) (ε : ℝ) :
    x ^ d = x ^ ((d : ℝ) - 1 - ε) * x ^ (1 + ε) := by
  rw [← Real.rpow_add hx, ← Real.rpow_natCast]
  congr 1
  ring

end prime_sieve_bound_transfer

open prime_sieve_bound_transfer in
theorem prime_sieve_bound_transfer_holds : prime_sieve_bound_transfer := by
  intro h_loc_12389 h_loc_15349 R h_arg_1949 f hsep hd H hH S j m hm hfm
  set P : ℝ := ((∏ p ∈ S with p.Prime, p : ℕ) : ℝ) with hP
  set k : ℕ := (f.eval m).natAbs with hk
  set x : ℝ := |(m : ℝ)|
  set δ : ℝ := 1 / ((j : ℝ) + 1)
  have h_lt_380 : 0 < k := Int.natAbs_pos.mpr hfm
  have hx : 0 < x := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
  have h_loc_23798 : (k : ℝ) = |((f.eval m : ℤ) : ℝ)| := by
    rw [hk, Nat.cast_natAbs, Int.cast_abs]
  have hmul : (modify_ideal S k : ℝ) * (naturalRadical_1 k : ℝ) ≤
      P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree) := by
    have h1 : ((naturalRadical_1 k * modify_ideal S k : ℕ) : ℝ) ≤ ((∏ p ∈ S with p.Prime, p) * k : ℕ) :=
      Nat.cast_le.mpr (h_loc_12389 S k h_lt_380)
    rw [mul_comm]
    calc (naturalRadical_1 k : ℝ) * modify_ideal S k ≤ P * k := by rw [hP]; exact_mod_cast h1
      _ ≤ P * (((f.natDegree + 1) * H : ℕ) * x ^      f.natDegree) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [h_loc_23798]; exact h_loc_15349 f H hH m hm
  have hb : 0 < x ^ ((f.natDegree : ℝ) - 1 - δ) := Real.rpow_pos_of_pos hx _
  have hRb := h_arg_1949 f hsep hd H hH j m hm hfm
  have hs : (0 : ℝ) ≤ modify_ideal S k := by positivity
  have key : (modify_ideal S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ) ≤
      (P * (scaled_recursive_bound R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
        x ^ ((f.natDegree : ℝ) - 1 - δ) := by
    calc (modify_ideal S k : ℝ) * x ^ ((f.natDegree : ℝ) - 1 - δ)
        ≤ (modify_ideal S k : ℝ) * ((R f.natDegree H j : ℝ) * (naturalRadical_1 k : ℝ)) :=
          mul_le_mul_of_nonneg_left hRb hs
      _ = (R f.natDegree H j : ℝ) * ((modify_ideal S k : ℝ) * (naturalRadical_1 k : ℝ)) := by ring
      _ ≤ (R f.natDegree H j : ℝ) * (P * (((f.natDegree + 1) * H : ℕ) * x ^ f.natDegree)) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = (P * (scaled_recursive_bound R f.natDegree H j : ℕ) * x ^ (1 + δ)) *
            x ^ ((f.natDegree : ℝ) - 1 - δ) := by
          rw [pow_eq_rpow_mul_rpow hx f.natDegree δ, scaled_recursive_bound]
          push_cast
          ring
  exact le_of_mul_le_mul_right key hb

end w_arith.FiniteIndexFilters.ExplicitInequalities_1
