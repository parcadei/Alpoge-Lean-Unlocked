import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595
import P.ExistsPrimeDvdCyclotomic_M30323

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

theorem exists_prime_order_odd_mul {N n : ℕ} (hN : 2 ≤ N) (hn : 0 < n) (B : ℕ) :
    ∃ Q : ℕ, Q.Prime ∧ B < Q ∧ ¬ Q ∣ N ∧ ∃ j : ℕ, Odd j ∧ orderOf (N : ZMod Q) = n * j := by
  obtain ⟨j, h_loc_14676, hj⟩ := Nat.exists_infinite_primes (max (B + 1) (n + 8))
  have h_le_4432 : B < j := by have := le_max_left (B + 1) (n + 8); omega
  have h_le_312 : n + 8 ≤ j := le_trans (le_max_right _ _) h_loc_14676
  have hjn : n < j := by omega
  obtain ⟨Q, hQ, hdvd, hnd⟩ := exists_prime_dvd_cyclotomic hN hn hj (by omega) hjn
  have : Fact Q.Prime := ⟨hQ⟩
  have eva_108 : ((n * j : ℕ) : ZMod Q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact hnd
  have : NeZero ((n * j : ℕ) : ZMod Q) := ⟨eva_108⟩
  have h0 : (((Polynomial.cyclotomic (n * j) ℤ).eval (N : ℤ) : ℤ) : ZMod Q) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact hdvd
  have scaled_root_bound : (Polynomial.cyclotomic (n * j) (ZMod Q)).IsRoot (N : ZMod Q) := by
    rw [← Polynomial.map_cyclotomic_int, Polynomial.IsRoot, Polynomial.eval_map]
    rw [show ((N : ℕ) : ZMod Q) = (Int.castRingHom (ZMod Q)) ((N : ℕ) : ℤ) by simp]
    rw [Polynomial.eval₂_hom]
    simpa using h0
  have hprim : IsPrimitiveRoot (N : ZMod Q) (n * j) := Polynomial.isRoot_cyclotomic_iff.mp scaled_root_bound
  have h_ne_zero_210 : n * j ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.mul_pos hn hj.pos)
  have lie_103 : (N : ZMod Q) ≠ 0 := hprim.ne_zero h_ne_zero_210
  have h_loc_11950 : orderOf (N : ZMod Q) = n * j := hprim.eq_orderOf.symm
  have h_loc_810 : n * j ∣ Q - 1 := h_loc_11950 ▸ ZMod.orderOf_dvd_card_sub_one lie_103
  have h_le_3344 : 2 ≤ Q := hQ.two_le
  have hle : n * j ≤ Q - 1 := Nat.le_of_dvd (by omega) h_loc_810
  have h_le_535 : j ≤ n * j := Nat.le_mul_of_pos_left j hn
  refine ⟨Q, hQ, by omega, ?_, j, hj.odd_of_ne_two (by omega), h_loc_11950⟩
  intro h_loc_7919
  exact lie_103 ((ZMod.natCast_eq_zero_iff N Q).mpr h_loc_7919)

end

end two_operator_vanishing_principle

end Deduction_1
