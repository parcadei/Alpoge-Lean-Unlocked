module
public import P.NumberFieldCoordinateConditions_M89084

@[expose] public section

namespace w_arith.Deduction_1.RationalValues_1

namespace local_taylor_congruence

open Finset

variable {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)

theorem iterate_derivation_mul (a b : K) (n : ℕ) :
    D^[n] (a * b) = ∑ weighted_polynomial_degree ∈ antidiagonal n, (n.choose weighted_polynomial_degree.1 : K) * (D^[weighted_polynomial_degree.1] a * D^[weighted_polynomial_degree.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => D^[i] a * D^[j] b), map_sum, ← sum_add_distrib]
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    have hc : (n.choose weighted_polynomial_degree.2 : K) = n.choose weighted_polynomial_degree.1 := by
      rw [← hij, Nat.choose_symm_add]
    rw [hc, Derivation.leibniz, Derivation.leibniz, Derivation.map_natCast]
    simp only [smul_eq_mul, Function.iterate_succ_apply']
    ring

theorem iterate_derivation_one (n : ℕ) : D^[n + 1] 1 = 0 := by
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero]
  exact Function.iterate_fixed (map_zero D) n

noncomputable def specializes_to_endomorphism_polynomial : K →+* PowerSeries K where
  toFun z := PowerSeries.mk fun n => D^[n] z / n.factorial
  map_one' := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_one]
    rcases n with _ | n
    · simp
    · simp [iterate_derivation_one]
  map_mul' a b := by
    ext n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul, iterate_derivation_mul, sum_div]
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    simp only [PowerSeries.coeff_mk]
    have h := Nat.add_choose_mul_factorial_mul_factorial weighted_polynomial_degree.1 weighted_polynomial_degree.2
    rw [← Nat.choose_symm_add, hij] at h
    have hc : (n.choose weighted_polynomial_degree.1 : K) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega)).ne'
    have h' : (n.factorial : K) = n.choose weighted_polynomial_degree.1 * weighted_polynomial_degree.1.factorial * weighted_polynomial_degree.2.factorial := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  map_zero' := by
    ext n
    simp [Function.iterate_fixed (map_zero D)]
  map_add' a b := by
    ext n
    simp [add_div]

end local_taylor_congruence

theorem exists_eval_sub_eq_sum : local_taylor_congruence := fun _ _ _ D =>
  ⟨local_taylor_congruence.specializes_to_endomorphism_polynomial D, fun _ _ => by simp [local_taylor_congruence.specializes_to_endomorphism_polynomial]⟩

end w_arith.Deduction_1.RationalValues_1
