module

public import P.LocalizedPolynomialAdjoinRoot_M80466

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open Finset

private theorem iterate_leibniz_sum {R K : Type*} [CommRing R] [CommRing K]
    [Algebra R K] (D : Derivation R K K) (n : ℕ) (a b : K) :
    D^[n] (a * b) = ∑ weighted_polynomial_degree ∈ antidiagonal n, n.choose weighted_polynomial_degree.1 • (D^[weighted_polynomial_degree.1] a * D^[weighted_polynomial_degree.2] b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (fun i j => D^[i] a * D^[j] b) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, ← sum_add_distrib]
    refine sum_congr rfl fun weighted_polynomial_degree hij => ?_
    rw [n.choose_symm_of_eq_add (HasAntidiagonal.mem_antidiagonal.1 hij).symm, ← smul_add,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm (D^[weighted_polynomial_degree.2] b)]

theorem prime_ring_property : polynomial_evaluation_condition_37 := by
  intro p hp R K _ _ _ _ D
  refine ⟨Derivation.mk' ((D : K →ₗ[R] K) ^ p) fun a b => ?_, fun z => ?_⟩
  · simp only [Module.End.coe_pow, Derivation.coeFn_coe, iterate_leibniz_sum, smul_eq_mul]
    rw [sum_eq_add_of_mem (0, p) (p, 0) (by simp) (by simp) (by simp [hp.out.ne_zero])]
    · simp only [Nat.choose_zero_right, Nat.choose_self, one_smul, Function.iterate_zero, id_eq]
      ring
    · rintro ⟨i, j⟩ hij eva_108
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      have hi : i ≠ 0 := by rintro rfl; exact eva_108.1 (Prod.ext rfl (by omega))
      have hip : i < p := (by omega : i ≤ p).lt_of_ne fun h => eva_108.2 (Prod.ext h (by omega))
      rw [nsmul_eq_mul, (CharP.cast_eq_zero_iff K p _).2 (hp.out.dvd_choose_self hi hip), zero_mul]
  · simp [Module.End.coe_pow]

end w_arith.AbelianHeights_1.valuation_level_condition
