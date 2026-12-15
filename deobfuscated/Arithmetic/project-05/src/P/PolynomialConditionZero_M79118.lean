module
public import P.IntegralPolynomialSystemCondition_M61311

@[expose] public section

namespace Corollaries_1

open Finset

private theorem polynomial_condition_zero_2 : number_field_index_condition 0 := by
  intro F hF η _ δ hδ
  have hFc : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc0 : F.coeff 0 ≠ 0 := by
    intro h
    rw [hFc, h, map_zero, map_zero] at hF
    exact not_squarefree_zero hF
  refine ⟨(F.coeff 0).natAbs, 0, fun X _ a b _ => ?_⟩
  have h_loc_18314 : integer_pair_poly_bound F (F.coeff 0).natAbs a b = 0 := by
    classical
    unfold integer_pair_poly_bound
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, -, h_lt_49, hdvd⟩
    rw [hFc, MvPolynomial.eval_C] at hdvd
    have h1 : (p : ℤ) ∣ F.coeff 0 := (dvd_pow_self _ two_ne_zero).trans hdvd
    have h2 := Int.natAbs_le_of_dvd_ne_zero h1 hc0
    rw [Int.natAbs_natCast] at h2
    omega
  rw [h_loc_18314, Nat.cast_zero]
  exact mul_nonneg hδ.le (Nat.cast_nonneg _)

theorem dedekind_polynomial_bound_1 : ideal_specialization_condition := by
  intro exists_square_parameter_configuration n
  induction n with
  | zero => exact polynomial_condition_zero_2
  | succ n ih => exact exists_square_parameter_configuration n ih

end Corollaries_1
