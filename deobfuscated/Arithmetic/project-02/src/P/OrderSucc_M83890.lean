import P.RelationTermWeightSucc_M76768

noncomputable section
namespace w_arith.Flat.One
open w_arith.ridout_form_condition w_arith.ridout_form_condition.ValuationOperatorBounds

namespace has_bounded_discriminant

theorem order_succ (t : ℕ) : order (t + 1) = 2 ^ (1488 * (t + 2) + 8) := by
  have hl : tuple_height (t + 1) = 1488 * (t + 2) := by
    simp only [tuple_height, six_mul_shifted_parameter_product, polynomial_size_bound_add_three, polynomial_size_bound_8, add_four, polynomial_degree_growth_bound_1]
    ring
  have hk : (tuple_height (t + 1) + add_four 3 + 1) / 2 = 744 * (t + 2) + 4 := by
    rw [hl]
    simp only [add_four]
    omega
  have h4 : (4 : ℕ) ^ (744 * (t + 2) + 4) = 2 ^ (1488 * (t + 2) + 8) := by
    rw [show 1488 * (t + 2) + 8 = 2 * (744 * (t + 2) + 4) by ring, pow_mul]
    norm_num
  unfold order pow_four_half_size_sub_one
  rw [hk, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)), h4]

end has_bounded_discriminant

open is_principal_ideal_condition has_bounded_discriminant in
theorem discriminant_bound_3 : has_bounded_discriminant := by
  intro t
  have hr : 18 * (t + 2) ≤ 2 ^ (t + 7) := by
    have h : t + 2 < 2 ^ (t + 2) := Nat.lt_two_pow_self
    have e : 2 ^ (t + 7) = 2 ^ (t + 2) * 32 := by
      rw [show t + 7 = (t + 2) + 5 by ring, pow_add]
      norm_num
    omega
  have rea_104 : (18 * (t + 2)) ^ 2 ≤ 2 ^ (1488 * (t + 2) + 8) := by
    calc (18 * (t + 2)) ^ 2 ≤ (2 ^ (t + 7)) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * t + 14) := by rw [← pow_mul]; ring_nf
      _ ≤ 2 ^ (1488 * (t + 2) + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold weighted_norm_parameter_bound tangent_minor_cross_identity
  rw [relation_term_weight_succ, order_succ]
  set o := 2 ^ (1488 * (t + 2) + 8) with ho
  have hsum : (18 * (t + 2)) ^ 2 + o ≤ 2 * o := by omega
  obtain ⟨K, h_le_1358, hK⟩ : ∃ K, o = 2 ^ K ∧ K = 1488 * (t + 2) + 8 := ⟨_, ho, rfl⟩
  calc 40 * o ^ 3 * (18 * (t + 2) * ((18 * (t + 2)) ^ 2 + o))
      ≤ 2 ^ 6 * o ^ 3 * (2 ^ (t + 7) * (2 * o)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (by norm_num)) (Nat.mul_le_mul hr hsum)
    _ = 2 ^ (4 * K + t + 14) := by rw [h_le_1358]; ring
    _ ≤ 2 ^ (2 ^ 13 * (t + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

end w_arith.Flat.One
