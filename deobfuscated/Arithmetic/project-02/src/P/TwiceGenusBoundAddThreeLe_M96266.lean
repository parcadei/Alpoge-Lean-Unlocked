module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality

namespace genus_power_bound_2

private theorem twice_genus_bound_add_three_le {a A : ℕ} (hA : submodule_dimension_bound_of_span a 3 ≤ A) : 2 * submodule_dimension_bound_of_span a 1 + 3 ≤ A := by
  have hc : 1000 ≤ submodule_dimension_bound_of_span a 1 := by simp only [submodule_dimension_bound_of_span, pow_one]; omega
  have h3 : submodule_dimension_bound_of_span a 3 = submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := by simp only [submodule_dimension_bound_of_span]; ring
  rw [h3] at hA
  have h4 : 3 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem scaled_bound_succ (a A L i : ℕ) :
    A * (hom_congruence_of_trace_nondegenerate a A L (i + 1) + submodule_dimension_bound_of_span a 1) = A * (A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)) + A * (submodule_dimension_bound_of_span a 1 + 2) := by
  simp only [hom_congruence_of_trace_nondegenerate]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * submodule_dimension_bound_of_span a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) + A * (submodule_dimension_bound_of_span a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [hom_congruence_of_trace_nondegenerate, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * submodule_dimension_bound_of_span a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [scaled_bound_succ]
    have hA2 : 2 ≤ A := by omega
    set z := A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1)
    set B := A * (submodule_dimension_bound_of_span a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end genus_power_bound_2

theorem genus_power_estimate : genus_power_bound_2 := by
  intro a A L n hA hL hn
  have hA' := genus_power_bound_2.twice_genus_bound_add_three_le hA
  have hb := genus_power_bound_2.bound hA' hL n
  have hc : n + 1 ≤ submodule_dimension_bound_of_span a 1 := by
    simp only [submodule_dimension_bound_of_span, pow_one]
    omega
  have : submodule_dimension_bound_of_span a 1 + 2 ≤ A * (submodule_dimension_bound_of_span a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
