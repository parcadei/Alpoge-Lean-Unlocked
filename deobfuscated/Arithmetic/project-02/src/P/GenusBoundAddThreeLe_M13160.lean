module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality

namespace degree_growth_bounds

theorem genus_bound_add_three_le {a A : ℕ} (hA : submodule_dimension_bound_of_span a 3 ≤ A) : submodule_dimension_bound_of_span a 1 + 3 ≤ A := by
  have hc : 1000 ≤ submodule_dimension_bound_of_span a 1 := by
    unfold submodule_dimension_bound_of_span
    simp only [pow_one]
    omega
  have h3 : submodule_dimension_bound_of_span a 3 = submodule_dimension_bound_of_span a 1 ^ 3 := by
    unfold submodule_dimension_bound_of_span
    rw [pow_one]
  have h_loc_14487 : submodule_dimension_bound_of_span a 1 + 3 ≤ submodule_dimension_bound_of_span a 1 ^ 3 := by
    rw [show submodule_dimension_bound_of_span a 1 ^ 3 = submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 * submodule_dimension_bound_of_span a 1 by ring]
    nlinarith [Nat.mul_le_mul hc hc]
  omega

theorem trace_bound_le_succ {a A L : ℕ} (hA : 1 ≤ A) :
    ∀ i, L ≤ hom_congruence_of_trace_nondegenerate a A L i ∧ hom_congruence_of_trace_nondegenerate a A L i ≤ hom_congruence_of_trace_nondegenerate a A L (i + 1) := by
  intro i
  have step : ∀ j, hom_congruence_of_trace_nondegenerate a A L j ≤ hom_congruence_of_trace_nondegenerate a A L (j + 1) := by
    intro j
    show hom_congruence_of_trace_nondegenerate a A L j ≤ A * (hom_congruence_of_trace_nondegenerate a A L j + submodule_dimension_bound_of_span a 1) + 2
    nlinarith
  refine ⟨?_, step i⟩
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (step i)

theorem trace_congruence_add_genus_le {a A L : ℕ} (hA : submodule_dimension_bound_of_span a 3 ≤ A) (hL : 0 < L) :
    ∀ i, hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * i + 1) * L := by
  have h3 := genus_bound_add_three_le hA
  intro i
  induction i with
  | zero =>
    show L + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * 0 + 1) * L
    rw [show 2 * 0 + 1 = 1 from rfl, pow_one]
    nlinarith
  | succ i ih =>
    show A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) + 2 + submodule_dimension_bound_of_span a 1 ≤ A ^ (2 * (i + 1) + 1) * L
    have hB : 1 ≤ A ^ (2 * i + 2) * L :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
    have e1 : A * (A ^ (2 * i + 1) * L) = A ^ (2 * i + 2) * L := by ring
    have e2 : A ^ (2 * (i + 1) + 1) * L = A * (A ^ (2 * i + 2) * L) := by ring
    have hmul : A * (hom_congruence_of_trace_nondegenerate a A L i + submodule_dimension_bound_of_span a 1) ≤ A * (A ^ (2 * i + 1) * L) :=
      Nat.mul_le_mul_left A ih
    rw [e2]
    rw [e1] at hmul
    nlinarith

end degree_growth_bounds

theorem unimodular_lift_bound_2 : degree_growth_bounds := by
  intro a A L i hA hL
  have h1 : 1 ≤ A := by have := degree_growth_bounds.genus_bound_add_three_le hA; omega
  exact ⟨(degree_growth_bounds.trace_bound_le_succ h1 i).1, (degree_growth_bounds.trace_bound_le_succ h1 i).2, degree_growth_bounds.trace_congruence_add_genus_le hA hL i⟩

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
