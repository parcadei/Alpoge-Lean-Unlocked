import P.HomCongruenceOfTraceNondegenerate_M05927
import P.ResidueCongrMul_M48751

namespace w_arith.NumberFieldNorms.valuation_uniformity_of_local_global_estimates
open w_arith.V.number_field_polynomial_2

theorem twice_add_two_le_pow (n : ℕ) : 2 * n ≤ 2 ^ n := by
  rcases n with _ | n
  · simp
  · have h : n < 2 ^ n := Nat.lt_two_pow_self
    rw [pow_succ]
    omega

theorem valuation_bound_le_rank_bound (g : ℕ) : valuation_genus_bound g ≤ finrank_add_one_of_cyclic_ker g := by
  have h : valuation_genus_bound g < 2 ^ valuation_genus_bound g := Nat.lt_two_pow_self
  show valuation_genus_bound g ≤ 2 ^ (valuation_genus_bound g + 1)
  rw [pow_succ]
  omega

theorem genus_sum_sq_le_valuation_bound (g : ℕ) : (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) ^ 2 ≤ valuation_genus_bound g := by
  show _ ≤ 2 ^ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2)
  generalize hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 = U
  have h1 : U ≤ 2 ^ U := Nat.lt_two_pow_self.le
  calc U ^ 2 ≤ (2 ^ U) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 2 ^ (U * 2) := (pow_mul 2 U 2).symm
    _ ≤ 2 ^ 2 ^ U := Nat.pow_le_pow_right two_pos (by have := twice_add_two_le_pow U; omega)

theorem span_bound_le_trace_bound (g : ℕ) : g + 1 + submodule_dimension_bound_of_span (g + 1) 4 ≤ finrank_add_one_of_cyclic_ker g ∧ hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 3 ≤ finrank_add_one_of_cyclic_ker g ∧
    g + 2 + submodule_dimension_bound_of_span (g + 1) 1 + submodule_dimension_bound_of_span (g + 1) 1 ≤ finrank_add_one_of_cyclic_ker g ∧ g + 1 + submodule_dimension_bound_of_span (g + 1) 1 ≤ hom_congruence_of_trace_nondegenerate g := by
  have hU := (genus_sum_sq_le_valuation_bound g).trans (valuation_bound_le_rank_bound g)
  have hc : ∀ k, submodule_dimension_bound_of_span (g + 1) k = (1000 * (g + 2)) ^ k := fun k => rfl
  have hl : hom_congruence_of_trace_nondegenerate g = 10 ^ 10 * (g + 2) ^ 2 := rfl
  rw [hc, hl] at hU
  rw [hc, hc, hc, hl]
  rw [pow_one]
  generalize finrank_add_one_of_cyclic_ker g = r at hU
  generalize hx : g + 2 = x at hU ⊢
  have hd : g + 1 + 1000 * x ≤ 10 ^ 10 * x ^ 2 :=
    calc g + 1 + 1000 * x ≤ 1001 * x := by omega
      _ ≤ 10 ^ 10 * x := Nat.mul_le_mul_right x (by norm_num)
      _ ≤ 10 ^ 10 * x ^ 2 := Nat.mul_le_mul_left _ (Nat.le_self_pow two_ne_zero x)
  have hq : x ≤ 10 ^ 10 * x ^ 2 := by omega
  have neg_three_quarters_lt_im : (1000 * x) ^ 3 ≤ (1000 * x) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h_le_3817 : 1000 * x ≤ (1000 * x) ^ 2 := Nat.le_self_pow two_ne_zero _
  have h4 : (1000 * x) ^ 4 = ((1000 * x) ^ 2) ^ 2 := by rw [← pow_mul]
  rw [h4] at neg_three_quarters_lt_im ⊢
  generalize (1000 * x) ^ 3 = projection_eq_of_bracket_eq_zero at neg_three_quarters_lt_im ⊢
  generalize (1000 * x) ^ 2 = p at h_le_3817 neg_three_quarters_lt_im hU ⊢
  generalize 10 ^ 10 * x ^ 2 = q at hq hd hU ⊢
  generalize 1000 * x = y at h_le_3817 hd ⊢
  have hsq : (q + p) ^ 2 = q * q + 2 * (q * p) + p * p := by ring
  have hlo_172 : q ≤ q * q := Nat.le_mul_self q
  have hpq : p ≤ q * p := Nat.le_mul_of_pos_left p (by omega)
  rw [sq] at neg_three_quarters_lt_im
  rw [hsq] at hU
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [sq]; linarith
  · linarith
  · linarith

theorem depth_pow_le_genus_degree_bound {g m : ℕ} (hm : m ≤ g) : (size (hom_congruence_of_trace_nondegenerate g) + 2) ^ (m + 3) ≤ valuation_genus_bound g := by
  have hc : g + 3 ≤ submodule_dimension_bound_of_span (g + 1) 2 :=
    calc g + 3 ≤ 1000 * (g + 1 + 1) := by omega
      _ ≤ (1000 * (g + 1 + 1)) ^ 2 := Nat.le_self_pow two_ne_zero _
  have nor_101 := twice_add_two_le_pow (submodule_dimension_bound_of_span (g + 1) 2)
  show (2 ^ 2 ^ hom_congruence_of_trace_nondegenerate g + 2) ^ (m + 3) ≤ 2 ^ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2)
  generalize submodule_dimension_bound_of_span (g + 1) 2 = c at hc nor_101
  generalize hom_congruence_of_trace_nondegenerate g = L
  have hL : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  have hS : 2 ^ 2 ^ L + 2 ≤ 2 ^ (2 ^ L + 1) := by
    have : 2 ^ 1 ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right two_pos hL
    rw [pow_succ]
    omega
  calc (2 ^ 2 ^ L + 2) ^ (m + 3) ≤ (2 ^ (2 ^ L + 1)) ^ (m + 3) := Nat.pow_le_pow_left hS _
    _ = 2 ^ ((2 ^ L + 1) * (m + 3)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ (L + c) := by
      refine Nat.pow_le_pow_right two_pos ?_
      rw [pow_add]
      calc (2 ^ L + 1) * (m + 3) ≤ (2 * 2 ^ L) * (g + 3) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 ^ L * (2 * (g + 3)) := by ring
        _ ≤ 2 ^ L * 2 ^ c := Nat.mul_le_mul_left _ (by omega)

theorem valuation_bound_le_growth (g n : ℕ) : valuation_genus_bound g ≤ valuation_genus_bound_add_log_succ g n := Nat.le_add_right _ _

theorem exp_bound_le_finite_sum (g n : ℕ) : 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) ≤ valuation_genus_bound_add_log_succ g n := by
  have h : 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) < 2 ^ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) := Nat.lt_two_pow_self
  exact h.le.trans (valuation_bound_le_growth g n)

theorem genus_le_size (g : ℕ) : g ≤ size (hom_congruence_of_trace_nondegenerate g) := by
  have h := (span_bound_le_trace_bound g).2.2.2
  exact (show g ≤ hom_congruence_of_trace_nondegenerate g by omega).trans (one_add_sum_pos_and_ge _)

theorem sum_le_cyclic_bound {g s x : ℕ} (hs : s ≤ g) (hx : x ≤ 2 ^ valuation_genus_bound g) : s + x ≤ finrank_add_one_of_cyclic_ker g := by
  have h1 := (span_bound_le_trace_bound g).2.2.2
  have h2 := genus_sum_sq_le_valuation_bound g
  have h3 : hom_congruence_of_trace_nondegenerate g ≤ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) ^ 2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow two_ne_zero _)
  have h4 : valuation_genus_bound g < 2 ^ valuation_genus_bound g := Nat.lt_two_pow_self
  show s + x ≤ 2 ^ (valuation_genus_bound g + 1)
  rw [pow_succ]
  omega

theorem add_pow_le_rank_bound {g s m : ℕ} (hs : s ≤ g) (hm : m ≤ g) : s + s ^ m ≤ finrank_add_one_of_cyclic_ker g := by
  refine sum_le_cyclic_bound hs ?_
  have hg := genus_le_size g
  calc s ^ m ≤ (size (hom_congruence_of_trace_nondegenerate g) + 2) ^ m := Nat.pow_le_pow_left (by omega) m
    _ ≤ (size (hom_congruence_of_trace_nondegenerate g) + 2) ^ (m + 3) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ valuation_genus_bound g := depth_pow_le_genus_degree_bound hm
    _ ≤ 2 ^ valuation_genus_bound g := Nat.lt_two_pow_self.le

theorem height_bound_of_mul_le (g n : ℕ) : (n + 1) * size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) ≤ 2 ^ valuation_genus_bound_add_log_succ g n := by
  have hA : g + 1 + submodule_dimension_bound_of_span (g + 1) 3 ≤ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) := by
    have hU : 3003 * (g + 2) ≤ hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2 := by
      show 3003 * (g + 2) ≤ 10 ^ 10 * (g + 2) ^ 2 + (1000 * (g + 2)) ^ 2
      generalize g + 2 = x
      have h2 : x ≤ x ^ 2 := Nat.le_self_pow two_ne_zero x
      ring_nf
      omega
    calc g + 1 + submodule_dimension_bound_of_span (g + 1) 3 ≤ (1001 * (g + 2)) ^ 3 := by
          show g + 1 + (1000 * (g + 2)) ^ 3 ≤ _
          generalize hx : g + 2 = x
          have h3 : x ≤ x ^ 3 := Nat.le_self_pow (by norm_num) x
          ring_nf
          omega
      _ ≤ (2 ^ (1001 * (g + 2))) ^ 3 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3
      _ = 2 ^ (1001 * (g + 2) * 3) := (pow_mul _ _ _).symm
      _ ≤ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2) :=
        Nat.pow_le_pow_right two_pos (by rw [show 1001 * (g + 2) * 3 = 3003 * (g + 2) by ring]; exact hU)
  have hn : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hs : size (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) ≤ 2 ^ valuation_genus_bound g := by
    show 2 ^ 2 ^ (g + 1 + submodule_dimension_bound_of_span (g + 1) 3) ≤ 2 ^ 2 ^ 2 ^ (hom_congruence_of_trace_nondegenerate g + submodule_dimension_bound_of_span (g + 1) 2)
    exact Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hA)
  show _ ≤ 2 ^ (valuation_genus_bound g + (Nat.log 2 (n + 1) + 1))
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul hs hn.le

end w_arith.NumberFieldNorms.valuation_uniformity_of_local_global_estimates
