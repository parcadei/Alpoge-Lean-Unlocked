import Mathlib

open Polynomial Finset

namespace w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.ComplexRootSets

def polynomial_expansion_term (p : Polynomial ℂ) (d j : ℕ) (r : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (d + 1), if j < k then p.coeff k * r ^ (k - 1 - j) else 0

private theorem eval_divided_difference (p : Polynomial ℂ) (d : ℕ) (r s : ℂ) :
    ∑ j ∈ Finset.range d, polynomial_expansion_term p d j r * s ^ j =
      ∑ k ∈ Finset.range (d + 1), p.coeff k * ∑ j ∈ Finset.range k, s ^ j * r ^ (k - 1 - j) := by
  simp only [polynomial_expansion_term, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have entry_bound_and_exists_pullback : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h_loc_19742 : (Finset.range d).filter (fun j => j < k) = Finset.range k := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [ite_mul, zero_mul]
  rw [← Finset.sum_filter, h_loc_19742]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem sub_mul_divided_difference_eq_eval_sub {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r s : ℂ) :
    (s - r) * ∑ j ∈ Finset.range d, polynomial_expansion_term p d j r * s ^ j = p.eval s - p.eval r := by
  rw [eval_divided_difference, Finset.mul_sum, eval_eq_sum_range' (Nat.lt_succ_of_le hp) s,
    eval_eq_sum_range' (Nat.lt_succ_of_le hp) r, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← mul_sub, ← geom_sum₂_mul]
  ring

theorem divided_difference_self_eq_derivative {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (r : ℂ) :
    ∑ j ∈ Finset.range d, polynomial_expansion_term p d j r * r ^ j = p.derivative.eval r := by
  rw [eval_divided_difference, derivative_eval,
    sum_over_range' p (fun n => by simp) (d + 1) (Nat.lt_succ_of_le hp)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h_loc_5629 : ∀ j ∈ Finset.range k, r ^ j * r ^ (k - 1 - j) = r ^ (k - 1) := by
    intro j hj
    rw [← pow_add]
    congr 1
    have := Finset.mem_range.mp hj
    omega
  rw [Finset.sum_congr rfl h_loc_5629, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem eval_root_interpolation {p : Polynomial ℂ} {d : ℕ} (hp : p.natDegree ≤ d) (eva_108 : p ≠ 0) (v : ℂ → ℂ)
    {s : ℂ} (hs : p.IsRoot s) :
    ∑ j ∈ Finset.range d, (∑ r ∈ p.roots.toFinset, v r * polynomial_expansion_term p d j r) * s ^ j =
      v s * p.derivative.eval s := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have h_mem_2222 : s ∈ p.roots.toFinset := Multiset.mem_toFinset.mpr ((mem_roots eva_108).mpr hs)
  rw [Finset.sum_eq_single_of_mem s h_mem_2222, divided_difference_self_eq_derivative hp]
  intro r hr hrs
  have scaled_root_bound : p.IsRoot r := (mem_roots eva_108).mp (Multiset.mem_toFinset.mp hr)
  have house_zero_2 := sub_mul_divided_difference_eq_eval_sub hp r s
  rw [hs.eq_zero, scaled_root_bound.eq_zero, sub_zero] at house_zero_2
  rw [(mul_eq_zero.mp house_zero_2).resolve_left (sub_ne_zero.mpr (Ne.symm hrs)), mul_zero]

end w_arith.Hyperbolic_1.DifferentialIntegration.polynomial_bound_of_box_measure.ComplexRootSets
