module
public import P.RationalAdjointSpan_M30052

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
namespace PolynomialGluing
open MetricCone Had_100 weighted_atlas_transform int_102.Sub Fin_101
variable {K : Type} [Field K] {M : Fin_101.{0} K}

theorem sum_partial_sums_eq_weighted_sum_1 (a : ℕ → ℝ) (q : ℕ) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), a j = ∑ j ∈ Finset.range q, (q - j : ℝ) * a j := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : ∀ j : ℕ, (((q + 1 : ℕ) : ℝ) - j) * a j = (q - j) * a j + a j := fun j => by push_cast; ring
    simp_rw [Finset.sum_range_succ (fun d => ∑ j ∈ Finset.range (d + 1), a j), ih, e, Finset.sum_add_distrib,
      Finset.sum_range_succ (fun j => ((q : ℝ) - j) * a j), sub_self, zero_mul, add_zero]

theorem sum_range_cast_eq_choose_two (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top_of_le_neg_radius {x : M.F} {R : ℕ} (h : is_bounded_integral_filtration x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_le_iff.1 (h.2.1 ▸ x.anti ha)

theorem sum_steps_eq_dot_product {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) :
    ∑ j ∈ Finset.range (2 * c), (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) = exists_separating_dot_product x c := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← h.projection_coloring_eq]
  delta exists_separating_dot_product; push_cast; ring

theorem step_sum_eq_dot_product {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) = sum_prod_dot_product x c := by
  have h2 := h.norm_sq_eq_step_sum
  have h4 : ∑ i ∈ Finset.range (2 * c), (2 * (c - i : ℝ) - 1) * eta_100 (x.step (c - i)) =
      (2 * c - 1) * ∑ i ∈ Finset.range (2 * c), eta_100 (x.step (c - i)) -
        2 * ∑ i ∈ Finset.range (2 * c), (i : ℝ) * eta_100 (x.step (c - i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h2
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_range_cast_eq_choose_two]
  delta sum_prod_dot_product; push_cast at *
  linear_combination (-1 / 2 : ℝ) * h2 + ((2 * c - 1) / 2 : ℝ) * h.projection_coloring_eq

theorem frame_bound_of_auxiliary_bounds {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) =
      q * exists_separating_dot_product x c - sum_prod_dot_product x c := by
  have hz : ∀ j ∈ Finset.Ico (2 * c) q, ((q : ℝ) - j) * (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) = 0 := by
    intro j hj
    have : (2 * c : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.1 hj).1
    rw [step_eq_top_of_le_neg_radius h (by linarith)]
    simp only [Fin_101.paired_integrals_eq_diagonal, sub_self, mul_zero]
  rw [sum_partial_sums_eq_weighted_sum_1, ← Finset.sum_range_add_sum_Ico _ hq, Finset.sum_eq_zero hz, add_zero]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_steps_eq_dot_product h, step_sum_eq_dot_product h]

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
