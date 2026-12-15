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
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc,
      ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem sum_range_cast_eq_choose_two (s : ℕ) : ∑ j ∈ Finset.range s, (j : ℝ) = s * (s - 1) / 2 := by
  induction s with
  | zero => simp
  | succ s ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem step_eq_top_of_le_neg_radius {x : M.F} {R : ℕ} (h : is_bounded_integral_filtration x R) {a : ℝ} (ha : a ≤ -R) : x.step a = ⊤ :=
  top_unique (h.2.1 ▸ x.anti ha)

theorem sum_steps_eq_dot_product {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) :
    ∑ j ∈ Finset.range (2 * c), (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) = exists_separating_dot_product x c := by
  rw [Finset.sum_sub_distrib, ← h.projection_coloring_eq, exists_separating_dot_product]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast
  ring

theorem step_sum_eq_dot_product {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) :
    ∑ j ∈ Finset.range (2 * c), (j : ℝ) * (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) = sum_prod_dot_product x c := by
  have e : ∑ j ∈ Finset.range (2 * c), (2 * (c - j : ℝ) - 1) * eta_100 (x.step (c - j)) =
      (2 * c - 1) * (x.mul_volume_ball_le_lintegral_of_circle_average + c * M.paired_integrals_eq_diagonal) - 2 * ∑ j ∈ Finset.range (2 * c), (j : ℝ) * eta_100 (x.step (c - j)) := by
    rw [h.projection_coloring_eq, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [sum_prod_dot_product, h.norm_sq_eq_step_sum, e, sum_range_cast_eq_choose_two]
  push_cast
  ring

theorem frame_bound_of_auxiliary_bounds {x : M.F} {c : ℕ} (h : is_bounded_integral_filtration x c) {q : ℕ} (hq : 2 * c ≤ q) :
    ∑ d ∈ Finset.range q, ∑ j ∈ Finset.range (d + 1), (M.paired_integrals_eq_diagonal - eta_100 (x.step (c - j))) =
      q * exists_separating_dot_product x c - sum_prod_dot_product x c := by
  rw [sum_partial_sums_eq_weighted_sum_1, ← sum_steps_eq_dot_product h, ← step_sum_eq_dot_product h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  symm
  refine (Finset.sum_congr rfl fun j _ => (sub_mul _ _ _).symm).trans
    (Finset.sum_subset (Finset.range_mono hq) fun j _ hj => ?_)
  have : (2 * c : ℝ) ≤ j := by exact_mod_cast not_lt.1 (mt Finset.mem_range.2 hj)
  rw [step_eq_top_of_le_neg_radius h (by linarith), Fin_101.paired_integrals_eq_diagonal, sub_self, mul_zero]

end PolynomialGluing
end Ari_102.PrimeLocalAnalysis
