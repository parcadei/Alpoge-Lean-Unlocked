module
public import P.LogNormCondition_M55717

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.finite_feature_condition

namespace ultrametric_log_bound

theorem bound_of_disjoint_prime_supports {W : Type} [Fintype W] (wt h μ ν r : W → ℝ) (n η : ℝ) (hwt : ∀ w, 0 ≤ wt w)
    (hle : ∀ w, h w ≤ n * μ w + η * n * ν w + r w) :
    ∑ w, wt w * h w ≤
      n * ∑ w, wt w * μ w + η * n * ∑ w, wt w * ν w + ∑ w, wt w * r w := by
  calc ∑ w, wt w * h w ≤ ∑ w, wt w * (n * μ w + η * n * ν w + r w) :=
        Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hle w) (hwt w)
    _ = ∑ w, (n * (wt w * μ w) + η * n * (wt w * ν w) + wt w * r w) :=
        Finset.sum_congr rfl fun w _ => by ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

end ultrametric_log_bound

theorem ultrametric_log_bound_holds : ultrametric_log_bound := by
  intro W _ wt h μ ν r n η hn hwt hh hle
  have key := ultrametric_log_bound.bound_of_disjoint_prime_supports wt h μ ν r n η hwt hle
  rw [hh] at key
  have height_ratio_le : -(η * ∑ w, wt w * ν w) - (∑ w, wt w * r w) / n =
      (-(η * n * ∑ w, wt w * ν w) - ∑ w, wt w * r w) / n := by
    field_simp
  rw [height_ratio_le, div_le_iff₀ hn]
  linarith

end w_arith.tower_pairing_criterion.finite_feature_condition
