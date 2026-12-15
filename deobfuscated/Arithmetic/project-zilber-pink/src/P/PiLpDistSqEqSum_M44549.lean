module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.EqInterpolationOfDistSq_M08834

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

private theorem pi_lp_dist_sq_eq_sum {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    (p q : PiLp 2 X) : dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, Had_100 (X i)] :
    Had_100 (PiLp 2 X) where
  exists_midpoint x y := ⟨WithLp.toLp 2 fun i => Had_100.mid (x.ofLp i) (y.ofLp i), fun z => by
    simp only [pi_lp_dist_sq_eq_sum, ← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => Had_100.dist_midpoint_sq_le _ _ _⟩

def scaled_space (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (scaled_space c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := mul_eq_zero_of_right _ (dist_self (α := X) x)
  dist_comm x y := congrArg (c.1 * ·) (dist_comm (α := X) x y)
  dist_triangle x y z := (mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le).trans_eq
    (mul_add _ _ _)
  eq_of_dist_eq_zero h := (dist_eq_zero (γ := X)).1 ((mul_eq_zero.1 h).resolve_left c.2.ne')

instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [Had_100 X] :
    Had_100 (scaled_space c X) where
  toCompleteSpace := (completeSpace_congr (α := X) (β := scaled_space c X) (e := Equiv.refl X)
    (AntilipschitzWith.isUniformEmbedding (K := ⟨c.1⁻¹, (inv_pos.2 c.2).le⟩)
      (.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge)
      (LipschitzWith.of_dist_le_mul (K := ⟨c.1, c.2.le⟩) fun _ _ => le_rfl).uniformContinuous)).1
    inferInstance
  exists_midpoint x y := ⟨Had_100.mid (X := X) x y, fun z => by
    change (c.1 * _) ^ 2 ≤ ((c.1 * _) ^ 2 + (c.1 * _) ^ 2) / 2 - (c.1 * _) ^ 2 / 4
    nlinarith [mul_le_mul_of_nonneg_left (Had_100.dist_midpoint_sq_le (X := X) x y z) (sq_nonneg c.1)]⟩

namespace Had_100

theorem segment_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    [∀ i, Had_100 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (exists_iterate_stable_prime_subset x y t).ofLp i = exists_iterate_stable_prime_subset (x.ofLp i) (y.ofLp i) t := by
  rw [← ExtendedNonnegativeBounds.eq_interpolation_of_dist_sq (p := WithLp.toLp 2 fun j => exists_iterate_stable_prime_subset (x.ofLp j) (y.ofLp j) t)
    ht fun z => by
      simp only [pi_lp_dist_sq_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => dist_sq_geodesic_le _ _ _ ht]

theorem segment_mem_of_unit_interval (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [Had_100 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : exists_iterate_stable_prime_subset (X := scaled_space c X) x y t = exists_iterate_stable_prime_subset (X := X) x y t :=
  (ExtendedNonnegativeBounds.eq_interpolation_of_dist_sq (X := scaled_space c X) ht fun z => by
    change (c.1 * _) ^ 2 ≤ (1 - t) * (c.1 * _) ^ 2 + t * (c.1 * _) ^ 2 - t * (1 - t) * (c.1 * _) ^ 2
    nlinarith [mul_le_mul_of_nonneg_left (dist_sq_geodesic_le (X := X) x y z ht) (sq_nonneg c.1)]).symm

end Had_100

end Ari_102
