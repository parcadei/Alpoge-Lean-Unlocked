module

public import P.ProjMem_M89110
import P.PiLpDistSqEqSum_M44549

@[expose] public section

open Filter Topology
open scoped BigOperators
noncomputable section
namespace Ari_102.Had_100.FiniteApproximation
variable {X : Type*} [MetricSpace X] [Had_100 X]

section h_arg_8147
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1

theorem barycenter_variance_le (z : X) : dist z (weighted_barycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2 ≤
    ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  (barycenter_variance_inequality s w x).choose_spec h0 h1 z

theorem weighted_barycenter_minimizes_energy (z : X) :
    ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 := by
  linarith [barycenter_variance_le s w x h0 h1 z, sq_nonneg (dist z (weighted_barycenter s w x))]

theorem eq_barycenter_of_energy_le {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2) :
    b = weighted_barycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [barycenter_variance_le s w x h0 h1 b])

theorem weighted_barycenter_mem {K : Set X} (hK : NonemptyClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weighted_barycenter s w x ∈ K := by
  have hp := proj_mem_and_sub_mem hK (weighted_barycenter s w x)
  have h : proj K (weighted_barycenter s w x) = weighted_barycenter s w x := by
    refine eq_barycenter_of_energy_le s w x h0 h1 (Finset.sum_le_sum fun i hi => ?_)
    refine mul_le_mul_of_nonneg_left ?_ (h0 i hi)
    linarith [hp.2 (x i) (hx i hi), sq_nonneg (dist (weighted_barycenter s w x) (proj K (weighted_barycenter s w x)))]
  rw [← h]
  exact hp.1

theorem map_weighted_barycenter {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) :
    f (weighted_barycenter s w x) = weighted_barycenter s w fun i => f (x i) := by
  obtain ⟨c, hc⟩ := weighted_barycenter_mem s w (fun i => f (x i)) h0 h1 (closed_convex_range_of_isometry hf) fun i _ => ⟨x i, rfl⟩
  refine eq_barycenter_of_energy_le s w _ h0 h1 ?_
  rw [← hc]
  simp only [hf.dist_eq]
  exact weighted_barycenter_minimizes_energy s w x h0 h1 c

theorem dist_weighted_barycenter_le (y : ι → X) :
    dist (weighted_barycenter s w x) (weighted_barycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  have hx := barycenter_variance_le s w x h0 h1 (weighted_barycenter s w y)
  have hy := barycenter_variance_le s w y h0 h1 (weighted_barycenter s w x)
  have key : ∑ i ∈ s, w i * (dist (weighted_barycenter s w y) (x i) ^ 2 + dist (weighted_barycenter s w x) (y i) ^ 2 -
      dist (weighted_barycenter s w x) (x i) ^ 2 - dist (weighted_barycenter s w y) (y i) ^ 2) ≤
      ∑ i ∈ s, w i * (2 * dist (weighted_barycenter s w x) (weighted_barycenter s w y) * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (by linarith [exists_hermitian_quadratic_potential (weighted_barycenter s w x) (weighted_barycenter s w y) (x i) (y i)]) (h0 i hi)
  have hr : ∑ i ∈ s, w i * (2 * dist (weighted_barycenter s w x) (weighted_barycenter s w y) * dist (x i) (y i)) =
      2 * dist (weighted_barycenter s w x) (weighted_barycenter s w y) * ∑ i ∈ s, w i * dist (x i) (y i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib] at key
  rw [dist_comm (weighted_barycenter s w y)] at hx
  refine le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  linarith

theorem weighted_barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weighted_barycenter t (fun k => w (e k)) (fun k => x (e k)) = weighted_barycenter s w x := by
  have h_loc_23187 : ∀ k ∈ t, 0 ≤ w (e k) := fun k hk => h0 _ ((he k).1 hk)
  have h_loc_21736 : ∑ k ∈ t, w (e k) = 1 := by
    rw [← h1]
    exact Finset.sum_equiv e he fun _ _ => rfl
  have hs : ∀ z : X, ∑ k ∈ t, w (e k) * dist z (x (e k)) ^ 2 = ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
    fun z => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_barycenter_of_energy_le s w x h0 h1 ?_
  rw [← hs, ← hs]
  exact weighted_barycenter_minimizes_energy t (fun k => w (e k)) (fun k => x (e k)) h_loc_23187 h_loc_21736 (weighted_barycenter s w x)

end h_arg_8147

end Ari_102.Had_100.FiniteApproximation
