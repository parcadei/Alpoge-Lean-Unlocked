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
    ∑ i ∈ s, w i * dist z (x i) ^ 2 := (barycenter_variance_inequality s w x).choose_spec h0 h1 z

theorem weighted_barycenter_minimizes_energy (z : X) : ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (barycenter_variance_le s w x h0 h1 z)

theorem eq_barycenter_of_energy_le {b : X}
    (h : ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2) : b = weighted_barycenter s w x :=
  eq_of_dist_sq_nonpos (by linarith [barycenter_variance_le s w x h0 h1 b])

theorem weighted_barycenter_mem {K : Set X} (hK : NonemptyClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weighted_barycenter s w x ∈ K := by
  have h : proj K (weighted_barycenter s w x) = weighted_barycenter s w x := by
    refine eq_barycenter_of_energy_le s w x h0 h1 (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (h0 i hi))
    exact le_trans (le_add_of_nonneg_left (sq_nonneg _)) ((proj_mem_and_sub_mem hK (weighted_barycenter s w x)).2 _ (hx i hi))
  rw [← h]
  exact proj_mem hK _

theorem map_weighted_barycenter {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty Y] {f : X → Y} (hf : Isometry f) :
    f (weighted_barycenter s w x) = weighted_barycenter s w fun i => f (x i) := by
  obtain ⟨b, hb⟩ := weighted_barycenter_mem s w (fun i => f (x i)) h0 h1 (closed_convex_range_of_isometry hf) fun i _ => ⟨x i, rfl⟩
  refine eq_barycenter_of_energy_le s w (fun i => f (x i)) h0 h1 ?_
  rw [← hb]
  simp only [hf.dist_eq]
  exact weighted_barycenter_minimizes_energy s w x h0 h1 b

theorem dist_weighted_barycenter_le (y : ι → X) : dist (weighted_barycenter s w x) (weighted_barycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) := by
  set b := weighted_barycenter s w x with hb
  set c := weighted_barycenter s w y with hc
  refine le_of_two_mul_sq_le (Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) dist_nonneg) ?_
  have h₁ := barycenter_variance_le s w x h0 h1 c
  have h₂ := barycenter_variance_le s w y h0 h1 b
  rw [← hb, dist_comm c b] at h₁
  rw [← hc] at h₂
  have h₃ : ∑ i ∈ s, (w i * dist b (y i) ^ 2 + w i * dist c (x i) ^ 2 - w i * dist b (x i) ^ 2 -
      w i * dist c (y i) ^ 2) ≤ ∑ i ∈ s, 2 * dist b c * (w i * dist (x i) (y i)) :=
    Finset.sum_le_sum fun i hi => by linarith [mul_le_mul_of_nonneg_left (exists_hermitian_quadratic_potential b c (x i) (y i)) (h0 i hi)]
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at h₃
  linarith

theorem weighted_barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weighted_barycenter t (fun k => w (e k)) (fun k => x (e k)) = weighted_barycenter s w x := by
  have hsum : ∀ F : ι → ℝ, ∑ k ∈ t, F (e k) = ∑ i ∈ s, F i := fun F => Finset.sum_equiv e he fun _ _ => rfl
  refine eq_barycenter_of_energy_le s w x h0 h1 ?_
  have h := weighted_barycenter_minimizes_energy t (fun k => w (e k)) (fun k => x (e k)) (fun k hk => h0 _ ((he k).1 hk))
    ((hsum w).trans h1) (weighted_barycenter s w x)
  rwa [hsum fun i => w i * dist (weighted_barycenter s w x) (x i) ^ 2,
    hsum fun i => w i * dist (weighted_barycenter t (fun k => w (e k)) fun k => x (e k)) (x i) ^ 2] at h

end h_arg_8147

end Ari_102.Had_100.FiniteApproximation
