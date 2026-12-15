module

public import P.BoundedLieEquations_M53316
import P.FixedPointsClosedConvex_M96164

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem proj_mem_and_sub_mem {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) :
    proj K x ∈ K ∧ ∀ y ∈ K, dist x (proj K x) ^ 2 + dist (proj K x) y ^ 2 ≤ dist x y ^ 2 :=
  FiniteApproximation.proj_mem_and_sub_mem h x
theorem proj_mem {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) : proj K x ∈ K :=
  FiniteApproximation.proj_mem h x
theorem barycenter_variance_le [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i = 1) (z : X) :
    dist z (weighted_barycenter s w x) ^ 2 + ∑ i ∈ s, w i * dist (weighted_barycenter s w x) (x i) ^ 2 ≤
      ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  FiniteApproximation.barycenter_variance_le s w x h0 h1 z
theorem dist_proj_le {K : Set X} (h : NonemptyClosedConvexSet K) (x : X) {y : X} (hy : y ∈ K) :
    dist x (proj K x) ≤ dist x y :=
  FiniteApproximation.dist_proj_le h x hy
theorem eq_proj_of_dist_le {K : Set X} (h : NonemptyClosedConvexSet K) {x p : X} (hp : p ∈ K)
    (hd : dist x p ≤ dist x (proj K x)) : p = proj K x :=
  FiniteApproximation.eq_proj_of_dist_le h hp hd
theorem pro_108 {K : Set X} (h : NonemptyClosedConvexSet K) {x : X} (hx : x ∈ K) : proj K x = x :=
  FiniteApproximation.pro_108 h hx
theorem projection_eq_of_subset {K K' : Set X} (h : NonemptyClosedConvexSet K) (h' : NonemptyClosedConvexSet K') (hs : K ⊆ K') {x : X}
    (hx : proj K' x ∈ K) : proj K x = proj K' x :=
  FiniteApproximation.projection_eq_of_subset h h' hs hx
theorem isometry_proj {Y : Type*} [MetricSpace Y] [Had_100 Y] {f : X → Y} (hf : Isometry f) {K : Set X}
    (h : NonemptyClosedConvexSet K) (x : X) : f (proj K x) = proj (f '' K) (f x) :=
  FiniteApproximation.isometry_proj hf h x
theorem lipschitz_with_proj {K : Set X} (h : NonemptyClosedConvexSet K) : LipschitzWith 1 (proj K) :=
  FiniteApproximation.lipschitz_with_proj h
theorem exists_invariant_representative {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] (x : X) (r : ℝ)
    (h : ∀ g : G, dist (g • x) x ≤ r) : ∃ p, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  FiniteApproximation.exists_invariant_representative x r h
theorem fixed_points_closed_convex {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X]
    (h : (MulAction.fixedPoints G X).Nonempty) : NonemptyClosedConvexSet (MulAction.fixedPoints G X) :=
  FiniteApproximation.fixed_points_closed_convex h
theorem tendsto_proj_antitone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Antitone K) (ne : (⋂ n, K n).Nonempty) (x : X) :
    Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (⋂ n, K n) x)) :=
  FiniteApproximation.tendsto_proj_antitone h hK ne x
theorem tendsto_projection_of_monotone {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {K : ι → Set X}
    (h : ∀ n, NonemptyClosedConvexSet (K n)) (hK : Monotone K) (x : X) : NonemptyClosedConvexSet (closure (⋃ n, K n)) ∧
      Tendsto (fun n => proj (K n) x) atTop (𝓝 (proj (closure (⋃ n, K n)) x)) :=
  ⟨FiniteApproximation.closed_convex_closure_monotone_union h hK, FiniteApproximation.tendsto_projection_of_monotone h hK x⟩
theorem exists_nearby_fixed_point {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X}
    (hK : NonemptyClosedConvexSet K) (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  FiniteApproximation.exists_nearby_fixed_point hK x r hx h
section h_arg_8147
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
theorem weighted_barycenter_mem {K : Set X} (hK : NonemptyClosedConvexSet K) (hx : ∀ i ∈ s, x i ∈ K) : weighted_barycenter s w x ∈ K :=
  FiniteApproximation.weighted_barycenter_mem s w x h0 h1 hK hx
theorem map_weighted_barycenter {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty Y] {f : X → Y}
    (hf : Isometry f) : f (weighted_barycenter s w x) = weighted_barycenter s w fun i => f (x i) :=
  FiniteApproximation.map_weighted_barycenter s w x h0 h1 hf
theorem dist_weighted_barycenter_le (y : ι → X) :
    dist (weighted_barycenter s w x) (weighted_barycenter s w y) ≤ ∑ i ∈ s, w i * dist (x i) (y i) :=
  FiniteApproximation.dist_weighted_barycenter_le s w x h0 h1 y
theorem weighted_barycenter_reindex {κ : Type*} (t : Finset κ) (e : κ ≃ ι) (he : ∀ k, k ∈ t ↔ e k ∈ s) :
    weighted_barycenter t (fun k => w (e k)) (fun k => x (e k)) = weighted_barycenter s w x :=
  FiniteApproximation.weighted_barycenter_reindex s w x h0 h1 t e he
end h_arg_8147
theorem orbit_average_eq_projection [Nonempty X] {G : Type*} [Group G] [Fintype G] [MulAction G X]
    [IsIsometricSMul G X] (y : X) :
    weighted_barycenter Finset.univ (fun _ : G => (1 / Fintype.card G : ℝ)) (fun g => g • y) =
      proj (MulAction.fixedPoints G X) y :=
  FiniteApproximation.orbit_average_eq_projection y
end Had_100

end Ari_102
