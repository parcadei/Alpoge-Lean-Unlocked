module

public import P.ExistsIterateStablePrimeSubset_M08252
import P.HeightBoundOfDegreewiseEstimate_M16536
import P.ClosedConvexRangeOfIsometry_M08623

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem dist_geodesic_le (x y x' y' : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y t) (exists_iterate_stable_prime_subset x' y' t) ≤ (1 - t) * dist x x' + t * dist y y' :=
  NormLimits.dist_geodesic_le x y x' y' ht
theorem exists_hermitian_quadratic_potential (x x' y y' : X) :
    dist x y' ^ 2 + dist x' y ^ 2 - dist x y ^ 2 - dist x' y' ^ 2
    ≤ 2 * dist x x' * dist y y' :=
  NormLimits.exists_hermitian_quadratic_potential x x' y y'
theorem map_interpolation {Y : Type*} [MetricSpace Y] [Had_100 Y] {f : X → Y} (hf : LipschitzWith 1 f)
    {x y : X} (h : dist (f x) (f y) = dist x y) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    f (exists_iterate_stable_prime_subset x y t) = exists_iterate_stable_prime_subset (f x) (f y) t :=
  NormLimits.map_interpolation hf h ht
theorem dist_interpolate_1 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist x (exists_iterate_stable_prime_subset x y t) = t * dist x y :=
  NormLimits.dist_interpolate_1 x y ht
theorem dist_segment_right_1 (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (exists_iterate_stable_prime_subset x y t) y = (1 - t) * dist x y :=
  NormLimits.dist_segment_right_1 x y ht
theorem eq_segment_point_of_dist_le {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (h₁ : dist x p ≤ t * dist x y)
    (h₂ : dist p y ≤ (1 - t) * dist x y) : p = exists_iterate_stable_prime_subset x y t :=
  NormLimits.eq_segment_point_of_dist_le ht h₁ h₂
theorem mid_comm (x y : X) : mid x y = mid y x :=
  NormLimits.mid_comm x y
theorem dist_midpoint_sq_le (x y z : X) :
    dist z (mid x y) ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4 :=
  NormLimits.dist_midpoint_sq_le x y z
theorem tendsto_interval_family {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ))
    (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => exists_iterate_stable_prime_subset (x i) (y i) (t i)) l (𝓝 (exists_iterate_stable_prime_subset a b τ)) :=
  NormLimits.tendsto_interval_family hx hy ht h hτ
theorem four_point_inequality (a b c d : X) :
    dist a c ^ 2 + dist b d ^ 2 ≤ dist a b ^ 2 + dist b c ^ 2 + dist c d ^ 2 + dist d a ^ 2 :=
  NormLimits.four_point_inequality a b c d
theorem geodesic_distance_estimate {x y z : X} {τ : ℝ} (hτ : τ ∈ Set.Ioo (0:ℝ) 1) (h : dist z (exists_iterate_stable_prime_subset x y τ) ^ 2 =
    (1 - τ) * dist z x ^ 2 + τ * dist z y ^ 2 - τ * (1 - τ) * dist x y ^ 2) {s t : ℝ}
    (hs : s ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Set.Icc (0:ℝ) 1) : dist (exists_iterate_stable_prime_subset z x s) (exists_iterate_stable_prime_subset z y t) ^ 2 =
      s ^ 2 * dist z x ^ 2 + t ^ 2 * dist z y ^ 2
        - s * t * (dist z x ^ 2 + dist z y ^ 2 - dist x y ^ 2) :=
  NormLimits.geodesic_distance_estimate hτ h hs ht
theorem map_geodesic {Y : Type*} [MetricSpace Y] [Had_100 Y] {f : X → Y} (hf : Isometry f)
    (x y : X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : f (exists_iterate_stable_prime_subset x y t) = exists_iterate_stable_prime_subset (f x) (f y) t :=
  map_interpolation hf.lipschitzWith (hf.dist_eq x y) ht
theorem stable_subset_smul {G : Type*} [SMul G X] [IsIsometricSMul G X] (g : G) (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : g • exists_iterate_stable_prime_subset x y t = exists_iterate_stable_prime_subset (g • x) (g • y) t :=
  map_geodesic (isometry_smul X g) x y ht
theorem admissible_measure_set.exists_seq_lift_with_algebraic_extension {K : Set X} (h : admissible_measure_set K) : admissible_measure_set (closure K) :=
  NormLimits.admissible_closure h
theorem admissible_measure_set.nonempty_closed_convex_intersection {ι : Sort*} {K : ι → Set X} (h : ∀ i, admissible_measure_set (K i)) :
    admissible_measure_set (⋂ i, K i) := fun x hx y hy t ht =>
  Set.mem_iInter.2 fun i => h i x (Set.mem_iInter.1 hx i) y (Set.mem_iInter.1 hy i) t ht
theorem admissible_measure_set.intertwining_of_right_inverse {K K' : Set X} (h : admissible_measure_set K) (h' : admissible_measure_set K') : admissible_measure_set (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem NonemptyClosedConvexSet.exists_etale_algebra_of_polynomials [Nonempty X] : NonemptyClosedConvexSet (Set.univ : Set X) :=
  ⟨isClosed_univ, fun _ _ _ _ _ _ => trivial, Set.univ_nonempty⟩
theorem NonemptyClosedConvexSet.intertwining_of_right_inverse {K K' : Set X} (h : NonemptyClosedConvexSet K) (h' : NonemptyClosedConvexSet K') (ne : (K ∩ K').Nonempty) :
    NonemptyClosedConvexSet (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.intertwining_of_right_inverse h'.convex, ne⟩
theorem NonemptyClosedConvexSet.nonempty_closed_convex_intersection {ι : Sort*} {K : ι → Set X} (h : ∀ i, NonemptyClosedConvexSet (K i)) (ne : (⋂ i, K i).Nonempty) :
    NonemptyClosedConvexSet (⋂ i, K i) :=
  ⟨isClosed_iInter fun i => (h i).closed, admissible_measure_set.nonempty_closed_convex_intersection fun i => (h i).convex, ne⟩
theorem admissible_isometry_equalizer {Y : Type*} [MetricSpace Y] [Had_100 Y] {f g : X → Y} (hf : Isometry f)
    (hg : Isometry g) : admissible_measure_set {x | f x = g x} := fun x hx y hy t ht => by
  simp only [Set.mem_ofPred_eq, map_geodesic hf x y ht, map_geodesic hg x y ht, hx.out, hy.out]
theorem closed_convex_range_of_isometry {Y : Type*} [MetricSpace Y] [Had_100 Y] [Nonempty X] {f : X → Y}
    (hf : Isometry f) : NonemptyClosedConvexSet (Set.range f) :=
  NormLimits.closed_convex_range_of_isometry hf
theorem NonemptyClosedConvexSet.hadamard_space_projective_chain {K : Set X} (h : NonemptyClosedConvexSet K) : Had_100 K :=
  NormLimits.hadamard_of_closed_convex h
theorem NonemptyClosedConvexSet.convex_subtype_segment {K : Set X} (h : NonemptyClosedConvexSet K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.hadamard_space_projective_chain; exists_iterate_stable_prime_subset x y t : K) : X) = exists_iterate_stable_prime_subset (x : X) y t :=
  have := h.hadamard_space_projective_chain; map_geodesic isometry_subtype_coe x y ht
omit [Had_100 X] in
theorem hadamard_of_midpoint_inequality [CompleteSpace X] {D : Set X} (hD : Dense D) (h : ∀ x ∈ D, ∀ y ∈ D, ∃ m, ∀ z ∈ D,
    dist z m ^ 2 ≤ (dist z x ^ 2 + dist z y ^ 2) / 2 - dist x y ^ 2 / 4) : Had_100 X :=
  NormLimits.hadamard_of_midpoint_inequality hD h
instance (priority := 100) hadamard_of_complete_inner_product {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] : Had_100 E :=
  NormLimits.hadamard_of_complete_inner_product
end Had_100

end Ari_102
