module

public import P.ExistsTermRepresentative_M14327
public import P.EqInterpolationOfDistSq_M08834
public import P.ProjMem_M64211

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.ExtendedNonnegativeBounds
open pointed_metric_ultralimit Had_100
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i}
  {s : I → ℝ}
variable [∀ i, Had_100 (X i)]

omit [∀ i, Had_100 (X i)] in
theorem tendsto_scaled_dist_sq (x y : BoundedScaledSequence 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰
      (𝓝 (dist (mk x) (mk y) ^ 2)) :=
  ((tendsto_dist_lift x y).pow 2).congr fun i => by rw [mul_pow, sq_abs]

theorem product_geodesic_apply (x y : BoundedScaledSequence 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BoundedScaledSequence 𝒰 X o s, ∀ i, z.val i = exists_iterate_stable_prime_subset (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => exists_iterate_stable_prime_subset (x.val i) (y.val i) t,
    eventually_bounded_scaled_dist x (D := dist (mk x) (mk y) + 1) ((eventually_scaled_dist_le_dist_add_one x y).mono fun i hi => ?_)⟩,
    fun _ => rfl⟩
  rw [dist_comm, dist_interpolate_1 _ _ ht]
  calc |s i| * (t * dist (x.val i) (y.val i)) ≤ |s i| * dist (x.val i) (y.val i) := by
        gcongr; exact mul_le_of_le_one_left dist_nonneg ht.2
    _ ≤ _ := hi

theorem ultralimit_dist_sq_convex (x y z : BoundedScaledSequence 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = exists_iterate_stable_prime_subset (x.val i) (y.val i) t) (p : pointed_metric_ultralimit 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 -
        t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ : ∃ w : BoundedScaledSequence 𝒰 X o s, pointed_metric_ultralimit.mk w = p := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist_sq w z)
    ((((tendsto_scaled_dist_sq w x).const_mul (1 - t)).add ((tendsto_scaled_dist_sq w y).const_mul t)).sub
      ((tendsto_scaled_dist_sq x y).const_mul (t * (1 - t)))) fun i => ?_
  have uniform_point_valuation_bound := dist_sq_geodesic_le (x.val i) (y.val i) (w.val i) ht
  rw [← h i] at uniform_point_valuation_bound
  have := mul_le_mul_of_nonneg_left uniform_point_valuation_bound (sq_nonneg (s i))
  linarith

theorem pointed_ultralimit_hadamard : Had_100 (pointed_metric_ultralimit 𝒰 X o s) := by
  refine { toCompleteSpace := complete_pointed_metric_ultralimit, exists_midpoint := fun x y => ?_ }
  obtain ⟨x, rfl⟩ : ∃ x' : BoundedScaledSequence 𝒰 X o s, pointed_metric_ultralimit.mk x' = x := SeparationQuotient.surjective_mk x
  obtain ⟨y, rfl⟩ : ∃ y' : BoundedScaledSequence 𝒰 X o s, pointed_metric_ultralimit.mk y' = y := SeparationQuotient.surjective_mk y
  have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := by norm_num
  obtain ⟨z, hz⟩ := product_geodesic_apply x y ht
  refine ⟨mk z, fun p => ?_⟩
  have := ultralimit_dist_sq_convex x y z ht hz p
  linarith

end Ari_102.ExtendedNonnegativeBounds
