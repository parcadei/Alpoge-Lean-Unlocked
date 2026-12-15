module

public import P.BoundedScaledSequence_M08261
public import P.ProjMem_M64211
import P.ProductGeodesicApply_M96839

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    [∀ i, Had_100 (X i)] (o : ∀ i, X i) (s : I → ℝ) : Had_100 (pointed_metric_ultralimit 𝒰 X o s) :=
  ExtendedNonnegativeBounds.pointed_ultralimit_hadamard
namespace pointed_metric_ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)]
  [∀ i, MetricSpace (Y i)] {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem exists_hom_of_period_map (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : pointed_metric_ultralimit 𝒰 X o s → pointed_metric_ultralimit 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : BoundedScaledSequence 𝒰 X o s) (y : BoundedScaledSequence 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hf' : ∀ᶠ i in (𝒰 : Filter I), ∀ a b,
      |s i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b) :=
    Eventually.of_forall fun i a b => by
      calc |s i| * dist (f i a) (f i b) ≤ |s i| * (K * dist a b) :=
            mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)
        _ = K * (|s i| * dist a b) := by ring
  obtain ⟨F, hF, -, uniform_intermediate_valuation_condition_1⟩ := ExtendedNonnegativeBounds.exists_pointed_ultralimit_map f K hf' ho
  exact ⟨F, hF, fun x y hxy => uniform_intermediate_valuation_condition_1 x y (Eventually.of_forall hxy)⟩
theorem geodesic_mk_eq [∀ i, Had_100 (X i)] (x y z : BoundedScaledSequence 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = Had_100.exists_iterate_stable_prime_subset (x.val i) (y.val i) t) :
    Had_100.exists_iterate_stable_prime_subset (mk x) (mk y) t = mk z :=
  (ExtendedNonnegativeBounds.eq_interpolation_of_dist_sq ht fun p => ExtendedNonnegativeBounds.ultralimit_dist_sq_convex x y z ht h p).symm
theorem mk_surjective_1 : Function.Surjective (mk : BoundedScaledSequence 𝒰 X o s → pointed_metric_ultralimit 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendsto_dist_lift (x y : BoundedScaledSequence 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) :=
  ExtendedNonnegativeBounds.tendsto_dist_lift x y
theorem scheme_with_ideal_mk_congr {x y : BoundedScaledSequence 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) :=
  ExtendedNonnegativeBounds.scheme_with_ideal_mk_congr
theorem ideal_sheaf_data_congr {x y : BoundedScaledSequence 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) :
    mk x = mk y :=
  ExtendedNonnegativeBounds.ideal_sheaf_data_congr h
theorem exists_pointed_ultralimit_map {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : pointed_metric_ultralimit 𝒰 X o s → pointed_metric_ultralimit 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : BoundedScaledSequence 𝒰 X o s, ∃ y : BoundedScaledSequence 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : BoundedScaledSequence 𝒰 X o s) (y : BoundedScaledSequence 𝒰 Y o' s'),
        (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) → F (mk x) = mk y :=
  ExtendedNonnegativeBounds.exists_pointed_ultralimit_map f K hf ho
theorem product_geodesic_apply [∀ i, Had_100 (X i)] (x y : BoundedScaledSequence 𝒰 X o s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : BoundedScaledSequence 𝒰 X o s, ∀ i, z.val i = Had_100.exists_iterate_stable_prime_subset (x.val i) (y.val i) t :=
  ExtendedNonnegativeBounds.product_geodesic_apply x y ht
end pointed_metric_ultralimit

end Ari_102
