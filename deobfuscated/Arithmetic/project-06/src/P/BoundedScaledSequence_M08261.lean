module

public import P.TendstoUltrafilterOfBounded_M95557
public import P.ExistsIterateStablePrimeSubset_M08252

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure BoundedScaledSequence {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace BoundedScaledSequence
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def scaled_sequence_distance (x y : BoundedScaledSequence 𝒰 X o s) : ℝ := exists_pointwise_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendsto_scaled_dist (x y : BoundedScaledSequence 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (scaled_sequence_distance x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendsto_ultrafilter_of_bounded_1 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem scaled_dist_self (x : BoundedScaledSequence 𝒰 X o s) : scaled_sequence_distance x x = 0 := by simp [scaled_sequence_distance]
theorem scaled_dist_comm (x y : BoundedScaledSequence 𝒰 X o s) : scaled_sequence_distance x y = scaled_sequence_distance y x := by simp only [scaled_sequence_distance, dist_comm]
theorem scaled_dist_triangle (x y z : BoundedScaledSequence 𝒰 X o s) : scaled_sequence_distance x z ≤ scaled_sequence_distance x y + scaled_sequence_distance y z := by
  refine le_of_tendsto_of_tendsto' (tendsto_scaled_dist x z) ((tendsto_scaled_dist x y).add (tendsto_scaled_dist y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end BoundedScaledSequence
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (BoundedScaledSequence 𝒰 X o s) where
  dist x y := exists_pointwise_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := BoundedScaledSequence.scaled_dist_self
  dist_comm := BoundedScaledSequence.scaled_dist_comm
  dist_triangle := BoundedScaledSequence.scaled_dist_triangle
abbrev pointed_metric_ultralimit {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (BoundedScaledSequence 𝒰 X o s)
namespace pointed_metric_ultralimit
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : BoundedScaledSequence 𝒰 X o s) : pointed_metric_ultralimit 𝒰 X o s := SeparationQuotient.mk x
theorem dist_mk_mk (x y : BoundedScaledSequence 𝒰 X o s) :
    dist (mk x) (mk y) = exists_pointwise_ultrafilter_limit 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end pointed_metric_ultralimit

end Ari_102
