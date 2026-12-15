module

public import P.ExistsSeqLiftWithAlgebraicExtension_M03765
import P.DistLeOfApproxMinimizers_M17783

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace Had_100
variable {X : Type*} [MetricSpace X] [Had_100 X]

theorem bounded_lie_equations (K : Set X) (x : X) : ∃ p : X, NonemptyClosedConvexSet K →
    p ∈ K ∧ ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  FiniteApproximation.bounded_lie_equations K x
def proj (K : Set X) (x : X) : X := (bounded_lie_equations K x).choose
theorem barycenter_variance_inequality {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : ∃ b : X,
    (∀ i ∈ s, 0 ≤ w i) → ∑ i ∈ s, w i = 1 → ∀ z,
      dist z b ^ 2 + ∑ i ∈ s, w i * dist b (x i) ^ 2 ≤ ∑ i ∈ s, w i * dist z (x i) ^ 2 :=
  FiniteApproximation.barycenter_variance_inequality s w x
def weighted_barycenter {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) [Nonempty X] : X :=
  (barycenter_variance_inequality s w x).choose
structure ConvexProjectionFamily {r : Type} [DecidableEq r] (K : Finset r → Set X) : Prop where
  cc : ∀ S, NonemptyClosedConvexSet (K S)
  inter : ∀ S T, K S ∩ K T = K (S ∩ T)
  proj_mem : ∀ S T, ∀ y ∈ K T, proj (K S) y ∈ K (S ∩ T)
end Had_100

end Ari_102
