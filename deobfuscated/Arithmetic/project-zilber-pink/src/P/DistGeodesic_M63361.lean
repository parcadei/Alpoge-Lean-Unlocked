module

public import P.BaseEstimateOfNormTransform_M51174
import P.ExistsBranchedFibersAndPullback_M18208

@[expose] public section

open Finset Filter Topology

namespace Ari_102

namespace GeodesicTensorFunctional
variable {P : Type} (G : GeodesicTensorFunctional P)

theorem dist_geodesic (p q : P) {r s : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p q s) = |r - s| * G.d p q :=
  FiniteAverage.dist_geodesic G p q hr hs
theorem interpolation_distance_convex (p q p' q' : P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    G.d (G.exists_iterate_stable_prime_subset p q r) (G.exists_iterate_stable_prime_subset p' q' r) ≤ (1 - r) * G.d p p' + r * G.d q q' :=
  FiniteAverage.interpolation_distance_convex G p q p' q' hr
theorem convex_distance_along_segment (a b q : P) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) fun s => G.d q (G.exists_iterate_stable_prime_subset a b s) :=
  FiniteAverage.convex_distance_along_segment G a b q
theorem differentiable_distance_along_path (a b q : P) {r₀ r₁ : ℝ} (h0 : 0 ≤ r₀) (h : r₀ < r₁)
    (h1 : r₁ ≤ 1) :
    ∃ r ∈ Set.Ioo r₀ r₁, DifferentiableAt ℝ (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) r :=
  FiniteAverage.differentiable_distance_along_path G a b q h0 h h1

theorem first_variation_of_distance (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.exists_iterate_stable_prime_subset a b r))
    (hd : HasDerivAt (fun s => G.d q (G.exists_iterate_stable_prime_subset a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : double_block_equiv) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.exists_iterate_stable_prime_subset a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.finsupp_integer_weight_compatibility ∧ (∀ O, G.dist_le_of_observable_family_close O → F'.dist_le_of_observable_family_close O) ∧
      ∀ (x : IsCompatibleSplitIndex P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.has_real_bound N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N :=
  FiniteAverage.first_variation_of_distance G a b q r θ hr hθ hab hq hd A B Q c hA hB hQ hc

end GeodesicTensorFunctional

end Ari_102
