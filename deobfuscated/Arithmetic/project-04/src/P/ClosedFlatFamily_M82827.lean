module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M64375

@[expose] public section

open Finset Filter Topology

namespace Ari_102

variable {V : Type} {X : V → Type}

abbrev double_block_equiv := EuclideanSpace ℝ (Fin 2)

structure Flat extends MonotoneTensorFunctional double_block_equiv where
  distance_eq_dist : ∀ p q, toMonotoneTensorFunctional.d p q = dist p q

namespace Flat
variable (F : Flat)

instance : TopologicalSpace Flat := TopologicalSpace.induced (fun F => F.val) inferInstance

def finsupp_integer_weight_compatibility : Prop := ∀ (x : IsCompatibleSplitIndex double_block_equiv) (t : ℝ), 0 ≤ t → F.val { x with y := fun v => t • x.y v } = t * F.val x

noncomputable def half_support_integral {V : Type} [Fintype V] (y : V → double_block_equiv) : ℝ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi, ⨆ v, (y v 0 * Real.cos θ + y v 1 * Real.sin θ)) / 2

end Flat

def exists_flat_with_analytic_matrix_bounds (O : GrowthScale) : Prop := ∃ F : Flat, F.dist_le_of_observable_family_close O

abbrev prime_integrality_condition_8 : Prop := exists_flat_with_analytic_matrix_bounds GrowthScale.finite_bound_of_height_and_encoding

def Flat.flat_support_bound (F : Flat) (x : IsCompatibleSplitIndex double_block_equiv) (S : Finset ℕ) (s H c : ℝ) : Prop :=
  ∃ᶠ m : ℕ in atTop, ∃ (b : ℕ → ℕ) (y : ℕ → (∀ v, Fin m → x.X v) → ℚ),
    (∀ p ∈ S, Integral (y p) ∧ (∀ z, |(y p z : ℝ)| ≤ Real.exp (H * m)) ∧
      (∀ z, ∃ n : ℤ, exists_uniform_valuation_bound_of_is_algebraic m x.T z - y p z = p ^ b p * n) ∧ (y p ≠ 0 → F.val (is_term_eval_section (y p) x.y) ≤ s * m)) ∧
    ∀ z, |(exists_uniform_valuation_bound_of_is_algebraic m x.T z : ℝ)| * Real.exp (c * m) ≤ ∏ p ∈ S, (p : ℝ) ^ b p

structure ClosedFlatFamily where
  K : Set Flat
  closed : IsClosed K
  exists_homogeneous_substitution : ∀ G ∈ K, G.finsupp_integer_weight_compatibility
  F : Flat
  mem : F ∈ K
  minimal : ∀ G ∈ K, G.rooted_direction_relation F.toMonotoneTensorFunctional → G = F
  liouville : ∀ (L : List (IsCompatibleSplitIndex double_block_equiv)) (δ κ : ℝ), (∀ l ∈ L, ∀ v, ‖l.y v‖ ≤ 1) → 0 < δ → 0 < κ → ∃ C : ℝ,
    ∀ (x : IsCompatibleSplitIndex double_block_equiv) (N v s H : ℝ) (S : Finset ℕ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N →
      x.has_real_bound N → (∀ p ∈ S, p.Prime) →
      (∀ G ∈ K, (∀ l ∈ L, G.val l ≤ F.val l + δ) → v ≤ G.val x) →
      F.flat_support_bound x S s H (C * N) → v - κ * N ≤ max s 0

end Ari_102
