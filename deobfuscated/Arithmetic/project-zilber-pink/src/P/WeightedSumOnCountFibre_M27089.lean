module

public import P.Core_M09523

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def weighted_integer_polynomial_family_condition (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ) (S : (∀ v, X v) → ℚ)
    (T : (∀ v, Y v) → ℚ) : Prop :=
  polynomial_kernel_relation (fun v a b => (A v a b).map (Int.castRingHom ℚ)) e S T

structure BoundedTensorFunctional (V : Type) [Fintype V] [DecidableEq V] where
  val : ∀ {X : V → Type} [∀ v, Fintype (X v)], ((∀ v, X v) → ℚ) → ℝ
  G : ℝ
  g : Finset V → ℝ
  g_nonneg : ∀ S, 0 ≤ g S
  standard_growth_le : ∀ S, g S ≤ G
  mono : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, tensor_comparison S T → S ≠ 0 → val S ≤ val T
  kernel_generators_eq : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ}, S ≠ 0 → T ≠ 0 → val (exists_bounded_integer_kernel_generators S T) ≤ val S + val T
  pow : ∀ {X : V → Type} [∀ v, Fintype (X v)] {T : (∀ v, X v) → ℚ} (n : ℕ), T ≠ 0 →
    val (exists_uniform_valuation_bound_of_is_algebraic n T) = n * val T
  sum_le : ∀ {X : V → Type} {ι : Type} [∀ v, Fintype (X v)] [Fintype ι]
    (T : ι → (∀ v, X v) → ℚ) {s : ℝ}, (∀ i, T i ≠ 0 → val (T i) ≤ s) → ∑ i, T i ≠ 0 →
    val (∑ i, T i) ≤ s + G * Real.log (Fintype.card ι)
  siegel_value_le_of_polynomial_map : ∀ {X Y : V → Type} [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)] {S : (∀ v, X v) → ℚ}
    {T : (∀ v, Y v) → ℚ} {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ}, weighted_integer_polynomial_family_condition A e S T →
    S ≠ 0 → val S ≤ val T
  unit : ∀ {X : V → Type} {M : Type} [∀ v, Fintype (X v)] [Fintype M] [DecidableEq M]
    [Nonempty M] {T : (∀ v, X v) → ℚ} (S : Finset V), T ≠ 0 →
    val (exists_bounded_integer_kernel_generators T (finite_product_integrality (A := M) S)) = val T + g S * Real.log (Fintype.card M)

def weighted_sum_on_count_fibre {Λ : V → Type} (c : ∀ v, X v → Λ v) (T : (∀ v, X v) → ℚ) (n : ℕ) (τ : ∀ v, Λ v → ℕ)
    (z : ∀ v, Fin n → X v) : ℚ :=
  open Classical in
  if ∀ v l, #{i | c v (z v i) = l} = τ v l then exists_uniform_valuation_bound_of_is_algebraic n T z else 0

def weighted_degree_sum {Λ : V → Type} [∀ v, Fintype (Λ v)] (β : ∀ v, Λ v → ℝ) (τ : ∀ v, Λ v → ℕ) : ℝ :=
  ∑ v, ∑ l, β v l * τ v l

namespace BoundedTensorFunctional
variable (φ : BoundedTensorFunctional V)

def weighted_tensor_size (T : (∀ v, X v) → ℚ) (wt : ∀ v, X v → ℝ) : ℝ :=
  sSup {r | ∃ (n : ℕ) (τ : ∀ v, X v → ℕ), 0 < n ∧ weighted_sum_on_count_fibre (fun _ a => a) T n τ ≠ 0 ∧
    r = (φ.val (weighted_sum_on_count_fibre (fun _ a => a) T n τ) + weighted_degree_sum wt τ) / n}

end BoundedTensorFunctional
end Ari_102.FiniteConfigurations
