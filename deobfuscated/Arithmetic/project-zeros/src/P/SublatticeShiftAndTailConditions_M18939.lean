module

public import P.ExistsNonzeroWeightedFiber_M62443

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations
variable {V P : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)]

def rational_functional_condition (ℓ : ℕ) (m : ℤ) (T : (∀ v, X v) → ℚ) : Prop :=
  ∀ x, padicNorm ℓ (T x) ≤ (ℓ : ℚ) ^ (-m)

def weighted_tensor_functional (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ (J : ℕ) (t : Fin J → (∀ v, X v) → ℚ) (m : Fin J → ℤ),
    (∀ j, t j ≠ 0 ∧ rational_functional_condition ℓ (m j) (t j)) ∧
    T = ∑ j, t j ∧ r = G * Real.log (∑ j, Real.exp ((F.val (is_term_eval_section (t j) y) - m j) / G))}

def is_algebraic_of_mem_adjoin_1 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ n : ℕ, 0 < n ∧ r = weighted_tensor_functional F ℓ G (exists_uniform_valuation_bound_of_is_algebraic n T) y / n}

structure WeightedFiniteSets (V : Type) where
  m : ℕ
  S : Fin m → Finset V
  n : Fin m → ℕ

def WeightedFiniteSets.exists_ring_model_of_product_independence (z : WeightedFiniteSets V) : (V → ∀ i, Fin (z.n i + 1)) → ℚ :=
  family_comparison_of_pointwise (X := fun i _ => Fin (z.n i + 1)) fun i => finite_product_integrality (z.S i)

def tensor_functional_estimate_1 (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (T : (∀ v, X v) → ℚ) (y : V → P) : ℝ :=
  sInf {r | ∃ z : WeightedFiniteSets V, r = is_algebraic_of_mem_adjoin_1 F ℓ G (exists_bounded_integer_kernel_generators T z.exists_ring_model_of_product_independence) y - F.val (is_term_eval_section z.exists_ring_model_of_product_independence y)}

def SublatticeShiftAndTailConditions (F : MonotoneTensorFunctional P) (ℓ : ℕ) (G : ℝ) (y : V → P) : Prop :=
  ∀ z : WeightedFiniteSets V, F.val (is_term_eval_section z.exists_ring_model_of_product_independence y) ≤ is_algebraic_of_mem_adjoin_1 F ℓ G z.exists_ring_model_of_product_independence y

theorem WeightedFiniteSets.model_ne_zero_of_coeff_ne_zero (z : WeightedFiniteSets V) : z.exists_ring_model_of_product_independence ≠ 0 :=
  product_form_ne_zero fun _ => finite_assignment_bound _

theorem WeightedFiniteSets.finite_monomial_family_bound (z : WeightedFiniteSets V) : Integral z.exists_ring_model_of_product_independence :=
  Integral.family_comparison_of_pointwise fun _ => integral_finset_construction _

end Ari_102.FiniteConfigurations
