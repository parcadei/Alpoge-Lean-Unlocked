module
public import P.RootTranslationCondition_M10717

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

def period_matrix_independence (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) : Prop :=
  ∃ (N : ℕ) (S : Fin N → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)),
    p ^ 4 ≤ 10 ^ 4 * N * A.ncard ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) ∧
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
    LinearIndependent ℂ fun i m => torsion_subset_value Λ (S i m)

def relative_degree_bound_3 : Prop :=
  ∀ (Λ : PeriodPair) (z : ℂ), z ∉ Λ.lattice →
    HasSum (fun ω : Λ.lattice => 6 / (z - ω) ^ 4) (6 * Λ.weierstrassP z ^ 2 - Λ.g₂ / 2)

def independence_mod_prime : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (s : Finset (Fin 2 → ZMod p)), WeightedLatticeBasis Λ → 0 ∉ s →
    ∑ a ∈ s, ‖6 * Λ.weierstrassP (scaled_period_vector Λ a) ^ 2 - Λ.g₂ / 2‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4

def prime_linear_independence : Prop := weierstrass_root_translation_condition → relative_degree_bound_3 → independence_mod_prime

def exists_independent_trace_bound : Prop :=
  ∀ (ι X : Type) [Fintype ι] (F : ι → X → ℂ) (x : ι → X), ∃ s : Finset ι,
    LinearIndependent ℂ (fun i : s => F i) ∧
      ‖∑ i, F i (x i)‖ ^ 2 ≤ s.card * ∑ i, ∑ j, ‖F i (x j)‖ ^ 2

def prime_span_condition_2 : Prop := root_translation_condition → exists_independent_trace_bound

def period_matrix_independence_criterion : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (A : Set (Matrix (Fin 2) (Fin 2) (ZMod p))) (ι : Type) [Fintype ι]
    (S : ι → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : ι → Matrix (Fin 2) (Fin 2) (ZMod p)) (δ : ℂ),
    WeightedLatticeBasis Λ → (∀ i m, 0 ∉ S i m) → (∀ i m, ∀ a ∈ A, S i (m + a) = S i m) →
    (∀ i m, ∀ g ∈ A, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) →
    (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) → (∀ i, torsion_subset_value Λ (S i (x i)) = δ) →
    (p : ℝ) ^ 4 * (180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4) ^ 2 ≤ 10 ^ 4 * Fintype.card ι * A.ncard * ‖δ‖ ^ 2 →
      period_matrix_independence p Λ A

def prime_basis_condition : Prop := exists_independent_trace_bound → independence_mod_prime → period_matrix_independence_criterion

def residue_pair (p : ℕ) : Fin 2 → ZMod p := Pi.single 0 1

def paired_residue_vectors {p : ℕ} [NeZero p] (u ν : Fin 2 → ZMod p) : Finset (Fin 2 → ZMod p) :=
  Finset.univ.filter fun a => ∃ t : ZMod p, a = u + t • ν

def equivariant_disjoint_family : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ν : Fin 2 → ZMod p), 3 ≤ p → ν ≠ 0 → (∀ t : ZMod p, residue_pair p ≠ t • ν) →
    ∃ (S : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p)) (x : (ZMod p)ˣ → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (residue_matrix_fiber ν).ncard = p ^ 3 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ residue_matrix_fiber ν, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ residue_matrix_fiber ν, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = paired_residue_vectors (residue_pair p) ν

def prime_linear_independence_condition_2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 3 ≤ p → zmod_two_by_two_matrix_condition J →
    ∃ (S : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p) → Finset (Fin 2 → ZMod p))
      (x : {v : Fin 2 → ZMod p // v ≠ 0} → Matrix (Fin 2) (Fin 2) (ZMod p)),
      (matrix_orbit J).ncard = p ^ 2 ∧ (∀ i m, 0 ∉ S i m) ∧ (∀ i m, ∀ a ∈ matrix_orbit J, S i (m + a) = S i m) ∧
      (∀ i m, ∀ g ∈ matrix_orbit J, IsUnit g → S i (m * g) = (S i m).image (· ᵥ* g)) ∧
      (∀ i j k, j ≠ k → Disjoint (S i (x j)) (S i (x k))) ∧ ∀ i, S i (x i) = {residue_pair p}

def period_norm_lower_bound_1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → WeightedLatticeBasis Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → residue_matrix_fiber ν = residue_matrix_fiber (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖torsion_subset_value Λ (paired_residue_vectors (residue_pair p) ν)‖

def prime_rank_bound : Prop := weierstrass_root_translation_condition → relative_degree_bound_3 → period_norm_lower_bound_1

def prime_independence_condition_10 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair), 10 ^ 8 ≤ p → WeightedLatticeBasis Λ →
    5 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 ≤ ‖torsion_subset_value Λ {residue_pair p}‖

def prime_independence_condition_3 : Prop := weierstrass_root_translation_condition → relative_degree_bound_3 → prime_independence_condition_10

def period_matrix_independence_of_residue_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (ν : Fin 2 → ZMod p), 10 ^ 8 ≤ p → WeightedLatticeBasis Λ → ν ≠ 0 →
    (∀ μ : Fin 2 → ℤ, (fun i => (μ i : ZMod p)) ≠ 0 → residue_matrix_fiber ν = residue_matrix_fiber (fun i => (μ i : ZMod p)) →
      p < max (μ 0).natAbs (μ 1).natAbs ^ 4) → period_matrix_independence p Λ (residue_matrix_fiber ν)

def prime_dependence_condition : Prop := period_matrix_independence_criterion → equivariant_disjoint_family → period_norm_lower_bound_1 → period_matrix_independence_of_residue_bound

def period_matrix_estimate : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Λ : PeriodPair) (J : Matrix (Fin 2) (Fin 2) (ZMod p)), 10 ^ 8 ≤ p → WeightedLatticeBasis Λ → zmod_two_by_two_matrix_condition J →
    period_matrix_independence p Λ (matrix_orbit J)

def prime_dimension_bound : Prop := period_matrix_independence_criterion → prime_linear_independence_condition_2 → prime_independence_condition_10 → period_matrix_estimate

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
