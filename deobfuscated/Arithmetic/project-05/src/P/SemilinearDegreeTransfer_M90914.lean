module
public import P.AuxiliaryPolynomialRelations_M69152

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.NaturalScalarFamilyCondition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.translated_modular_norm w_arith.ridout_form_condition

abbrev block_index (r m : ℕ) : SevenIndexConstraint r → ℕ := fun _ => m + 1

def semilinear_degree_transfer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) : WittVector p K →+* K :=
  (iterateFrobenius K p m).comp (WittVector.constantCoeff)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (d r m : ℕ)

def witt_lift_of_constraints (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) : WittCoordinateLift p (Fin 5) (Pol_101 K (block_index r m)) :=
  fun j => eval₂ (WittVector.map (C : K →+* Pol_101 K (block_index r m))) (exists_universal_support_polynomial p (block_index r m) K) (ρ j)

def witt_relation_span (k : ℕ) (ρ : Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) : Submodule K (Pol_101 K (block_index r m)) :=
  associated_submodule_2 p K (m + 1) k (witt_lift_of_constraints p K r m ρ)

def witt_polynomial_span (k : ℕ) (ρ : Fin d → Fin 5 → MvPolynomial (SevenIndexConstraint r) (WittVector p K)) :
    Submodule K (Pol_101 K (polynomial_multi_index d r m)) :=
  associated_submodule_2 p K (m + 1) k (witt_coordinate_lift p K d r m ρ)

def box_slices (i : Fin d) : Pol_101 K (block_index r m) →ₐ[K] Pol_101 K (polynomial_multi_index d r m) :=
  ev (p := p) K (block_index r m) (fun y => exists_universal_support_polynomial p (polynomial_multi_index d r m) K (y, i))

def idempotent_block_polynomial (y : SevenIndexConstraint r) : Pol_101 K (block_index r m) := disjoint_average_norm_dist_bounds p (block_index r m) K (X y)

def binary_witt_lift_1 : WittCoordinateLift p (Fin 2) (Pol_101 K (block_index r m)) :=
  ![exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.auxiliary_variable_polynomial_transform, exists_universal_support_polynomial p (block_index r m) K SevenIndexConstraint.exists_common_polynomial_denominator]

end

section DifferentialExactness
variable (K : Type) [Field K] (d r : ℕ)

def enlarged_index_coordinate_polynomial (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  aeval ![X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i), X (SevenIndexConstraint.exists_common_polynomial_denominator, i)] (h i)

def indexed_bivariate_polynomial_1 (mem_of_pow_mem_2 : ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ mem_of_pow_mem_2 * enlarged_index_coordinate_polynomial K d r h i

def distinguished_coordinate_monomial (mem_of_pow_mem_2 E : ℕ) (δ : Fin d → ℕ) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) ^ (mem_of_pow_mem_2 + δ i) * (∏ i' ∈ Finset.univ.erase i, X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i')) ^ E

def auxiliary_coefficient_polynomial_1 (mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (h : Fin d → MvPolynomial (Fin 2) K) (δ : Fin d → ℕ) (j : ℕ) :
    MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  (∏ i ∈ Finset.univ.filter (fun i : Fin d => j ≤ (i : ℕ)), indexed_bivariate_polynomial_1 K d r mem_of_pow_mem_2 h i) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin d => (i : ℕ) < j), distinguished_coordinate_monomial K d r mem_of_pow_mem_2 (E ((i : ℕ) + 1)) δ i

def coordinate_degree_bound (mem_of_pow_mem_2 : ℕ) (E : ℕ → ℕ) (δ : Fin d → ℕ) (i : Fin d) : ℕ :=
  mem_of_pow_mem_2 + δ i + ∑ i' ∈ Finset.univ.erase i, E ((i' : ℕ) + 1)

def scalar_coordinate_polynomial (c : K) (i : Fin d) : MvPolynomial (SevenIndexConstraint r × Fin d) K :=
  X (SevenIndexConstraint.left_index_constraint, i) * X (SevenIndexConstraint.auxiliary_variable_polynomial_transform, i) + X (SevenIndexConstraint.right_index_constraint, i) * X (SevenIndexConstraint.exists_common_polynomial_denominator, i) - C c

end DifferentialExactness

end w_arith.ridout_form_condition.NaturalScalarFamilyCondition
