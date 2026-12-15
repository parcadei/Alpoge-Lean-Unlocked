module
public import P.HomogeneousBinaryMap_M53531
public import P.NumberRingIdealFactorizationCondition_M07829

@[expose] public section

noncomputable section

namespace w_arith.uniform_boundedness_of_preperiodic_points

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def exists_generating_subset_card_le_finrank : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (S : Set F), IntermediateField.adjoin ℚ S = ⊤ →
    ∃ T : Finset F, (T : Set F) ⊆ S ∧ T.card ≤ finrank ℚ F ∧ IntermediateField.adjoin ℚ (T : Set F) = ⊤

def exists_small_vector_avoiding_hyperplanes : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (L : Finset (Fin n → K)), (∀ l ∈ L, l ≠ 0) → L.card ≤ N →
    ∃ c : Fin n → ℕ, (∀ i, c i ≤ N) ∧ ∀ l ∈ L, ∑ i, (c i : K) * l i ≠ 0

def dedekind_number_field_condition_22 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (θ : F), (∀ σ τ : F →ₐ[ℚ] ℂ, σ θ = τ θ → σ = τ) →
    IntermediateField.adjoin ℚ {θ} = ⊤

def bounded_primitive_element : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : Finset F), IntermediateField.adjoin ℚ (T : Set F) = ⊤ →
    ∃ c : F → ℕ, (∀ t, c t ≤ finrank ℚ F ^ 2) ∧ IntermediateField.adjoin ℚ {∑ t ∈ T, (c t : F) * t} = ⊤

def dedekind_number_field_condition_7 : Prop := exists_small_vector_avoiding_hyperplanes → dedekind_number_field_condition_22 → bounded_primitive_element

def dedekind_basis_condition_1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F), IsIntegral ℤ α → IntermediateField.adjoin ℚ {α} = ⊤ →
    |(discr F : ℝ)| ≤ |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)|

def power_basis_discriminant_bound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (α : F),
    log |((Algebra.discr ℚ (fun i : Fin (finrank ℚ F) => α ^ (i : ℕ)) : ℚ) : ℝ)| ≤
      2 * ((finrank ℚ F : ℝ) - 1) * logHeight₁ α + (finrank ℚ F : ℝ) ^ 2 * log 2

def determinant_congruence : Prop := exists_generating_subset_card_le_finrank → bounded_primitive_element → dedekind_basis_condition_1 → power_basis_discriminant_bound → number_ring_ideal_factorization_condition

end w_arith.uniform_boundedness_of_preperiodic_points
