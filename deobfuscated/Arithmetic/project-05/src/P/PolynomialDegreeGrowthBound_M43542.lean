module
public import P.FieldExtensionGrowthCondition_M26613

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

def polynomial_degree_growth_bound (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.normalized_at o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.FieldValuedPoint E × AddSubgroup (G.FieldValuedPoint E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).power_series_evaluation_condition σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
          P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ → ω.filtered_finite_place_log_norm_sum z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def polynomial_height_growth_bound_1 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → (∀ b, ω.Λ b = ∅) → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.normalized_at o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.FieldValuedPoint E × AddSubgroup (G.FieldValuedPoint E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).power_series_evaluation_condition σ) ∧ ∀ (P : G.FieldValuedPoint E) (n : ℕ) (z : Fin (r + 1) → F), P.power_series_evaluation_condition σ → n ≠ 0 →
          (n • P).BaseChangeCompatibility (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def arithmetic_polynomial_condition_62 : Prop := ∀ G G', theta_locus_at 1 G G' → extension_degree_and_log_height_bounds G (faltings_coset_bound G) → polynomial_degree_growth_bound G'

def polynomial_specialization_property_2 : Prop := ∀ G G', theta_locus_at 1 G G' → field_extension_growth_condition_1 G → polynomial_height_growth_bound_1 G'

end Corollaries_1.LogCotangent_1
