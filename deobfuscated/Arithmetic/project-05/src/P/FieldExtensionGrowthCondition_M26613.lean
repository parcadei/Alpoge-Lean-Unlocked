module
public import P.AdditionLawBound_M62209

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

def field_extension_growth_condition_1 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → (∀ b, ω.Λ b = ∅) → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.normalized_at o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.FieldValuedPoint E) (n : ℕ) (z : Fin (r + 1) → F), P.power_series_evaluation_condition σ → n ≠ 0 →
      (n • P).BaseChangeCompatibility (fun l => algebraMap F E (z l)) →
      ∃ (H : AddSubgroup (G.FieldValuedPoint E)) (Q : G.FieldValuedPoint E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.point_subgroup_condition_1 (A (g + finrank ℚ F)) H ∧ Q.BaseChangeCompatibility (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).power_series_evaluation_condition σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries_1.LogCotangent_1
