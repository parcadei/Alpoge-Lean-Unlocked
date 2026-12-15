module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

def coeffHeight_1 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def effective_faltings_bounds (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, Homogeneous_1 σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ A g * (ω.filtered_finite_place_log_norm_sum z + ∑ i, coeffHeight_1 (ρ i) + ∑ i, coeffHeight_1 (σ i) +
          ∑ a, ∑ b, ∑ l, coeffHeight_1 (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Corollaries_1.LogCotangent_1
