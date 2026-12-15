module
public import P.Value_M53349

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

def polynomial_growth_bounds_1 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), Homogeneous_1 σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ A g * (ω.filtered_finite_place_log_norm_sum z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def polynomial_height_growth (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω →
    (∀ j l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → Q.BaseChangeCompatibility (fun l => algebraMap F' E (y l)) → (P - Q).power_series_evaluation_condition σ →
      (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).power_series_evaluation_condition σ) ∨
        logHeight z ≤ A g * (ω.filtered_finite_place_log_norm_sum z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def dimension_degree_bound (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end Corollaries_1.LogCotangent_1
