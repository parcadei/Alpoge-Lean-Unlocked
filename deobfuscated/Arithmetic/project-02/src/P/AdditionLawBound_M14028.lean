import P.ProjectiveAdditionCondition_M61995
import P.AdditionLawBound_M62209

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

def HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.addition_law_bound {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (N : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (N : L)⁻¹ ∈ O →
    ∀ (n : ℕ) (P : G.FieldValuedPoint L) x y, n ≠ 0 → P.BaseChangeCompatibility x → (n • P).BaseChangeCompatibility y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def valuation_height_condition_4 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : HomogeneousCoefficientSystem ρ)
    (G : ω.CompleteProjectiveAdditionLaws), G.projective_addition_condition → ∃ N₀, N₀ ≠ 0 ∧ ∀ N, N ≠ 0 → N₀ ∣ N → G.addition_law_bound N

def valuation_growth_condition (A : ℕ → ℕ) : Prop :=
  ∀ (g N : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → N ≠ 0 → N.primeFactors.card ≤ g → G.addition_law_bound N → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.normalized_at o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (P : G.FieldValuedPoint E) (n : ℕ) (z : Fin (r + 1) → F), P.power_series_evaluation_condition σ → n ≠ 0 →
      (n • P).BaseChangeCompatibility (fun l => algebraMap F E (z l)) →
      (∀ w : FinitePlace F, w N = 1 → ∃ b, ω.Λ b = ∅ ∧ ∀ l, w (z l) ≤ w (z b)) →
      ∃ (H : AddSubgroup (G.FieldValuedPoint E)) (Q : G.FieldValuedPoint E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.point_subgroup_condition_1 (A (g + finrank ℚ F)) H ∧ Q.BaseChangeCompatibility (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).power_series_evaluation_condition σ) ∧ finrank F F' ≤ A (g + finrank ℚ F) ∧
        logHeight y ≤ A (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)| + Real.log N)

end Corollaries_1.LogCotangent_1
