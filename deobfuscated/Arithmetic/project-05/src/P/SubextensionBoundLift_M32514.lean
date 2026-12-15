module
public import P.DifferentialExpression_M29544
public import P.UltrafilterBoxFamily_M11172

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1 w_arith.AmpleCotangent_1

def SmoothHomogeneousPresentation.presentation_equations_condition (S : SmoothHomogeneousPresentation) {ι : Type} (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k) : Prop :=
  ∀ (f : MvPolynomial (Fin (S.r + 1)) S.k) (e : ℕ), f.IsHomogeneous e →
    ((∀ P : S.G.FieldValuedPoint S.E, aeval P.1.rep f = 0) ↔ ∀ j, ∃ N, X j ^ N * f ∈ Ideal.span (Set.range ρ₁))

def tangent_relation_of_derivation_relation : Prop :=
  ∀ (S : SmoothHomogeneousPresentation), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.normalized_at o ζ → ∀ (ι : Type) (ρ₁ : ι → MvPolynomial (Fin (S.r + 1)) S.k),
    Homogeneous_1 ρ₁ → S.presentation_equations_condition ρ₁ → ∀ (L : Type) [Field L] [Algebra S.k L] (x y : Fin (S.r + 1) → L) b,
      Tangent_1 ρ₁ x y → x b = 1 → y b = 0 → ∀ c : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k,
      (∀ D : Derivation S.k K K, ∑ l, aeval (fun j => ζ j / ζ b) (c l) * D (ζ l / ζ b) = 0) →
        ∑ l, aeval x (c l) * y l = 0

variable (G : ℕ → ℕ)

def intermediate_field_bound_condition_2 : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ), IntermediateField.adjoin ℚ {θ} = ⊤ →
    Exceptional_1 g (fun _ : Unit => θ) → r ≤ g → ∃ N : ℕ, N ≠ 0 ∧ ∀ p : MvPolynomial (Fin (r + 1)) k,
      p.totalDegree ≤ g → coeffHeight_1 p ≤ g → Sized_1 (G g) θ (C (N : k) * p)

def normalized_addition_law_lift : Prop :=
  ∀ (S : SmoothHomogeneousPresentation), (∀ b, S.ω.Λ b = ∅) → ∀ (K : Type) [Field K] [Algebra S.k K] (o : Fin (S.r + 1))
    (ζ : Fin (S.r + 1) → K), S.ω.normalized_at o ζ → ∀ (g m n : ℕ) (θ : S.k)
    (ρ₁ : Fin m → MvPolynomial (Fin (S.r + 1)) S.k)
    (law : Fin n → Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k),
    IntermediateField.adjoin ℚ {θ} = ⊤ → Exceptional_1 g (fun _ : Unit => θ) → m + n + S.r ≤ g → Homogeneous_1 ρ₁ →
    S.presentation_equations_condition ρ₁ → (∀ i, Sized_1 g θ (ρ₁ i)) → (∀ j l, ∃ q, Bounded_1 g q ∧
      aeval (fun o : Option (Fin (S.r + 1) ⊕ Fin (S.r + 1)) => o.elim (C θ) X) q = law j l) →
    (∀ (P Q : S.G.FieldValuedPoint S.E) x y, P.BaseChangeCompatibility x → Q.BaseChangeCompatibility y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → (P - Q).BaseChangeCompatibility fun l => aeval (Sum.elim x y) (law j l)) →
    ∃ (ω₁ : HomogeneousCoefficientSystem ρ₁) (G₁ : ω₁.CompleteProjectiveAdditionLaws) (e : S.G.FieldValuedPoint S.E ≃+ G₁.FieldValuedPoint S.E), ω₁.IntegralSubsetMonomials ∧ ω₁.Closed_1 ∧
      (∀ b, ω₁.Λ b = ∅) ∧ effective_coset_condition_1 (G g) θ ρ₁ ω₁ ∧ G₁.addition_law_bound_1 g θ ∧ ω₁.normalized_at o ζ ∧
      ∀ P x, (e P).BaseChangeCompatibility x ↔ P.BaseChangeCompatibility x

def intermediate_degree_of_valuation_and_extension : Prop := number_field_valuation_hypothesis_2 → generating_point_data_of_normalized → tangent_relation_of_derivation_relation
def intermediate_field_bound_of_growth_duality : Prop := ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → intermediate_field_bound_condition_2 G'
def subextension_bound_lift : Prop := generating_point_data_of_normalized → tangent_relation_of_derivation_relation → ∀ G G', theta_locus_at 1 G G' → GrowthDualityHypotheses G → number_field_extension_condition_2 G →
  intermediate_field_bound_condition_2 G → normalized_addition_law_lift G'

end Corollaries_1.LogCotangent_1
