module
public import P.AdditionLawBound_M62209

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1

def HomogeneousCoefficientSystem.homogeneous_point_condition {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousCoefficientSystem ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ∀ D : Derivation k K K, (∀ a, ω.value_1 a o ξ D ∈ (algebraMap k K).range) →
    ∀ b l, D (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def polynomial_degree_bounds (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
    ω.homogeneous_point_condition o ξ → ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → Sized_1 g θ s →
    ω.Med_100 ξ s → ω.pointed_polynomial_condition o ξ (fun _ : Unit => s) →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized_1 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
        P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ tuple_height_weight z (aeval z s) e + A g * ω.filtered_finite_place_log_norm_sum z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def polynomial_height_bounds (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
    ω.homogeneous_point_condition o ξ → ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → Fintype.card ι' ≤ g → (∀ i, Sized_1 g θ (σ i)) → ω.faltings_coset_condition K σ → ω.pointed_polynomial_condition o ξ σ →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), Sized_1 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
        P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.FieldValuedPoint E), Infinite H ∧ ∀ b ∈ H, (P + b).power_series_evaluation_condition fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A g * ω.filtered_finite_place_log_norm_sum z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def finite_place_height {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) (V : Finset (FinitePlace F)) :
    ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (t i)) +
    ∑ w ∈ V, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (t i))

def finite_place_height_discriminant_bound (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → (∀ b, ω.Λ b = ∅) → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → (∀ i, aeval z (ρ i) = 0) →
      (∃ i, aeval z (σ i) ≠ 0) → ∀ V : Finset (FinitePlace F),
      finite_place_height e z (fun i => aeval z (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight z +
        A g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def uniform_polynomial_bounds_2 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
      (∀ b, ω.Λ b = ∅) → ω.homogeneous_point_condition o ξ

end Corollaries_1.LogCotangent_1
