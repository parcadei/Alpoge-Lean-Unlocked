module
public import P.ReducedPeriodMatrix_M26525
public import P.NumberFieldValuationHypothesis_M82260

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial GeneratedCotangent_1 w_arith.V

structure HomogeneousCoefficientSystem.GeneratingPointData {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : HomogeneousCoefficientSystem ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) where
  reindex_auxiliary_polynomial : ω.projective_chart_condition_1 o ξ
  adjoin : IntermediateField.adjoin k (Set.range ξ) = ⊤
  n : ℕ
  D : Basis (Fin n) K (Derivation k K K)
  e : Fin n → Fin ω.g → k
  independent : LinearIndependent k e
  value_eq_sum_over_extensions : ∀ i a, ω.value_1 a o ξ (D i) = algebraMap k K (e i a)
  regular : ∀ b, ω.Λ b = ∅ → ∀ i l, D i (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def HomogeneousCoefficientSystem.projective_point_field_condition {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : HomogeneousCoefficientSystem ρ)
    {K : Type} [Field K] [Algebra k K] (ξ : Fin (r + 1) → K)
    (Q : ∀ (F : Type) [Field F] [NumberField F], w_arith.V.FieldValuedPoint K F → ℝ → Prop) : Prop :=
  ∃ A : ℝ, ∀ ε > (0 : ℝ), ∃ 𝒢 : Finset K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ z : w_arith.V.FieldValuedPoint K F, (∀ g ∈ 𝒢, g ∈ z.A) → (∀ c : k, algebraMap k K c ∈ z.A) → ∀ t, Q F z t →
      t ≤ ε * logHeight (fun l => z.val (ξ l)) + A * ω.filtered_finite_place_log_norm_sum (fun l => z.val (ξ l)) +
        C * (1 + Real.log |(discr F : ℝ)|)

def generating_point_data_of_normalized : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.normalized_at o ξ →
      Nonempty (ω.GeneratingPointData o ξ)

def generating_point_extension_condition : Prop := number_field_valuation_hypothesis_2 → theta_embedding_of_point_specialization → generating_point_data_of_normalized

def has_intermediate_extension : Prop := admissible_error_bound Set.univ fun C L => C * (1 + L)

def number_field_extension_condition_21 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.GeneratingPointData o ξ), ∀ (B : Type) [Finite B] (u : B → K) (i : B → Fin Φ.n), (∀ β, Φ.D (i β) (u β) ≠ 0) →
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ a b, t = adelic_height (fun β : Option B => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β))
      (fun β (_ : Unit) => β.elim 1 fun β => z.val (u β)) a b

def number_field_extension_of_intermediate : Prop := has_intermediate_extension → number_field_extension_condition_21

def projective_log_ratio_place_formula : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.GeneratingPointData o ξ), ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → ω.pointed_polynomial_condition o ξ σ → ∃ N : ℕ, ω.projective_point_field_condition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F),
      t = ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (z.val (ξ l))) ^ e / ⨆ i, v (z.val (aeval ξ (σ i)))) +
        ∑ w ∈ T, (Real.log ((⨆ l, w (z.val (ξ l))) ^ e / ⨆ i, w (z.val (aeval ξ (σ i)))) -
          N * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def subextension_degree_bound_2 : Prop := number_field_extension_condition_21 → projective_log_ratio_place_formula

def normalized_coordinate_finite_place_formula : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (Φ : ω.GeneratingPointData o ξ), ω.IntegralSubsetMonomials → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ (ι' : Type) [Finite ι']
    (τ : ι' → MvPolynomial (Fin (r + 1)) k),
    (∀ (L : Type) [Field L] [Algebra k L] (x : Fin (r + 1) → L), is_specialization_over k (fun l => ξ l / ξ b) x →
      (∀ i, aeval x (τ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Φ.n) →
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, -Real.log (⨆ i, w (z.val (aeval (fun l => ξ l / ξ b) (τ i))))

def intermediate_condition_of_number_field_extension : Prop := number_field_extension_condition_21 → normalized_coordinate_finite_place_formula

def number_field_extension_condition_142 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
    ∀ (ω : HomogeneousCoefficientSystem ρ) (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K)
      (_ : ω.GeneratingPointData o ξ), ω.IntegralSubsetMonomials → ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → ∀ s : MvPolynomial (Fin (r + 1)) k,
    aeval (fun l => ξ l / ξ b) s ≠ 0 →
    (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical →
    ω.projective_point_field_condition ξ fun F _ _ z t => ∃ T : Finset (FinitePlace F), (∀ w ∈ T, ∀ l, w (z.val (ξ l / ξ b)) ≤ 1) ∧
      t = ∑ w ∈ T, (-Real.log (w (z.val (aeval (fun l => ξ l / ξ b) s))) -
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal))

def intermediate_field_condition_13 : Prop := number_field_extension_condition_21 → normalized_coordinate_finite_place_formula → number_field_extension_condition_142

def intermediate_number_field_bound_1 : Prop := generating_point_data_of_normalized → projective_log_ratio_place_formula → number_field_extension_condition_142 → effective_faltings_cosets_3 → effective_faltings_coset_condition_1

def generating_point_field_extension_condition : Prop := generating_point_data_of_normalized → projective_log_ratio_place_formula → normalized_coordinate_finite_place_formula → effective_faltings_cosets_3 → coset_height_condition

def number_field_extension_condition_20 : Prop := generating_point_data_of_normalized → coset_count_condition

end Corollaries_1.LogCotangent_1
