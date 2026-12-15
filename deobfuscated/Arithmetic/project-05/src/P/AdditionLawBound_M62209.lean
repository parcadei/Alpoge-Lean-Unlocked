module
public import P.ReducedPeriodMatrix_M26525
public import P.ExistsChartForParameterFiber_M04861

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Height Module MvPolynomial

def HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.point_subgroup_condition_1 {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (g : ℕ) {E : Type} [Field E] [Algebra k E]
    (H : AddSubgroup (G.FieldValuedPoint E)) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (_ : Algebra E L) (_ : IsScalarTower k E L) (δ : G.FieldValuedPoint L)
    (o : Fin (r + 1)) (b : Fin (r + 1) → L) (T : Finset (Fin (r + 1))), δ.BaseChangeCompatibility b ∧ b o = 1 ∧
    AlgebraicIndependent E (fun t : T => b t) ∧ (∀ l, w_arith.V.EffectiveForm_1.Alg_102 g (fun t : T => b t) (b l)) ∧
    ∀ p : G.FieldValuedPoint E, p ∈ H ↔ δ.Specialises_1 E p

def HomogeneousCoefficientSystem.CompleteProjectiveAdditionLaws.addition_law_bound_1 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : HomogeneousCoefficientSystem ρ} (G : ω.CompleteProjectiveAdditionLaws) (g : ℕ) (θ : k) : Prop :=
  ∀ j l, ∃ q, w_arith.V.EffectiveForm_1.Bounded_1 g q ∧
    aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l

def extension_degree_and_log_height_bounds (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ → ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
    ω.Closed_1 → effective_coset_condition_1 g θ ρ ω → G.addition_law_bound_1 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.normalized_at o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, Homogeneous_1 σ → (∀ i, Sized_1 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.FieldValuedPoint E),
      P.BaseChangeCompatibility (fun l => algebraMap F E (z l)) → P.power_series_evaluation_condition σ →
      ∃ (H : AddSubgroup (G.FieldValuedPoint E)) (Q : G.FieldValuedPoint E) (F' : IntermediateField F E) (_ : NumberField F')
        (y : Fin (r + 1) → F'), G.point_subgroup_condition_1 (A g) H ∧ Q.BaseChangeCompatibility (fun l => (y l : E)) ∧ P - Q ∈ H ∧
        (∀ b ∈ H, (Q + b).power_series_evaluation_condition σ) ∧ finrank F F' ≤ A g ∧
        logHeight y ≤ A g * ω.filtered_finite_place_log_norm_sum z + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def effective_coset_bound : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : HomogeneousCoefficientSystem ρ)
    (G : ω.CompleteProjectiveAdditionLaws) (g : ℕ) (E : Type) [Field E] [Algebra k E], {H : AddSubgroup (G.FieldValuedPoint E) | G.point_subgroup_condition_1 g H}.Finite

end Corollaries_1.LogCotangent_1
