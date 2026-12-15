module
public import P.ExistsChartForParameterFiber_M04861
public import P.ExistsChartForParameterFiber_M33429

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField Module MvPolynomial

section Defs
variable {E K : Type} [Field E] [Field K] [Algebra E K] {g : ℕ}

def derivation_coordinate_condition_1 (w : Derivation E K K → Fin g → K) (D : Derivation E K K) : Prop :=
  ∀ u, ∃ s, (fun a => D (w u a)) = w s

def derivation_image_spanned_over_base (w : Derivation E K K → Fin g → K) (p : Derivation E K K → Prop) : Prop :=
  ∃ (m : ℕ) (e : Fin m → Fin g → E), ∀ t : Fin g → K,
    (∃ D, p D ∧ w D = t) ↔ t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a))

def intermediate_field_tuple_condition {k : Type} [Field k] [Algebra k E] (F : IntermediateField k E) {n : Type} (ξ : n → K) : Prop :=
  ∀ q : MvPolynomial n E, aeval ξ q ≠ 0 → ∃ x : n → E, (∀ l, x l ∈ F) ∧ eval x q ≠ 0 ∧
    ∀ q' : MvPolynomial n E, aeval ξ q' = 0 → eval x q' = 0
end Defs

def faltings_coset_bound_transfer_2 : Prop :=
  ∀ G G' : ℕ → ℕ, w_arith.V.EffectiveForm_1.theta_locus_at 4 G G' → w_arith.V.EffectiveForm_1.StableLiftFamily G w_arith.V.EffectiveForm_1.Pol_100.EquivariantRadialContraction →
    w_arith.V.EffectiveForm_1.Field.coordinate_condition_of_specialization → w_arith.V.EffectiveForm_1.uniform_arithmetic_bounds_1 G (w_arith.V.EffectiveForm_1.faltings_coset_bound G) →
    effective_faltings_coset_bound_1 G' (w_arith.V.EffectiveForm_1.faltings_coset_bound G')

def intermediate_field_condition_108 : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (G : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (P : G.FieldValuedPoint K), ω.projective_chart_condition_1 o ξ → P.BaseChangeCompatibility ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    derivation_image_spanned_over_base (fun (D : Derivation E K K) a => ω.value_1 a o ξ D) (fun _ => True) →
    ∀ p q s : G.FieldValuedPoint E, P.Specialises_1 E p → P.Specialises_1 E q → P.Specialises_1 E s → P.Specialises_1 E (p - q + s)

def subfield_comparison : Prop := intermediate_field_condition_108 → ∀ A B, effective_faltings_coset_bound_1 A B → growth_comparison A B

def number_field_descent_condition_3 : Prop := ∀ A B, growth_comparison A B → effective_faltings_cosets_3

def derivation_vanishes : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (E K : Type) [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.projective_chart_condition_1 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ (s : K) (μ : Fin ω.g → E), (∀ v : Derivation E K K, v s = ∑ a, μ a • ω.value_1 a o ξ v) →
    ∀ v : Derivation E K K, v s = 0

def intermediate_field_of_derivation_constants : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ ω : HomogeneousCoefficientSystem ρ, ω.IntegralSubsetMonomials → ω.Closed_1 →
  ∀ (E K : Type) [Field E] [IsAlgClosed E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.projective_chart_condition_1 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    let w := fun (D : Derivation E K K) a => ω.value_1 a o ξ D
    derivation_image_spanned_over_base w (derivation_coordinate_condition_1 w) ∧ ∃ C : IntermediateField E K,
      (∀ D, derivation_coordinate_condition_1 w D ↔ ∀ f ∈ C, D f = 0) ∧ ∀ f, (∀ D, derivation_coordinate_condition_1 w D → D f = 0) → f ∈ C

def intermediate_number_field_condition_3 : Prop := derivation_vanishes → intermediate_field_of_derivation_constants

def subfield_derivation_condition : Prop :=
  ∀ (k : Type) [Field k] [CharZero k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.Closed_1 →
  ∀ (E C K : Type) [Field E] [Field C] [Field K] [Algebra k E] [Algebra k C] [Algebra k K] [Algebra E C]
    [Algebra E K] [Algebra C K] [IsScalarTower k E C] [IsScalarTower k E K] [IsScalarTower E C K]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.projective_chart_condition_1 o ξ → IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    (∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range) →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E), (∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value_1 a o ξ v = 0) →
    ∃ (n : ℕ) (o' : Fin (r + 1)) (y : Fin (r + 1) → C), 0 < n ∧ ω.projective_chart_condition_1 o' y ∧
      ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (∑ a, lam i a • ω.value_1 a o' y D') = n • ∑ a, lam i a • ω.value_1 a o ξ D

def intermediate_field_hypothesis_5 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ ω : HomogeneousCoefficientSystem ρ, (∀ b, ω.Λ b = ∅) →
  ∀ (E C : Type) [Field E] [Field C] [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C]
    [IsScalarTower k E C] (o : Fin (r + 1)) (y : Fin (r + 1) → C), ω.projective_chart_condition_1 o y →
    ∀ (p : ℕ) (lam : Fin p → Fin ω.g → E),
    let w := fun (D : Derivation E C C) i => ∑ a, lam i a • ω.value_1 a o y D
    (∃ D : Derivation E C C, D ≠ 0) → (∀ D, w D = 0 → D = 0) → (∀ D, derivation_coordinate_condition_1 w D → D = 0) →
    ∀ F : IntermediateField k E, FiniteDimensional k F → ¬ intermediate_field_tuple_condition F y

def integer_integrality_condition_2 : Prop := AbcStatement_1.witt_lift_valuation_condition → intermediate_field_hypothesis_5

def intermediate_field_embedding_condition_1 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), Homogeneous_1 ρ →
  ∀ (ω : HomogeneousCoefficientSystem ρ) (_ : ω.CompleteProjectiveAdditionLaws), ω.IntegralSubsetMonomials → ω.Closed_1 → (∀ b, ω.Λ b = ∅) →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.projective_chart_condition_1 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ →
    ∀ F : IntermediateField k E, FiniteDimensional k F → intermediate_field_tuple_condition F ξ →
    derivation_image_spanned_over_base (fun (D : Derivation E K K) a => ω.value_1 a o ξ D) fun _ => True

def intermediate_field_criterion_3 : Prop := intermediate_field_of_derivation_constants → subfield_derivation_condition → intermediate_field_hypothesis_5 → intermediate_field_embedding_condition_1

def intermediate_field_span_condition : Prop := intermediate_field_embedding_condition_1 → intermediate_field_condition_108 → empty_family_coset_index_condition

end Corollaries_1.LogCotangent_1
