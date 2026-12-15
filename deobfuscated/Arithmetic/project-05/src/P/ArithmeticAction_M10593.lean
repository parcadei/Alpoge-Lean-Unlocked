module
public import P.ProjectiveAdditionCondition_M61995
public import P.LieSubalgebraReduction_M77372

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open NumberField MvPolynomial Pointwise

structure SmoothHomogeneousPresentation : Type 1 where
  k : Type
  [field : Field k]
  [numberField : NumberField k]
  r : ℕ
  ι : Type
  ρ : ι → MvPolynomial (Fin (r + 1)) k
  homogeneous : Homogeneous_1 ρ
  ω : HomogeneousCoefficientSystem ρ
  G : ω.CompleteProjectiveAdditionLaws
  spanning : ω.IntegralSubsetMonomials
  closed : ω.Closed_1
  E : Type
  [map_coordinate_eq_smul : Field E]
  [algebra : Algebra k E]
  [closure : IsAlgClosure k E]

attribute [instance] SmoothHomogeneousPresentation.field SmoothHomogeneousPresentation.numberField SmoothHomogeneousPresentation.map_coordinate_eq_smul SmoothHomogeneousPresentation.algebra SmoothHomogeneousPresentation.closure

def add_subgroup_condition {A : Type} [AddCommGroup A] (H : AddSubgroup A) : Prop :=
  ∀ m : ℕ, m ≠ 0 → ∀ s ∈ H, ∃ s' ∈ H, m • s' = s

def integer_polynomial_valuation_condition (F : Polynomial ℤ) : Prop :=
  ∀ j : ℕ, j ≠ 0 → ∃ (a b : Polynomial ℤ) (R : ℤ), R ≠ 0 ∧ a * F + b * (Polynomial.X ^ j - 1) = Polynomial.C R

def ramification_condition {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (q : ℕ) (τ : E ≃ₐ[k] E) :
    Prop :=
  (∀ a, a ∈ O ↔ τ a ∈ O) ∧ ∀ a ∈ O, O.valuation (τ a - a ^ q) < 1

def valuation_inertia_condition {k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) (p : ℕ) (I : Set (E ≃ₐ[k] E)) :
    Prop :=
  {γ | O.valuation (p : E) ≤ γ ∧ γ ≤ 1 ∧ ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ}.Finite

namespace SmoothHomogeneousPresentation
variable (S : SmoothHomogeneousPresentation) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def arithmeticAction_1 (τ : S.E ≃ₐ[S.k] S.E) : Module.End ℤ (S.G.FieldValuedPoint S.E) :=
  (S.G.map S.homogeneous (τ : S.E →ₐ[S.k] S.E)).toIntLinearMap

def const (K : Type) [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] :
    S.G.FieldValuedPoint S.E →+ S.G.FieldValuedPoint K :=
  S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K)

def point_derivation_coordinate (D : Derivation S.E K K) (P : S.G.FieldValuedPoint K) (a : Fin S.ω.g) : K :=
  S.G.gram_form_eq_quadratic_of_sum S.homogeneous a (D.restrictScalars S.k) P

def projective_polynomial_condition (P : S.G.FieldValuedPoint K) : Prop :=
  ∃ o ξ, S.ω.projective_chart_condition_1 o ξ ∧ P.BaseChangeCompatibility ξ ∧ IntermediateField.adjoin S.E (Set.range ξ) = ⊤

def binary_witt_polynomials (P : S.G.FieldValuedPoint K) : Set (S.G.FieldValuedPoint S.E) := {p | P.Specialises_1 S.E p}

def point_subgroup (P : S.G.FieldValuedPoint K) : AddSubgroup (S.G.FieldValuedPoint S.E) := AddAction.stabilizer (S.G.FieldValuedPoint S.E) (S.binary_witt_polynomials P)

def point_specialization_condition (A : Set (S.G.FieldValuedPoint S.E)) (δ : S.G.FieldValuedPoint K) : Prop :=
  ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → (∀ p ∈ A, aeval p.1.rep q = 0) →
    aeval δ.1.rep q = 0

def point_set_relation (P : S.G.FieldValuedPoint K) (A : Set (S.G.FieldValuedPoint S.E)) : Prop := A ⊆ S.binary_witt_polynomials P ∧ S.point_specialization_condition A P

def ThetaRelationEmbedding (P : S.G.FieldValuedPoint K) (δ : S.G.FieldValuedPoint L) : Prop :=
  ∀ lam : Fin S.ω.g → S.E,
    (∀ v : Fin S.ω.g → S.E, (∃ D, S.point_derivation_coordinate D P = fun a => algebraMap S.E K (v a)) → ∑ a, lam a * v a = 0) →
    ∀ D : Derivation S.E L L, ∑ a, lam a • S.point_derivation_coordinate D δ a = 0

def point_subgroup_condition (H₀ H : AddSubgroup (S.G.FieldValuedPoint S.E)) : Prop :=
  H₀ ≤ H ∧ (H₀.addSubgroupOf H).FiniteIndex ∧ add_subgroup_condition H₀ ∧
    ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra S.k K₀) (_ : Algebra S.E K₀) (_ : IsScalarTower S.k S.E K₀)
      (Z : S.G.FieldValuedPoint K₀), S.projective_polynomial_condition Z ∧ S.binary_witt_polynomials Z = H₀

def valuation_ring_coordinates (O : ValuationSubring S.E) (x : Fin (S.r + 1) → S.E) : Prop :=
  (∀ l, x l ∈ O) ∧ ∃ o, S.ω.Λ o = ∅ ∧ O.valuation (x o) = 1

def Integral (O : ValuationSubring S.E) (p : S.G.FieldValuedPoint S.E) : Prop := ∃ x, p.BaseChangeCompatibility x ∧ S.valuation_ring_coordinates O x

def congruent_mod_valuation (O : ValuationSubring S.E) (p q : S.G.FieldValuedPoint S.E) : Prop :=
  ∃ x y, p.BaseChangeCompatibility x ∧ q.BaseChangeCompatibility y ∧ S.valuation_ring_coordinates O x ∧ ∀ l, O.valuation (x l - y l) < 1

def iterated_derivative_bound (O : ValuationSubring S.E) : Prop :=
  (∀ j l α, algebraMap S.k S.E ((S.G.law j l).coeff α) ∈ O) ∧ S.Integral O 0 ∧
    ∀ (p q : S.G.FieldValuedPoint S.E) x y, p.BaseChangeCompatibility x → q.BaseChangeCompatibility y → S.valuation_ring_coordinates O x → S.valuation_ring_coordinates O y →
      ∃ j, S.valuation_ring_coordinates O fun l => aeval (Sum.elim x y) (S.G.law j l)

end SmoothHomogeneousPresentation
end Corollaries_1.LogCotangent_1
