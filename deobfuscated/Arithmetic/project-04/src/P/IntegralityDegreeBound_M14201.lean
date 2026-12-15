module
public import P.Bounded_M91216

@[expose] public section

noncomputable section
namespace IntegralPolynomials.IntegralPolynomialCoordinates
open MvPolynomial IntegralPolynomials.EffectiveForm_1
open Fintype (card)

def integrality_degree_bound (M g : ℕ) : ℕ := (M + 2) * (g + 1) ^ (M + 2)

def integrality_degree_bound_2 (M g : ℕ) : ℕ := (g + M + 3) ^ (4 * (M + 2) ^ 3)

def is_algebraic_integer : Prop := ∀ (K A ι : Type) [Field K] [Infinite K] [CommRing A] [IsDomain A] [Algebra K A] [Finite ι]
  (z : ι → A), Algebra.adjoin K (Set.range z) = ⊤ → ∃ (n : ℕ) (ψ : Fin n → A), AlgebraicIndependent K ψ ∧
    (∀ i, ψ i ∈ Submodule.span K (Set.range z)) ∧ Algebra.IsIntegral (Algebra.adjoin K (Set.range ψ)) A

def relation_coeff_weight_filtration : Prop := ∀ (K ι : Type) [Field K] [Fintype ι] (g : ℕ) (f : Option ι → MvPolynomial ι K), 0 < g →
  (∀ o, (f o).totalDegree ≤ g) → ∃ W : MvPolynomial (Option ι) K, W ≠ 0 ∧
    W.totalDegree ≤ (card ι + 1) * g ^ card ι ∧ aeval f W = 0

def homogeneous_mem_span_of_common_zeros : Prop := ∀ (K ι κ : Type) [Field K] [Infinite K] [Fintype ι] [Fintype κ] (g : ℕ)
  (f : κ → MvPolynomial ι K), (∀ i, (f i).totalDegree ≤ g) → (∀ y : ι → AlgebraicClosure K, ∃ i, aeval y (f i) ≠ 0) →
    ∃ h : κ → MvPolynomial ι K, (∀ i, (h i).totalDegree ≤ integrality_degree_bound (card ι) g) ∧ ∑ i, h i * f i = 1

def mv_polynomial_family_specialization {γ ι κ Ω : Type} [Field Ω] (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω) : Prop :=
  ∃ y : ι → Ω, ∀ i, aeval (Sum.elim c y) (Y i) = 0

def specialization_invariance : Prop := ∀ (γ ι κ Ω : Type) [Fintype ι] [Fintype κ] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (M g : ℕ)
  (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (c : γ → Ω), card ι ≤ M → (∀ i, Bounded_1 g (Y i)) →
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), Bounded_1 (integrality_degree_bound_2 M g - 1) μ ∧ aeval c μ ≠ 0 ∧
      (∀ r ∈ R, Bounded_1 (integrality_degree_bound_2 M g) r ∧ aeval c r = 0) ∧
      ∀ (Ω' : Type) [Field Ω'] [CharZero Ω'] [IsAlgClosed Ω'] (c' : γ → Ω'), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        (mv_polynomial_family_specialization Y c' ↔ mv_polynomial_family_specialization Y c)

def number_field_integrality_condition_8 : Prop := is_algebraic_integer → relation_coeff_weight_filtration → homogeneous_mem_span_of_common_zeros

def integral_number_field_condition : Prop := homogeneous_mem_span_of_common_zeros → specialization_invariance

end IntegralPolynomials.IntegralPolynomialCoordinates
