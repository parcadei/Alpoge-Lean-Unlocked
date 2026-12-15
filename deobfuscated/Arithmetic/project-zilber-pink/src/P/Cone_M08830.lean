import P.CutOutInWeight_M26472

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.Q
open Matrix finite_scale_index ArithmeticMatrix MvPolynomial

def PolynomialExpressionBound {κ : Type} (R : ℕ) (P : MvPolynomial κ ℤ) : Prop := P.totalDegree ≤ R ∧ ∀ m, |P.coeff m| ≤ R
def NaturalScalarFamilyCondition (R : ℕ) (η : ℂ) : Prop := ∃ P : MvPolynomial Unit ℤ, P ≠ 0 ∧ PolynomialExpressionBound R P ∧ aeval (fun _ => η) P = 0

variable {n : ℕ} (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Λ : Subgroup (GL (Fin n) ℤ)) {κ : Type} [Fintype κ] (θ : (Fin n → ℂ) → κ → ℂ)

def con_100 (W : Set (Fin n → ℂ)) : Set (κ → ℂ) := {x | ∃ μ ∈ W, ∃ s : ℂ, s ≠ 0 ∧ x = s • θ μ}

structure ProjectiveImageCriterion (R : ℕ) : Prop where
  card : Fintype.card κ ≤ R
  form : ∀ μ₁ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, ∃ k ≤ R, ∃ (χ : κ → Fin n → ℚ) (f : κ → ArithmeticMatrix.DifferentialGeneratingSystem D μ₀ → ℂ),
    (∀ i, HeightAxioms R (χ i) ∧ ArithmeticMatrix.IsForm_1 D μ₀ Λ k (χ i) (f i)) ∧
      ∀ μ B, ArithmeticMatrix.IntegralDifferentialBasis D μ₀ μ B → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i B = s * θ μ i
  ne : 0 ∉ con_100 θ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀)
  sep : ∀ μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, ∀ μ' ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀, con_100 θ {μ} = con_100 θ {μ'} → ∃ γ ∈ Λ, μ' = γ.1.map Int.cast *ᵥ μ
  cl : ∀ V, is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Λ) V → ∃ 𝒢 : Set (MvPolynomial κ ℂ),
    V = {μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ | ∀ P ∈ 𝒢, ∀ x ∈ con_100 θ {μ}, eval x P = 0}
  eqn : ∃ ζ, NaturalScalarFamilyCondition R ζ ∧ ∃ 𝓔 𝓧 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔 ∪ 𝓧, PolynomialExpressionBound R P) ∧ con_100 θ (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) =
    {x | (∀ P ∈ 𝓔, aeval (fun o => o.elim ζ x) P = 0) ∧ ∃ P ∈ 𝓧, aeval (fun o => o.elim ζ x) P ≠ 0}

def has_bounded_height_1 (b : ℕ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ η, NaturalScalarFamilyCondition b η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, PolynomialExpressionBound b P) ∧
    S = {μ ∈ ArithmeticMatrix.prime_quotient_substitution_relations D μ₀ | ∀ P ∈ 𝓔, ∀ x ∈ con_100 θ {μ}, aeval (fun o => o.elim η x) P = 0}

def coefficient_growth_condition (c : ℕ → ℕ) : Prop := ∀ (ω : ℕ) (U : Submodule ℚ (Fin n → ℚ)), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | HeightAxioms ω x} →
    has_bounded_height_1 D μ₀ θ (c ω) {μ | ∃ γ ∈ Λ, ∃ μ' ∈ ArithmeticMatrix.exists_uniform_specialization_bounds D μ₀ U, μ = γ.1.map Int.cast *ᵥ μ'}

def degree_sequence_condition (c : ℕ → ℕ) : Prop := ∀ Γ, Λ ≤ Γ → ArithmeticMatrix.is_arithmetic_subgroup D μ₀ Γ → ∀ V b, is_admissible_matrix.Closed_1 (ArithmeticMatrix.prime_quotient_substitution_relations D μ₀) (ArithmeticMatrix.filtered_piece_le_homogeneous_image D μ₀ Γ) V →
  has_bounded_height_1 D μ₀ θ b V → {W | ideal_rank_relation D μ₀ Γ V W}.Finite ∧ {W | ideal_rank_relation D μ₀ Γ V W}.ncard ≤ c b ∧ ∀ W, ideal_rank_relation D μ₀ Γ V W → has_bounded_height_1 D μ₀ θ (c b) W

def exists_integral_lift_of_integer (s : ℕ) : ℕ := ack 26 (s + 1)

def number_field_zeta_condition : Prop := ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (N s : ℕ), μ₀ ∈ ArithmeticMatrix.homogeneous_system_of_integral_extension D → projective_point_field_condition D s → 0 < N → N ≤ s →
  ∃ (Λ : Subgroup (GL (Fin n) ℤ)) (κ : Type) (_ : Fintype κ) (θ : (Fin n → ℂ) → κ → ℂ), sta_100 D μ₀ Λ (exists_integral_lift_of_integer s) ∧
    (∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) ∧ ProjectiveImageCriterion D μ₀ Λ θ (exists_integral_lift_of_integer s) ∧
      coefficient_growth_condition D μ₀ Λ θ (fun ω => exists_integral_lift_of_integer (ω + s)) ∧ degree_sequence_condition D μ₀ Λ θ fun b => exists_integral_lift_of_integer (b + s)

end ArithmeticAlgebra.Q
