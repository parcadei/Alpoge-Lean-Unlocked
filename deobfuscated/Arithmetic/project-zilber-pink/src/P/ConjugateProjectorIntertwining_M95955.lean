import P.ArithmeticAction_M57602

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix

variable {n : ℕ} (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ))

def real_span_of_rational_subspace (U : Submodule ℚ (Fin n → ℚ)) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ ((fun (x : Fin n → ℚ) (i : Fin n) => (x i : ℝ)) '' (U : Set (Fin n → ℚ)))

def RelatedMatrixImages (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Prop :=
  J ∈ prime_quotient_substitution_relations L J₀ ∧ (∀ x ∈ U, ∀ y ∈ U, ad L ℚ x *ᵥ y ∈ U) ∧ ∀ x ∈ U, (ad L ℝ J *ᵥ fun i => (x i : ℝ)) ∈ real_span_of_rational_subspace U

def conjugate_projector_intertwining (U : Submodule ℚ (Fin n → ℚ)) (J : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {y | ∃ γ ∈ Γ, ∃ y' ∈ prime_quotient_substitution_relations L J₀, y' - J ∈ real_span_of_rational_subspace U ∧ y = arithmeticAction_1 γ y'}

def real_coordinate_set_condition (S : Set (Fin n → ℝ)) : Prop := ∃ U J, RelatedMatrixImages L J₀ U J ∧ S = conjugate_projector_intertwining L J₀ Γ U J

def real_locus_dimension (W : Set (Fin n → ℝ)) : ℤ :=
  (sInf {m | ∃ S, real_coordinate_set_condition L J₀ Γ S ∧ W ⊆ S ∧ dim L J₀ Γ S = m} : ℕ) - (dim L J₀ Γ W : ℤ)

def height_comparison_2 (V W : Set (Fin n → ℝ)) : Prop :=
  matrix_domain_condition L J₀ Γ W ∧ W ⊆ V ∧
    ∀ W', matrix_domain_condition L J₀ Γ W' → W ⊂ W' → W' ⊆ V → real_locus_dimension L J₀ Γ W < real_locus_dimension L J₀ Γ W'

def half_finrank_and_least_superset_condition : Prop :=
  (∀ U J, RelatedMatrixImages L J₀ U J → matrix_domain_condition L J₀ Γ (conjugate_projector_intertwining L J₀ Γ U J) ∧ dim L J₀ Γ (conjugate_projector_intertwining L J₀ Γ U J) =
    Module.finrank ℝ ↥(real_span_of_rational_subspace U ⊓ LinearMap.range (ad L ℝ J).mulVecLin) / 2) ∧
  ∀ W, matrix_domain_condition L J₀ Γ W → ∃ S, IsLeast {S | real_coordinate_set_condition L J₀ Γ S ∧ W ⊆ S} S

def complex_curve_height_bound {κ : Type} (a : ℕ) (f : ℂ → κ → ℂ) : Prop :=
  ∀ j : Fin (a + 1) → κ, ∃ P : MvPolynomial (Fin (a + 1)) ℂ, P ≠ 0 ∧
    ∀ t ∈ Metric.ball (0 : ℂ) 1, MvPolynomial.eval (fun i => f t (j i)) P = 0

def exceptional_height_condition_2 : Prop :=
  ∀ (y : ℂ → Fin n → ℝ) (B : ℂ → DifferentialGeneratingSystem L J₀), DifferentiableOn ℂ B (Metric.ball 0 1) →
    (∀ t ∈ Metric.ball (0 : ℂ) 1, IntegralDifferentialBasis L J₀ (y t) (B t)) → (∃ t ∈ Metric.ball (0 : ℂ) 1, y t ≠ y 0) →
    ∃ S, real_coordinate_set_condition L J₀ Γ S ∧ y '' Metric.ball 0 1 ⊆ S ∧ ∀ V a, matrix_domain_condition L J₀ Γ V → y '' Metric.ball 0 1 ⊆ V →
      complex_curve_height_bound a (fun t (p : Fin n × Fin (mollify_support_and_fderiv L J₀)) => B t p.1 p.2) → dim L J₀ Γ S < a + dim L J₀ Γ V

def finite_submodule_family_for_least_supersets : Prop :=
  ∀ V, matrix_domain_condition L J₀ Γ V → ∃ 𝒰 : Set (Submodule ℚ (Fin n → ℚ)), 𝒰.Finite ∧ ∀ W, height_comparison_2 L J₀ Γ V W →
    ∃ U ∈ 𝒰, ∃ J, RelatedMatrixImages L J₀ U J ∧ IsLeast {S | real_coordinate_set_condition L J₀ Γ S ∧ W ⊆ S} (conjugate_projector_intertwining L J₀ Γ U J)

def CompatibleThresholdExtension : Prop :=
  ∀ (n : ℕ) (L : IntegralLieBracket n) (J₀ : Fin n → ℝ) (Γ : Subgroup (GL (Fin n) ℤ)), J₀ ∈ homogeneous_system_of_integral_extension L → is_arithmetic_subgroup L J₀ Γ →
    search_procedure_spec L J₀ Γ ∧ half_finrank_and_least_superset_condition L J₀ Γ ∧ exceptional_height_condition_2 L J₀ Γ ∧ finite_submodule_family_for_least_supersets L J₀ Γ

end finite_scale_index
