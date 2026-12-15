import P.DifferentialGeneratingSystem_M99013

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix finite_scale_index

variable {n : ℕ} (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ))

def is_rational_affine_slice (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), ∃ μ₁ ∈ prime_quotient_substitution_relations D μ₀, (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (∀ x ∈ U, ad D.L ℂ μ₁ *ᵥ derivation_valuation_bound_mono ℂ x ∈ is_admissible_matrix.rational_span ℂ (U : Set (Fin n → ℚ))) ∧
    S = is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) {μ ∈ prime_quotient_substitution_relations D μ₀ | μ - μ₁ ∈ is_admissible_matrix.rational_span ℂ (U : Set (Fin n → ℚ))}

def exists_pullback_evaluation (μ : Fin n → ℂ) : Set (Fin n → ℂ) :=
  {μ' ∈ prime_quotient_substitution_relations D μ₀ | ∃ (U : Submodule ℚ (Fin n → ℚ)) (φ : Matrix (Fin n) (Fin n) ℚ), D.u ≤ U ∧ μ ∈ exists_uniform_specialization_bounds D μ₀ U ∧
    (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U ∧ φ *ᵥ ad D.L ℚ x *ᵥ y - ad D.L ℚ (φ *ᵥ x) *ᵥ φ *ᵥ y ∈ D.u) ∧
    (∀ s ∈ D.u, φ *ᵥ s ∈ D.u) ∧ μ' - φ.map (Rat.cast : ℚ → ℂ) *ᵥ μ ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (Fin n → ℚ))}

def complex_point_condition (a : Fin n → ℂ) (S : Set (Fin n → ℂ)) : Prop :=
  ∃ G : Submodule ℚ (Fin n ⊕ Fin n → ℚ),
    (∀ x ∈ G, ∀ y ∈ G, Sum.elim (ad D.L ℚ (x ∘ .inl) *ᵥ y ∘ .inl) (ad D.L ℚ (x ∘ .inr) *ᵥ y ∘ .inr) ∈ G) ∧
    (∀ s ∈ D.u, Sum.elim s (fun _ => 0) ∈ G ∧ Sum.elim (fun _ => 0) s ∈ G) ∧ S.Nonempty ∧
    S = is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) {μ ∈ prime_quotient_substitution_relations D μ₀ | Sum.elim a μ ∈ is_admissible_matrix.rational_span ℂ (G : Set (Fin n ⊕ Fin n → ℚ))}

def pullback_matrix_submodule_condition : Prop :=
  ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ homogeneous_system_of_integral_extension D → is_arithmetic_subgroup D μ₀ Γ → ∀ a ∈ prime_quotient_substitution_relations D μ₀,
    is_admissible_matrix.SmallParameterValuation (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (complex_point_condition D μ₀ Γ a) (Eqv D Γ) (mollify_support_and_fderiv D μ₀ - Module.finrank ℚ D.u)

def intermediate_polynomial_condition_3 : Prop :=
  ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ homogeneous_system_of_integral_extension D → is_arithmetic_subgroup D μ₀ Γ →
    ∀ V, is_admissible_matrix.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) V → {Q | Maximal (fun S => dyadic_derivation_condition D μ₀ Γ S ∧ S ⊆ V) Q}.Finite ∧
      ∀ S, dyadic_derivation_condition D μ₀ Γ S → S ⊆ V → ∃ Q, Maximal (fun S => dyadic_derivation_condition D μ₀ Γ S ∧ S ⊆ V) Q ∧ S ⊆ Q

def matrix_submodule_condition_10 : Prop :=
  ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ homogeneous_system_of_integral_extension D → is_arithmetic_subgroup D μ₀ Γ →
    ∀ V μ, is_admissible_matrix.matrix_domain_condition (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) V →
      (∀ F ∈ filtered_piece_le_homogeneous_image D μ₀ Γ, (∀ p ∈ V ∩ exists_pullback_evaluation D μ₀ μ, F p = 0) → ∀ p ∈ V, F p = 0) → is_rational_affine_slice D μ₀ Γ V

end ArithmeticMatrix
