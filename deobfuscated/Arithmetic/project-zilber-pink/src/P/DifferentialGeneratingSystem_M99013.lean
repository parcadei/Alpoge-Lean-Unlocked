import P.ArithmeticAction_M57602
import P.Closed_M31213

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix
open Matrix Complex finite_scale_index

variable {n : ℕ}

def derivation_valuation_bound_mono (R : Type) [Field R] (x : Fin n → ℚ) : Fin n → R := fun i => (x i : R)

def transfer_invariant_valuation_predicate (L : IntegralLieBracket n) (w : Fin n → ℚ) (R : Type) [Field R] (k : ℕ) : Set (Fin n → R) :=
  {x | ad L R (derivation_valuation_bound_mono R w) *ᵥ x = (k : R) • x}

structure ApproximateRootTranslations (n : ℕ) where
  L : IntegralLieBracket n
  w : Fin n → ℚ
  u : Submodule ℚ (Fin n → ℚ)
  deg : ad L ℚ w * (ad L ℚ w - 1) * (ad L ℚ w - 2) = 0
  exists_common_valuation_denominator : ∀ x ∈ transfer_invariant_valuation_predicate L w ℚ 0, x ⬝ᵥ scaled_mul_mem_filtration L ℚ *ᵥ w = 0 → ∀ s ∈ transfer_invariant_valuation_predicate L w ℚ 2, ad L ℚ x *ᵥ s = 0
  low : (u : Set (Fin n → ℚ)) ⊆ transfer_invariant_valuation_predicate L w ℚ 2

variable (D : ApproximateRootTranslations n)

def PrincipalPartBasis (J : Fin n → ℝ) : Prop :=
  J ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 0 ∧
  (∀ x ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 0, (ad D.L ℝ J ^ 3) *ᵥ x = -(ad D.L ℝ J *ᵥ x) ∧ (x ≠ 0 → x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w = 0 →
    x ⬝ᵥ (scaled_mul_mem_filtration D.L ℝ * (1 + (2 : ℝ) • ad D.L ℝ J ^ 2)) *ᵥ x < 0)) ∧
  (∃ χ : Fin n → ℝ, ∀ v ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 1, ((4 : ℝ) • ad D.L ℝ J ^ 2) *ᵥ v = -v ∧
    (v ≠ 0 → 0 < χ ⬝ᵥ ad D.L ℝ v *ᵥ ad D.L ℝ J *ᵥ v)) ∧
  ∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 2, ad D.L ℝ J *ᵥ s = 0

def homogeneous_system_of_integral_extension : Set (Fin n → ℂ) :=
  {μ | ∃ J v s, PrincipalPartBasis D J ∧ v ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 1 ∧ s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2 ∧
    μ = ((1 + ad D.L ℂ s) * (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal) *ᵥ
      fun i => -I * J i - D.w i / 2}

variable (μ₀ : Fin n → ℂ)

def prime_quotient_substitution_relations : Set (Fin n → ℂ) := connectedComponentIn (homogeneous_system_of_integral_extension D) μ₀

def mollify_support_and_fderiv : ℕ := n - (ad D.L ℂ μ₀ + 1).rank

abbrev DifferentialGeneratingSystem := Fin n → Fin (mollify_support_and_fderiv D μ₀) → ℂ

def IntegralDifferentialBasis (μ : Fin n → ℂ) (B : DifferentialGeneratingSystem D μ₀) : Prop :=
  μ ∈ prime_quotient_substitution_relations D μ₀ ∧ (ad D.L ℂ μ)ᵀ * Matrix.of B = -Matrix.of B ∧ (Matrix.of B).rank = mollify_support_and_fderiv D μ₀

def real_matrix_condition (a : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  a.det ≠ 0 ∧ (∀ x, a * ad D.L ℝ x = ad D.L ℝ (a *ᵥ x) * a) ∧ (∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℝ 2, a *ᵥ s = s) ∧
    (fun μ => a.map ofReal *ᵥ μ) '' prime_quotient_substitution_relations D μ₀ = prime_quotient_substitution_relations D μ₀

def is_arithmetic_subgroup (Γ : Subgroup (GL (Fin n) ℤ)) : Prop :=
  (∀ γ ∈ Γ, real_matrix_condition D μ₀ (γ.1.map (Int.cast : ℤ → ℝ))) ∧ ∃ T : Set (GL (Fin n) ℤ), T.Finite ∧
    ∀ γ : GL (Fin n) ℤ, real_matrix_condition D μ₀ (γ.1.map (Int.cast : ℤ → ℝ)) → ∃ t ∈ T, t⁻¹ * γ ∈ Γ

variable (Γ : Subgroup (GL (Fin n) ℤ))

structure IsForm_1 (k : ℕ) (χ : Fin n → ℚ) (f : DifferentialGeneratingSystem D μ₀ → ℂ) : Prop where
  holo : AnalyticOn ℂ f {B | ∃ μ, IntegralDifferentialBasis D μ₀ μ B}
  wt : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ∀ g : Matrix (Fin (mollify_support_and_fderiv D μ₀)) (Fin (mollify_support_and_fderiv D μ₀)) ℂ, g.det ≠ 0 →
    f (Matrix.of B * g) * g.det ^ k = f B
  inv : ∀ γ ∈ Γ, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → f ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * Matrix.of B) = f B
  index : ∀ s ∈ transfer_invariant_valuation_predicate D.L D.w ℂ 2, ∀ μ B, IntegralDifferentialBasis D μ₀ μ B →
    f ((1 + ad D.L ℂ s)ᵀ * Matrix.of B) = is_admissible_matrix.eval_product_coeff_relation (derivation_valuation_bound_mono ℂ χ ⬝ᵥ s) * f B
  bdd : ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → ∃ C : ℝ, ∀ a, real_matrix_condition D μ₀ a → ‖f ((a.map ofReal)ᵀ * Matrix.of B)‖ ≤ C

def filtered_piece_le_homogeneous_image : Set ((Fin n → ℂ) → ℂ) :=
  {F | ∃ (k : ℕ) (s : Finset (Fin n → ℚ)) (f : (Fin n → ℚ) → DifferentialGeneratingSystem D μ₀ → ℂ),
    (∀ χ ∈ s, IsForm_1 D μ₀ Γ k χ (f χ) ∧ ∀ χ' ∈ s, ∀ x ∈ D.u, χ ⬝ᵥ x = χ' ⬝ᵥ x) ∧
      ∀ μ B, IntegralDifferentialBasis D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ s, f χ B = 0)}

def Eqv (μ μ' : Fin n → ℂ) : Prop := ∃ γ ∈ Γ, ∃ s ∈ is_admissible_matrix.rational_span ℂ (D.u : Set (Fin n → ℚ)),
  μ' = (γ.1.map (Int.cast : ℤ → ℂ) * (1 + ad D.L ℂ s)) *ᵥ μ

def exists_uniform_specialization_bounds (U : Submodule ℚ (Fin n → ℚ)) : Set (Fin n → ℂ) :=
  {μ ∈ prime_quotient_substitution_relations D μ₀ | μ ∈ is_admissible_matrix.rational_span ℂ (U : Set (Fin n → ℚ))}

def dyadic_derivation_condition (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Submodule ℚ (Fin n → ℚ), (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) ∧ D.u ≤ U ∧
    (exists_uniform_specialization_bounds D μ₀ U).Nonempty ∧ S = is_admissible_matrix.exists_bounded_galois_extension (Eqv D Γ) (exists_uniform_specialization_bounds D μ₀ U)

def matrix_differential_hypothesis_1 : Prop :=
  ∀ (n : ℕ) (D : ApproximateRootTranslations n) (μ₀ : Fin n → ℂ) (Γ : Subgroup (GL (Fin n) ℤ)), μ₀ ∈ homogeneous_system_of_integral_extension D → is_arithmetic_subgroup D μ₀ Γ →
    is_admissible_matrix.SmallParameterValuation (prime_quotient_substitution_relations D μ₀) (filtered_piece_le_homogeneous_image D μ₀ Γ) (dyadic_derivation_condition D μ₀ Γ) (Eqv D Γ) (mollify_support_and_fderiv D μ₀ - Module.finrank ℚ D.u)

end ArithmeticMatrix
