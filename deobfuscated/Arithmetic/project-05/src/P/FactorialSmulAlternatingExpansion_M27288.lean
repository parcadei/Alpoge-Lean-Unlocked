import P.ExistsNormalizedGenericPoint_M31616
import P.TranslatedFrame_M19585

open ExplicitBounds_1.ArithmeticLinearAlgebra
namespace NumberFieldEmbeddings_1

open Matrix

section
variable {L κ β ι σ : Type} [Field L] [NumberField L] [Fintype κ]

open Classical in
structure BoundedTraceDualSystem (c : ℕ) (δ ω : κ → L) : Prop where
  integral : ∀ j, IsIntegral ℤ (ω j)
  dual : ∀ j y, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ L (δ j * y) = z
  norm_le : ∀ (φ : L →+* ℂ) j, ‖φ (δ j)‖ ≤ c
  sum_eq : ∀ φ ψ : L →+* ℂ, ∑ j, φ (ω j) * ψ (δ j) = if φ = ψ then 1 else 0
  bounded : ∀ φ : L →+* ℂ, ∃ γ : κ → ℂ, (∀ j, ‖γ j‖ ≤ c) ∧
    ∀ ψ : L →+* ℂ, ∑ j, γ j * ψ (δ j) = if φ = ψ then 1 else 0

noncomputable def galois_product_coefficient (δ : κ → L) (p : β → L) (v : κ × ((L ≃ₐ[ℚ] L) → β)) : ℚ :=
  Algebra.trace ℚ L (δ v.1 * ∏ s : L ≃ₐ[ℚ] L, s (p (v.2 s)))

def factorial_smul_alternating_expansion [Fintype σ] [DecidableEq σ] (T : Matrix ι σ ℂ) (I : σ → ι) : ℂ := (T.submatrix I id).det

variable {g k : ℕ}

noncomputable def augmented_derivative_matrix_2 (ψ : ι → period_coordinate_space (Fin g) → ℂ) (a : period_coordinate_space (Fin g)) :
    Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure ComplexTorusAction.GaloisThetaForms (X : ComplexTorusAction g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → paired_residue_indices (Fin g) N → period_coordinate_space (Fin g) → ℂ
  odd_power_product_relation : ∀ s b, period_function_condition_1 X.Ω X.lattice (N ^ 2) (form s b)
  gram_form_ones_eq_zero : ∀ b a, form 1 b a = exi_109 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : matrix_parameter_space (Fin g), (a : matrix_parameter_space (Fin g) ⧸ X.lattice) ∈ X.nor_100 →
    ∃ p : paired_residue_indices (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, is_etale_polynomial_presentation i (s ∘ p) fun b =>
      form s b (geometric_differential a)

noncomputable def ComplexTorusAction.GaloisThetaForms.trace {X : ComplexTorusAction g k ⊤} {N : ℕ} {i : L →+* ℂ}
    (D : X.GaloisThetaForms N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → paired_residue_indices (Fin g) N)) (a : period_coordinate_space (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

end NumberFieldEmbeddings_1
