import P.ExistsEquivariantPeriodAction_M47078
import P.RationalMatrixBound_M01284
import P.ExistsAuxiliaryOfOrbitApproximation_M55780
import P.ContDiffClmApplyOfContDiff_M44430

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K is_dependent_over_set Matrix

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

noncomputable def augmented_derivative_matrix_2 (ψ : ι → V (Fin g) → ℂ) (a : V (Fin g)) : Matrix ι (Option (Fin g)) ℂ :=
  of fun l j => j.elim (ψ l a) fun n => deriv (fun s : ℝ => ψ l (a + s • (0, Pi.single n 1))) 0

structure ComplexTorusAction.GaloisThetaForms (X : ComplexTorusAction g k ⊤) (N : ℕ) (i : L →+* ℂ) where
  form : (L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N → V (Fin g) → ℂ
  odd_power_product_relation : ∀ s b, period_function_condition_1 X.Ω X.lattice (N ^ 2) (form s b)
  gram_form_ones_eq_zero : ∀ b a, form 1 b a = exi_109 N X.Ω ((N : ℝ) • a) b
  value : ∀ a : auxiliary_index_type (Fin g), (a : auxiliary_index_type (Fin g) ⧸ X.lattice) ∈ X.nor_100 →
    ∃ p : FiniteRelationWitnesses (Fin g) N → L, ∀ s : L ≃ₐ[ℚ] L, is_etale_polynomial_presentation i (s ∘ p) fun b => form s b (chain_of_injective_reindexing a)

noncomputable def ComplexTorusAction.GaloisThetaForms.trace {X : ComplexTorusAction g k ⊤} {N : ℕ} {i : L →+* ℂ} (D : X.GaloisThetaForms N i)
    (δ : κ → L) (v : κ × ((L ≃ₐ[ℚ] L) → FiniteRelationWitnesses (Fin g) N)) (a : V (Fin g)) : ℂ :=
  ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * ∏ s, D.form (u * s) (v.2 s) a

end

def alternating_expansion_integral_degree_bound (d : ℕ) : ℕ := 2 * (d + 1) ^ 2 * (d + 1).factorial

def integral_degree_bound_7 (g k N : ℕ) : ℕ := ((2 * (N ^ 2 * k ^ 2) ^ 2 * k) ^ (2 * g)).factorial

def integral_degree_bound_of_estimates (e : ℕ → ℕ) (n r : ℕ) : ℕ := NumberFieldPolynomials_6.bound e (n * (n + 2) ^ n + r * n + r + n + 1)

def alternating_expansion_bound (n : ℕ) : ℕ := (n * (n + 2) ^ n + 1) * (n * ((n + 2) ^ n * ((n + 2) ^ n + n))) + 1

end NumberFieldEmbeddings_1
