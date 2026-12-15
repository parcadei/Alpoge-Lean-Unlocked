module
public import P.DerivationRankConditions_M93282

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex MvPolynomial

variable {g : ℕ}

def theta_lattice_summand_1 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def complex_of_integer_vector (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def theta_transformation_law_2 (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + complex_of_integer_vector m) = f z ∧
      f (z + τ *ᵥ complex_of_integer_vector m) =
        exp (-(Real.pi * I * a * (complex_of_integer_vector m ⬝ᵥ τ *ᵥ complex_of_integer_vector m)) -
          2 * Real.pi * I * a * (complex_of_integer_vector m ⬝ᵥ z)) * f z

def intermediate_field_span (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, theta_transformation_law_2 a τ f ∧ theta_transformation_law_2 b τ h ∧ F = f * h}

def theta_lattice_term_1 (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def siegel_matrix_transform (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def period_matrix_action (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def siegel_transform (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  siegel_matrix_transform γ τ * (period_matrix_action γ τ)⁻¹

def period_matrix_bound_2 (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def upper_triangular_deformation (τ : Matrix (Fin g) (Fin g) ℂ) (t : upper_triangular_indices g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • upper_triangular_basis_matrix p

def period_coordinate_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Der_100 g M → ℂ :=
  fun c => theta_value_at_level M τ c

def derivation_coordinate_locus (g M : ℕ) : Set (Der_100 g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel_1 τ ∧ ∃ s : ℂ, x = s • period_coordinate_value M τ}

def theta_relation_ideal (g M : ℕ) : Ideal (MvPolynomial (Der_100 g M) ℂ) :=
  vanishingIdeal ℂ (derivation_coordinate_locus g M)

def theta_index_condition (M : ℕ) (c : Der_100 g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def characteristic_multiindices (M : ℕ) (c : Der_100 g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def admissible_rank_indices (M : ℕ) (T : Finset (Der_100 g M)) : Prop :=
  (∀ c ∈ T, theta_index_condition M c) ∧
    Set.BijOn (characteristic_multiindices M) (T : Set (Der_100 g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def rank_condition_polynomial_1 {M : ℕ} (T : Finset (Der_100 g M)) : MvPolynomial (Der_100 g M) ℂ :=
  ∏ c ∈ T, X c

def chart_pair_evaluation {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure SeparatingPolynomialData_1 (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  scaled_ball_mean_le_integral : MvPolynomial (Fin d) ℂ
  auxiliary_variable_polynomial_transform : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace SeparatingPolynomialData_1

variable {ι : Type} {d : ℕ} (𝒢 : SeparatingPolynomialData_1 ι d)

def exists_embedding_tensor_retraction (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def BoundedIntegralFrame (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.scaled_ball_mean_le_integral ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation E (𝒢.exists_embedding_tensor_retraction x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation 𝒢.eqn (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.exists_embedding_tensor_retraction x) 𝒢.scaled_ball_mean_le_integral * x i = chart_pair_evaluation (𝒢.auxiliary_variable_polynomial_transform i) (𝒢.exists_embedding_tensor_retraction x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.scaled_ball_mean_le_integral ≠ 0 → chart_pair_evaluation 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.exists_embedding_tensor_retraction x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.scaled_ball_mean_le_integral ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end SeparatingPolynomialData_1

end w_arith.AbelianHeights_1
