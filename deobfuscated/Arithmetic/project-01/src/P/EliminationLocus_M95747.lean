module
public import P.LinearFormsOfMatrix_M71376

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def elimination_locus (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, chart_pair_evaluation (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def normalized_coordinate_vector [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def exists_nonzero_eliminant_of_not_mem : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.exists_embedding_tensor_retraction x) N = 0

def normalized_elimination_locus_relation : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ elimination_locus coord E N, x i₀ ≠ p i₀ → eval (normalized_coordinate_vector b p i₀ x) R = 0

def ae_linear_forms_separate_of_relations : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (normalized_coordinate_vector b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (linear_forms_of_matrix a j) = eval p (linear_forms_of_matrix a j)) →
      x = p

def ae_linear_forms_separate_elimination_locus : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ elimination_locus coord E N,
      (∀ j, eval x (linear_forms_of_matrix a j) = eval p (linear_forms_of_matrix a j)) → x = p

def polynomial_measure_condition_37 : Prop :=
  ae_linear_forms_separate_of_relations → normalized_elimination_locus_relation →
    ae_linear_forms_separate_elimination_locus

def polynomial_measure_condition_3 : Prop :=
  exists_nonzero_eliminant_of_not_mem → ae_linear_forms_separate_elimination_locus → ae_coordinate_fiber_zero_unique

end w_arith.AbelianHeights_1
