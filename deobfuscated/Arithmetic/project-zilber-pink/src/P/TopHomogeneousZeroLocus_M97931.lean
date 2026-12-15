module
public import P.LinearFormsOfMatrix_M71376

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial MeasureTheory

variable {ι : Type}

def top_homogeneous_zero_locus (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def coordinate_ideal_condition (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, chart_pair_evaluation E (fun j => eval x (coord j)) (x i) = 0

def coordinate_ideal_of_trivial_locus_kernel : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ top_homogeneous_zero_locus P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      coordinate_ideal_condition P (linear_forms_of_matrix a)

def ae_trivial_kernel_on_complex_zero_locus : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d), P.IsPrime → 𝒢.BoundedIntegralFrame P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ top_homogeneous_zero_locus P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def aeval_not_mem_of_coordinate_ideal : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : SeparatingPolynomialData_1 ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.BoundedIntegralFrame P h → coordinate_ideal_condition P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def polynomial_measure_condition_4 : Prop :=
  coordinate_ideal_of_trivial_locus_kernel → ae_trivial_kernel_on_complex_zero_locus → aeval_not_mem_of_coordinate_ideal → polynomial_measure_condition_38

end w_arith.AbelianHeights_1
