import P.DiscriminantErrorBound_M95767
set_option autoImplicit false

namespace FieldCoordinates_2
open E291425

def Pol_100 (σ : ℕ) (a : base_field) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0

structure Data_1 (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  d : ι → ℕ
  f : ∀ i, ProjectiveEndomorphismData 1 (d i)
  x : ι → Fin 2 → base_field
  W : Set (MvPolynomial (ι × Fin 2) base_field)
  card : Fintype.card ι ≤ σ
  deg : ∀ i, 2 ≤ d i ∧ d i ≤ σ
  map : ∀ i j m, Pol_100 σ (((f i).F j).coeff m)
  point : ∀ i, x i ≠ 0 ∧ ∀ j, Pol_100 σ (x i j)
  filtered_piece_le_homogeneous_image : ∀ A ∈ W, ∀ i, ∃ m : ℕ, A.IsWeightedHomogeneous (fun p => if p.1 = i then 1 else 0) m
  eqns : ∀ A ∈ W, A.totalDegree ≤ σ ∧ ∀ m, Pol_100 σ (A.coeff m)

def Data_1.polynomial_degree_set {σ : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (D : Data_1 σ ι) : Set (ι → ℕ) :=
  {n | ∀ A ∈ D.W, MvPolynomial.eval (fun p => (D.f p.1).theta_bound_of_reduced_periods (D.x p.1) (n p.1) p.2) A = 0}

def MatrixSplittingConditions : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data_1 σ ι) (n : ℕ), ack 20 σ ≤ n →
  ((fun _ => n) ∈ D.polynomial_degree_set ↔ (fun _ => n + (ack 20 σ).factorial) ∈ D.polynomial_degree_set)

def binary_value_condition_2 : Prop := ∀ (σ : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (D : Data_1 σ ι), ∀ n ∈ D.polynomial_degree_set,
  ∃ (n₀ : ι → ℕ) (V : Finset (ι → ℕ)), (∀ i, n₀ i ≤ ack 30 σ) ∧ (∀ v ∈ V, ∀ i, v i ≤ ack 30 σ) ∧
    (∀ v ∈ V, ∀ v' ∈ V, v ≠ v' → ∀ i, v i = 0 ∨ v' i = 0) ∧ n ∈ PolynomialExtensions_1.con_100 n₀ V ∧ PolynomialExtensions_1.con_100 n₀ V ⊆ D.polynomial_degree_set

end FieldCoordinates_2
