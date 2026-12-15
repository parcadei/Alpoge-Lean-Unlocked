module
public import P.MatrixPeriodPoint_M13652

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry MvPolynomial

def period_point_open_set_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (W : A.toOver.left.Opens), Nonempty W → ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ z ∈ V₀, ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W

def geometric_differential_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (f : A.coordinate_field_of_two_families) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.is_coordinate_pullback (A.matrix_period_point u N M) f h V

def exists_coordinate_pullback_of_density : Prop := period_point_open_set_condition → geometric_differential_condition_1

def scheme_differential_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (f f' : A.coordinate_field_of_two_families) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.is_coordinate_pullback (A.matrix_period_point u N M) f h V → A.is_coordinate_pullback (A.matrix_period_point u N M) f' h V →
      f = f'

def scheme_differential_compatibility : Prop := period_point_open_set_condition → scheme_differential_condition

def scheme_derivation_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.coordinate_field_of_two_families) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def linear_independent_coordinate_pullbacks : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.coordinate_field_of_two_families) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty → LinearIndependent F f →
      (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, c k = 0

def scheme_differential_extension : Prop :=
  linear_independent_coordinate_pullbacks → scheme_derivation_condition

def geometric_differential_condition_2 : Prop :=
  ∀ (g M : ℕ), 0 < M → 8 ∣ M → ∀ Ω : Matrix (Fin g) (Fin g) ℂ, Siegel_1 Ω →
    ∀ G H : (Fin g → ℂ) → ℂ, Differentiable ℂ G → Differentiable ℂ H → (∃ z, H z ≠ 0) →
    (∀ (m : Fin g ⊕ Fin g → ℤ) (z : Fin g → ℂ),
      G (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)) * H z =
        G z * H (z + (M : ℂ) • (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ))) →
    ∃ (P Q : MvPolynomial (Der_100 g M) ℂ) (e : ℕ), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧
      (∃ z, eval (fun c => the_102 M Ω z c) Q ≠ 0) ∧
      ∀ z, G z * eval (fun c => the_102 M Ω z c) Q = H z * eval (fun c => the_102 M Ω z c) P

def scheme_derivative_condition_1 : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ (f : A.coordinate_field_of_two_families) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (G H h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧
        Differentiable ℂ G ∧ Differentiable ℂ H ∧ IsOpen V ∧ V.Nonempty ∧
        A.is_coordinate_pullback (A.matrix_period_point u N M) f h V ∧ (∀ z ∈ V, H z ≠ 0 ∧ h z = G z / H z) ∧
        ∀ v, u (N.mulVec v) = 0 → ∀ z, G (z + (M : ℂ) • v) * H z = G z * H (z + (M : ℂ) • v)

def geometric_regularity_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    ∀ f : A.coordinate_field_of_two_families, ∃ (W : A.toOver.left.Opens) (_ : Nonempty W) (s : Γ(A.toOver.left, W))
      (G H : (Fin A.dim → ℂ) → ℂ),
      (A.toOver.left.germToFunctionField W).hom s = f ∧ Differentiable ℂ G ∧ Differentiable ℂ H ∧
      (∃ z, H z ≠ 0) ∧
      ∀ z, ⊤ ≤ (Additive.toMul (A.matrix_period_point u N M z)).left ⁻¹ᵁ W →
        H z * AbelianVariety_1.sectionValue_1 (Additive.toMul (A.matrix_period_point u N M z)).left W s = G z

def scheme_derivative_condition : Prop :=
  period_point_open_set_condition → geometric_regularity_condition → scheme_derivative_condition_1

def scheme_differentiability_condition : Prop :=
  dedekind_extension_condition_8 → geometric_differential_condition_2 → scheme_derivative_condition_1 →
    intermediate_field_condition_98

end w_arith.AbelianHeights_1
