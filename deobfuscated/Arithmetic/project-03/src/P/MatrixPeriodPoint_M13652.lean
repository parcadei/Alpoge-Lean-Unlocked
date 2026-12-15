module
public import P.DedekindFieldCondition_M12422
public import P.DedekindExtensionCondition_M65650
public import P.TwistedThetaEvaluation_M92227

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open CategoryTheory AlgebraicGeometry NumberField Module MvPolynomial

def theta_coordinate_of_period_matrix {g M : ℕ} (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Der_100 g M)
    (z : Fin g → ℂ) : ℂ :=
  the_102 M τ z c / the_102 M τ z (standard_derivation_conditions hM)

namespace AbelianVariety_1

variable {F : Type} [Field F]

def period_matrix_compatibility_3 (A : AbelianVariety_1 F) {σ : F →+* ℂ} {U : A.toOver.left.Opens}
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) : Prop :=
  AbelianExponentialMap t u ∧ N.det ≠ 0 ∧
    ∀ v, u (N.mulVec v) = 0 ↔ ∃ m : Fin A.dim ⊕ Fin A.dim → ℤ,
      v = (Matrix.fromCols Ω 1).mulVec fun j => (m j : ℂ)

def matrix_period_point (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n : ℕ} (u : (Fin n → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin n) (Fin n) ℂ) (M : ℕ) (z : Fin n → ℂ) : A.poi_100 σ :=
  u (N.mulVec ((M : ℂ)⁻¹ • z))

def is_coordinate_pullback (A : AbelianVariety_1 F) {σ : F →+* ℂ} {n : ℕ} (ψ : (Fin n → ℂ) → A.poi_100 σ)
    (f : A.coordinate_field_of_two_families) (h : (Fin n → ℂ) → ℂ) (V : Set (Fin n → ℂ)) : Prop :=
  ∃ (U : A.toOver.left.Opens) (_ : Nonempty U) (s : Γ(A.toOver.left, U)),
    (A.toOver.left.germToFunctionField U).hom s = f ∧
    ∀ z ∈ V, ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ U ∧
      h z = sectionValue_1 (Additive.toMul (ψ z)).left U s

end AbelianVariety_1

def period_uniformization_condition : Prop :=
  ∀ (F : Type) [Field F] (A : AbelianVariety_1 F) (σ : F →+* ℂ) (U : A.toOver.left.Opens)
    (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
    (N : Matrix (Fin A.dim) (Fin A.dim) ℂ) (M : ℕ), 0 < M → AbelianVariety_1.AbelianExponentialMap t u →
    N.det ≠ 0 →
    (∀ (f : A.coordinate_field_of_two_families) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
        DifferentiableOn ℂ h V ∧ A.is_coordinate_pullback (A.matrix_period_point u N M) f h V) ∧
    (∀ (f f' : A.coordinate_field_of_two_families) (h : (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V →
      V.Nonempty → A.is_coordinate_pullback (A.matrix_period_point u N M) f h V → A.is_coordinate_pullback (A.matrix_period_point u N M) f' h V →
      f = f') ∧
    ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.coordinate_field_of_two_families) (h : Fin n → (Fin A.dim → ℂ) → ℂ)
      (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) →
      (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) → (∀ z ∈ V, ∑ k, c k * h k z = 0) →
      ∀ k, f k = 0

def period_point_number_field_extension_condition : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel_1 Ω → A.period_matrix_compatibility_3 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Der_100 A.dim M → L), i.comp (algebraMap K L) = σ →
      embedded_coordinate_condition i (theta_value_at_level M Ω) y → A.galois_fixes_torsion_over_embedding (4 * M ^ 2) j →
    ∀ c : Der_100 A.dim M, ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.coordinate_field_of_two_families),
      ∀ V₀ : Set (Fin A.dim → ℂ), IsOpen V₀ → V₀.Nonempty →
      ∃ (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), V ⊆ V₀ ∧ IsOpen V ∧ V.Nonempty ∧
      (∀ k, A.is_coordinate_pullback (A.matrix_period_point u N M) (f k) (h k) V) ∧
      ∀ z ∈ V, theta_coordinate_of_period_matrix hM Ω c z = ∑ k, i (a k) * h k z

def intermediate_field_condition_98 : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ)
      (U : A.toOver.left.Opens) (t : Fin A.dim → Γ(A.toOver.left, U))
      (u : (Fin A.dim → ℂ) →+ A.poi_100 σ) (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel_1 Ω →
      A.period_matrix_compatibility_3 t u N Ω →
    ∀ (f : A.coordinate_field_of_two_families) (V₀ : Set (Fin A.dim → ℂ)), IsOpen V₀ → V₀.Nonempty →
      ∃ (P Q : MvPolynomial (Der_100 A.dim M) ℂ) (e : ℕ) (h : (Fin A.dim → ℂ) → ℂ)
        (V : Set (Fin A.dim → ℂ)), P.IsHomogeneous e ∧ Q.IsHomogeneous e ∧ V ⊆ V₀ ∧
      IsOpen V ∧ V.Nonempty ∧ A.is_coordinate_pullback (A.matrix_period_point u N M) f h V ∧
      ∀ z ∈ V, eval (fun c => the_102 M Ω z c) Q ≠ 0 ∧
        h z = eval (fun c => the_102 M Ω z c) P / eval (fun c => the_102 M Ω z c) Q

def period_evaluation_compositum_of_uniformization : Prop :=
  dedekind_extension_condition_8 → number_field_integrality_condition_6 → period_variable_not_mem_relation_ideal → period_uniformization_condition →
    period_point_number_field_extension_condition → intermediate_field_condition_98 → integral_coordinate_mem_base_field_range →
    dedekind_field_domain_condition

def theta_period_matrix_criterion : Prop :=
  ∀ (M : ℕ), 0 < M → 8 ∣ M →
    ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K] (A : AbelianVariety_1 K)
      (σ : K →+* ℂ) (Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ) (U : A.toOver.left.Opens)
      (t : Fin A.dim → Γ(A.toOver.left, U)) (u : (Fin A.dim → ℂ) →+ A.poi_100 σ)
      (N : Matrix (Fin A.dim) (Fin A.dim) ℂ), Siegel_1 Ω → A.period_matrix_compatibility_3 t u N Ω →
    ∀ (L : Type) [Field L] [NumberField L] [Algebra K L] (j : L →ₐ[K] AlgebraicClosure ℚ)
      (i : L →+* ℂ) (y : Der_100 A.dim M → L), i.comp (algebraMap K L) = σ →
      embedded_coordinate_condition i (theta_value_at_level M Ω) y → A.galois_fixes_torsion_over_embedding (4 * M ^ 2) j →
      period_relation_ideal_base_change L i Ω M

def period_matrix_condition_of_uniformization : Prop :=
  dedekind_extension_condition_8 → arithmetic_lattice_condition_1 → period_uniformization_condition → period_point_number_field_extension_condition →
    integral_coordinate_mem_base_field_range → theta_period_matrix_criterion

end w_arith.AbelianHeights_1
