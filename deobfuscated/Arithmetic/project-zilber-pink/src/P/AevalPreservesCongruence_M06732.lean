import P.Closed_M14332

set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.OrthogonalCoordinateConditions
open Matrix Complex
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {m : ℕ} (Q : Matrix (Fin m) (Fin m) ℤ) (X : Set (Fin m → ℂ)) (Γ : Subgroup (GL (Fin m) ℤ))

def smooth_bilinear_compact_bound (z w : Fin m → ℂ) : ℂ := z ⬝ᵥ Q.map (Int.cast : ℤ → ℂ) *ᵥ w

def zmod_linear_independence_condition : Prop := ∃ (P : Matrix (Fin m) (Fin m) ℚ) (d : Fin m → ℚ), P.det ≠ 0 ∧
  Pᵀ * Q.map (Int.cast : ℤ → ℚ) * P = diagonal d ∧ ∀ i, if i.1 < 2 then d i < 0 else 0 < d i

def con_100 : Set (Fin m → ℂ) := {z | smooth_bilinear_compact_bound Q z z = 0 ∧ (smooth_bilinear_compact_bound Q z (star z)).re < 0}

def aeval_preserves_congruence (γ : GL (Fin m) ℤ) (z : Fin m → ℂ) : Fin m → ℂ := γ.1.map (Int.cast : ℤ → ℂ) *ᵥ z

def subobject_family_relation (γ : GL (Fin m) ℤ) : Prop := γ.1ᵀ * Q * γ.1 = Q ∧ aeval_preserves_congruence γ '' X = X

def is_arithmetic_subgroup : Prop :=
  (∀ γ ∈ Γ, subobject_family_relation Q X γ) ∧ ∃ F : Finset (GL (Fin m) ℤ), ∀ γ, subobject_family_relation Q X γ → ∃ γ' ∈ F, γ'⁻¹ * γ ∈ Γ

def matrix_subgroup_condition : Prop :=
  (∀ γ ∈ Γ, subobject_family_relation Q X γ) ∧ ∃ N : ℕ, 0 < N ∧ ∀ γ, subobject_family_relation Q X γ → (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ

structure IsForm_1 (k : ℕ) (F : (Fin m → ℂ) → ℂ) : Prop where
  holo : DifferentiableOn ℂ F X
  hom : ∀ t : ℂ, t ≠ 0 → ∀ z ∈ X, t ^ k * F (t • z) = F z
  inv : ∀ γ ∈ Γ, ∀ z ∈ X, F (aeval_preserves_congruence γ z) = F z
  finrank_span_aeval_le : ∃ (C : ℝ) (N : ℕ), ∀ z ∈ X, smooth_bilinear_compact_bound Q z (star z) = -1 → ‖F z‖ ≤ C * ‖z‖ ^ N

def filtered_piece_le_homogeneous_image : Set ((Fin m → ℂ) → ℂ) := {F | ∃ k, IsForm_1 Q X Γ k F}

def complex_vector_matrix_condition (z : Fin m → ℂ) (A : Matrix (Fin m) (Fin m) ℝ) : Prop :=
  A.map ofReal *ᵥ z = I • z ∧ ∀ v : Fin m → ℝ, smooth_bilinear_compact_bound Q z (fun i => v i) = 0 → A *ᵥ v = 0

def exists_uniform_specialization_bounds (𝔨 : LieSubalgebra ℚ (Matrix (Fin m) (Fin m) ℚ)) : Set (Fin m → ℂ) :=
  {z ∈ X | ∃ A ∈ Submodule.span ℝ ((fun A : Matrix (Fin m) (Fin m) ℚ => A.map (Rat.cast : ℚ → ℝ)) ''
    (𝔨 : Set (Matrix (Fin m) (Fin m) ℚ))), complex_vector_matrix_condition Q z A}

def Eqv (z z' : Fin m → ℂ) : Prop := ∃ γ ∈ Γ, ∃ t : ℂ, t ≠ 0 ∧ z' = t • aeval_preserves_congruence γ z

def dyadic_derivation_condition (S : Set (Fin m → ℂ)) : Prop :=
  ∃ 𝔨, (exists_uniform_specialization_bounds Q X 𝔨).Nonempty ∧ S = exists_bounded_galois_extension (Eqv Γ) (exists_uniform_specialization_bounds Q X 𝔨)

def matrix_differential_hypothesis_1 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), zmod_linear_independence_condition Q → ∀ z₀ ∈ con_100 Q, ∀ X, X = connectedComponentIn (con_100 Q) z₀ →
    ∀ Γ, is_arithmetic_subgroup Q X Γ → SmallParameterValuation X (filtered_piece_le_homogeneous_image Q X Γ) (dyadic_derivation_condition Q X Γ) (Eqv Γ) n

def matrix_differential_condition_14 : Prop :=
  ∀ (n : ℕ) (Q : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ), zmod_linear_independence_condition Q → ∀ z₀ ∈ con_100 Q, ∀ X, X = connectedComponentIn (con_100 Q) z₀ →
    ∀ Γ, matrix_subgroup_condition Q X Γ → SmallParameterValuation X (filtered_piece_le_homogeneous_image Q X Γ) (dyadic_derivation_condition Q X Γ) (Eqv Γ) n

end differential_continuity_condition.OrthogonalCoordinateConditions
