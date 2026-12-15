import Mathlib

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1
open Module Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def bound (g d : ℕ) : ℕ := (ack 6 (g + 9) * d) ^ ack 6 (g + 9)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def projective_point_field_condition {κ ι : Type} (X : ℕ) (S : Set (Matrix κ ι ℤ)) : Prop := S ⊆ AddSubgroup.closure {a ∈ S | ∀ i j, |a i j| ≤ X}

def scaled_ball_mean_le_integral {R : Type} [Ring R] {r : ℕ} (b : Basis (Fin r) ℤ R) : ℤ :=
  (of fun i j => LinearMap.trace ℤ R (LinearMap.mulLeft ℤ (b i * b j))).det

def Order (X : ℕ) (R : Subring (Matrix ι ι ℤ)) : Prop :=
  projective_point_field_condition X (R : Set (Matrix ι ι ℤ)) ∧ ∃ (r : ℕ) (b : Basis (Fin r) ℤ R), scaled_ball_mean_le_integral b ≠ 0 ∧ |scaled_ball_mean_le_integral b| ≤ X

def congruence_orbit_bound (j : Matrix ι ι ℝ) : LieSubalgebra ℚ (Matrix ι ι ℚ) :=
  sInf {𝔥 | j ∈ Submodule.span ℝ ((fun a : Matrix ι ι ℚ => a.map (Rat.cast : ℚ → ℝ)) '' 𝔥)}

def is_compatible_complex_structure (j : Matrix ι ι ℝ) (E : Matrix ι ι ℤ) : Prop := Eᵀ = -E ∧ (jᵀ * E.map (Int.cast : ℤ → ℝ)).PosDef

def ApproximateRootTranslations (X : ℕ) (x : LieSubalgebra ℚ (Matrix ι ι ℚ) × Matrix ι ι ℤ) : Prop :=
  projective_point_field_condition X {a | a.map (Int.cast : ℤ → ℚ) ∈ x.1} ∧ (∀ i j, |x.2 i j| ≤ X) ∧ x.2.det ≤ X

def Dua_100 {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (P : Matrix (Fin g) ι ℂ) (j : Matrix ι ι ℝ) : Prop :=
  (Function.Bijective fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∧
    (∀ z, z ∈ Λ ↔ ∃ m : ι → ℤ, z = P *ᵥ fun i => (m i : ℂ)) ∧ P * j.map Complex.ofReal = Complex.I • P

end TorsionPoints_1
