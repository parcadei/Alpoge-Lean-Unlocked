module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Polynomial
open scoped BigOperators Matrix

noncomputable section

namespace ExtendedRiemannHypothesis_1.Filter

def A : Fin 3 → ℝ := ![2 / 5, 2 / 5, 1 / 5]

def exists_bounded_projective_scaling (v : Fin 3) : ℝ := 1 - A v

def recursive_weight_bound : ℝ := (∑ v, exists_bounded_projective_scaling v * Real.log (exists_bounded_projective_scaling v) - ∑ v, A v * Real.log (A v)) / 2

def ev (x : ℝ) (v : Fin 3) : ℤ := 1 + ∑ v' ∈ Finset.univ.erase v, ⌊A v' / x⌋

def ideal_tuple_condition (x : ℝ) : ℝ := max 0 (x - ∑ v, |exists_bounded_projective_scaling v - (ev x v : ℝ) * x|) / 2

def rational_matrix_point_condition (r : ℕ) : ℕ := (r + 2).choose 3

def faithful_killing_representation : Fin 3 → Option ℤ := ![some (-1), some (-2), none]

def residue_polynomial_constant : ℝ := 14 / 25

def extract_matrix_block : ℝ := 6 / 25

def residue_bound : ℝ := 4 / 25

def ProductCoordinateModel (σ τ : ℝ) : ℝ := residue_polynomial_constant + extract_matrix_block * (σ + τ) + residue_bound * σ * τ

def det : ℝ := residue_polynomial_constant * residue_bound - extract_matrix_block ^ 2

def la (v : Fin 3) : ℝ := Real.sqrt (exists_bounded_projective_scaling v * A v)

def relation_term_value (v : Fin 3) : ℝ[X] :=
  match faithful_killing_representation v with
  | some t => Polynomial.C ((residue_polynomial_constant + extract_matrix_block * t) / la v) + Polynomial.C ((extract_matrix_block + residue_bound * t) / la v) * X
  | none => Polynomial.C (extract_matrix_block / la v) + Polynomial.C (residue_bound / la v) * X

def le_of_index_le (v : Fin 3) : ℝ[X] :=
  match faithful_killing_representation v with
  | some t => Polynomial.C (Real.sqrt det / la v) * (X - Polynomial.C (t : ℝ))
  | none => Polynomial.C (Real.sqrt det / la v)

def bivariate_real_polynomial : Polynomial (Polynomial ℝ) :=
  Polynomial.C (Polynomial.C residue_polynomial_constant + Polynomial.C extract_matrix_block * (X : ℝ[X])) +
    Polynomial.C (Polynomial.C extract_matrix_block + Polynomial.C residue_bound * (X : ℝ[X])) * (X : Polynomial (Polynomial ℝ))

def automorphy_coefficient_locus (r : ℕ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun i j => ((bivariate_real_polynomial ^ r).coeff j).coeff i

def fin_100 (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ :=
  fun k l => (Polynomial.C (Real.sqrt ((r.choose l : ℕ) : ℝ)) * relation_term_value v ^ (r - (l : ℕ)) *
    le_of_index_le v ^ (l : ℕ)).coeff k

def sd (r : ℕ) (v : Fin 3) (l : Fin (r + 1)) : ℝ :=
  Real.sqrt ((r.choose l : ℕ) : ℝ) * la v ^ (r - (l : ℕ)) * (Real.sqrt det / la v) ^ (l : ℕ)

def ApproximateQuadraticForm (r : ℕ) (y : Fin (r + 1) → ℝ) : ℝ := y ⬝ᵥ ((automorphy_coefficient_locus r)⁻¹ *ᵥ y)

def translation_matrix {R : Type*} [CommRing R] (r : ℕ) (t : R) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  fun i l => ((l : ℕ).choose i : R) * t ^ ((l : ℕ) - i)

def generator_matrix {R : Type*} [CommRing R] (r : ℕ) (v : Fin 3) : Matrix (Fin (r + 1)) (Fin (r + 1)) R :=
  match faithful_killing_representation v with
  | some t => translation_matrix r (t : R)
  | none => fun i j => if j = Fin.rev i then 1 else 0

def bilinear_map_mem_of_compatible {R : Type*} [CommRing R] {r : ℕ} (v : Fin 3) (Z : Fin (r + 1) → R) : Fin (r + 1) → R :=
  generator_matrix r v *ᵥ Z

def lift_residue_array {κ r N : ℕ} (Y : Fin κ → Fin (r + 1) → ℤ) (Ξ : Fin κ → Fin (r + 1) → ZMod N) :
    Fin κ → Fin (r + 1) → ℤ :=
  fun k l => (N : ℤ) * Y k l + ((Ξ k l).val : ℤ)

end ExtendedRiemannHypothesis_1.Filter
