module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace w_arith.PolynomialMeasure_10

variable {d : ℕ}

def complex_family_size (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def integer_vector_weight_1 (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def integer_vector_transform (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / integer_vector_weight_1 x

def integer_box (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => complex_family_size x = n

def lattice_coefficient_functional (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ integer_box d n, ‖a x‖ ^ 2

open Classical in
def quartic_relation_sum (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ integer_box d n, ∑ x₂ ∈ integer_box d n, ∑ x₃ ∈ integer_box d n, ∑ x₄ ∈ integer_box d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def lattice_weight_sum (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := quartic_relation_sum d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def integral_vector_relation (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ complex_family_size (integer_vector_transform v) ≤ complex_family_size (integer_vector_transform u) ∧
    complex_family_size (integer_vector_transform w) ≤ complex_family_size (integer_vector_transform u)

end w_arith.PolynomialMeasure_10
