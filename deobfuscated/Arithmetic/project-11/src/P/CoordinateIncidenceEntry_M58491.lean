import P.ConstantH_M44363
import P.NumberFieldPolynomialProperty_M87160

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds_1.PolynomialSpecialization_23
open Ari_102 w_arith w_arith.E MvPolynomial

section
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s k : ℕ}

open Classical in
def coordinate_incidence_entry (n : ℕ) (y : ι → ℤ) (w : ℕ → φ → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (pl : ℕ → φ → ι) : ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℤ
  | .inl _, _ => 0
  | .inr (.inl i), l => match l with
    | .inl m => y m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => w j f
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then y m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | .inr (.inr (i, g)), l =>
    ArithmeticGrowth.pointed_extension_substitution (s := s) (k := k) n 0 ρ (fun j f => X (pl j f)) (.inr (.inr (i, g))) l

open Classical in
def tower_exponent (n : ℕ) (e : ι → ℕ) (pl : ℕ → φ → ι) :
    ArithmeticGrowth.FieldPointFunctor ι s (ArithmeticGrowth.finite_type_polynomial_complexity_bound ι n s k) → ArithmeticGrowth.PrimeFamilyCompatibility ι κ φ s → ℕ
  | .inr (.inl i), l => match l with
    | .inl m => e m
    | .inr (.inl _) => 0
    | .inr (.inr (.inl (j, f))) => e (pl j f)
    | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then e m else 0
    | .inr (.inr (.inr (.inr _))) => 0
  | _, _ => 0

end

end ExplicitBounds_1.PolynomialSpecialization_23
