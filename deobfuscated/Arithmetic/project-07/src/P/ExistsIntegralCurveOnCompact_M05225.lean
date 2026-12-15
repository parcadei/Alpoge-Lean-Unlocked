module
public import P.PrimeMatrixConditionOfSiegelGeometry_M45999
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion
open Polynomial

section Flow
variable {A : Type} [Field A] {g : ℕ}

def apply_derivation_list (D : Fin g → A → A) {m : ℕ} (a : Fin m → Fin g) (f : A) : A := (List.ofFn a).foldr (fun b x => D b x) f

def iterated_polynomial_differential (D : Fin g → A → A) (f : A) (m : ℕ) : MvPolynomial (Fin g) A :=
  MvPolynomial.C ((m.factorial : A)⁻¹) *
    ∑ a : Fin m → Fin g, (∏ i, MvPolynomial.X (a i)) * MvPolynomial.C (apply_derivation_list D a f)

def exists_integral_curve_on_compact (D : Fin g → A → A) (f : A) : PowerSeries (MvPolynomial (Fin g) A) := PowerSeries.mk (iterated_polynomial_differential D f)

def indexed_coordinate_1 (t : Fin g → A) (κ : Fin g) : A := (∏ j, ((((κ : ℕ) + 1 : ℕ) : A) - t j)) / ∏ j, (-t j)

def iterated_derivative_polynomial (D : Fin g → A → A) (f : A) (n : ℕ) : MvPolynomial (Fin g) A :=
  (Matrix.of fun i j : Fin n => iterated_polynomial_differential D f ((i : ℕ) + j + 1)).det

end Flow

section IntegralPolynomialTests
variable {k : Type} [Field k] {g : ℕ}

def directional_polynomial (v : Fin g → k) (H : MvPolynomial (Fin g) k) : (MvPolynomial (Fin g) k)[X] :=
  MvPolynomial.aeval (fun i => C (MvPolynomial.X i) + C (MvPolynomial.C (v i)) * X) H

def directional_polynomial_pair (n : ℕ) (v : Fin g → k) (H₁ H₂ : MvPolynomial (Fin g) k) : MvPolynomial (Fin g) k :=
  resultant (directional_polynomial v H₁) (directional_polynomial v H₂) n n

def paired_polynomial_family {l : ℕ} (n : ℕ) (v : Fin g → k) (H₁ : MvPolynomial (Fin g) k) (H : Fin l → MvPolynomial (Fin g) k) :
    Fin (n * l) → MvPolynomial (Fin g) k :=
  fun κ => directional_polynomial_pair n v H₁ (∑ j : Fin l, (((κ : ℕ) + 1 : ℕ) : k) ^ ((j : ℕ) + 1) • H j)

def scalar_extension_span (Ω : Type) [Field Ω] [Algebra k Ω] (W : Submodule k (Fin g → k)) : Submodule Ω (Fin g → Ω) :=
  Submodule.span Ω ((fun w : Fin g → k => fun i => algebraMap k Ω (w i)) '' (W : Set (Fin g → k)))

def invariant_under_translation (H : MvPolynomial (Fin g) k) (w : Fin g → k) : Prop :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (w i)) H = H

end IntegralPolynomialTests

end w_arith.tower_pairing_criterion
