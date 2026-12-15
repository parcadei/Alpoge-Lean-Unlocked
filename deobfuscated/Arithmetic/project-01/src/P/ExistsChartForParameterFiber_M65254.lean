module
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.Smooth.Basic

@[expose] public section

noncomputable section

namespace w_arith.number_field_valuation_condition_1

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

variable (B) in
def exists_chart_for_parameter_fiber (y : ι → K) (c : ι) : Subalgebra B K := Algebra.adjoin B (Set.range fun a => y a / y c)

variable (B) in
def local_sq_error_cutoff_estimate (y : ι → K) (m : ℕ) : Submodule B K := Submodule.span B (Set.range y) ^ m

variable (B) in
def coordinate_tuple_condition_2 (y : ι → K) : Prop :=
  ∀ G : MvPolynomial ι B, aeval y G = 0 → ∀ m, aeval y (homogeneousComponent m G) = 0

variable (B) in
def local_ideal_condition_2 (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ b ∈ local_sq_error_cutoff_estimate B y m, (∀ c, b / y c ^ m ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule) → b ∈ I • local_sq_error_cutoff_estimate B y m

variable (B) in
def vanishing_to_order (y : ι → K) (I : Ideal B) (m : ℕ) : Prop :=
  ∀ t : ι → K, (∀ c, t c ∈ exists_chart_for_parameter_fiber B y c) →
    (∀ c c', t c - (y c' / y c) ^ m * t c' ∈ I • (exists_chart_for_parameter_fiber B y c ⊔ exists_chart_for_parameter_fiber B y c').toSubmodule) →
      ∃ b ∈ local_sq_error_cutoff_estimate B y m, ∀ c, b / y c ^ m - t c ∈ I • (exists_chart_for_parameter_fiber B y c).toSubmodule

variable (B ν g) in
structure GeneratingPointData (y : ι → K) where
  deriv : Fin g → Derivation B K K
  index_eq : ν → Fin g → K
  volume : K
  minor : (Fin g → ν) → B
  matrix_strict_bound : ∀ E, algebraMap B K (minor E) = volume * (Matrix.of fun i j => index_eq (E i) j).det
  ideal_matrix_eq : Ideal.span (Set.range minor) = ⊤
  wronskian : ∀ a b, (fun j => y b * deriv j (y a) - y a * deriv j (y b)) ∈
    Submodule.span B {v | ∃ w ∈ local_sq_error_cutoff_estimate B y 2, ∃ e, v = w • index_eq e}
  gradient : ∀ c e, y c ^ 4 • index_eq e ∈
    Submodule.span B {v | ∃ w ∈ local_sq_error_cutoff_estimate B y 2, ∃ a b, v = w • fun j => y b * deriv j (y a) - y a * deriv j (y b)}

namespace GeneratingPointData

variable {y : ι → K} (P : GeneratingPointData B ν g y)

def polynomial_list_entry (E : Fin g → ν) (i j : Fin g) : K :=
  P.volume * ((Matrix.of fun i j => P.index_eq (E i) j).updateRow i (Pi.single j 1)).det

def field (E : Fin g → ν) (i : Fin g) : Derivation B K K := ∑ j, P.polynomial_list_entry E i j • P.deriv j

def complement_jacobian (c : ι) (I : Fin g → ι) : K := P.volume * (Matrix.of fun i j => P.deriv j (y (I i) / y c)).det

def is_admissible_coordinate (c : ι) : Prop :=
  ∀ (m : ℕ) (u v : Fin m → exists_chart_for_parameter_fiber B y c), (∀ j, ∑ i, (u i : K) * P.deriv j (v i) = 0) →
    ∑ i, u i • KaehlerDifferential.D B (exists_chart_for_parameter_fiber B y c) (v i) = 0

end GeneratingPointData

end w_arith.number_field_valuation_condition_1
