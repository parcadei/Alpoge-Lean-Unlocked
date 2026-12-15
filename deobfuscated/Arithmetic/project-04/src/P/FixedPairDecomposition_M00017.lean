import Mathlib

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1

structure FixedPairDecomposition (R : Type) [CommRing R] (g : ℕ) where
  card_mul_error_le : Finset ℕ
  f : ℕ → R⸨X⸩

namespace FixedPairDecomposition
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : FixedPairDecomposition R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure theta_value_entry_nonvanishing : Prop where
  card : C.card_mul_error_le.card = g
  range : ∀ i ∈ C.card_mul_error_le, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.card_mul_error_le, C.f j = 0
  exists_optimal_coeff_minor : ∀ j ∉ C.card_mul_error_le, ∀ i ∉ C.card_mul_error_le, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : FixedPairDecomposition R' g := ⟨C.card_mul_error_le, fun j => (C.f j).map ρ⟩

def ScaleHierarchy (μ : Rˣ) (C' : FixedPairDecomposition R g) : Prop := C'.card_mul_error_le = C.card_mul_error_le ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def BlockNormalForm : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.card_mul_error_le.sup id

def RelatedMatrixImages : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.card_mul_error_le → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def conjugate_dual_list_criterion (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def exists_section_derivative_matrix : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.card_mul_error_le} => C.conjugate_dual_list_criterion C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end FixedPairDecomposition

variable {R : Type} [CommRing R] {g : ℕ}

def laurent_series_condition (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def has_unit_multiplier (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def FixedPairDecomposition.OrderedFamilyIso (C C' : FixedPairDecomposition R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  has_unit_multiplier μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def FixedPairDecomposition.CoprimeTripleSequence (C : FixedPairDecomposition R g) : Prop := ∃ T : R⸨X⸩, laurent_series_condition 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def bounded_standard_monomials (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def standard_monomials (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end w_arith.PolynomialLinearAlgebra_1.Genus_1
