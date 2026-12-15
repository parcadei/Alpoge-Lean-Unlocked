import P.LaurentSeriesSmulEqMul_M45309

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1
open HahnSeries (single)

variable {R : Type} [CommRing R] {g : ℕ}

def BoundedFiltration (S : Set R) (y : R⸨X⸩) : Prop := ∀ n, y.coeff n ∈ S

def laurent_coeff_condition (S : Set R) (k M : ℕ) (y : R⸨X⸩) : Prop := ∀ w : ℕ, w ≤ M → y.coeff ((w : ℤ) - k) ∈ S

def small (g : ℕ) : ℕ := ((4 * g + 2) ^ 4).factorial

def bounded_triple (g : ℕ) (S : Finset ℕ) : Prop := S.card = g ∧ ∀ i ∈ S, 1 ≤ i ∧ i < 2 * g

def FixedPairDecomposition.laurent_finite_functional (C : FixedPairDecomposition R g) (Φ : R⸨X⸩ → R⸨X⸩) (S : Finset ℕ) : R :=
  (Matrix.of fun a b : Fin g => (Φ (C.f (Nat.nth (· ∉ C.card_mul_error_le) a))).coeff (-(Nat.nth (· ∉ S) b : ℤ))).det

def matrix_local_bound (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) : Prop := MvPolynomial.aeval ![y, z] F = 0 ∧
  ∀ m ∈ (F - MvPolynomial.X 1 ^ a + MvPolynomial.X 0 ^ b).support, m 0 * a + m 1 * b < a * b

def filtered_submodule_condition (g : ℕ) (A : Subalgebra R R⸨X⸩) (y : ℕ → R⸨X⸩) : Prop := y (2 * g) = single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), y j ∈ A ∧ laurent_series_condition j (y j)

def unique_laurent_map_of_uniformizer : Prop := ∀ (R : Type) [CommRing R] (μ : Rˣ) (u : R⸨X⸩), u.coeff 1 = μ → (∀ n < 1, u.coeff n = 0) →
  ∃! Φ, has_unit_multiplier μ Φ ∧ Φ (single 1 1) = u

def mv_polynomial_absolute_value_condition_2 : Prop := ∀ (R : Type) [CommRing R], has_unit_multiplier (1 : Rˣ) AlgEquiv.refl ∧ ∀ μ : Rˣ,
  (∃ Φ, has_unit_multiplier μ Φ ∧ ∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧ ∀ Φ, has_unit_multiplier μ Φ → has_unit_multiplier μ⁻¹ Φ.symm ∧
    (∀ ν Ψ, has_unit_multiplier ν Ψ → has_unit_multiplier (μ * ν) (Φ.trans Ψ)) ∧
    (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), ∃ Φ', has_unit_multiplier (Units.map (ρ : R →* R') μ) Φ' ∧
      ∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) ∧
    ∀ I : Ideal R, BoundedFiltration I (Φ (single 1 1) - single 1 1) → ∀ y, BoundedFiltration I (Φ y - y) ∧
      BoundedFiltration (I ^ 2 : Ideal R) (Φ y - y - (Φ (single 1 1) - single 1 1) * LaurentSeries.derivative R y)

def LocalPeriodChart : Prop := ∀ (R : Type) [CommRing R] (a : ℕ) (y : R⸨X⸩), 0 < a → IsUnit (a : R) → laurent_series_condition a y →
  ∃! Φ, has_unit_multiplier 1 Φ ∧ Φ y = single (-(a : ℤ)) 1

def absolute_polynomial_bound : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g), C.theta_value_entry_nonvanishing →
  (∀ y : R⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l) ∧ (∀ j ≥ 2 * g, laurent_series_condition j (C.f j)) ∧
  (∀ C' : FixedPairDecomposition R g, C'.theta_value_entry_nonvanishing → C'.card_mul_error_le = C.card_mul_error_le → C'.ring = C.ring → C' = C) ∧
  C.ring = Algebra.adjoin R (C.f '' Set.Iic (4 * g + 1)) ∧
  (∀ μ : Rˣ, ∃ C' Φ, C'.theta_value_entry_nonvanishing ∧ C.ScaleHierarchy μ C' ∧ C.OrderedFamilyIso C' μ Φ ∧ (∀ y n, (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n) ∧
    C'.exists_section_derivative_matrix = C.exists_section_derivative_matrix ∧ (C.RelatedMatrixImages → C'.RelatedMatrixImages) ∧ (C.BlockNormalForm → C'.BlockNormalForm)) ∧
  (∀ (R' : Type) [CommRing R'] (ρ : R →+* R'), (C.map ρ).theta_value_entry_nonvanishing ∧ (C.map ρ).exists_section_derivative_matrix = ρ C.exists_section_derivative_matrix ∧
    (C.RelatedMatrixImages → (C.map ρ).RelatedMatrixImages) ∧ (∀ y ∈ C.ring, y.map ρ ∈ (C.map ρ).ring) ∧
    ∀ C' μ Φ Φ', C'.theta_value_entry_nonvanishing → C.OrderedFamilyIso C' μ Φ → has_unit_multiplier (Units.map (ρ : R →* R') μ) Φ' →
      (∀ y : R⸨X⸩, Φ' (y.map ρ) = (Φ y).map ρ) → (C.map ρ).OrderedFamilyIso (C'.map ρ) (Units.map (ρ : R →* R') μ) Φ') ∧
  ∀ (R₀ : Type) [CommRing R₀] (ρ : R₀ →+* R), Function.Injective ρ → (∀ j w, C.c j w ∈ ρ.range) →
    ∃ C₀ : FixedPairDecomposition R₀ g, C₀.theta_value_entry_nonvanishing ∧ C₀.map ρ = C ∧ (C.RelatedMatrixImages → C₀.RelatedMatrixImages) ∧ (C.BlockNormalForm → C₀.BlockNormalForm)

def PhasedCongruenceEquiv : Prop := ∀ (R : Type) [CommRing R] (g : ℕ) (C : FixedPairDecomposition R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) (S : Finset ℕ),
  C.theta_value_entry_nonvanishing → has_unit_multiplier μ Φ → bounded_triple g S → (IsUnit (C.laurent_finite_functional Φ S) ↔ ∃ C' : FixedPairDecomposition R g, C'.theta_value_entry_nonvanishing ∧ C'.card_mul_error_le = S ∧ C.OrderedFamilyIso C' μ Φ)

def multivariate_abs_estimate : Prop := ∀ (K : Type) [Field K] (g : ℕ) (A : Subalgebra K K⸨X⸩),
  ((∀ f ∈ A, f.order ≤ 0) → {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g →
    ∃ C : FixedPairDecomposition K g, C.theta_value_entry_nonvanishing ∧ C.BlockNormalForm ∧ C.ring = A) ∧
  ∀ C : FixedPairDecomposition K g, C.theta_value_entry_nonvanishing → C.ring = A → (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g ∧
    ∀ (a : ℕ) (y : A), laurent_series_condition a y.1 → 0 < a → Module.Finite (Algebra.adjoin K {y}) A ∧
      Module.finrank (Algebra.adjoin K {y}) A = a

def polynomial_absolute_value_bound : Prop := ∀ (R : Type) [CommRing R] (a b : ℕ) (y z : R⸨X⸩), 0 < a → 0 < b → a.Coprime b → laurent_series_condition a y →
  laurent_series_condition b z → (∀ F F', matrix_local_bound a b y z F → matrix_local_bound a b y z F' → F = F') ∧
  (∀ F (S : Subring R), matrix_local_bound a b y z F → laurent_coeff_condition S a (a * b) y → laurent_coeff_condition S b (a * b) z → ∀ m, F.coeff m ∈ S) ∧
  (∀ F G, matrix_local_bound a b y z F → MvPolynomial.aeval ![y, z] G = 0 → F ∣ G) ∧
  ∀ (g : ℕ) (C : FixedPairDecomposition R g), IsDomain R → C.theta_value_entry_nonvanishing → y ∈ C.ring → z ∈ C.ring → ∃ F, matrix_local_bound a b y z F

def Pair : Prop := ∀ (R : Type) [CommRing R] (S : Subring R) (a b : ℕ) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R),
  0 < a → IsUnit (a : S) → laurent_series_condition a y → laurent_series_condition b z → matrix_local_bound a b y z F → (∀ m, F.coeff m ∈ S) → BoundedFiltration S y →
    BoundedFiltration S z

def laurent_coeff_absolute_value_bounds : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (a b : ℕ) (y z : E⸨X⸩)
  (F : MvPolynomial (Fin 2) E) (B : ℝ), 0 < a → 0 < b → a.Coprime b → laurent_series_condition a y → laurent_series_condition b z →
  matrix_local_bound a b y z F → 0 < B → (∀ w : ℕ, v (y.coeff ((w : ℤ) - a)) ≤ B ^ w) →
  (∀ w ≤ a * b, v (z.coeff ((w : ℤ) - b)) ≤ B ^ w) → ∀ w : ℕ,
    (1 ≤ v a → v (z.coeff ((w : ℤ) - b)) ≤ (B * 2 ^ 2 ^ (a * b + 5)) ^ w) ∧
    (IsNonarchimedean v → v (z.coeff ((w : ℤ) - b)) * v a ^ (2 * w) ≤ B ^ w)

def Generate_1 : Prop := ∀ (R : Type) [CommRing R] [IsDomain R] (S : Subring R) (g : ℕ) (C : FixedPairDecomposition R g), 0 < g →
  IsUnit (small g : S) → C.theta_value_entry_nonvanishing →
  (∀ y, filtered_submodule_condition g C.ring y → (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), laurent_coeff_condition S j ((4 * g + 2) ^ 2) (y j)) →
    (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), BoundedFiltration S (y j)) ∧ ∀ h ∈ C.ring, (∀ n < -(2 * g : ℤ), h.coeff n = 0) →
      laurent_coeff_condition S (2 * g) (2 * g * (2 * g + 1)) h → BoundedFiltration S h) ∧
  (C.RelatedMatrixImages → (∀ p ∈ bounded_standard_monomials g, C.c p.1 p.2 ∈ S) → ∀ j w, C.c j w ∈ S)

def gap_basis_coeff_abs_bounds : Prop := ∀ (E : Type) [Field E] [CharZero E] (v : AbsoluteValue E ℝ) (g : ℕ) (C : FixedPairDecomposition E g), 0 < g →
  C.theta_value_entry_nonvanishing → C.RelatedMatrixImages → (∀ p ∈ standard_monomials g, v (C.c p.1 p.2) ≤ 1) → ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ,
    ((∀ a : ℕ, 0 < a → 1 ≤ v a) → v (C.c j w) ≤ (2 ^ 2 ^ (4 * g + 4) ^ 2) ^ w) ∧
    (IsNonarchimedean v → v (C.c j w) * v (small g) ^ (2 * w) ≤ 1)

end w_arith.PolynomialLinearAlgebra_1.Genus_1
