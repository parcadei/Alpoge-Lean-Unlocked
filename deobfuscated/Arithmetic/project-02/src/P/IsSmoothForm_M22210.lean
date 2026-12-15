import P.LocalSeriesGrowth_M40118

noncomputable section

open NumberField Height Module MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1

def IsSmoothForm_1 {R : Type} [CommRing R] (G : MvPolynomial (Fin 3) R) : Prop := ∀ (L : Type) [Field L] (ρ : R →+* L)
  (x : Fin 3 → L), G.eval₂ ρ x = 0 → (∀ i, (pderiv i G).eval₂ ρ x = 0) → x = 0

def smooth_plane_curve_height_bound (δ r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (G : MvPolynomial (Fin 3) F) (x : Fin 3 → F), G.IsHomogeneous δ → IsSmoothForm_1 G → eval x G = 0 →
    (δ - 3 : ℝ) * logHeight x ≤ (3 * (δ - 1) ^ 2 - 1 + ε) * logHeight (fun m : G.support => G.coeff m) +
      (1 + ε) * Real.log |(NumberField.discr F : ℝ)| + B

def number_field_polynomial_condition_25 : Prop := ∀ δ r : ℕ, 3 ≤ δ → ∀ ε > (0 : ℝ), ∃ B : ℝ, smooth_plane_curve_height_bound δ r ε B

def smooth_form_coordinate_polynomial_condition : Prop := ∀ s δ : ℕ, 3 ≤ δ → δ ≤ s → smooth_plane_curve_height_bound δ s (1 / (s + 1)) (ack 20 (s + 5))

def iterated_derivative_bounds_outside_finite_set : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g →
  laurent_genus_condition g A → {w : FinitePlace F | ¬ GoodReduction_1 g A w.1}.Finite

end w_arith.PolynomialLinearAlgebra_1
