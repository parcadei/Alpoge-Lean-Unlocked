module
public import P.MordellBoundOfLe_M09836

@[expose] public section

noncomputable section
namespace w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
open Polynomial NumberField Height Module w_arith.quadratic_field_conjugate_height_bound.Frame

def finite_place_condition_2 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : F[X]), interior_coefficients g ≠ 0 →
  number_field_polynomial_height g = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (polynomial_absolute_size v.1 g) +
    ∑ᶠ w : FinitePlace F, Real.log (polynomial_absolute_size w.1 g)

def absolute_value_condition_82 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (g : K[X]) (r r' : K),
  g.Monic → 2 ≤ g.natDegree → g.eval r = 0 → g.eval r' = 0 →
    w (r - r') ≤ 4 * polynomial_absolute_size w g ∧ (IsNonarchimedean w → w (r - r') ≤ polynomial_absolute_size w g)

def root_difference_ratio_height_bound : Prop := ∀ (L : Type) [Field L] [NumberField L] (g : L[X]) (r₁ r₂ r₃ : L), g.Monic →
  2 ≤ g.natDegree → g.eval r₁ = 0 → g.eval r₂ = 0 → g.eval r₃ = 0 → r₃ ≠ r₂ →
    logHeight₁ ((r₁ - r₂) / (r₃ - r₂)) ≤ number_field_polynomial_height g + finrank ℚ L * Real.log 4

def number_field_absolute_value_condition_55 : Prop := finite_place_condition_2 → absolute_value_condition_82 → root_difference_ratio_height_bound

def sum_infinite_place_comap_eq_finrank_mul : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  (φ : InfinitePlace F → ℝ), ∑ w : InfinitePlace L, (w.mult : ℝ) * φ (w.comap (algebraMap F L)) =
    finrank F L * ∑ v : InfinitePlace F, (v.mult : ℝ) * φ v

def finite_place_log_sup_sum_base_change : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), x ≠ 0 →
    ∑ᶠ w : FinitePlace L, Real.log (⨆ i, w (algebraMap F L (x i))) =
      finrank F L * ∑ᶠ v : FinitePlace F, Real.log (⨆ i, v (x i))

def dedekind_integrality_condition_23 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {ι : Type} [Finite ι] (x : ι → F), logHeight (fun i => algebraMap F L (x i)) = finrank F L * logHeight x

def number_field_absolute_value_bound_8 : Prop := sum_infinite_place_comap_eq_finrank_mul → finite_place_log_sup_sum_base_change → dedekind_integrality_condition_23

def polynomial_and_point_height_base_change : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
  (∀ g : F[X], number_field_polynomial_height (g.map (algebraMap F L)) = finrank F L * number_field_polynomial_height g) ∧
    ∀ (f : F[X]) (t : F), point_height (f.map (algebraMap F L)) (algebraMap F L t) = finrank F L * point_height f t

def absolute_value_height_bound_1 : Prop := dedekind_integrality_condition_23 → polynomial_and_point_height_base_change

end w_arith.quadratic_field_conjugate_height_bound.Frame.number_field_zeta_condition
