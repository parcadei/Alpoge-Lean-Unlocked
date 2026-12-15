import P.FieldValuedPoint_M24945

section

noncomputable section

namespace ExplicitBounds_1.height_bound_with_error

open AbcStatement_1 NumberField Height Real Module MvPolynomial

def generic_point_compatibility (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure _root_.w_arith.V.AffineRatioCover.SeparatingFormFamily (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  compact_product_measure_estimate : ℕ
  valuation_monomial_lt_comparison : ℕ
  exists_chart_for_parameter_fiber : Fin compact_product_measure_estimate → Fin (P.M + 1)
  s : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin compact_product_measure_estimate → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  weighted_bottom_row_sq_pos : 0 < den
  partition : ∀ b, ∑ t with exists_chart_for_parameter_fiber t = b, generic_point_compatibility P b (r t * s t) = den
  c : Fin compact_product_measure_estimate → Fin N → Fin valuation_monomial_lt_comparison → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin compact_product_measure_estimate → Fin valuation_monomial_lt_comparison → Fin m → Fin P.n → P.K
  expand : ∀ t i, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t) * (f i / P.x (exists_chart_for_parameter_fiber t) ^ k) =
    ∑ a, generic_point_compatibility P (exists_chart_for_parameter_fiber t) (c t i a) * ∏ l, P.der_117 (u t a l)
  unit_factor_spec : ∀ t a l i, u t a l i ≠ 0 ∧
    ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * u t a l i = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p ∧
      generic_point_compatibility P (exists_chart_for_parameter_fiber t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = generic_point_compatibility P (exists_chart_for_parameter_fiber t) p'

def _root_.w_arith.V.AffineRatioCover.log_residue_norm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def _root_.w_arith.V.AffineRatioCover.finite_place_point_condition_1 (P : Pair) {F : Type} [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure _root_.w_arith.V.AffineRatioCover.PlacewiseCoordinateData {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ}
    (k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (reduction_of_canonical_height_hypotheses : FinitePlace F → Prop)
    (local_derivative : Fin m → InfinitePlace F → B) (h_arg_5162 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i,
    w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (local_derivative l w))
  finite : ∀ (w : FinitePlace F) i,
    w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (h_arg_5162 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ reduction_of_canonical_height_hypotheses w → ∀ l i, w (U (h_arg_5162 l w) i) = 1

def number_field_polynomial_bound_10 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B]
  [Fintype ι] [Fintype κ] [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F)
  (U : B → ι → F) (reduction_of_canonical_height_hypotheses : FinitePlace F → Prop) (local_derivative : Fin m → InfinitePlace F → B)
  (h_arg_5162 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 → (∀ a, J a ≠ 0) →
  (∀ a i, U a i ≠ 0) → {w | reduction_of_canonical_height_hypotheses w}.Finite →
  w_arith.V.AffineRatioCover.PlacewiseCoordinateData k R y x J U reduction_of_canonical_height_hypotheses local_derivative h_arg_5162 →
  logHeight y ≤ k * logHeight x + ∑ l, w_arith.V.adelic_height J U (local_derivative l) (h_arg_5162 l) +
    m * (∑ᶠ (w) (_ : reduction_of_canonical_height_hypotheses w), w_arith.V.AffineRatioCover.log_residue_norm w) + (m + 2) * finrank ℚ F * log R

def arithmetic_mv_polynomial_condition_1 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F]
  (y : Fin (P.M + 1) → F),
  P.projective_height_1 y = (∑ᶠ (w) (_ : w_arith.V.AffineRatioCover.finite_place_point_condition_1 P y w), w_arith.V.AffineRatioCover.log_residue_norm w) /
      finrank ℚ F ∧
    0 ≤ P.projective_height_1 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | w_arith.V.AffineRatioCover.finite_place_point_condition_1 P y w}.Finite)

end ExplicitBounds_1.height_bound_with_error
