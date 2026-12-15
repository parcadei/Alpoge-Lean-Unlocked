module
public import P.LabelledQuotientBound_M81804
public import P.ApproximationBoundAevalAeval_M00066
public import P.ApproximationBoundDerivSelfDiv_M23640

@[expose] public section

noncomputable section

namespace w_arith.scalar_extension_condition_1
open w_arith.V.EffectiveForm_1 NumberField Polynomial has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace ApproximateRootTranslations

variable {g d c : ℕ} {X : ApproximateRootTranslations g d} {J : ℝ} {e : Fin (dimension_degree_bound g d) → X.K}
  {la : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c + 1)} {E : X.F[X][Y]} {G : ℕ → ℕ} {i b : ℕ}
variable (hG : Num_100 G) (hg : 2 ≤ g) (hgb : g ≤ G^[i] b) (hd : d ≤ G^[i] b) (hc : c ≤ G^[i] b) (he : X.BoundedSectionGenerators J e)
  (hE : X.labelled_polynomial_condition e la E)
include hG hg hgb hd hc he hE

theorem labelled_polynomial_condition.triple_invariant_derivative_ratio {c' : ℕ} (hc' : c' ≤ G^[i] b)
    (la' : Fin 3 → Fin (dimension_degree_bound g d) → Fin (c' + 1)) :
    algebraic_approximation_bound X.F J (triple_invariant (monomial_triple e la)) (ternary_expression (monomial_triple e la)) (G^[i + 100] b)
      (rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la')) / rat_func_derivation X.F X.x (triple_invariant (monomial_triple e la))) := by
  have h_mem_2178 := hG.up (hE.power_window_endpoint_bound hG hg hgb hd hc he) (show i + 30 ≤ i + 74 by omega)
  exact hE.coordinate_data_of_field_condition.approximation_bound_normalized_deriv hG h_mem_2178 (rat_func_derivation X.F X.x)
    (hE.monomial_triple_invariant_bound hG hg hgb hd hc he hc' la')

end ApproximateRootTranslations

end w_arith.scalar_extension_condition_1
