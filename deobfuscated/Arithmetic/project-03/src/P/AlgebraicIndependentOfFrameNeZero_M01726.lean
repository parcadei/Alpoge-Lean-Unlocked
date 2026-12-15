module
public import P.FrameIndexWeight_M53790
import P.DerivationMvPolynomialAeval_M99598

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.PolynomialRelations_11
open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 Fintype
open scoped Nat

variable {g M : ℕ}
theorem algebraic_independent_of_frame_ne_zero {f : Frame g M} (hf : frame_index M f ≠ 0) :
    AlgebraicIndependent ℚ fun i => relative_polynomial_of_rank (g := g) M (f i) := by
  classical
  have h_loc_2086 : w_arith.AnalyticHypotheses.holomorphic_subalgebra.complement_jacobian (fun s => theta_constant (g := g) M (f s)) ≠ 0 := by
    intro h0
    apply hf
    rw [frame_index, combine_polynomial_indices, h0, mul_zero, smul_zero]
  have hconv : Convex ℝ (complex_coordinate_domain g : Set (polynomial_grid g → ℂ)) :=
    fun x hx y hy a b ha hb hab => convex_siegel_domain_1 hx hy ha hb hab
  have hq : AlgebraicIndependent ℚ fun s => theta_constant (g := g) M (f s) :=
    (w_arith.AnalyticHypotheses.holomorphic_subalgebra.algebraic_independent_of_jacobian_ne_zero_1 hconv.isPreconnected h_loc_2086).restrictScalars
      (K := ℂ) (algebraMap ℚ ℂ).injective
  exact hq.map' (f := IsScalarTower.toAlgHom ℚ (polynomial_index_space_1 g) (relative_polynomial g))
    (IsFractionRing.injective (polynomial_index_space_1 g) (relative_polynomial g))

end w_arith.AbelianHeights_1.PolynomialRelations_11
