module
public import P.ShiftedPolynomialCoeff_M60397
public import P.PlaneInterpolationBound_M82382

@[expose] public section

noncomputable section

open IntermediateFieldArithmetic Polynomial IntermediateField
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k F : Type} [Field k] [Field F] [Algebra k F]
variable {t y : F} {G : k[X][Y]} (hG : PlaneFunctionFieldPresentation t y G) (ht : valuation_tuple_condition k t)
include hG ht

theorem PlaneFunctionFieldPresentation.trace_eq_remainder_coeff (A : k[X][Y]) (j : ℕ) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A * aevalAeval t y (shifted_polynomial G j) /
      aevalAeval t y (derivative G)) = aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff j) := by
  have := hG.finite_dimensional_of_algebraic_subextension
  have := ht.2
  have h := _root_.w_arith.scalar_extension_condition_1.trace_eq_remainder_coeff hG.adjoin_plane_coordinates_eq_top
    (A.map (aeval (AdjoinSimple.gen k t) : k[X] →ₐ[k] k⟮t⟯).toRingHom) j
  rw [hG.monic_relation_over_simple_extension, polynomial_operator_map, derivative_map, ← map_modByMonic _ hG.monic, coeff_map,
    aeval_adjoin_generator, aeval_adjoin_generator, aeval_adjoin_generator] at h
  exact h

theorem PlaneFunctionFieldPresentation.trace_div_derivative_eq_remainder_coeff (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A / aevalAeval t y (derivative G)) =
      aeval (AdjoinSimple.gen k t) ((A %ₘ G).coeff (G.natDegree - 1)) := by
  have := hG.trace_eq_remainder_coeff ht A (G.natDegree - 1)
  rwa [monic_penultimate_index_eq_one hG.monic hG.nat_degree_pos_of_irreducible_dvd_monic, map_one, mul_one] at this

theorem PlaneFunctionFieldPresentation.trace_eq_remainder_coeff_1 (A : k[X][Y]) :
    Algebra.trace k⟮t⟯ F (aevalAeval t y A) =
      aeval (AdjoinSimple.gen k t) (((A * derivative G) %ₘ G).coeff (G.natDegree - 1)) := by
  rw [← hG.trace_div_derivative_eq_remainder_coeff ht, map_mul, mul_div_assoc,
    div_self (hG.derivative_ne_zero_iff.2 ht), mul_one]

end w_arith.scalar_extension_condition_1
