module
public import P.NumberFieldCoordinateConditions_M72609
public import P.OrderAtPlaceEqZero_M21709
public import P.DerivationCharPowEqZero_M10417

@[expose] public section

noncomputable section
namespace w_arith.scalar_extension_condition_1
open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial prime_poly_ring
open scoped WithZero Polynomial.Bivariate
variable {p : ℕ} [Fact p.Prime] {k K A α : Type} [Field k] [Field K] [Algebra k K] [CommRing A]
  [Algebra (prime_poly_ring p k) A] [CharP K p] [IsAlgClosed k] [Mie_100 k K]

namespace BivariatePolynomialData
variable {M : LocalReductionData p k K A} {E : α → A} {c : BivariatePolynomialData M E} {P : PadicComplexValuation k K}

theorem exists_lift_vanishing_at_point (c : BivariatePolynomialData M E) : ∃ φ : M.Lift, φ.compare_local_measure_profiles c.x = 0 :=
  M.exists_lift_vanishing (d := rat_func_derivation k (M.red c.x)) (by rw [rat_func_derivation_self_1 c.valuation_growth_of_transcendental]; exact one_ne_zero)

theorem Num_100.exists_plane_parametrization_lift (h : c.Num_100 P) : ∃ φ : M.Lift, M.plane_parametrization_condition E P φ := by
  obtain ⟨φ, hφ⟩ := c.exists_lift_vanishing_at_point
  exact ⟨φ, h.plane_parametrization_of_vanishing (by rw [hφ, map_zero]; exact zero_le)⟩

omit [CharP K p] in
theorem Num_100.relative_derivation_eq_zero_of_window (h : c.Num_100 P) : relative_derivation_at k (M.red c.x) P = 0 := by
  rw [valuation_expansion_eq c.valuation_growth_of_transcendental]
  exact iterated_derivative_bound.order_at_place_eq_zero h (c.monic.map _) c.valuation_bound_of_cusp_coeffs c.adjoin_eq_top_of_consecutive_orders

omit [CharP K p] in
theorem Num_100.valuation_derivation_red_eq_exp (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates) (h : c.Num_100 P) :
    P.1 (rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red c.x)) = WithZero.exp (relative_derivation_at k M.exists_valuation_adapted_coordinates P) := by
  have hf : rat_func_derivation k M.exists_valuation_adapted_coordinates (M.red c.x) ≠ 0 := (parameter_iff_derivation_ne_zero hx).1 c.valuation_growth_of_transcendental
  have h1 := DFunLike.congr_fun (relative_derivation_change hx c.valuation_growth_of_transcendental) P
  rw [Finsupp.add_apply, local_order_eq_valuation_exponent, h.relative_derivation_eq_zero_of_window] at h1
  rw [PadicComplexValuation.valuation_eq_exp_neg_valuation_exponent P hf]
  congr 1
  omega

theorem Num_100.valuation_condition_of_prime_window (hx : valuation_tuple_condition k M.exists_valuation_adapted_coordinates) (h : c.Num_100 P) : M.relative_derivation_value_attainment E P :=
  ⟨c.x, h.coordinate_mem_linear_filtration, h.valuation_derivation_red_eq_exp hx⟩

omit [CharP K p] [IsAlgClosed k] [Mie_100 k K] in
theorem prime_power_window_of_derivative (hx : P.1 (M.red c.x) ≤ 1) {U : k[X][Y]} {n : K}
    (h : aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G) * U) = n) (hn : P.1 n = 1) :
    c.Num_100 P := by
  have hy := valuation_le_one_of_monic P (c.monic.map _) c.valuation_bound_of_cusp_coeffs hx
  have hD := bivariate_evaluation_valuation_le_one P hx hy (derivative (polynomial_condition_of_prime_lift c.G))
  have hU := bivariate_evaluation_valuation_le_one P hx hy U
  have hle : P.1 n ≤ P.1 (aevalAeval (M.red c.x) (M.red c.y) (derivative (polynomial_condition_of_prime_lift c.G))) := by
    rw [← h, map_mul, map_mul]
    exact mul_le_of_le_one_right' hU
  unfold Num_100 iterated_derivative_bound
  rw [hn] at hle
  exact ⟨hx, le_antisymm hD hle⟩

end BivariatePolynomialData
end w_arith.scalar_extension_condition_1
