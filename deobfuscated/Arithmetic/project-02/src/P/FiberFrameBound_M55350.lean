module
public import P.PolynomialSolutionSizeLeIterate_M89147
public import P.CompatiblePlanePresentation_M57647
public import P.UniformBasisBound_M84485
public import P.UniformBasisBound_M14239
public import P.WeightedPhaseMem_M37002
public import P.SizeModByMonicLe_M31713
import all P.WeightedPhaseMem_M37002

@[expose] public section

noncomputable section

open NumberField Polynomial
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {J : ℝ} {G : ℕ → ℕ} (hG : Num_100 G)
  {i b : ℕ}
include hG

theorem FiberLineRelation.UniformBasisBound.fiber_frame_bound {κ : Type} {L : FiberLineRelation κ F} (hL : L.UniformBasisBound (field_weight_filtration F J) (G^[i] b))
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (h_loc_20222 : L.PolynomialUnitConditions n m) {x y : K} (hxy : PlaneFunctionFieldPresentation x y L.G)
    {η : Frame F K} (hη : η.T = L.exists_geometric_bound_of_generators x) {u : K} (hu : algebraic_approximation_bound F J x y (G^[i] b) u)
    (hreg : η.plane_parametrization_condition u) : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (η.polynomial_of_adjoin_element u) ≤ G^[i + 120] b := by
  obtain ⟨P, Q, hP, hQ, h_ne_zero_368, hPQ⟩ := hu
  have h_ne_zero_496 : n ≤ G^[i] b := by
    rw [← h_loc_20222.generator_polynomial_condition.nat_degree_eq]
    exact (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.minpoly_nat_degree_le_of_size hG hL.exists_local_hypersurface_presentation
  have h_le_2459 : m ≤ G^[i] b := by
    rw [← h_loc_20222.projection_polynomial_condition.nat_degree_eq]
    exact (field_weight_filtration F J).minpoly_nat_degree_le_of_size hG hL.poly
  obtain ⟨U, D, hU, hD, hdvd, hD0⟩ := (field_weight_filtration F J).compatible_plane_presentation hG hn hm h_loc_20222.generator_polynomial_condition h_loc_20222.projection_polynomial_condition h_loc_20222.unit
    h_ne_zero_496 h_le_2459 hL.exists_local_hypersurface_presentation hQ hL.poly hL.centre hL.radius hL.polynomial_index_coefficient
  have hxy' : PlaneFunctionFieldPresentation x y (L.G.map (mapRingHom (RingHom.id F))) := by simpa using hxy
  have h_loc_2149 : aevalAeval x y (Q.map (mapRingHom (RingHom.id F))) ≠ 0 := by simpa using h_ne_zero_368
  have h_loc_14352 : D ≠ 0 := by simpa using hD0 F K (RingHom.id F) x y hxy' h_loc_2149
  have h_loc_24503 : aevalAeval x y (U * Q) = aeval (L.exists_geometric_bound_of_generators x) D := by
    obtain ⟨W, hW⟩ := hdvd
    have h := congrArg (aevalAeval x y) hW
    rw [map_sub, map_mul, map_mul, hxy.aeval_eq_zero, zero_mul, aevalAeval_C, sub_eq_zero] at h
    rw [map_mul, h, FiberLineRelation.exists_geometric_bound_of_generators, FiberLineRelation.one_or_variable_of_coordinate, aeval_comp]
  have hmul : aeval η.T D * u = aevalAeval x y (P * U) := by
    rw [hη, ← h_loc_24503, map_mul, map_mul, ← hPQ]
    ring
  have trace_bound_of_entry_bounds := Frame.polynomial_of_aeval_mul hreg D
  rw [hmul, adjoin_polynomial_of_generator h_loc_20222 hn hm hxy _ hη] at trace_bound_of_entry_bounds
  have h_loc_16544 : (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.size (P * U) ≤ G^[i + 51] b :=
    (field_weight_filtration F J).energy_gap_le_perturbed_norm_sq.mat_101 hG (hG.up hP (by omega)) hU
  have hT : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (bivariate_auxiliary_univariate_polynomial n m L.G L.π (P * U)) ≤ G^[i + 77] b :=
    (field_weight_filtration F J).adjoin_polynomial_size_le hG (hG.up h_ne_zero_496 (by omega)) (hG.up h_le_2459 (by omega))
      (hG.up hL.exists_local_hypersurface_presentation (by omega)) (hG.up hL.poly (by omega)) h_loc_16544
  have coefficient_linear_map_3 : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size (C L.ρ * X + C L.b) ≤ G^[i + 3] b :=
    (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.lev_100 hG
      ((field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.mat_101 hG (hG.up ((field_weight_filtration F J).size_const_le_iterate hG hL.radius) (by omega))
        ((field_weight_filtration F J).cubic_coordinate_le hG))
      (hG.up ((field_weight_filtration F J).size_const_le_iterate hG hL.centre) (by omega))
  have hcomp : (field_weight_filtration F J).map_pow_and_aeval_of_map_mul_right.size ((bivariate_auxiliary_univariate_polynomial n m L.G L.π (P * U)).comp (C L.ρ * X + C L.b)) ≤
      G^[i + 81] b :=
    (field_weight_filtration F J).integral_structure_iteration_bound hG hT (hG.up coefficient_linear_map_3 (by omega))
  exact hG.up (polynomial_solution_size_le_iterate hG h_loc_14352 (by rw [mul_comm]; exact trace_bound_of_entry_bounds.symm) hcomp
    (hG.up hD (by omega))) (by omega)

end w_arith.scalar_extension_condition_1
