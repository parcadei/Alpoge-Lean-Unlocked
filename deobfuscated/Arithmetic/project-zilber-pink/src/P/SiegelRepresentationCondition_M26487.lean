import P.NatAbsMatrixMulLe_M10003
import P.SmoothMollifierCommutatorDerivBound_M66407

set_option autoImplicit false
noncomputable section
namespace ArithmeticAlgebra.IntegerMatrix
open Matrix finite_scale_index finite_scale_index.L finite_scale_index.fib_100 PolynomialMethods PolynomialMethods.K
open PolynomialMethods.multivariate_polynomial_condition_29 (height_growth_bounds_mono_1 weight_condition_mono)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : IsHypersurfacePresentation}
theorem siegel_representation_condition (l1 : SiegelGeometry.coefficientNorm_1) (exists_affine_fourth_power_repr : SiegelGeometry.exponential_coordinate_list) (pt : Sym_100.etale_solution_specialization_lift) (on : Sym_100.local_automorphism_compatibility_criterion) {k : ℕ} (l : k ≤ R) (s : ContainsSpecialLinear_1 R) :
    ∃ (G : IsHypersurfacePresentation) (ρ : complex_coordinate_condition G.n ℚ →ₗ[ℚ] SiegelGeometry.upper_half_plane_relation k ℚ) (π : _), hypersurface_coordinate_condition G ρ π ∧ HeightGrowthBounds G (A 74 R) ∧ ∀ i, IteratedIdealBounds (A 74 R) (ρ (Pi.single i 1)) := by
  obtain ⟨n, n1, L, b, h, evr_100, c1⟩ := coordinate_neighborhood.exists_bounded_symplectic_lie_basis k
  obtain ⟨y, m, π, t⟩ := coordinate_neighborhood.exists_analytic_presentation_of_integral_bracket l1 exists_affine_fourth_power_repr pt on h
  have : ScaleDominates (coordinate_row_pairing s) k 0 := ⟨l⟩
  obtain ⟨T, t0, t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ : ∃ T, ContainsSpecialLinear_1 T ∧ (k + k) * (k + k) ≤ T ∧ 2 * (k + k) ^ 4 ≤ T ∧ k + k ≤ T ∧ A 65 T ≤ A 74 R :=
    ⟨(coordinate_row_pairing s).arithmetic_function_family_of_intertwining 9, (coordinate_row_pairing s).definable_vector_combination 9, o097893 (coordinate_row_pairing s) _ 9, o097893 (coordinate_row_pairing s) _ 9, o097893 (coordinate_row_pairing s) _ 9, (Function.iterate_add_apply (ack 6) 65 9 R).ge⟩
  have c : ∀ {x : ℤ} {Z : ℕ}, x.natAbs ≤ Z → |x| ≤ Z := fun h => (Int.natCast_natAbs _).ge.trans (Int.ofNat_le.2 h)
  obtain ⟨z, o, a⟩ := multivariate_polynomial_condition_29.IntegerMatrix.exists_valuation_parameter ⟨n, L, y, m⟩ t0 ⟨n1.trans t1, fun i j l => c ((c1 i j l).trans t2)⟩
  replace a := weight_condition_mono a integral_base_of_positive_level
  replace integral_base_of_positive_level := (P.le_expanded_bound_of_level_le 65 T).trans integral_base_of_positive_level
  generalize A 74 R = Z at *
  exact ⟨⟨n, L, z, mem_homogeneous_system_1 o⟩, coordinate_neighborhood.commute_or_bounded_common_multiple ℚ b, π, ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, (congrArg (Set.BijOn π _) (orbit_eq_of_mem o)).mpr t.2.2.2.2.1, t.2.2.2.2.2⟩,
    ⟨t0.trans integral_base_of_positive_level, ⟨n1.trans (t1.trans integral_base_of_positive_level), fun i j l => c ((c1 i j l).trans (t2.trans integral_base_of_positive_level))⟩, a⟩, fun i p q =>
      (congrArg (is_dependent_over_set Z) (congrFun₂ (coordinate_neighborhood.linear_combination_single_one i) p q)).mpr (AckermannBounds_1.exists_int_eq_coordinate (c ((evr_100 i p q).trans (matrix_submodule_bound_combined.trans integral_base_of_positive_level))) (P.exists_rescaled_parameter_bounds (t0.trans integral_base_of_positive_level)))⟩
end ArithmeticAlgebra.IntegerMatrix
