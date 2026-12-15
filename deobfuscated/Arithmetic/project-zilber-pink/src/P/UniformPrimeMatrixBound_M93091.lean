import P.GOfLefschetzAndSymmetricOperators_M54323
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ExistsUniqueAlgebraicCoordinateData_M58312
import P.PrimeIntegrality_M69771
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.T
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.BoundedLieFiltration MonotoneOrbitBounds K A MvPowerSeries
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses AnalyticLocalSection)
open multivariate_polynomial_analytic_hypothesis (Ari_100 CommonFormallyEtaleHypersurfaceChart pairing_condition_of_abs_det_le)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {p d M M' B : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P Q Q' : WittCoordinateLift e} {y y' : complex_coordinate_condition D.n ℝ} {F F' : OrthogonalTripotentDecomposition e}
  {a a' k k' : transform_compatible D.n (EventuallyRingHom p)} {α : transform_compatible D.n ℚ} {c c' : AnalyticLocalSection e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : transform_compatible e.s.N ℂ}
  {j Y : transform_compatible e.s.N e.w.V} {Z : complex_coordinate_condition e.s.N e.w.V} {z : complex_coordinate_condition e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace ProjectiveLatticeEmbedding
variable (E : ProjectiveLatticeEmbedding e)
include E
end ProjectiveLatticeEmbedding
variable (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.prime_integral_condition) (lx : zero_free_polydisc_criterion)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx
theorem uniform_prime_matrix_bound : uniform_prime_matrix_condition_1 (h_arg_2719 := (PolynomialMethods.Y.arithmetic_function_family_of_intertwining 14)) (Sₜ := PolynomialMethods.Y.BoundedCoefficientFamily.top) fun e _ => ProjectiveLatticeEmbedding e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c2, -, h2⟩ := prime_integrality ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem ring_condition_of_valuation_extension (etale_multiplicity_eq_mul : substitution_valuation_extension_condition) : differential_valuation_and_theta_ratio := fun D C g s => (uniform_prime_matrix_bound ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s).projective_point_condition_mono fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).exists_etale_chart_auxiliary etale_multiplicity_eq_mul L u co⟩
theorem prime_ideal_comparison : exists_unique_algebraic_coordinate_data := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_bound ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => exists_arithmetic_action_factorization E.binary_cubic_covariant_holds L r, fun Q s _ => exists_lie_data_of_compatible_valuations E.binary_cubic_covariant_holds L r s,
    fun _ _ _ _ _ => exists_transformed_factorization E.binary_cubic_covariant_holds L.2.1 r⟩, fun P h affine_lie_morphism_of_torsion_fixed => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_mem_matrix_set, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id affine_lie_morphism_of_torsion_fixed
  have a : valuation_transform_condition e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (zero_free_polydisc_iff_bifiltration lx (etale_solution_reindex_iff u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_aeval_matrix a _).1).2 (induced_homology_map f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_common_annihilating_polynomial s
  rw [pow_one]
  have t := cont_diff_at_transformed_operator t p
  obtain ⟨x', Y, -, y, -, f'⟩ := o097893 (E.K ⊤) (projective_chart_valuation_estimate u.1) E.complex_coordinate_components x (siegel_arithmetic_action_mul (exists_det_one_parameters E.g_of_lefschetz_and_symmetric_operators (ad_neg_cube_eq_zero t) fun _ _ => trivial) a) (dvd_entry_of_weight_lt f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.affine_lie_morphism_of_torsion_fixed t affine_lie_morphism_of_torsion_fixed s, fun _ => E.lift_unique_of_jacobian t affine_lie_morphism_of_torsion_fixed s⟩⟩
end finite_scale_index.PadicLieComparison.T
