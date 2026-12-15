import P.LiftCompatibilityOfIntertwining_M03893
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
import P.EventualPrimeDeterminantBound_M09601
import P.BoundedCoeffFamilyTransfer_M09274
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A RankedValueSpace.BoundedLieFiltration IsHypersurfacePresentation
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L N d k : ℕ} {α β : transform_compatible D.n ℚ} {y y' : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e}
  {κ κ' : transform_compatible D.n (EventuallyRingHom p)}
section
variable {a a' : OrthogonalParitySystem e L} {ξ coordinate_values Γ}
variable (exists_bounded_degree_coefficients : automorphic_norm_condition_1) {φ : a.R →+* a.R} (l : integral_matrix_polynomial_bound.Lift a φ) {x : a.R →+* e.W}
include exists_bounded_degree_coefficients l
end
variable {a a' : OrthogonalParitySystem e 3} {φ : a.R →+* a.R} (h3 : 3 < p) (hδ : WeightedPullbackData D D p e.δ ∧ permutation_support_condition e.w D e.δ) (m : a ∈ e.𝒜 3) (l : integral_matrix_polynomial_bound.Lift a φ)
  (f : integral_matrix_polynomial_bound.RingBifiltration (e.Φ a φ))
include h3 hδ m l f
variable (not_countable_image_ball : finite_scale_index.E.UnitRatioConditions D) (m' : a' ∈ e.𝒜 3)
include not_countable_image_ball m'
omit h3 hδ m l f not_countable_image_ball m' in
theorem valuation_bound_of_trace_sum (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (exists_generators_and_derivations : exists_compatible_level_operators) (definable_coordinate_bounds : valued_polynomial_hypothesis_1) (ring_condition_of_adic_hypotheses : valuation_polynomial_compatibility) (scale_dominates_trace_sum_mul : polynomial_valuation_hypothesis) : prime_power_conjugation_condition := fun D 𝒞 g s => by
  obtain ⟨c1, _, definable_coordinate_bounds⟩ := definable_coordinate_bounds D 𝒞 g s
  obtain ⟨c2, -, ring_condition_of_adic_hypotheses⟩ := ring_condition_of_adic_hypotheses D 𝒞 g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, scale_dominates_trace_sum_mul⟩ := scale_dominates_trace_sum_mul D 𝒞 g s
  obtain ⟨integer_ring_criterion_of_saturation, -, K⟩ := local_ideal_estimate (weighted_basis_reduction (MonotoneOrbitBounds.eventual_prime_determinant_bound ty nat exists_congruent_lift_of_small_coordinates)) D 𝒞 g s
  refine ⟨c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, fun p _ e u l N α g_of_lefschetz_and_symmetric_operators => ?_⟩
  have c := Nat.coprime_one_left p
  have one : int_102 D p 1 := ⟨1, c, orbit_approximation_even_scale⟩
  replace K : MonotoneOrbitBounds.PrimeAdicLiftingHypotheses p e.H e.μ ⊤ := K p e u (by omega)
  obtain ⟨E₀, ⟨F, -, -, exists_unique_adic_variable_lift, -⟩, definable_coordinate_bounds⟩ := definable_coordinate_bounds p e u (by omega)
  replace ring_condition_of_adic_hypotheses := ring_condition_of_adic_hypotheses p e u (by omega) 1 c
  obtain ⟨ev, _, -, _, -, _, -, _, _, _, _, -, _, -, hα, -, _, _, o₁, h_arg_6607, -⟩ := id g_of_lefschetz_and_symmetric_operators
  replace scale_dominates_trace_sum_mul := scale_dominates_trace_sum_mul p e u (by omega) N α D.y₀ 1 1 α g_of_lefschetz_and_symmetric_operators one one (by simp) hα 1 c
  have not_countable_image_ball := (exists_generators_and_derivations D _ s e.exi_138).1
  obtain ⟨-, P, -, h_loc_12472, -⟩ := exists_bounded_degree_coefficients.2 p e.toLoc
  obtain ⟨a₀, m₀, x₀, F₀, u₀⟩ := e.integral_matrix_bound_data.cover 1 (trdeg_of_independent_coordinate_polynomials 1 D.y₀) c (by rw [trace_one_ne_zero_of_finite_extension]; exact integral_condition_of_series_eval o₁)
  obtain ⟨φ₀, l₀⟩ := MonotoneOrbitBounds.exists_lift_of_mem e m₀
  obtain ⟨a, m, -, -, ξ, φ, -, ⟨E, o⟩, -, l, f⟩ := e.integral_matrix_bound_data.can _ a₀ m₀ φ₀ x₀ _ F₀ l₀ u₀ (e.integral_matrix_bound_data.hs _ a₀ m₀ φ₀ 1 1 x₀ F₀ l₀ c orbit_approximation_even_scale u₀)
  obtain ⟨a₁, m₁, x₁, F₁, u₁⟩ := e.integral_matrix_bound_data.cover 1 (trdeg_of_independent_coordinate_polynomials α (trdeg_of_independent_coordinate_polynomials 1 D.y₀)) c (by rw [trace_one_ne_zero_of_finite_extension]; exact integral_condition_of_series_eval h_arg_6607)
  obtain ⟨φ₁, l₁⟩ := MonotoneOrbitBounds.exists_lift_of_mem e m₁
  obtain ⟨U, x, x', Γ, fa, z, -, -, rfl, -⟩ := scale_dominates_trace_sum_mul a m a₁ m₁ ξ x₁ E F₁ o u₁
  obtain ⟨a', m', -, -, coordinate_values, φ', -, ⟨E', o'⟩, -, l', f'⟩ := e.integral_matrix_bound_data.can _ a₁ m₁ φ₁ _ _ F₁ l₁ u₁ (by
    rw [← det_eq_weight_two_minor, RingHom.comp_apply, ← polynomial_expression_map]
    exact ((ring_condition_of_adic_hypotheses a m a₁ m₁ N _ U x x' Γ fa).2.2.2.1 φ₁ l₁).map _)
  obtain ⟨U, x, x', Γ, fa, z, bounded_complexity_polynomial_locus, rfl, rfl, t⟩ := scale_dominates_trace_sum_mul a m a' m' ξ coordinate_values E E' o o'
  obtain ⟨zero_free_polydisc_iff_ring_bifiltration, h_loc_19674, cm, -, off, -⟩ := ring_condition_of_adic_hypotheses a m a' m' N _ U x x' Γ fa
  have coordinate_mul_j_mem_adjoin : (e.ι.comp z).comp U.j = e.ι := congrArg e.ι.comp bounded_complexity_polynomial_locus
  obtain ⟨_, _, v, t'⟩ := off _ coordinate_mul_j_mem_adjoin
  obtain ⟨w, ε, k, h_loc_22067, h_loc_16105, -, h_arg_8412⟩ := definable_coordinate_bounds 1 c a m 1 _ E one o
  obtain rfl : z.comp x = w := RingHom.ext fun r => loc_embedding_injective e.toLoc (RingHom.congr_fun k r)
  obtain ⟨h, b⟩ := orthogonal_relation_expansion exists_bounded_degree_coefficients l K m f fun G b => bifiltration_of_compatible h_loc_22067.1 h_loc_16105 (ring_bifiltration_diagonal_1 _) (h_arg_8412 G b)
  obtain ⟨h', b'⟩ := orthogonal_relation_expansion exists_bounded_degree_coefficients l' K m' f' (x := z.comp x') fun G b' => ring_bifiltration_of_mul_right (induced_homology_map h_loc_19674 z) (IsRegular.of_ne_zero fun n => by
    obtain ⟨t1, -, _, _, -, q, t⟩ := t
    exact (abs_val_eq_one_of_valuation_eq_one q t1 t).ne_zero (((exists_bounded_integer_scaling e).map_det (Γ.map z)).symm.trans (by rw [n, map_zero])))
    ((show G * _ = _ from cm _ _ z _ G P h_loc_12472 b b') ▸ exists_leibniz_correction (induced_homology_map (induced_homology_map h_loc_19674 z) _) (induced_homology_map (image_kernel_factorizations.1 f) _))
  exact ⟨pow_ratio_bounds_of_mul_eq not_countable_image_ball t t' v, prod_ratio_le_of_pointwise_le K.hp.2 exists_unique_adic_variable_lift.del m l f not_countable_image_ball m' (matrix_congruent_of_equiv prod_vars_is_homogeneous ev) t fun r k => by
    have := val_map_ring_hom (e.ι.comp z) U.j x x' Γ r
    rw [coordinate_mul_j_mem_adjoin] at this
    rw [← this, eq_zero_of_forall_pow_dvd U.pad fun i => zero_free_polydisc_iff_ring_bifiltration i r fun α y _ _ _ o t => k α y _ _ _ o t ▸ dvd_zero _, map_zero],
    lift_compatibility_of_intertwining K.hp.2 exists_unique_adic_variable_lift.del m l f not_countable_image_ball m' exists_bounded_degree_coefficients l' f' t h h' (cm _ _ z _ _ P h_loc_12472 b b')⟩
end finite_scale_index.period_coordinate_list.block_matrix_data
