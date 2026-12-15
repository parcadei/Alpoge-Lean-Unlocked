import P.FactorialMemPrimeOfLogNormBound_M92172
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.PrimeIntegralityOfValuation_M82113
import P.IntermediateFieldDescent_M98796
import P.UniformPrimeMatrixOfIntegral_M31920
import P.UniformPowerMemTransformSet_M28889
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
open Matrix finite_scale_index.RankedValueSpace finite_scale_index.RankedValueSpace.MonotoneOrbitBounds finite_scale_index.RankedValueSpace.BoundedLieFiltration finite_scale_index.RankedValueSpace.K Filter
open finite_scale_index.RankedValueSpace.A hiding finsupp_weight_bound
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses)
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {n p d : ℕ} {α : transform_compatible D.n ℚ}
section
variable [Fact p.Prime] {e : RationalMatrixAlgebraConditions D C p} {P : WittCoordinateLift e} {b : transform_compatible e.s.N e.K} {γ : transform_compatible D.n (EventuallyRingHom p)}
end
variable (ty : matrix_ideal_condition_2) (nat : matrix_ideal_condition_1) (exists_congruent_lift_of_small_coordinates : ideal_matrix_condition_1) (fb : ideal_condition) (weighted_projectors_mul_inverse : growth_subalgebra.valuative_ideal_condition) (exists_bounded_degree_coefficients : automorphic_norm_condition_1) (red : RankedValueSpace.prime_integral_condition)
include ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red in
theorem interfield_of_prime_ideal_bounds (exists_theta_wronskian_bound : exists_ad_polynomial_with_fixed_space_eq_ker) (split_frame_polynomial_bound : uniform_power_mem_transform_set) (rat : siegel_generator_step_condition) (pos : exists_unique_algebraic_coordinate_data) : intermediate_field_generation := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := uniform_prime_matrix_of_integral ty nat exists_congruent_lift_of_small_coordinates fb weighted_projectors_mul_inverse exists_bounded_degree_coefficients red D C g s
  obtain ⟨c, cp, h2⟩ := split_frame_polynomial_bound D C g s
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, h3⟩ := rat D C g s
  obtain ⟨integer_ring_criterion_of_saturation, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (lie_representation_of_analytic_parametrization E bs).1).1 _ _ _ _ (lie_representation_of_analytic_parametrization E bs).2
  rw [inv_one, Matrix.one_mul, zero_free_polydisc_zero_iff] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := exists_theta_wronskian_bound D p prod_vars_is_homogeneous P.y f.1 t hd
  have gi := padic_map_pow (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (skew_adjoint_mem_fiber hk)).2
  replace hk := exists_weighted_pullback_of_prime_power hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := factorial_mem_prime_of_log_norm_bound (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := factorial_mem_prime_of_log_norm_bound (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : trdeg_of_independent_coordinate_polynomials θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = _ from
      (L.ad_rat_cast_2 _).symm, L.ad_mul_vec_eq_neg_swap, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.map_matrix_ad _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.exists_etale_factorization_1 (L.killing_det_ne_zero D.mem) e.hH.1.scaled_mul_mem_filtration f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have mul_vec_eq_zero_of_det_ne_zero : S * P.E * intermediate_field_of_polynomial_hypotheses θ = intermediate_field_of_polynomial_hypotheses θ * (S * P.E) := valuation_matrix_approximation (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (intermediate_field_of_polynomial_hypotheses θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * intermediate_field_of_polynomial_hypotheses θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show intermediate_field_of_polynomial_hypotheses θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : intermediate_field_of_polynomial_hypotheses θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_vec_eq_zero_of_det_ne_zero, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : RankedValueSpace.Eq (⟨P.y, P.a, P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E⟩ : WittCoordinateLift e) (P.exists_congruent_factor (skew_adjoint_of_hermitian_contraction p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← mul_vec_eq_zero_of_det_ne_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := exists_data_of_etale_solution u
    residue_map_eq_of_prime (matrix_reduction_of_height_bounds (Q := ⟨P.y, P.a, P.E * intermediate_field_of_polynomial_hypotheses θ * S * P.E⟩) (matrix_relation_of_eq w) (matrix_relation_of_eq w :) k (local_pair_relation.exists_root_reflection_matrix (integral_condition_of_series_eval o))) q)
  have z := E.etale_multiplicity_eq_mul st.2.2 (etale_solution_reindex_iff (etale_solution_mul_left u _) q) (MonotoneOrbitBounds.etale_solution_mul u j') (.exists_root_reflection_matrix E.v (E.K ⊤) (projective_chart_valuation_estimate u.1) _)
  rw [map_one, mul_one] at z
  have cm : arithmetic_analytic_parametrization_base_change e j * arithmetic_analytic_parametrization_base_change e j' = arithmetic_analytic_parametrization_base_change e j' * arithmetic_analytic_parametrization_base_change e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (valuation_matrix_approximation (exists_ring_realization_of_stabilizer p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (eventual_transform_mem_fiber pp.1.1)).1.2 (isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t))
      rwa [fx, show ad D.L (EventuallyRingHom p) (isa_101 p (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero t)) = _ from (B.map_matrix_ad (exists_ring_realization_of_stabilizer p) _).symm] at this))]
  rw [key, key, (hu.map (arithmetic_analytic_parametrization_base_change e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.algebraic_adjoin_of_dimension_gap e.W.subtype pp.1.2.1).1.1.1.map (arithmetic_analytic_parametrization_base_change e))).eq_iff.symm
end finite_scale_index.PadicLieComparison.auxiliary_matrix_minor
