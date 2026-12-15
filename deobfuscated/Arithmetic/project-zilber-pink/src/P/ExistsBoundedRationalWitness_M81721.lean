import P.ExistsHermitianQuadraticPotential_M01934
import P.ExistsFrameRepresentative_M69324
import P.ScaledBallMeanLeIntegral_M95843

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
variable {D : IsHypersurfacePresentation}

theorem exists_bounded_rational_witness (cn : analytic_on_complex_ball.smooth_continuity_condition_2) : valuative_matrix_condition_2 := fun D a => by
  obtain ⟨C, c', h1, h2⟩ := (cn D).2.2.2.2
  obtain ⟨E, inverse_matrix_relations, hE⟩ := norm_le_projection_of_ad_cube_zero (D := D)
  obtain ⟨B, constantZero_1, hB⟩ := period_vector_norm_bound a
  have valuation_det_le_of_span : ∀ y ∈ D.X, ‖D.co D.y₀ y‖ ≤ C := fun y hy => (h1 y hy).2.2.2.2
  have C0 : 0 ≤ C := (norm_nonneg _).trans (valuation_det_le_of_span _ analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients)
  refine ⟨B * (1 + D.n * C * (E * C)), fun y hy γ hγ ⟨t, t0, x, hx, ht⟩ => ?_⟩
  have mixed_anticommutator_eq_scaled_delta : 1 ≤ 1 + ‖y‖ := le_add_of_nonneg_right (norm_nonneg y)
  have K0 : 0 ≤ D.n * C * (E * C) := by positivity
  rw [mul_assoc]
  refine hB _ (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right K0) mixed_anticommutator_eq_scaled_delta) t (fun j => ⟨t0 j, ?_⟩) x hx _ ht
  rcases (t0 j).eq_or_lt with z | z
  · rw [← z]; positivity
  obtain ⟨g, g', bounded_relation_complexity_of_section_coordinate, ra', e, hg⟩ := exists_matrix_transport ht.1
  have e' := mul_eq_one_comm.1 e
  have h3 : ad D.L ℝ (g' *ᵥ fun i => (a.N j i : ℝ)) ^ 3 = 0 := by
    rw [SurjectiveParabolicLieEndomorphism.adjoint_matrix_eq ra'.1.2 e']
    exact exists_frame_representative e (by rw [analytic_on_complex_ball.Y.ad_int_cast_2, ← map_pow, pow_three', (a.adjoint_commutator_estimate j j j).2, map_zero])
  have h_le_2638 : ad D.L ℂ (block_mem_lie_algebra_iff (g' *ᵥ fun i => (a.N j i : ℝ))) ^ 3 = 0 := by
    rw [ad_complexification]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans (by rw [h3, map_zero])
  have b := (hE _ h3).trans (mul_le_mul_of_nonneg_left
    (one_le_inverse_branch_jacobian_bound valuation_det_le_of_span h_le_2638 z (scaled_ball_mean_le_integral a t0 (a.exists_finite_valuation_cover_2.2 hx) bounded_relation_complexity_of_section_coordinate ra' e' (by rw [hg]; exact ht) j)) inverse_matrix_relations.le)
  obtain ⟨i, hi⟩ := exists_coordinate_abs_ge_one γ⁻¹ (a.ind.ne_zero j)
  have r := fun i j => (h2 _ (finite_family_condition_mul (finite_family_of_inverse_lift hγ) bounded_relation_complexity_of_section_coordinate) i j).1
  have e1 : (exists_congruent_lift_of_small_coordinates ℝ γ⁻¹ * g) *ᵥ D.y₀ = y := by
    rw [← mulVec_mulVec, hg, arithmeticAction_1, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).2, one_mulVec]
  rw [e1] at r
  have k := abs_mul_vec_apply_le r (g' *ᵥ fun i => (a.N j i : ℝ)) i
  rw [mulVec_mulVec, mul_assoc _ g, e, mul_one] at k
  have mul_106 := (hi.trans k).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b (by positivity)) D.n.cast_nonneg)
  rw [show D.n * (C * (1 + ‖y‖) * (E * (C / t j))) = D.n * C * (E * C) * (1 + ‖y‖) / t j by ring, one_le_div₀ z] at mul_106
  linarith

end finite_scale_index.Z.PolynomialDifferentials_2
