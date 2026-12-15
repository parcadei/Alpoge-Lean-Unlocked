import P.PermutedCoordinateValuationGap_M68241

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.Z.PolynomialDifferentials_2
open Matrix Complex Filter Topology Metric finite_scale_index.L
open finite_scale_index.N (ProductFieldAutomorphism real_pair_transform_condition)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition sum_100)
open finite_scale_index.analytic_on_complex_ball.Y
open finite_scale_index.analytic_on_complex_ball.P (exists_bounded_polynomial_coefficients)
variable {D : IsHypersurfacePresentation}

theorem scaled_ball_mean_le_integral (a : D.CompactDomainData) {t : Fin a.m → ℝ} (t0 : ∀ j, 0 ≤ t j) {x : complex_coordinate_condition D.n ℝ} (hx : x ∈ D.X) {g g' : transform_compatible D.n ℝ} (bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D g)
    (ra' : differential_height_family_condition D g') (e : g' * g = 1) (ht : D.PeriodUniformization (a.complex_linear_combination_1 fun j => I * t j) x (g *ᵥ D.y₀)) (j : Fin a.m) :
    ∀ ζ ∈ ball (0 : ℂ) (t j), ∃ p, real_pair_transform_condition D (D.e2 (ζ • block_mem_lie_algebra_iff (g' *ᵥ fun i => (a.N j i : ℝ)))) D.y₀ p := fun ζ hζ => by
  have weighted_projectors_mul_inverse := zilber_pink_height_bound_holds_2
  obtain ⟨p, hp⟩ := a.pos (Pi.single j ζ + fun j => I * t j) (fun k => by
    rcases eq_or_ne k j with rfl | n
    · have := (abs_im_le_norm ζ).trans_lt (mem_ball_zero_iff.1 hζ)
      rw [Pi.add_apply, Pi.single_eq_same, add_im, I_mul_im, ofReal_re]
      linarith [neg_abs_le ζ.im]
    · rw [Pi.add_apply, Pi.single_eq_of_ne n, zero_add, I_mul_im, ofReal_re]
      exact t0 k) x hx
  have hp1 : real_pair_transform_condition D (D.e2 (a.complex_linear_combination_1 (Pi.single j ζ)) * D.e2 (a.complex_linear_combination_1 fun j => I * t j)) x p := by
    rw [← (weighted_projectors_mul_inverse D).2.1]; exact hp
  have hp2 := (action_iff_mul_action weighted_projectors_mul_inverse hx (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) ht (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _)).2 hp1
  have hp3 := (action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (product_automorphism_of_real_1 bounded_relation_complexity_of_section_coordinate.1) (real_pair_transform_of_mul_vec bounded_relation_complexity_of_section_coordinate exists_bounded_polynomial_coefficients) (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _)).1 hp2
  have h_le_3848 := (action_iff_mul_action weighted_projectors_mul_inverse exists_bounded_polynomial_coefficients (N.AnalyticDerivatives.matrix_condition_mul_1 (product_automorphism_of_coordinates weighted_projectors_mul_inverse a _) (product_automorphism_of_real_1 bounded_relation_complexity_of_section_coordinate.1)) hp3 (product_automorphism_of_real_1 ra'.1)).1 (real_pair_transform_of_mul_vec ra' hp3.1)
  have map_zeta_ratio_inv_action : a.complex_linear_combination_1 (Pi.single j ζ) = ζ • block_mem_lie_algebra_iff fun i => (a.N j i : ℝ) := by
    rw [IsHypersurfacePresentation.CompactDomainData.complex_linear_combination_1, Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
    exact congrArg _ (funext fun i => (ofReal_intCast _).symm)
  refine ⟨g' *ᵥ p, ?_⟩
  rw [complexify_mul_vec_1, ← mulVec_smul, ← map_zeta_ratio_inv_action, quadratic_embedding_mul_vec (product_automorphism_of_real_1 ra'.1) (map_of_real_mul_eq_one e)]
  exact h_le_3848

end finite_scale_index.Z.PolynomialDifferentials_2
