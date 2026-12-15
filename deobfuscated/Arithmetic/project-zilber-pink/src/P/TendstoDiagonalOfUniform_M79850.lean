import P.PermutedCoordinateValuationGap_M68241
import P.ExistsUniformValuationBoundOfIsAlgebra_M42191
import P.HomIntertwinesAd_M13423

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace finite_scale_index.Z.canonical_transform
open Matrix Filter Topology Metric finite_scale_index.H
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open finite_scale_index.analytic_on_complex_ball (differential_height_family_condition)

theorem theta_family_height_pos {D : IsHypersurfacePresentation} {κ : Type} [Fintype κ] {θ : complex_coordinate_condition D.n ℝ → κ → ℂ} {𝒯 M y} (b : D.Base M θ 𝒯) (h : y ∈ D.X) :
    0 < theta_family_height D θ 𝒯 y := by
  obtain ⟨T, m, n⟩ := b.model.exists_bounded_eliminant_of_invariant_family y h
  exact Finset.sum_pos' (fun _ _ => by positivity) ⟨T, m, Finset.prod_pos fun i a => div_pos
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 n i a)) (norm_pos_iff.2 (b.model.ne y h))⟩
theorem tendsto_diagonal_of_uniform (dep : polynomial_condition_over_number_field) (weighted_norm_sq_invariant : chart_jacobian_lower_bound) : normalized_witness_ratio_conditions := fun D κ _ θ 𝒯 k b f c v₁ h i m => by
  obtain ⟨ε, e, ε0, weighted_norm_sq_invariant⟩ := weighted_norm_sq_invariant D κ θ 𝒯 k b f c v₁ h
  obtain ⟨n, analytic_bound_of_sum⟩ := finite_analytic_principle i c.N
  obtain ⟨q, a, q0, a0, dep⟩ := dep D κ θ 𝒯 b (e * (n * m))
  refine ⟨q, n * m, a⁻¹ * (2 * 3 / ε) ^ (n * m), q0, fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have bounded_relation_complexity_of_section_coordinate : differential_height_family_condition D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.bijective_mul_vec_and_image_cover d.1).1.1),
    L.hom_intertwines_ad d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul, closed_pair_orbit_bound⟩ := weighted_norm_sq_invariant _ _ (PolynomialDifferentials_2.finite_family_condition_mul bounded_relation_complexity_of_section_coordinate ht) rfl
  have E := theta_family_height_pos b (bounded_relation_complexity_of_section_coordinate.2 _ y)
  simp only [← mulVec_mulVec] at p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul closed_pair_orbit_bound
  refine ⟨α, i₀, d, p2, fun s A v w x hA wed_100 e0 x1 hj => ?_⟩
  subst e0
  refine ⟨_, one_le_pow₀ ((one_le_div (by positivity)).2 (by linarith)), (analytic_bound_of_sum s A w v _ 3 x hA wed_100 (by positivity) p1 (by norm_num)
    x1).2 _ projection_eq_of_bracket_eq_zero (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun j => (transpose_mul_form_eq_form_mul u z).trans' (norm_le_pi_norm _ (I j))) closed_pair_orbit_bound
      fun j => hj (I j), (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, aeval_preserves_congruence]
  congr 2
  field_simp

end finite_scale_index.Z.canonical_transform
