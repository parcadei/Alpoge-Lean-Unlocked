import P.ExistsIntermediateFieldWithIndepGenera_M43548
import P.ExistsChartForParameterFiber_M21919
import P.PairingRadicalEqZero_M95035
import P.ExistsIntegralAdjointSeparator_M70851
import P.ExistsUniformTraceBound_M20678

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.exponential_coordinate_list
open Matrix Complex finite_scale_index finite_scale_index.finite_family_element Filter Topology
section
variable {D : IsHypersurfacePresentation} {y₀ y : complex_coordinate_condition D.n ℝ} (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13)
theorem projection_mul_vec_self_eq_zero : D.pm y *ᵥ block_mem_lie_algebra_iff y = 0 := (differential_height_at_zero y).pm (by simp)
theorem co_self : D.co y y = 0 := by rw [IsHypersurfacePresentation.co, projection_mul_vec_self_eq_zero, mulVec_zero, smul_zero]
theorem convex_coordinate_image (hc : Lie.bounded_convex_lie_chart_laws) (co : Lie.matrix_extension_property) (h : y ∈ D.X) : Convex ℝ (D.co y '' D.X) := by
  obtain ⟨a, b, -⟩ := hc _ _ y (adjoint_positivity_criterion h)
  obtain ⟨e, -, c⟩ := co D y h
  rw [← e, ← a.image_eq, Set.image_image, Set.image_congr fun b m => (c b m).1]
  refine b.is_linear_image ⟨fun u v => funext fun i => ?_, fun t u => funext fun i => ?_⟩ <;>
    simp [Lie.hermitian_pairing_eq_twice_norm_sq, Lie.exists_integral_commutator_expansion, block_mem_lie_algebra_iff, mulVec_add, mulVec_smul] <;> ring
include ch
theorem eventually_mem_coordinate_image (h : y₀ ∈ D.X) (h' : y ∈ D.X) : D.pm y₀ *ᵥ D.co y₀ y = D.co y₀ y ∧
    ∀ᶠ ξ in 𝓝 (D.co y₀ y), D.pm y₀ *ᵥ ξ = ξ → ξ ∈ D.co y₀ '' D.X :=
  let k := ((ch D).1 y₀ h).2 y h'
  ⟨k.1, eventually_nhdsWithin_iff.1 (k.2.2.2 _ self_mem_nhdsWithin)⟩
include weighted_projectors_mul_inverse
theorem base_coordinates_injective (h : y ∈ D.X) : D.X.InjOn (D.co y) := fun _ a u b e =>
  (((weighted_projectors_mul_inverse D).2.2 y h).2.2.2 _ u (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h b).2.1 (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h b).2.2).1 _ (e ▸ (exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h a).2.2)
theorem analytic_orbit_coordinates_comp (h₀ : y₀ ∈ D.X) (h : y ∈ D.X) {A ι : Type} {S : Set A} {c : A → ι → ℂ} {p : A → complex_coordinate_condition D.n ℝ} (m : ∀ z ∈ S, p z ∈ D.X)
    (r : is_analytic_over (exists_intermediate_field_with_indep_generators S c) fun z => D.co y₀ (p z)) : is_analytic_over (exists_intermediate_field_with_indep_generators S c) fun z => D.co y (p z) := by
  have r1 : is_analytic_over (exists_intermediate_field_with_indep_generators S c) fun z => ad D.L ℂ (-D.co y₀ (p z)) := r.polynomial_expression_bound_map_of_monomials (matrix_to_derivation_polynomial D.L ℂ ∘ₗ (-LinearMap.id))
  have r2 : is_analytic_over (exists_intermediate_field_with_indep_generators S c) fun z => D.e2 (-D.co y₀ (p z)) := by
    simp only [IsHypersurfacePresentation.e2, sq]
    exact ((is_analytic_over.const 1).add r1).add ((r1.smooth_bilinear_compact_bound r1 (LinearMap.mul ℂ _)).polynomial_expression_bound_map_of_monomials ((2 : ℂ)⁻¹ • LinearMap.id))
  refine .solve ((r2.polynomial_expression_bound_map_of_monomials (LinearMap.mulRight ℂ (D.pm y) ∘ₗ LinearMap.mulLeft ℂ (D.pm y₀))).add (.const ((1 - D.pm y₀) * (1 - D.pm y))))
    ((r2.smooth_bilinear_compact_bound (.const (block_mem_lie_algebra_iff y)) toLin'.toLinearMap).polynomial_expression_bound_map_of_monomials (I • (D.pm y₀).mulVecLin)) fun z a => ?_
  replace a := m z a
  generalize p z = u at a
  obtain ⟨tez_100, a1, t1⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h₀ a
  obtain ⟨twm_100, -, t2⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse h a
  obtain ⟨f1, f2⟩ := weight_inequality_of_eventual_comparison h₀ tez_100 a1 t1
  have i0 := (L.bounded_annihilator_idempotent h₀).1
  have i := (L.bounded_annihilator_idempotent h).1
  have k := fun u a => (((ch D).1 y h).2 u a).2.2.1
  change (D.pm y₀ * _ * D.pm y + _).det ≠ 0 ∧ (D.pm y₀ * _ * D.pm y + _) *ᵥ _ = I • D.pm y₀ *ᵥ _ *ᵥ block_mem_lie_algebra_iff y
  refine ⟨fun e => ?_, ?_⟩
  · obtain ⟨v, z, e⟩ := exists_mulVec_eq_zero_iff.2 e
    have e1 := congrArg (D.pm y₀ *ᵥ ·) e
    simp only [mulVec_mulVec, mul_add, ← mul_assoc, mul_sub, i0, mul_one, sub_self, zero_mul, add_zero, mulVec_zero] at e1
    rw [← mulVec_mulVec, ← mulVec_mulVec] at e1
    have e2 : D.pm y *ᵥ v = 0 := eq_zero_of_mulVec_eq_zero (k u a) (by
      rw [mulVec_mulVec, add_mul, mul_assoc, mul_assoc, sub_mul 1 (D.pm y), one_mul, i, sub_self, mul_zero, add_zero, ← mulVec_mulVec, f2 _ e1])
    refine z (eq_zero_of_mulVec_eq_zero (k y₀ h₀) ?_)
    rw [add_mulVec, ← mulVec_mulVec, e2, mulVec_zero] at e ⊢
    exact e
  · have e1 := (f1 _ (t1.2 ▸ differential_height_matrix_apply a _)).pm rfl
    have e2 := (f1 _ (t2.2 ▸ differential_height_matrix_apply a _)).pm rfl
    rw [mulVec_sub, mulVec_mulVec (block_mem_lie_algebra_iff y₀), (e_neg_mul_of_eigenvector h₀ tez_100).1, one_mulVec, mulVec_sub, projection_mul_vec_self_eq_zero, sub_zero] at e1
    rw [exponential_mul_base_point twm_100, mulVec_sub, mulVec_sub, e1, zero_sub, neg_eq_zero, mulVec_add, mulVec_add, mulVec_smul, mulVec_smul] at e2
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_mulVec 1 (D.pm y), (eventually_mem_coordinate_image ch h a).1, one_mulVec, sub_self,
      mulVec_zero, add_zero, eq_neg_of_add_eq_zero_left e2, smul_neg, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
end

section
open SiegelGeometry (WittCoordinateLift upper_half_plane_relation exi_130 stacked_period_matrix disjoint_average_norm_dist_bounds complex_of_rooted_direction_system toC)
open fib_100.coordinate_neighborhood
variable {g : ℕ} {D : IsHypersurfacePresentation} {b : Fin D.n → upper_half_plane_relation g ℤ} {π : WittCoordinateLift g → complex_coordinate_condition D.n ℝ} (h : PadicComplexRealization D b π) {τ τ' Y : WittCoordinateLift g} {a : complex_coordinate_condition D.n ℂ} {c : ℂ}
include h
theorem complexification_eq_twice_form (t : τ ∈ exi_130 g) : toC (complex_of_rooted_direction_system τ) = (2 : ℂ) • commute_or_bounded_common_multiple ℂ b (block_mem_lie_algebra_iff (π τ)) := by
  rw [h.complex_of_rooted_direction_system τ t, ← map_smul, ← map_smul, toC]
  exact (map_common_multiple ofRealHom _).trans (congrArg _ (funext fun i => by simp [block_mem_lie_algebra_iff]))
theorem map_coefficients_of_algebra_compatibility (l1 : SiegelGeometry.coefficientNorm_1) (t : τ ∈ exi_130 g) (w : DifferentialHeightData (π τ) c a) {B : Matrix (SiegelGeometry.power_series_order_ideal g) (Fin g) ℂ} (e : toC (complex_of_rooted_direction_system τ) * B = c • B)
    (c2 : c * c = -1) : commute_or_bounded_common_multiple ℂ b a * B = 0 := by
  have j : toC (complex_of_rooted_direction_system τ) * toC (complex_of_rooted_direction_system τ) = -1 := by
    have := congrArg ofRealHom.mapMatrix ((l1 g).1 τ t).1
    rwa [map_mul, map_neg, map_one] at this
  have k : toC (complex_of_rooted_direction_system τ) * commute_or_bounded_common_multiple ℂ b a = commute_or_bounded_common_multiple ℂ b a * toC (complex_of_rooted_direction_system τ) + (2 * c) • commute_or_bounded_common_multiple ℂ b a := by
    rw [mul_smul, ← map_smul _ c, ← w, IsHypersurfacePresentation.complex_structure_intertwine, h.toIntegralLieBracketBasis.exists_integral_commutator_expansion, complexification_eq_twice_form h t, smul_mul_assoc, mul_smul_comm, smul_sub, add_sub_cancel]
  have k' : toC (complex_of_rooted_direction_system τ) * (commute_or_bounded_common_multiple ℂ b a * B) = (3 * c) • (commute_or_bounded_common_multiple ℂ b a * B) := by
    rw [← Matrix.mul_assoc, k, Matrix.add_mul, Matrix.mul_assoc, e, Matrix.mul_smul, Matrix.smul_mul, ← add_smul]
    congr 1; ring
  have : toC (complex_of_rooted_direction_system τ) * (toC (complex_of_rooted_direction_system τ) * (commute_or_bounded_common_multiple ℂ b a * B)) = (3 * c) • (3 * c) • (commute_or_bounded_common_multiple ℂ b a * B) := by rw [k', Matrix.mul_smul, k']
  rw [← Matrix.mul_assoc, j, Matrix.neg_mul, Matrix.one_mul, smul_smul, ← neg_one_smul ℂ, ← sub_eq_zero, ← sub_smul,
    show -1 - 3 * c * (3 * c) = 8 by linear_combination -9 * c2] at this
  exact (smul_eq_zero.1 this).resolve_left (by norm_num)
theorem coordinate_extensionality (l1 : SiegelGeometry.coefficientNorm_1) (height_succ_le_pow_two : SiegelGeometry.mv_polynomial_continuity_condition) (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (t : τ ∈ exi_130 g) : ∃ Λ : WittCoordinateLift g →ₗ[ℂ] complex_coordinate_condition D.n ℂ,
    ∀ τ' ∈ exi_130 g, ∀ Y, τ' * (1 + Y) = τ + disjoint_average_norm_dist_bounds τ * Y → D.co (π τ) (π τ') = Λ Y := by
  obtain ⟨e1, e2, -⟩ := differential_continuity_condition.ClosedProjectiveEmbedding.symplectic_period_identities t
  have c2 : -I * -I = -1 := by rw [neg_mul_neg, I_mul_I]
  let V := Module.End.eigenspace (D.complex_structure_intertwine (π τ)).mulVecLin (-I)
  obtain ⟨l, hl⟩ := (mulRightLinearMap _ ℂ (stacked_period_matrix τ) ∘ₗ commute_or_bounded_common_multiple ℂ b ∘ₗ V.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun a e => Subtype.ext (h.toIntegralLieBracketBasis.common_multiple_map_injective (by
      have e' := map_coefficients_of_algebra_compatibility h l1 t (Module.End.mem_eigenspace_iff.1 a.2) e2 c2
      change commute_or_bounded_common_multiple ℂ b a * stacked_period_matrix τ = 0 at e
      obtain ⟨d1, d2, d3, -⟩ := height_succ_le_pow_two g τ t
      have d := (d2 _ (d1 τ t).1).2.2
      rw [d3, add_zero, ← isUnit_iff_ne_zero, isUnit_nonsing_inv_det_iff] at d
      rw [← fromCols_toCols (commute_or_bounded_common_multiple ℂ b a)] at e e' ⊢
      rw [stacked_period_matrix, fromCols_mul_fromRows, Matrix.mul_one] at e e'
      have z : (commute_or_bounded_common_multiple ℂ b a).toCols₁ = 0 := by
        rw [← mul_nonsing_inv_cancel_right _ (toCols₁ _) d, Matrix.mul_sub, eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e',
          sub_self, Matrix.zero_mul]
      rw [z, Matrix.zero_mul, zero_add] at e
      rw [z, e, fromCols_zero]
      exact (map_zero _).symm)))
  refine ⟨V.subtype ∘ₗ l ∘ₗ mulLeftLinearMap _ ℂ (stacked_period_matrix (disjoint_average_norm_dist_bounds τ)), fun τ' t' Y e => ?_⟩
  obtain ⟨w, -, s⟩ := exists_chart_for_parameter_fiber ch weighted_projectors_mul_inverse (h.bij.mapsTo t) (h.bij.mapsTo t')
  have k := map_coefficients_of_algebra_compatibility h l1 t' (s.2 ▸ differential_height_matrix_apply s.1 _) (differential_continuity_condition.ClosedProjectiveEmbedding.symplectic_period_identities t').1 I_mul_I
  have o : stacked_period_matrix τ' * (1 + Y) = stacked_period_matrix τ + stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * Y := by
    rw [stacked_period_matrix, stacked_period_matrix, stacked_period_matrix, fromRows_mul, fromRows_mul, e, Matrix.one_mul, Matrix.one_mul]
    ext (i | i) j <;> rfl
  refine (congrArg V.subtype (LinearMap.congr_fun hl ⟨_, Module.End.mem_eigenspace_iff.2 w⟩)).symm.trans (congrArg (V.subtype ∘ₗ l) ?_)
  replace k := congrArg (fun B : Matrix (SiegelGeometry.power_series_order_ideal g) (Fin g) ℂ => ((2 : ℂ) • B) * (1 + Y)) k
  simp only [exponential_mul_base_point w, map_sub, map_add, map_smul, ← Matrix.smul_mul, smul_sub, smul_add, ← complexification_eq_twice_form h t, ← complexification_eq_twice_form h t'] at k
  rw [Matrix.sub_mul, (differential_continuity_condition.ClosedProjectiveEmbedding.symplectic_period_identities t').1, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, o] at k
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, ← Matrix.mul_assoc, e1, e2, map_coefficients_of_algebra_compatibility h l1 t w e2 c2, Matrix.zero_mul] at k
  change commute_or_bounded_common_multiple ℂ b (D.co (π τ) (π τ')) * stacked_period_matrix τ = stacked_period_matrix (disjoint_average_norm_dist_bounds τ) * Y
  refine smul_right_injective _ (mul_ne_zero two_ne_zero I_ne_zero) ?_
  beta_reduce
  linear_combination (norm := module) -k
end
end ArithmeticMatrix.exponential_coordinate_list
