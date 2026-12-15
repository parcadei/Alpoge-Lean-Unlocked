import P.AdjointInvariantProjector_M89331
import P.ExistsUniformTraceBound_M45529
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.AnalyticLinearMaps
open Matrix Complex finite_scale_index finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.AnalyticContinuation_1 adjoint_mem_and_neg_eigenvalue
open scoped ComplexOrder MatrixOrder
variable {D : IsHypersurfacePresentation} {y y₁ : complex_coordinate_condition D.n ℝ} {u v : complex_coordinate_condition D.n ℂ} {s t : ℂ}

theorem mul_ad_eq_zero_of_weights (u v : complex_coordinate_condition D.n ℂ) : killing_pairing_ne_zero D u v = u ⬝ᵥ scaled_mul_mem_filtration D.L ℂ *ᵥ v := toBilin'_apply' _ _ _
theorem translated_coordinate_estimate (u v : complex_coordinate_condition D.n ℂ) : killing_pairing_ne_zero D u v = killing_pairing_ne_zero D v u := by rw [mul_ad_eq_zero_of_weights, mul_ad_eq_zero_of_weights, L.scaled_pairing_comm]
theorem com_109 (h : ∀ u, killing_pairing_ne_zero D u v = 0) : v = 0 := eq_zero_of_mulVec_eq_zero (L.killing_det_ne_zero D.mem) (funext fun i => by
  simpa [mul_ad_eq_zero_of_weights] using h (Pi.single i 1))
theorem uniform_bound_self_adjoint_integral_matrix (a x : complex_coordinate_condition D.n ℂ) : star (ad D.L ℂ a *ᵥ x) = ad D.L ℂ (star a) *ᵥ star x := funext fun i => by
  simp [ad, mulVec, dotProduct, Matrix.sum_apply]
theorem scaled_from_cols_weight_le (y : complex_coordinate_condition D.n ℝ) : star (block_mem_lie_algebra_iff y) = block_mem_lie_algebra_iff y := funext fun _ => conj_ofReal _
theorem is_term_fintype_sum (u v : complex_coordinate_condition D.n ℂ) : (killing_pairing_ne_zero D (star u) (star v)).re = (killing_pairing_ne_zero D u v).re := by
  rw [← conj_re (killing_pairing_ne_zero D u v)]; simp [mul_ad_eq_zero_of_weights, scaled_mul_mem_filtration, mulVec, dotProduct]
theorem matrix_transform_bound_mono_1 (h : D.complex_structure_intertwine y *ᵥ u = s • u) : D.complex_structure_intertwine y *ᵥ star u = star s • star u := by
  rw [← star_smul, ← h, IsHypersurfacePresentation.complex_structure_intertwine, uniform_bound_self_adjoint_integral_matrix, scaled_from_cols_weight_le]
theorem ske_100 (h : D.complex_structure_intertwine y *ᵥ u = s • u) (k : D.complex_structure_intertwine y *ᵥ v = t • v) (n : s + t ≠ 0) : killing_pairing_ne_zero D u v = 0 := by
  have := killing_pairing_ad_skew (D := D) (block_mem_lie_algebra_iff y) u v
  rw [show ad D.L ℂ _ *ᵥ u = _ from h, show ad D.L ℂ _ *ᵥ v = _ from k, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul] at this
  exact (mul_eq_zero.1 (by linear_combination this)).resolve_left n
theorem com_124 (y : complex_coordinate_condition D.n ℝ) : (D.exists_exponential_summability y).map ofReal = -(scaled_mul_mem_filtration D.L ℂ * (1 + (D.complex_structure_intertwine y * D.complex_structure_intertwine y + D.complex_structure_intertwine y * D.complex_structure_intertwine y))) := by
  rw [IsHypersurfacePresentation.exists_exponential_summability, two_smul, L.complex_filtration_equals_real_image, IsHypersurfacePresentation.complex_structure_intertwine, ad_of_real, sq]
  show ofRealHom.mapMatrix _ = _
  simp only [map_neg, map_mul, map_add, map_one]
  rfl
theorem exists_uniform_theta_exponent (y : complex_coordinate_condition D.n ℝ) (u v : complex_coordinate_condition D.n ℂ) : u ⬝ᵥ (D.exists_exponential_summability y).map ofReal *ᵥ v =
    -killing_pairing_ne_zero D u (v + (D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ v + D.complex_structure_intertwine y *ᵥ D.complex_structure_intertwine y *ᵥ v)) := by
  simp only [com_124, mul_ad_eq_zero_of_weights, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, add_mulVec, one_mulVec]
theorem localized_indicator_weight_sub_eq (h : y ∈ D.X) (e : D.complex_structure_intertwine y *ᵥ v = s • v) (i : s * s = -1) : exi_107 D y v = (killing_pairing_ne_zero D (star v) v).re ∧ 0 ≤ (killing_pairing_ne_zero D (star v) v).re := by
  have a : exi_107 D y v = (killing_pairing_ne_zero D (star v) v).re := by
    rw [exi_107, exists_uniform_theta_exponent, e, mulVec_smul, e, smul_smul, i]; simp
  exact ⟨a, a ▸ (le_def.1 ((L.constant_coeff_pos_of_quadratic (mem_homogeneous_system_of_mem_domain h).2).posSemidef.dotProduct_mulVec_nonneg v)).1⟩
variable (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
include hc ce
theorem valuation_comparison_of_linear_forms (h₁ : y₁ ∈ D.X) (h : y ∈ D.X) (e : D.complex_structure_intertwine y₁ *ᵥ v = I • v) :
    D.complex_structure_intertwine y *ᵥ D.e2 (D.co y₁ y) *ᵥ v = I • D.e2 (D.co y₁ y) *ᵥ v := by
  obtain ⟨r1, r⟩ := rel hc ce h₁ h
  have s := shift r1
  have z : ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ ad D.L ℂ _ *ᵥ v = 0 :=
    analytic_tensor_entry (E := (D.complex_structure_intertwine y₁).mulVecLin) (W := (ad D.L ℂ (D.co y₁ y)).mulVecLin) local_polynomial (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h₁)) s v
  have e : ad D.L ℂ (block_mem_lie_algebra_iff y₁) *ᵥ v = I • v := e
  refine shifted_commutator_sandwich_eq_zero (E := (D.complex_structure_intertwine y).mulVecLin) (W := (ad D.L ℂ _).mulVecLin) I_mul_I (mem_of_coordinate_extension (mem_homogeneous_system_of_mem_domain h)) (shift r) ?_
  rw [mulVecLin_apply, mulVecLin_apply, L.ad_sub_1, L.ad_add_3, L.ad_smul_of_comm_ring, sub_mulVec, add_mulVec, smul_mulVec]
  refine congrArg (HSub.hSub (D.complex_structure_intertwine y *ᵥ _)) ?_
  simp only [IsHypersurfacePresentation.e2, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, mulVec_add, mulVec_smul, s, e, z]
  module
theorem projected_form_le_of_translation (h : y ∈ D.X) (h₁ : y₁ ∈ D.X) (e : complex_coordinate_condition D.n ℂ) : exi_107 D y₁ (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) ≤ exi_107 D y (D.pm y *ᵥ e) := by
  obtain ⟨β, hβ, -, x⟩ := exists_bounded_integral_realization hc ce h₁ h
  have r := (rel hc ce h₁ h).1
  have tez_100 := complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h₁) (D.e2 (-D.co y₁ y) *ᵥ e)
  have evr_100 := matrix_transform_bound_mono_1 tez_100
  have u1 := complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h) e
  have h_loc_6023 : star (-I) = I := by simp
  have h_loc_12514 : star I = -I := by simp
  rw [h_loc_6023] at evr_100
  have vector_submodule_of_matrix := valuation_comparison_of_linear_forms hc ce h₁ h evr_100
  have n : killing_pairing_ne_zero D (D.e2 (D.co y₁ y) *ᵥ star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y *ᵥ e) =
      killing_pairing_ne_zero D (star (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e)) (D.pm y₁ *ᵥ D.e2 (-D.co y₁ y) *ᵥ e) := by
    rw [pairing_projection_adjoint y, projection_eq_self_of_eigenvector vector_submodule_of_matrix, pairing_projection_adjoint y₁, projection_eq_self_of_eigenvector evr_100]
    generalize star (D.pm y₁ *ᵥ _) = b
    simp only [IsHypersurfacePresentation.e2, L.ad_neg_2, pow_two, add_mulVec, one_mulVec, smul_mulVec, neg_mul_neg, neg_mulVec, ← mulVec_mulVec, map_add, map_smul,
      map_neg, killing_pairing_ad_skew, neg_neg, LinearMap.add_apply, LinearMap.smul_apply]
  have a : ad D.L ℂ (block_mem_lie_algebra_iff β) = (2 : ℂ)⁻¹ • (ad D.L ℂ (D.co y₁ y) + ad D.L ℂ (star (D.co y₁ y))) := by
    rw [← L.ad_add_3, ← L.ad_smul_of_comm_ring, x, Lie.hermitian_pairing_eq_twice_norm_sq, star_add, star_smul, scaled_from_cols_weight_le, scaled_from_cols_weight_le, h_loc_12514]
    exact congrArg _ (by module)
  rw [(localized_indicator_weight_sub_eq h₁ tez_100 local_polynomial).1, (localized_indicator_weight_sub_eq h u1 local_polynomial).1]
  generalize D.pm y₁ *ᵥ _ = w, D.pm y *ᵥ e = u at *
  generalize D.co y₁ y = ξ at *
  obtain ⟨k, hk⟩ : ∃ k, ad D.L ℂ ξ *ᵥ star w = k := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ k = c := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, (2 : ℂ)⁻¹ • ad D.L ℂ (star ξ) *ᵥ k = d := ⟨_, rfl⟩
  have shifted_commutator_sandwich_eq_zero : D.complex_structure_intertwine y₁ *ᵥ k = (0 : ℂ) • k := by
    rw [← hk, IsHypersurfacePresentation.complex_structure_intertwine, shift r, show ad D.L ℂ _ *ᵥ star w = _ from evr_100, mulVec_smul]; module
  have c1 : D.complex_structure_intertwine y₁ *ᵥ c = -I • c := by
    rw [← hc, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, shift r, show ad D.L ℂ _ *ᵥ k = _ from shifted_commutator_sandwich_eq_zero, mulVec_smul]; module
  have d1 : D.complex_structure_intertwine y₁ *ᵥ d = I • d := by
    rw [← hd, mulVec_smul, IsHypersurfacePresentation.complex_structure_intertwine, shift (matrix_transform_bound_mono_1 r), show ad D.L ℂ _ *ᵥ k = _ from shifted_commutator_sandwich_eq_zero, mulVec_smul, h_loc_6023]; module
  have B : D.e2 ξ *ᵥ star w = star w + k + c := by
    rw [IsHypersurfacePresentation.e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, hk, hc]
  have ack_lower_bounds : ad D.L ℂ (block_mem_lie_algebra_iff β) *ᵥ k = c + d := by rw [a, smul_mulVec, add_mulVec, smul_add, hc, hd]
  have p1 := (le_def.1 ((L.constant_coeff_pos_of_quadratic hβ.2).posSemidef.dotProduct_mulVec_nonneg k)).1
  have mul_106 : ∀ z, killing_pairing_ne_zero D (star k) (D.complex_structure_intertwine y₁ *ᵥ z) = 0 := fun z => by
    rw [IsHypersurfacePresentation.complex_structure_intertwine, killing_pairing_ad_skew, show ad D.L ℂ _ *ᵥ star k = _ from matrix_transform_bound_mono_1 shifted_commutator_sandwich_eq_zero]; simp
  rw [show (Lie.finite_type_of_open_fiber_point D.L y₁ * (1 - ad D.L ℝ β ^ 2) : transform_compatible D.n ℝ).map ofReal = (D.exists_exponential_summability y₁).map ofReal * (1 - ad D.L ℂ (block_mem_lie_algebra_iff β) * ad D.L ℂ (block_mem_lie_algebra_iff β)) by
    rw [ad_of_real, sq]
    show ofRealHom.mapMatrix _ = _
    simp only [map_sub, map_mul, map_one]
    rfl, ← mulVec_mulVec, exists_uniform_theta_exponent, map_add, map_add, mul_106, sub_mulVec, one_mulVec, ← mulVec_mulVec, map_sub, killing_pairing_ad_skew, ack_lower_bounds, ← scaled_from_cols_weight_le β, ← uniform_bound_self_adjoint_integral_matrix, ack_lower_bounds] at p1
  have differential_field_condition_11 := matrix_transform_bound_mono_1 vector_submodule_of_matrix
  rw [h_loc_12514] at differential_field_condition_11
  have p2 := (localized_indicator_weight_sub_eq h (v := u - star (D.e2 ξ *ᵥ star w)) (by rw [mulVec_sub, u1, differential_field_condition_11, smul_sub]) local_polynomial).2
  have projection_eq_of_bracket_eq_zero := (localized_indicator_weight_sub_eq h₁ d1 I_mul_I).2
  have q := is_term_fintype_sum u (D.e2 ξ *ᵥ star w)
  rw [translated_coordinate_estimate u, n] at q
  rw [star_sub, star_star, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, n, sub_re, sub_re, sub_re, q,
    translated_coordinate_estimate (D.e2 ξ *ᵥ star w), B] at p2
  have ist_101 : I + I ≠ 0 := by simp [← two_mul]
  have ite_101 : -I + -I ≠ 0 := by simp [← two_mul]
  simp only [star_add, star_star, map_add, LinearMap.add_apply, translated_coordinate_estimate w (star w), ske_100 tez_100 shifted_commutator_sandwich_eq_zero (by simp), ske_100 tez_100 c1 ite_101, ske_100 (matrix_transform_bound_mono_1 shifted_commutator_sandwich_eq_zero) evr_100 (by simp),
    ske_100 (matrix_transform_bound_mono_1 shifted_commutator_sandwich_eq_zero) c1 (by simp), ske_100 (matrix_transform_bound_mono_1 c1) evr_100 (h_loc_6023.symm ▸ ist_101), ske_100 (matrix_transform_bound_mono_1 c1) shifted_commutator_sandwich_eq_zero (by simp), ske_100 (matrix_transform_bound_mono_1 c1) d1 (h_loc_6023.symm ▸ ist_101),
    ske_100 (matrix_transform_bound_mono_1 d1) c1 (h_loc_12514.symm ▸ ite_101), add_re, sub_re, neg_re, zero_re] at p1 p2
  linarith
theorem symmetric_transform_components : analytic_derivative_condition_23 := fun D y h y₁ h₁ e => by
  have := localized_indicator_weight_sub_eq h (complex_structure_negative_projection (mem_homogeneous_system_of_mem_domain h) e) local_polynomial
  linarith [projected_form_le_of_translation hc ce h h₁ e, this.1, this.2]

omit hc ce in
theorem tendsto_padic_of_pow_dvd_sub {n : ℕ} {Q W Z : transform_compatible n ℂ} (q : Q.PosDef) (e : Zᴴ * Q * Z = Q * W) (t : W.trace = 0) : Z = 0 := by
  obtain ⟨B, b, rfl⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 q.isStrictlyPositive
  obtain ⟨B', evr_100⟩ := b.exists_right_inv
  have blm_100 := mul_eq_one_comm.1 evr_100
  have def_100 : B'ᴴ * Bᴴ = 1 := by rw [← conjTranspose_mul, evr_100, conjTranspose_one]
  rw [star_eq_conjTranspose] at e
  have : B * Z * B' = 0 := trace_conjTranspose_mul_self_eq_zero_iff.1 (by
    rw [conjTranspose_mul, conjTranspose_mul, show B'ᴴ * (Zᴴ * Bᴴ) * (B * Z * B') = B * W * B' by
      linear_combination (norm := noncomm_ring) B'ᴴ * e * B' + def_100 * B * W * B', trace_mul_comm, ← mul_assoc, blm_100, one_mul, t])
  linear_combination (norm := noncomm_ring) B' * this * B - blm_100 * Z * B' * B - Z * blm_100
theorem mid (f670928 : analytic_matrix_data.idempotent_component_hom) (real_matrix_estimate_1 : analytic_matrix_data.analytic_continuity_condition_6) : exists_locus_preserving_involution := fun D => by
  obtain ⟨E, i, -⟩ := f670928 D
  obtain ⟨e1, e2, -⟩ := real_matrix_estimate_1 D E i
  have spe_100 : ∀ A : transform_compatible D.n ℂ, (∀ y ∈ D.X, A *ᵥ block_mem_lie_algebra_iff y = 0) → A * E.map ofReal = 0 := fun A h => Matrix.ext_of_mulVec_single fun j => by
    rw [← mulVec_mulVec, zero_mulVec, show (Pi.single j 1 : complex_coordinate_condition D.n ℂ) = block_mem_lie_algebra_iff (Pi.single j 1) from funext fun k => by
      simp [block_mem_lie_algebra_iff, Pi.single_apply, apply_ite ofReal], ← L.complexify_mul_vec_1]
    exact (Submodule.span_le (p := LinearMap.ker ((A.mulVecLin.restrictScalars ℝ).comp (complexify_coordinates _)))).2 h (i.2 _).1
  have finite_prime_condition_of_max_valuation_diff : (E.map ofReal)ᴴ = (E.map ofReal)ᵀ := Matrix.ext fun _ _ => conj_ofReal _
  have eval_product_coeff_relation : E.map ofReal * E.map ofReal = E.map ofReal := (map_mul ofRealHom.mapMatrix E E).symm.trans (congrArg _ e1)
  have h_loc_17283 : E.map ofReal * D.complex_structure_intertwine D.y₀ = D.complex_structure_intertwine D.y₀ := (e2 _).1.trans (by rw [← L.complexify_mul_vec_1, i.1 _ base_point_mem_1]; rfl)
  generalize E.map ofReal = E at *
  have cm : ∀ x, E * ad D.L ℂ x = ad D.L ℂ x * E := fun x => (e2 x).1.trans (e2 x).2.symm
  have relation_idempotent_presentation : E * D.complex_structure_intertwine D.y₀ = D.complex_structure_intertwine D.y₀ * E := cm _
  refine ⟨1 - E, _, by linear_combination (norm := noncomm_ring) eval_product_coeff_relation, fun x => by rw [sub_mul, mul_sub, cm, one_mul, mul_one],
    by rw [sub_mul, h_loc_17283, one_mul, sub_self], nonsing_inv_mul _ (Ne.isUnit fun d => ?_)⟩
  obtain ⟨x, x0, z⟩ := exists_mulVec_eq_zero_iff.2 d
  have pp : ∀ v, D.pm D.y₀ *ᵥ v + D.exi_101 D.y₀ *ᵥ v = -(D.complex_structure_intertwine D.y₀ *ᵥ D.complex_structure_intertwine D.y₀ *ᵥ v) := fun v => by rw [pm_mul_vec_apply, projection_mul_vec_formula]; module
  have t : ∀ u, (D.pm D.y₀ * ad D.L ℂ u * D.pm D.y₀ * ad D.L ℂ x).trace + killing_pairing_ne_zero D u ((1 - E) *ᵥ x) +
      2⁻¹ * killing_pairing_ne_zero D u (D.complex_structure_intertwine D.y₀ *ᵥ D.complex_structure_intertwine D.y₀ *ᵥ x) = 0 := fun u => by
    have := congrArg (killing_pairing_ne_zero D u) z
    rw [sub_mulVec, add_mulVec, smul_mulVec, add_mulVec, pp, map_sub, map_add, map_smul, map_neg, map_zero, mul_ad_eq_zero_of_weights, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (L.killing_det_ne_zero D.mem).isUnit] at this
    rw [← this, smul_neg, sub_neg_eq_add]
    congr 2
    simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, dotProduct, mulVec, of_apply,
      Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, smul_eq_mul]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  have cp : ∀ A, D.complex_structure_intertwine D.y₀ * A = A * D.complex_structure_intertwine D.y₀ → D.pm D.y₀ * A = A * D.pm D.y₀ := fun A (h : Commute _ _) =>
    (((h.smul_left I).sub_left (h.pow_left 2)).smul_left _ : Commute _ _)
  have jp : D.complex_structure_intertwine D.y₀ * D.pm D.y₀ = -I • D.pm D.y₀ := L.exists_endomorphism_of_transcendence_basis fun u v => by rw [← mulVec_mulVec, complex_structure_negative_projection D.mem, smul_mulVec]
  have pj := (cp _ rfl).trans jp
  have eventually_eq_of_equal_invariants : D.complex_structure_intertwine D.y₀ *ᵥ x = 0 := com_109 fun u => by
    have := t (ad D.L ℂ (block_mem_lie_algebra_iff D.y₀) *ᵥ u)
    rw [L.ad_mul_vec_eq_commutator, ← IsHypersurfacePresentation.complex_structure_intertwine, mul_sub, sub_mul, ← mul_assoc, pj, mul_assoc _ (_ * _), mul_assoc _ (D.complex_structure_intertwine _), jp, mul_smul_comm, mul_smul_comm,
      smul_mul_assoc, smul_mul_assoc, mul_assoc (D.pm _), sub_self, zero_mul, trace_zero, IsHypersurfacePresentation.complex_structure_intertwine, translated_coordinate_estimate (_ *ᵥ u), translated_coordinate_estimate (_ *ᵥ u), killing_pairing_ad_skew, killing_pairing_ad_skew,
      mem_of_coordinate_extension D.mem, mulVec_mulVec, ← IsHypersurfacePresentation.complex_structure_intertwine, mul_sub, ← relation_idempotent_presentation, h_loc_17283, translated_coordinate_estimate (-_)] at this
    simpa using this
  have coeff_add_2 : ∀ x, D.complex_structure_intertwine D.y₀ *ᵥ x = 0 → D.complex_structure_intertwine D.y₀ * ad D.L ℂ x = ad D.L ℂ x * D.complex_structure_intertwine D.y₀ := fun x h =>
    sub_eq_zero.1 ((L.ad_mul_vec_eq_commutator _ x).symm.trans ((congrArg _ h).trans L.ad_zero_2))
  have a1 := coeff_add_2 x eventually_eq_of_equal_invariants
  have a2 := coeff_add_2 (star x) (by rw [IsHypersurfacePresentation.complex_structure_intertwine, ← scaled_from_cols_weight_le, ← uniform_bound_self_adjoint_integral_matrix, ← IsHypersurfacePresentation.complex_structure_intertwine, eventually_eq_of_equal_invariants, star_zero])
  have h0 : ∀ a, (ad D.L ℂ a)ᴴ * scaled_mul_mem_filtration D.L ℂ = -(scaled_mul_mem_filtration D.L ℂ * ad D.L ℂ (star a)) := fun a =>
    (congrArg (· * _) (by ext p q; simp [ad, Matrix.sum_apply])).trans (L.transpose_ad_mul_eq_neg_mul_ad _)
  have h1 : (D.complex_structure_intertwine D.y₀)ᴴ * scaled_mul_mem_filtration D.L ℂ = -(scaled_mul_mem_filtration D.L ℂ * D.complex_structure_intertwine D.y₀) := by rw [IsHypersurfacePresentation.complex_structure_intertwine, h0, scaled_from_cols_weight_le]
  have h2 : (D.pm D.y₀ + (1 - E))ᴴ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * (D.pm D.y₀ + (1 - E)) := by
    have : Eᵀ * scaled_mul_mem_filtration D.L ℂ = scaled_mul_mem_filtration D.L ℂ * E := L.exists_endomorphism_of_transcendence_basis fun u v => by
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec, L.dot_killing_mul_vec_eq_trace_2, L.dot_killing_mul_vec_eq_trace_2, ← (e2 u).2, ← (e2 v).1, mul_assoc]
    simp only [IsHypersurfacePresentation.pm, sq, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, conjTranspose_mul, conjTranspose_one, finite_prime_condition_of_max_valuation_diff, add_mul, sub_mul,
      mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, h1, this, mul_neg, ← mul_assoc _ (scaled_mul_mem_filtration D.L ℂ), neg_mul, neg_neg]
    simp
  have f670928 : E * D.pm D.y₀ = D.pm D.y₀ := by simp only [IsHypersurfacePresentation.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, h_loc_17283]
  have valuation_bound_polynomial_eval := (cp E relation_idempotent_presentation.symm).trans f670928
  have id := L.projection_idempotent_1 (D := D) D.mem
  have tr := t (star x)
  rw [eventually_eq_of_equal_invariants, mulVec_zero, map_zero, mul_zero, add_zero, mul_ad_eq_zero_of_weights, L.dot_killing_mul_vec_eq_trace_2, sub_mulVec, one_mulVec, L.ad_sub_1, ← (e2 x).2, ← trace_add] at tr
  have p1 := cp _ a1
  have p2 := cp _ a2
  have h3 := h0 x
  have bracket_quadratic_form_le := cm x
  have definable_formula_exists_arrays := cm (star x)
  have z0 : ad D.L ℂ x * (D.pm D.y₀ + (1 - E)) = 0 := by
    refine tendsto_padic_of_pow_dvd_sub (L.constant_coeff_pos_of_quadratic (M := D.exists_exponential_summability D.y₀) D.mem.2) ?_ ((trace_neg _).trans (neg_eq_zero.2 tr))
    have h_loc_17516 := cp _ rfl
    rw [com_124, conjTranspose_mul]
    generalize ad D.L ℂ x = A, ad D.L ℂ (star x) = A', D.complex_structure_intertwine D.y₀ = J, D.pm D.y₀ = P, scaled_mul_mem_filtration D.L ℂ = K at *
    have c1 : Commute (P + (1 - E)) (A' * (1 + (J * J + J * J)) * A) := by
      have : ∀ X, P * X = X * P → E * X = X * E → Commute (P + (1 - E)) X := fun X (a : Commute _ _) (b : Commute _ _) =>
        a.add_left ((Commute.one_left X).sub_left b)
      have j := (this J h_loc_17516 relation_idempotent_presentation).mul_right (this J h_loc_17516 relation_idempotent_presentation)
      exact ((this _ p2 definable_formula_exists_arrays).mul_right ((Commute.one_right _).add_right (j.add_right j))).mul_right (this _ p1 bracket_quadratic_form_le)
    have c2 : Commute A' (1 + (J * J + J * J)) :=
      have j := (Commute.symm a2).mul_right (Commute.symm a2)
      (Commute.one_right _).add_right (j.add_right j)
    have curve_point_vanishing_of_fiber_hypotheses : (P + (1 - E)) * (P + (1 - E)) = P + (1 - E) := by linear_combination (norm := noncomm_ring) id + eval_product_coeff_relation - f670928 - valuation_bound_polynomial_eval
    have integer_ring_criterion_of_saturation : P * A' * P * A + A' * (A - A * E) = A' * A * (P + (1 - E)) := by
      linear_combination (norm := noncomm_ring) p2 * P * A + A' * id * A + A' * p1
    rw [integer_ring_criterion_of_saturation]
    generalize P + (1 - E) = N, 1 + (J * J + J * J) = T at *
    linear_combination (norm := noncomm_ring) -(Nᴴ * h3 * T * A * N) + h2 * A' * T * A * N + K * c1.eq * N + K * A' * T * A * curve_point_vanishing_of_fiber_hypotheses +
      K * c2.eq * A * N
  have map_zeta_ratio_inv_action : ad D.L ℂ x * D.pm D.y₀ = 0 := by
    linear_combination (norm := noncomm_ring) z0 * D.pm D.y₀ - ad D.L ℂ x * id + ad D.L ℂ x * f670928
  have determinant_product_equations_of_fintype : ∀ v, ad D.L ℂ x *ᵥ D.exi_101 D.y₀ *ᵥ v = 0 := fun v => com_109 fun u => by
    rw [killing_pairing_ad_skew, translated_coordinate_estimate, ← pairing_projection_adjoint, mulVec_mulVec, p1, map_zeta_ratio_inv_action, zero_mulVec, map_zero, neg_zero]
  refine x0 (L.eq_zero_of_ad_eq_zero D.mem ?_)
  have unit_equation_ratio_height_le := spe_100 (ad D.L ℂ x) fun y h => by
    obtain ⟨β, b, rfl, -⟩ := exists_bounded_integral_realization hc ce base_point_mem_1 h
    have k : ad D.L ℂ x *ᵥ block_mem_lie_algebra_iff β = 0 := by
      have := congrArg (ad D.L ℂ x *ᵥ ·) (pp (block_mem_lie_algebra_iff β))
      simp only [mulVec_add, determinant_product_equations_of_fintype, mulVec_mulVec _ _ (D.pm _), map_zeta_ratio_inv_action, zero_mulVec, add_zero, IsHypersurfacePresentation.complex_structure_intertwine, ad_mul_vec_block, mem_pp_iff.1 b.1] at this
      rwa [block_eq_complexify, map_neg, neg_neg, eq_comm] at this
    have c : ad D.L ℂ x * ad D.L ℂ (block_mem_lie_algebra_iff β) = ad D.L ℂ (block_mem_lie_algebra_iff β) * ad D.L ℂ x :=
      sub_eq_zero.1 ((L.ad_mul_vec_eq_commutator x _).symm.trans ((congrArg _ k).trans L.ad_zero_2))
    have n := congrArg ofRealHom.mapMatrix (nonsing_inv_mul _ (exists_adjoin_coeffs_of_valuation_cover b).isUnit)
    rw [Lie.projective_residue_value, L.complexify_mul_vec_1, mulVec_mulVec]
    show (_ * ofRealHom.mapMatrix _) *ᵥ _ = _
    simp only [map_mul, map_sub, map_add, map_one, ← ad_of_real] at n ⊢
    have n' := mul_eq_one_comm.1 n
    generalize ofRealHom.mapMatrix (1 - ad D.L ℝ β)⁻¹ = N at *
    rw [show ad D.L ℂ x * (N * (1 + ad D.L ℂ (block_mem_lie_algebra_iff β))) = N * (1 + ad D.L ℂ (block_mem_lie_algebra_iff β)) * ad D.L ℂ x by
      linear_combination (norm := noncomm_ring) -(n * ad D.L ℂ x * N * (1 + ad D.L ℂ (block_mem_lie_algebra_iff β))) + N * c * N * (1 + ad D.L ℂ (block_mem_lie_algebra_iff β)) +
        N * ad D.L ℂ x * n' * (1 + ad D.L ℂ (block_mem_lie_algebra_iff β)) + N * c, ← mulVec_mulVec, L.ad_mul_vec_eq_neg_swap, show ad D.L ℂ _ *ᵥ x = _ from eventually_eq_of_equal_invariants, neg_zero, mulVec_zero]
  linear_combination (norm := noncomm_ring) z0 - map_zeta_ratio_inv_action + unit_equation_ratio_height_le

end PolynomialMethods.AnalyticCoordinates.AnalyticLinearMaps
