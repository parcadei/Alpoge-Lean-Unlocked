import P.ValuationNatEqOneOfComapEq_M25065
import P.ExistsGaloisCompatibleLevel_M97553

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix Complex SiegelGeometry SiegelGeometry.number_field_prime_condition_16
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100 multivariate_polynomial_condition_29 integral_extension_condition_3 eq_zero_of_residue_pairings polynomial_backward_orbit_and)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ} (k : Equ_100) (τ : WittCoordinateLift g) {N N' : ℕ}

def differential_function_space (N : ℕ) : Set (upper_half_plane_relation g ℤ) := {w | ∃ σ v, (∀ a ∈ k, σ a = a) ∧ GaloisLevelCompatibility σ τ τ v ∧ congruent_at_prime 3 (v 3) 1 ∧ w = v N}
def compatible_derivation (N : ℕ) : Subring (upper_half_plane_relation g ℤ) := ((Subring.closure (differential_function_space k τ N)).map (lie_representation_of_adjoint_generation N)).comap (lie_representation_of_adjoint_generation N)
variable {k τ}
theorem derivation_mem_of_filtration {x y : upper_half_plane_relation g ℤ} (h : lie_representation_of_adjoint_generation N x = lie_representation_of_adjoint_generation N y) (m : y ∈ compatible_derivation k τ N) : x ∈ compatible_derivation k τ N := by
  rw [compatible_derivation, Subring.mem_comap] at m ⊢; rwa [h]
theorem mem_level_of_galois_compatibility {σ : ℂ ≃+* ℂ} {v : ℕ → upper_half_plane_relation g ℤ} (s : ∀ a ∈ k, σ a = a) (h : GaloisLevelCompatibility σ τ τ v) (h3 : congruent_at_prime 3 (v 3) 1)
    (h0 : 0 < N') (d : N ∣ N') : v N' ∈ compatible_derivation k τ N :=
  ⟨v N, Subring.subset_closure ⟨σ, v, s, h, h3, rfl⟩, conjugate_period_lattice_iff_local.1 (h.cyclotomic_exponents_compatible N N' h0 d)⟩
theorem compatible_derivation_antitone_dvd (h0 : 0 < N') (d : N ∣ N') : compatible_derivation k τ N' ≤ compatible_derivation k τ N := by
  rintro x ⟨y, m, e⟩
  refine derivation_mem_of_filtration (conjugate_period_lattice_iff_local.1 ((conjugate_period_lattice_iff_local.2 e.symm).integral_condition_of_dvd d)) (Subring.closure_le.2 ?_ m)
  rintro _ ⟨σ, v, s, h, h3, rfl⟩
  exact mem_level_of_galois_compatibility s h h3 h0 d
theorem symplectic_transpose_mem (l1 : coefficientNorm_1) {σ : ℂ ≃+* ℂ} {v : ℕ → upper_half_plane_relation g ℤ} (s : ∀ a ∈ k, σ a = a) (h : GaloisLevelCompatibility σ τ τ v)
    (h3 : congruent_at_prime 3 (v 3) 1) (h0 : 0 < N) : J (Fin g) ℤ * (v N)ᵀ * -J (Fin g) ℤ ∈ compatible_derivation k τ N := by
  obtain ⟨w, a, b⟩ := (galois_level_compatibility_iff.1 h).2.2.exi_104 (approximate_translations_of_small_range l1 h.tgt)
  obtain ⟨c, -, hc⟩ := h.mul N h0
  refine derivation_mem_of_filtration ?_ (zsmul_mem (mem_level_of_galois_compatibility (σ := σ.symm) (fun x m => σ.symm_apply_eq.2 (s x m).symm)
    (galois_level_compatibility_iff.2 ⟨h.tgt, h.src, a⟩) (conjugate_period_lattice_iff_local.2 (by simpa [conjugate_period_lattice_iff_local.1 h3] using (b 3 three_pos).1)) h0 dvd_rfl) c)
  have e : c • w N = -J (Fin g) ℤ * (c • J (Fin g) ℤ) * w N := by
    rw [mul_smul_comm, neg_mul, J_squared, neg_neg, smul_mul_assoc, one_mul]
  rw [e, map_mul _ _ (w N), map_mul _ (-_), ← conjugate_period_lattice_iff_local.1 hc]
  simp only [map_mul, map_neg, mul_assoc, (b N h0).2, mul_one, mul_neg, neg_mul]
theorem exists_congruent_mem_add_closure (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (h : τ ∈ exi_130 g) {x : upper_half_plane_relation g ℤ} (m : x ∈ compatible_derivation k τ N) :
    ∃ B ∈ AddSubgroup.closure (differential_function_space k τ N), congruent_at_prime N x B := by
  obtain ⟨y, m, e⟩ := m
  let S : Submonoid (upper_half_plane_relation g ℤ) :=
    { carrier := differential_function_space k τ N
      one_mem' := ⟨.refl ℂ, fun _ => 1, fun _ _ => rfl, by
        have := (ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic g).2 1 τ h (.inl fun i j => by simp)
        rwa [(exists_square_decomposition_of_quartic g).1, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 from matrix_transfer_one, ((exists_square_decomposition_of_quartic g).2.2.1 τ).1] at this, conjugate_period_lattice_iff_local.2 rfl, rfl⟩
      mul_mem' := by
        rintro _ _ ⟨σ, v, s, a, b, rfl⟩ ⟨σ', v', s', a', b', rfl⟩
        exact ⟨_, _, fun x m => by rw [RingEquiv.trans_apply, s' x m, s x m], (ring_property_of_nondegenerate l1 exists_square_decomposition_of_quartic g).1 _ _ _ _ _ _ _ a' a,
          conjugate_period_lattice_iff_local.2 (by rw [map_mul, conjugate_period_lattice_iff_local.1 b, conjugate_period_lattice_iff_local.1 b', ← map_mul, mul_one]), rfl⟩ }
  have := Subring.mem_closure_iff.1 m
  rw [show Submonoid.closure (differential_function_space k τ N) = S from S.closure_eq] at this
  exact ⟨y, this, conjugate_period_lattice_iff_local.2 e.symm⟩

theorem con_101 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (a1 : unlikely_intersection_height_bound_2) {X : ℕ} {𝔩 : Lie g} {k' : Equ_100}
    (transfer_of_algebraic_independent_images : k ≤ k') (H : ∀ (τ : WittCoordinateLift (BoundedCentralizerWitness g)) (𝔩 : Lie (BoundedCentralizerWitness g)), (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → galois_coordinate_compatibility σ τ) → ultrafilter_bounded 𝔩 τ → 𝔩 ≤ SiegelGeometry.subobject_of_weighted_submodule τ →
      ∃ N ≤ X, subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation (BoundedCentralizerWitness g) ℚ)) N)
    (o : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k', σ a = a) → ∃ v, GaloisLevelCompatibility σ τ τ v ∧ congruent_at_prime 3 (v 3) 1)
    (t : ultrafilter_bounded 𝔩 τ) (m : 𝔩 ≤ SiegelGeometry.subobject_of_weighted_submodule τ) (h0 : 0 < N) :
    ∃ b, 0 < b ∧ b ≤ X ∧ ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔩 → b • A ∈ compatible_derivation k τ N := by
  obtain ⟨α, a0, a2, a3, le_one_sub_inv_mul⟩ := rational_submodule_coefficient_relation (compatible_derivation k τ N) h0 fun x => derivation_mem_of_filtration (conjugate_period_lattice_iff_local.1 (congruent_iff_eq_add_smul.2 ⟨x, (zero_add _).symm⟩)) (zero_mem _)
  obtain ⟨t1, t2⟩ := repeated_matrix_subobject_bound (f670928 g) exists_affine_fourth_power_repr (fun i => (i, .inl 0)) t
  obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := lie_compatible_arithmetic_action _ α a0
  obtain ⟨h_arg_6425, exists_alg_equiv_of_fixed_values⟩ := c1 (𝔩.map (inst_normalized_inverse_data_linear (f670928 g)))
  have u := SymplecticGroup.symplectic_det a0
  have back : ∀ Y ∈ h_arg_6425, ∃ Y₀ ∈ 𝔩, α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y₀ * α⁻¹ = Y := fun Y y => by
    have e : α * (α⁻¹ * Y * α) * α⁻¹ = Y := by
      rw [← mul_assoc, mul_nonsing_inv_cancel_left _ _ u, mul_nonsing_inv_cancel_right _ _ u]
    obtain ⟨Y₀, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ := (exists_alg_equiv_of_fixed_values _).2 (e ▸ y)
    exact ⟨Y₀, frame_residual, by rw [← e, ← mixed_anticommutator_eq_scaled_delta]; rfl⟩
  obtain ⟨b, evr_100, exi_122, blm_100⟩ := H (upper_half_plane_action α (det_linear_evaluations_eq_det_mul_det (f670928 g) ℂ τ)) h_arg_6425 (fun σ s => by
      obtain ⟨v, wed_100, h3⟩ := o σ s
      replace s := fun a m => s a (transfer_of_algebraic_independent_images m)
      refine symplectic_similitude_product_transport l1 exists_square_decomposition_of_quartic a1 (coordinate_derivative_equivariance (f670928 g) l1 wed_100) a0 h0 fun N' p d => ?_
      rw [rational_repeated_matrix_comparison]
      exact a2 _ (mem_level_of_galois_compatibility s wed_100 h3 p d) (compatible_derivation_antitone_dvd p d (symplectic_transpose_mem l1 s wed_100 h3 p)))
    (((curve_point_vanishing_of_fiber_hypotheses _ _ exists_alg_equiv_of_fixed_values).2.2 _ t1.1.1).2.1 t1) fun Y y => by
      obtain ⟨Y₀, frame_residual, rfl⟩ := back Y y
      exact ((c2 _ t1.1.1).1 _).1 (t2 m ⟨Y₀, frame_residual, rfl⟩)
  refine ⟨b, exi_122, evr_100, fun A hA => ?_⟩
  obtain ⟨A', e⟩ := le_one_sub_inv_mul A
  obtain ⟨B, p, q⟩ := blm_100 A'
  obtain ⟨Y₀, frame_residual, mixed_anticommutator_eq_scaled_delta⟩ := back _ p
  obtain ⟨w, tez_100, rfl⟩ := a3 Y₀ (mixed_anticommutator_eq_scaled_delta ▸ integer_matrix_satisfies_system B)
  have : b • A = Fintype.card (preserves_product_and_polynomial g) • w := by
    refine matrix_transfer_injective ?_
    rw [fibre_relations_nsmul, fibre_relations_nsmul]
    refine sub_eq_zero.1 (eq_zero_of_residue_pairings count_le_succ_height_mul_pi t.1 _ (sub_mem (𝔩.smul_mem _ hA) (𝔩.smul_mem _ frame_residual)) fun Y y => ?_)
    have := q _ ((exists_alg_equiv_of_fixed_values _).1 ⟨Y, y, rfl⟩)
    change ((_ - _) * (α * det_linear_evaluations_eq_det_mul_det (eval_product_coeff_relation (f670928 g)) ℚ Y * α⁻¹)).trace = 0 at this
    rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, e, ← mixed_anticommutator_eq_scaled_delta, ← mul_assoc, trace_mul_comm _ α⁻¹, mul_assoc _ α⁻¹,
      nonsing_inv_mul_cancel_left _ _ u, mul_assoc α, nonsing_inv_mul_cancel_left _ _ u, ← map_mul, trace_repeated_matrix] at this
    rw [sub_mul, trace_sub, smul_mul_assoc, smul_mul_assoc, trace_smul, trace_smul]
    exact this
  rw [this]; exact nsmul_mem tez_100 _

theorem matrix_polynomial_estimate_3 (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (lie_normalizer_reduction_1 : lie_normalizer_reduction_2) (polynomial_matrix_data_5 : small_range_lie_subspace_laws) (lie_compatible_arithmetic_action : continuous_polynomial_condition_36) (eval_eq_zero_of_mapped_theta_vanishing : minimal_prime_count_and_generator_bounds)
    (base : SiegelGeometry.absolute_value_hypothesis) (a1 : unlikely_intersection_height_bound_2) (exists_linear_matrix_bound : SiegelGeometry.theta_relations_field_condition) (pulled_back_operator_condition : integral_extension_condition_3) (c2 : MatrixSubmoduleGeometry.automorphic_period_and_dual_lattice_laws) (f1 : MatrixSubmoduleGeometry.constraint_indicator_product) (g : ℕ) :
    ∃ c : ℕ, ∀ (k : Equ_100) (τ : WittCoordinateLift g) (𝔩 : Lie g),
    (FiniteDimensional ℚ k ∧ ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∃ v, GaloisLevelCompatibility σ τ τ v) → ultrafilter_bounded 𝔩 τ → 𝔩 ≤ SiegelGeometry.subobject_of_weighted_submodule τ →
      ∃ b : ℕ, b ≤ (Module.finrank ℚ k + 2) ^ c ∧ subalgebra_compatibility (𝔩 : Set (upper_half_plane_relation g ℚ)) b ∧ ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔩 → ∀ N, 0 < N →
        ∃ B ∈ AddSubgroup.closure (differential_function_space k τ N), congruent_at_prime N (b • A) B := by
  have integral_base_of_positive_level := SiegelGeometry.finite_place_chordal_distance_properties.T.integral_base_of_positive_level exists_square_decomposition_of_quartic pulled_back_operator_condition f1
  obtain ⟨c, d1⟩ := den exists_affine_fourth_power_repr polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 eval_eq_zero_of_mapped_theta_vanishing base integral_base_of_positive_level exists_linear_matrix_bound g
  obtain ⟨e, d2⟩ := den exists_affine_fourth_power_repr polynomial_continuity_2 lie_normalizer_reduction_1 polynomial_matrix_data_5 eval_eq_zero_of_mapped_theta_vanishing base integral_base_of_positive_level exists_linear_matrix_bound (BoundedCentralizerWitness g)
  obtain ⟨C, d3⟩ := uniform_witt_coordinate_bound l1 exists_square_decomposition_of_quartic base a1 pulled_back_operator_condition c2 f1 g
  obtain ⟨c', hc⟩ := exists_simple_lie_algebra_realization ((Polynomial.C C * Polynomial.X + 2) ^ e)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat] at hc
  refine ⟨c' + c, fun k τ 𝔩 ⟨f, o⟩ t m => ?_⟩
  have sf : ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → galois_coordinate_compatibility σ τ := fun σ s => by
    obtain ⟨v, wed_100⟩ := o σ s
    exact ⟨τ, v, 1, wed_100, by rw [(exists_square_decomposition_of_quartic g).1, show exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1 = 1 from matrix_transfer_one, ((exists_square_decomposition_of_quartic g).2.2.1 τ).1]⟩
  obtain ⟨n, n1, n0, power_growth_estimate_of_le_pow⟩ := d1 k τ 𝔩 f sf t m
  obtain ⟨k', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, o'⟩ := d3 k τ {τ} f fun σ s => by simpa only [Finset.mem_singleton, galois_coordinate_compatibility] using sf σ s
  rw [Finset.card_singleton, mul_one] at ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  obtain ⟨b, exi_122, evr_100, blm_100⟩ : ∃ b, 0 < b ∧ b ≤ (Module.finrank ℚ k + 2) ^ c' ∧
      ∀ N, 0 < N → ∀ A, exists_derivation_over_algebraic_extension A ∈ 𝔩 → b • A ∈ compatible_derivation k τ N := by
    by_contra! hn
    choose! F fixed_subfield A hA hF using hn
    have p : 0 < ∏ b ∈ Finset.Icc 1 ((Module.finrank ℚ k + 2) ^ c'), F b :=
      Finset.prod_pos fun b h => fixed_subfield b (Finset.mem_Icc.1 h).1 (Finset.mem_Icc.1 h).2
    obtain ⟨b, exi_122, evr_100, blm_100⟩ := con_101 l1 exists_square_decomposition_of_quartic exists_affine_fourth_power_repr count_le_succ_height_mul_pi lie_compatible_arithmetic_action a1 shifted_commutator_sandwich_eq_zero (fun τ 𝔩 => d2 k' τ 𝔩 mul_106) o' t m p
    replace evr_100 := evr_100.trans ((Nat.pow_le_pow_left (Nat.add_le_add_right ad_mul_vec_eq_inclusion_mul_ad_mul_projection 2) e).trans (hc _))
    exact hF b exi_122 evr_100 (compatible_derivation_antitone_dvd p (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.2 ⟨exi_122, evr_100⟩)) (blm_100 _ (hA b exi_122 evr_100)))
  refine ⟨b * n, by rw [pow_add]; exact Nat.mul_le_mul evr_100 n1, ⟨by positivity, fun A => ?_⟩, fun A a N h0 =>
    exists_congruent_mem_add_closure l1 exists_square_decomposition_of_quartic t.1.1 ?_⟩
  · obtain ⟨B, p, q⟩ := power_growth_estimate_of_le_pow (b • A)
    refine ⟨B, p, fun Y y => ?_⟩
    rw [← q Y y, show exists_derivation_over_algebraic_extension (b • A) = _ from fibre_relations_nsmul b A, smul_smul, Nat.cast_mul, mul_comm (b : ℚ)]; rfl
  · rw [mul_comm, mul_smul]; exact nsmul_mem (blm_100 N h0 A a) _

end finite_scale_index.ClosedProjectiveEmbedding
