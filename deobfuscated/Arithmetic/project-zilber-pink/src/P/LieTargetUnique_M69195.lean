import P.AffineLieMorphism_M32134
import P.TangentMinorCrossIdentity_M02029
import P.ExistsUniformValuationBoundOfIsAlgebra_M86423

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex
open finite_scale_index.bounded_affine_hypersurface_realization (HermitianLieRepresentation InvolutionPreservingRepresentation complex_matrix_condition_9 coefficient_bound_of_algebraic_independence weighted_derivative_sequence valuation_bound_weighted_family RationalBoxApproximation FilteredCoefficientConditions WeightedIrreducibilityBounds WeightedUnitaryPair Ari_100 lift_residue_array period_map_absolute_value_bound polynomial_degree_condition_11)
open finite_scale_index.W (aeval_eq_zero_iff_of_prime_relation bifiltration_and_deriv_compatibility_of_over matrix_sequence_congruence)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
variable {D : IsHypersurfacePresentation} {J : complex_coordinate_condition D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : InvariantTensorStabilizer → ι → ℤ}
  {𝔪 h_arg_1812 : Submodule ℂ (InvolutionPreservingRepresentation ι)} {ρ : complex_coordinate_condition D.n ℂ →ₗ[ℂ] InvolutionPreservingRepresentation ι} {σ τ : InvariantTensorStabilizer} {x y : complex_coordinate_condition D.n ℂ} {X Y K K' : InvolutionPreservingRepresentation ι} {U : Finset ι}
  {t : transform_compatible D.n ℚ}

theorem lie_target_unique (x : complex_coordinate_condition D.n ℂ) : bounded_affine_hypersurface_realization.exists_alg_equiv_of_fixed_values ρ K K' x = K' * ρ x * K := (mul_assoc _ _ _).symm
omit [DecidableEq ι] in
theorem matrix_condition_mul_3 (a : complex_matrix_condition_9 E X) (b : complex_matrix_condition_9 E Y) : complex_matrix_condition_9 E (X * Y) := fun p q => by
  rw [mul_apply]; exact sum_mem fun k _ => mul_mem (a p k) (b k q)
theorem restriction_eq_signed_diagonal (U : Finset ι) : valuation_bound_weighted_family U = 1 - (weighted_derivative_sequence U + weighted_derivative_sequence U) := by
  rw [valuation_bound_weighted_family, weighted_derivative_sequence, ← diagonal_one, diagonal_add, diagonal_sub]
  exact congrArg diagonal (funext fun p => by split_ifs <;> norm_num)
theorem commute_involution_iff : valuation_bound_weighted_family U * X = X * valuation_bound_weighted_family U ↔ weighted_derivative_sequence U * X = X * weighted_derivative_sequence U := by
  rw [restriction_eq_signed_diagonal]
  exact ⟨fun a => smul_right_injective _ (two_ne_zero (α := ℂ)) (by
    simp only [two_smul]; linear_combination (norm := noncomm_ring) -a), fun a => by linear_combination (norm := noncomm_ring) -a - a⟩
theorem fixed_real_and_imag {n : ℕ} (w : complex_coordinate_condition n ℂ) : ∃ a b : complex_coordinate_condition n ℝ, w = block_mem_lie_algebra_iff a + I • block_mem_lie_algebra_iff b ∧
    ∀ M : transform_compatible n ℝ, M.map ofReal *ᵥ w = w → M *ᵥ a = a ∧ M *ᵥ b = b :=
  ⟨fun i => (w i).re, fun i => (w i).im, funext fun i => by simp [block_mem_lie_algebra_iff, mul_comm I], fun M e =>
    ⟨funext fun i => by simpa [mulVec, dotProduct] using congrArg re (congrFun e i),
      funext fun i => by simpa [mulVec, dotProduct] using congrArg im (congrFun e i)⟩⟩

variable (R : HermitianLieRepresentation D J E h ν 𝔪 ρ)
include R
theorem hermitian_representation_extension (o : WeightedUnitaryPair E h ν 𝔪 K K') : HermitianLieRepresentation D J E h ν 𝔪 (bounded_affine_hypersurface_realization.exists_alg_equiv_of_fixed_values ρ K K') := by
  obtain ⟨i, shifted_commutator_sandwich_eq_zero, mul_106, u⟩ := o.inv
  have i' := mul_eq_one_comm.1 i
  have j : K'ᴴ * Kᴴ = 1 := by rw [← conjTranspose_mul, i, conjTranspose_one]
  refine ⟨R.mem, fun x y => ?_, fun k => ?_, fun x => ?_, fun x a => R.inj x fun σ => ?_, fun x => ?_, fun X a => ?_, fun σ x => ?_⟩
  · rw [lie_target_unique, lie_target_unique, lie_target_unique, R.lie]
    linear_combination (norm := noncomm_ring) K' * ρ y * i * ρ x * K - K' * ρ x * i * ρ y * K
  · rw [lie_target_unique]; exact matrix_condition_mul_3 (matrix_condition_mul_3 mul_106 (R.exists_uniform_residue_bound k)) shifted_commutator_sandwich_eq_zero
  · rw [lie_target_unique, lie_target_unique, conjTranspose_mul, conjTranspose_mul]
    have := R.ad_kernel_stable x
    generalize diagonal h = H at *
    linear_combination (norm := noncomm_ring) Kᴴ * this * K - Kᴴ * (ρ x)ᴴ * K'ᴴ * u + Kᴴ * (ρ x)ᴴ * j * H * K -
      u * K' * ρ (star x) * K + Kᴴ * H * i * ρ (star x) * K
  · have := a σ
    rw [lie_target_unique] at this
    linear_combination (norm := noncomm_ring) K * this * K' - i * ρ (σ ∘ x) * K * K' - ρ (σ ∘ x) * i
  · rw [lie_target_unique]; exact (o.exists_spanning_field_generators _ (R.ran x)).2
  · obtain ⟨x, b, c⟩ := R.lift _ (o.exists_spanning_field_generators X a).1
    exact ⟨x, by rw [lie_target_unique, b]; linear_combination (norm := noncomm_ring) i' * X * K' * K + X * i',
      fun σ => (c σ).imp_right fun z => by rw [lie_target_unique, z, mul_zero, zero_mul]⟩
  · rw [lie_target_unique, lie_target_unique, R.con_105, mul_smul_comm, smul_mul_assoc]
    have c := o.adjoint_commutator_estimate σ
    generalize coefficient_bound_of_algebraic_independence (ν σ) = G at *
    congr 1
    linear_combination (norm := noncomm_ring) -(K' * ρ x * c) + K' * c * K' * ρ x * K - i' * G * K' * ρ x * K + K' * G * i * ρ x * K
theorem subset_polynomial_iff_double_bracket : bounded_affine_hypersurface_realization.subset_polynomial (ν σ) (ρ (S σ.symm x)) ↔ ρ (S σ.symm (-B D.L (block_mem_lie_algebra_iff J) (B D.L (block_mem_lie_algebra_iff J) x))) = ρ (S σ.symm x) := by
  rw [map_neg, map_neg, conjugate_representation_formula R, conjugate_representation_formula R, ← Matrix.ext_iff]
  have c : σ.symm I * σ.symm I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]
  generalize ρ (S σ.symm x) = X, σ.symm I = z at *
  refine forall₂_congr fun p q => ?_
  simp only [coefficient_bound_of_algebraic_independence, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply, mul_diagonal, diagonal_mul, smul_eq_mul]
  refine ⟨fun a => (eq_or_ne (X p q) 0).elim (fun e => by simp [e]) fun e => ?_, fun a e => Int.cast_injective (α := ℂ)
    (mul_left_cancel₀ e ?_)⟩
  · have : ((ν σ q : ℂ) - ν σ p) ^ 2 = 1 := by exact_mod_cast a e
    linear_combination X p q * this - ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
  · push_cast; linear_combination a + ((ν σ q : ℂ) - ν σ p) ^ 2 * X p q * c
theorem subset_polynomial_of_tensor_action {v : complex_coordinate_condition D.n ℝ} (a : finite_scale_index.L.subset_polynomial D.L J v) (σ : InvariantTensorStabilizer) : bounded_affine_hypersurface_realization.subset_polynomial (ν σ) (ρ (S σ.symm (block_mem_lie_algebra_iff v))) :=
  (subset_polynomial_iff_double_bracket R).2 (by rw [← coordinates_ad_mul_vec, ← coordinates_ad_mul_vec, adjoint_condition_iff.1 a, complexify_vector_neg, neg_neg])
variable (a2 : SiegelGeometry.F.complex_automorphism_orbit_laws)
include a2
open Classical in
theorem valuation_projection_apply (σ : InvariantTensorStabilizer) : ∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), ∀ τ v,
    ρ (S τ (block_mem_lie_algebra_iff (P *ᵥ v))) = if PadicComplexValuation E (σ.trans τ) (.refl ℂ) then ρ (S τ (block_mem_lie_algebra_iff v)) else 0 := by
  have cm := R.mem.2.1
  obtain ⟨θ, h_le_4518, -, h_loc_18791, h_loc_8123, T, T1, -⟩ := height_data_reindex cm
  obtain ⟨ω, omega_inl, weight_middle_variable⟩ := smul_mem_sum_bound R a2 h_le_4518 h_loc_18791
  have ind : ∀ s : Finset InvariantTensorStabilizer, ∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), ∀ τ v,
      ρ (S τ (block_mem_lie_algebra_iff (P *ᵥ v))) = (∏ z ∈ s, (θ - τ (z θ)) / (τ (σ θ) - τ (z θ))) • ρ (S τ (block_mem_lie_algebra_iff v)) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, Submodule.subset_span ⟨1, fun z => Commute.one_left _, trace_ratio_one⟩, by simp⟩
    | insert z s d ih =>
      obtain ⟨P, p1, p2⟩ := ih
      refine ⟨((σ θ).re - (z θ).re)⁻¹ • (bifiltration_and_deriv_compatibility_of_over ω * P + -(z θ).re • P), Submodule.smul_mem _ _ (add_mem ((Submodule.span_le
        (p := .comap (LinearMap.mulLeft ℝ (bifiltration_and_deriv_compatibility_of_over ω)) (Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D)))).2 ?_ p1) (Submodule.smul_mem _ _ p1)), fun τ v => ?_⟩
      · rintro _ ⟨a, b, rfl⟩
        exact Submodule.subset_span ⟨ω * a, fun z => Commute.mul_left (omega_inl z) (b z), matrix_transform_mul_1 ω a⟩
      · rw [smul_mulVec, add_mulVec, smul_mulVec, ← mulVec_mulVec, complexification_real_smul_1, complexification_add, complexification_real_smul_1, show block_mem_lie_algebra_iff (bifiltration_and_deriv_compatibility_of_over ω *ᵥ _) = _ from complex_coordinates_mul_vec ω _]
        push_cast
        rw [of_real_re_apply_eq_of_star_eq cm σ h_le_4518 h_loc_18791, of_real_re_apply_eq_of_star_eq cm z h_le_4518 h_loc_18791, map_smul_semilinear, map_add, map_smul_semilinear, stabilizer_commutes_quadratic_mul_vec, map_smul, map_add, map_smul, weight_middle_variable, p2,
          Finset.prod_insert d, map_inv₀, map_sub, map_neg, div_eq_mul_inv (θ - τ (z θ))]
        module
  obtain ⟨P, p1, p2⟩ := ind (T.filter fun z => z θ ≠ σ θ)
  refine ⟨P, p1, fun τ v => (p2 τ v).trans ?_⟩
  split_ifs with a
  · have e : τ (σ θ) = θ := a θ h_le_4518 h_loc_18791
    rw [Finset.prod_eq_one fun z b => by
      rw [e]; exact div_self (sub_ne_zero.2 (e.symm.trans_ne (τ.injective.ne (Finset.mem_filter.1 b).2.symm))), one_smul]
  · obtain ⟨z, b, c⟩ := T1 τ.symm
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨b, fun e => a (h_loc_8123 _ _ (τ.eq_symm_apply.1 (e.symm.trans c)))⟩) (by simp [c]), zero_smul]
variable (l : Ari_100 E h ν 𝔪 h_arg_1812 U)
include l
theorem exists_nonzero_idempotent_in_span (e : ∀ x, ρ (com_124 t *ᵥ x) = valuation_bound_weighted_family U * ρ x * valuation_bound_weighted_family U) : ∃ P ∈ Submodule.span ℝ (bifiltration_and_deriv_compatibility_of_over '' matrix_sequence_congruence D), P ≠ 0 ∧ P * P = P ∧
    ∀ W : Submodule ℝ (complex_coordinate_condition D.n ℝ), (∀ x ∈ W, P *ᵥ x = x ∧ x ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ x = 0 ∧
      ∀ v ∈ D.pp J, aeval_eq_zero_iff_of_prime_relation t v = v → ad D.L ℝ v *ᵥ x ∈ W) → W = ⊥ := by
  have blo_104 := mem_homogeneous_system_1 R.mem.1
  obtain ⟨σ, hσ⟩ := l.nd
  obtain ⟨P, p1, p2⟩ := valuation_projection_apply R a2 σ
  refine ⟨P, p1, fun z => (exists_image_ne_zero R).elim fun v a => a ?_, ext_iff_mulVec.2 fun v => block_map_injective (exists_polynomial_lift_2 R fun τ => ?_), fun W w => ?_⟩
  · have := p2 σ.symm (cartier_operator_of_perfect_field v)
    rw [if_pos (show PadicComplexValuation E (σ.trans σ.symm) (.refl ℂ) from fun u _ _ => σ.symm_apply_apply u), z, zero_mulVec, show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field v) = intermediate_field_of_polynomial_hypotheses v from rfl, matrix_action_invariant,
      show block_mem_lie_algebra_iff 0 = (0 : complex_coordinate_condition D.n ℂ) from rfl, map_zero, map_zero] at this
    exact this.symm
  · rw [← mulVec_mulVec, p2, p2]
    split_ifs <;> rfl
  obtain ⟨V, v1, v2⟩ : ∃ V : Submodule ℂ (complex_coordinate_condition D.n ℂ), (∀ x ∈ W, block_mem_lie_algebra_iff x ∈ V) ∧
      ∀ N : Submodule ℂ (complex_coordinate_condition D.n ℂ), (∀ x ∈ W, block_mem_lie_algebra_iff x ∈ N) → ∀ x ∈ V, x ∈ N := ⟨.span ℂ (block_mem_lie_algebra_iff '' W), fun x a =>
    Submodule.subset_span ⟨x, a, rfl⟩, fun N a _ b => Submodule.span_le.2 (Set.image_subset_iff.2 a) b⟩
  have affine_lie_morphism_of_torsion_fixed : ∀ x ∈ V, S σ.symm x ∈ AffineLieMorphism E ρ := fun x a => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2
    (mem_affine_lie_morphism_iff.2 fun τ => (em _).imp_right fun p => by
      rw [reindex_reindex_1, ← (w x a).1, p2, if_neg fun q => p fun u b c => (congrArg τ (σ.symm_apply_apply u)).symm.trans (q u b c)])) x a)
  have st := hσ ((V.comap (S σ)).map ρ) (by rintro _ ⟨x, -, rfl⟩; exact R.ran x) fun X a b => by
    obtain ⟨u, u1, rfl⟩ := exists_affine_lie_preimage R (l.cont_diff_at_smul_fderiv_apply.2.1 a)
    obtain ⟨u, rfl⟩ : ∃ u', u = S σ.symm u' := ⟨_, (symm_action_action σ u).symm⟩
    have inj : ∀ y, S σ.symm y ∈ AffineLieMorphism E ρ → ρ (S σ.symm y) = ρ (S σ.symm u) → y = u := fun y c d => by
      rw [← action_symm_cancel σ y, affine_lie_injective R c u1 d, action_symm_cancel]
    obtain ⟨c, d, f, g⟩ := fixed_real_and_imag u
    have g1 := g (-(ad D.L ℝ J * ad D.L ℝ J)) (by
      rw [Matrix.map_neg _ ofReal_neg, show (ad D.L ℝ J * ad D.L ℝ J).map ofReal = _ from Matrix.map_mul (f := ofRealHom), neg_mulVec, ← mulVec_mulVec]
      erw [← ad_complexification]
      exact inj _ (by rw [map_neg, ← bracket_eq_ad_mul_vec_1, ← bracket_eq_ad_mul_vec_1, action_map_binary_operation, action_map_binary_operation]; exact neg_mem (bracket_mem_affine_lie_morphism R _ (bracket_mem_affine_lie_morphism R _ u1))) ((subset_polynomial_iff_double_bracket R).1 b))
    have g2 := g (bifiltration_and_deriv_compatibility_of_over t) (inj (com_124 t *ᵥ u) (mem_affine_lie_morphism_iff.2 fun τ => (mem_affine_lie_morphism_iff.1 u1 τ).imp_right fun z => by
      rw [stabilizer_commutes_quadratic_mul_vec, stabilizer_commutes_quadratic_mul_vec, e, z, mul_zero, zero_mul]) (by rw [stabilizer_commutes_quadratic_mul_vec, e, commute_involution_iff.2 (l.cont_diff_at_smul_fderiv_apply.2.2 _ a), mul_assoc, l.transformed_chart_value.inv.1, mul_one]))
    simp only [neg_mulVec, ← mulVec_mulVec, neg_eq_iff_eq_neg, ← adjoint_condition_iff, ← mem_fiber_iff blo_104] at g1
    have k : ∀ v ∈ D.pp J, aeval_eq_zero_iff_of_prime_relation t v = v → ∀ x ∈ V, B D.L (block_mem_lie_algebra_iff v) x ∈ V := fun v i j x m => Submodule.mem_comap.1 (v2 _
      (fun x m => Submodule.mem_comap.2 (by rw [← coordinates_ad_mul_vec]; exact v1 _ ((w x m).2.2 v i j))) x m)
    rintro _ ⟨z, m, rfl⟩
    refine ⟨_, Submodule.mem_comap.2 ?_, representation_bracket R _ z⟩
    rw [action_map_binary_operation, action_symm_cancel, f, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    exact add_mem (k c g1.1 g2.1 _ m) (V.smul_mem _ (k d g1.2 g2.2 _ m))
  refine eq_bot_iff.2 fun x a => block_map_injective (faithful_killing_representation blo_104 (fun y b => Submodule.mem_comap.1 (v2 _ (fun x a => Submodule.mem_comap.2 (by
    rw [scalar_action_fixes_real]; exact v1 x a)) y b)) (fun y b => ?_) _ (v1 x a) fun y b => (toBilin'_apply' _ _ _).symm.trans
      (LinearMap.mem_ker.1 (v2 _ (fun y b => LinearMap.mem_ker.2 ?_) y b)))
  · obtain ⟨z, c, d⟩ := Submodule.smul_mem _ (σ.symm I) (neg_mem (st _ ⟨S σ.symm y, Submodule.mem_comap.2 (by rwa [action_symm_cancel]), rfl⟩))
    have f := affine_lie_morphism_of_torsion_fixed _ c
    rw [symm_action_action] at f
    rw [neg_sub, ← conjugate_representation_formula R] at d
    rw [← action_symm_cancel σ (B D.L _ y), ← affine_lie_injective R f (by rw [action_map_binary_operation]; exact bracket_mem_affine_lie_morphism R _ (affine_lie_morphism_of_torsion_fixed y b)) d]
    exact c
  · have c := (w _ (add_mem a b)).2.1
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, (w x a).2.1, (w y b).2.1, scaled_pairing_comm y] at c
    rw [toBilin'_apply', ← block_pairing_formula, show x ⬝ᵥ _ = 0 by linarith, ofReal_zero]
theorem exists_commuting_isometry_fixing_base : ∃ t, (∀ x, ρ (com_124 t *ᵥ x) = valuation_bound_weighted_family U * ρ x * valuation_bound_weighted_family U) ∧ D.OrderedFamilyIso D t ∧ t * t = 1 ∧ (∀ ω ∈ matrix_sequence_congruence D, ω * t = t * ω) ∧
    aeval_eq_zero_iff_of_prime_relation t J = J := by
  have R' := hermitian_representation_extension R l.transformed_chart_value
  obtain ⟨t, e⟩ := exists_rational_matrix_realization R a2 (LinearMap.mulLeft ℂ (valuation_bound_weighted_family U) ∘ₗ LinearMap.mulRight ℂ (valuation_bound_weighted_family U)) fun v =>
    ⟨R'.ran (intermediate_field_of_polynomial_hypotheses v), mem_ring_iff_uniform_scaling R' (rational_vector_mem_algebra v), by have := weight_intertwine_neg R' (intermediate_field_of_polynomial_hypotheses v); rwa [matrix_action_invariant] at this⟩
  replace e : ∀ x, ρ (com_124 t *ᵥ x) = bounded_affine_hypersurface_realization.exists_alg_equiv_of_fixed_values ρ (valuation_bound_weighted_family U) (valuation_bound_weighted_family U) x := e
  have e' := fun x => (e x).trans (lie_target_unique x)
  have hb : ∀ x y, com_124 t *ᵥ B D.L x y = B D.L (com_124 t *ᵥ x) (com_124 t *ᵥ y) := fun x y => exists_polynomial_lift_2 R fun σ => by
    simp only [stabilizer_commutes_quadratic_mul_vec, action_map_binary_operation, e, representation_bracket R, representation_bracket R']
  have tt : ∀ x, com_124 t *ᵥ com_124 t *ᵥ x = x := fun x => exists_polynomial_lift_2 R fun σ => by
    rw [stabilizer_commutes_quadratic_mul_vec, stabilizer_commutes_quadratic_mul_vec, e', e']
    linear_combination (norm := noncomm_ring) l.transformed_chart_value.inv.1 * ρ (S σ x) * valuation_bound_weighted_family U * valuation_bound_weighted_family U + ρ (S σ x) * l.transformed_chart_value.inv.1
  have hj : ∀ x, com_124 t *ᵥ B D.L (block_mem_lie_algebra_iff J) x = B D.L (block_mem_lie_algebra_iff J) (com_124 t *ᵥ x) := fun x => exists_polynomial_lift_2 R fun σ => by
    rw [← σ.symm_symm, stabilizer_commutes_quadratic_mul_vec, e, conjugate_representation_formula R', conjugate_representation_formula R, stabilizer_commutes_quadratic_mul_vec, e]
  have t1 : t * t = 1 := ext_iff_mulVec.2 fun v => rat_matrix_map_injective (by rw [← mulVec_mulVec, coordinate_matrix_action_1, coordinate_matrix_action_1, tt, one_mulVec])
  have affine_row_derivative : aeval_eq_zero_iff_of_prime_relation t J = J := block_map_injective (sub_eq_zero.1 (eq_zero_of_pairing_zero_1 (mem_homogeneous_system_1 R.mem.1) fun y => by
    rw [← tt y, map_sub, LinearMap.sub_apply, complex_coordinates_mul_vec, ← hb, hj, sub_self]))
  have hq : Top.U.rectangular_matrix_condition D.L D.L t := fun x => ext_iff_mulVec.2 fun v => rat_matrix_map_injective (by simp only [← mulVec_mulVec, bilinear_form_transform, coordinate_matrix_action_1 t, hb])
  refine ⟨t, e', ⟨(rank_of_isUnit t (IsUnit.of_mul_eq_one _ t1)).trans (Fintype.card_fin _), rfl, hq, fun y a => ?_⟩, t1,
    fun ω a => ?_, affine_row_derivative⟩
  · have := Top.U.maps_to_substitution_relations (L := D.L) (L' := D.L) (α := exists_positive_trace_ratio t) (fun y => SurjectiveParabolicLieEndomorphism.homogeneous_system_of_integral_extension (hq.derivation_valuation_bound_mono ℝ) ((matrix_transform_mul_1 t t).symm.trans
      ((congrArg exists_positive_trace_ratio t1).trans trace_ratio_one))) ((orbit_eq_of_mem R.mem.1).ge a)
    rwa [show exists_positive_trace_ratio t *ᵥ J = J from affine_row_derivative, orbit_eq_of_mem R.mem.1] at this
  · obtain ⟨f, -, -, b⟩ := exists_self_adjoint_scalar_action R a
    exact ext_iff_mulVec.2 fun v => rat_matrix_map_injective (exists_polynomial_lift_2 R fun σ => by
      simp only [← mulVec_mulVec, coordinate_matrix_action_1, stabilizer_commutes_quadratic_mul_vec, e', b, mul_smul_comm, smul_mul_assoc])
omit R l
theorem mat_100 : polynomial_degree_condition_11 := fun D J E ι _ _ h ν 𝔪 ρ R => ⟨fun _ _ => hermitian_representation_extension R, fun h_arg_1812 U K K' l o tr s1 s2 mul_vec_eq_zero_of_det_ne_zero => by
  have R' := hermitian_representation_extension R o
  obtain ⟨t, a1, a2'⟩ := exists_commuting_isometry_fixing_base R a2 (l 0)
  obtain ⟨t', evr_100, blm_100⟩ := exists_commuting_isometry_fixing_base R' a2 (l 1)
  have a : period_map_absolute_value_bound ρ (valuation_bound_weighted_family (U 0)) t := fun x => by rw [a1, mul_assoc, (l 0).transformed_chart_value.inv.1, mul_one]
  have b : period_map_absolute_value_bound (bounded_affine_hypersurface_realization.exists_alg_equiv_of_fixed_values ρ K K') (valuation_bound_weighted_family (U 1)) t' := fun x => by rw [evr_100, mul_assoc, (l 1).transformed_chart_value.inv.1, mul_one]
  refine ⟨![t, t'], ⟨⟨s1, s2, mul_vec_eq_zero_of_det_ne_zero, R.mem.1⟩, Fin.forall_fin_two.2 ⟨a2', blm_100⟩, fun v c d => block_map_injective (R.inj _ fun σ => ?_),
    Fin.forall_fin_two.2 ⟨exists_nonzero_idempotent_in_span R a2 (l 0) a1, exists_nonzero_idempotent_in_span R' a2 (l 1) evr_100⟩⟩, a, b⟩
  refine tr σ.symm (ρ (S σ (block_mem_lie_algebra_iff v))) (R.ran _) (subset_polynomial_of_tensor_action R ((mem_fiber_iff (mem_homogeneous_system_1 R.mem.1)).1 c) σ.symm) ?_ ?_
  · rw [← a, ← stabilizer_commutes_quadratic_mul_vec, ← complex_coordinates_mul_vec, show aeval_eq_zero_iff_of_prime_relation t v = -v from d 0, complexify_vector_neg, map_neg, map_neg, neg_mul]
  · rw [← lie_target_unique, ← b, ← stabilizer_commutes_quadratic_mul_vec, ← complex_coordinates_mul_vec, show aeval_eq_zero_iff_of_prime_relation t' v = -v from d 1, complexify_vector_neg, map_neg, map_neg, neg_mul]⟩

end finite_scale_index.LT.A
