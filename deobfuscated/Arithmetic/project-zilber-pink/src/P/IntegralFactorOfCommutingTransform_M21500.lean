import P.MapAevalEqZeroOfKerLe_M39382
import P.EvalAppendRenameRight_M22530

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArithmeticMatrix.matrix_analytic_at
open Matrix finite_scale_index finite_scale_index.L ArithmeticMatrix.S
open SiegelGeometry (upper_half_plane_relation PlaceSpecialization exi_130 complex_of_rooted_direction_system coefficientNorm_1 WittCoordinateLift)
open is_admissible_matrix (bounded_aeval_of_common_denominator bilinear_operation_bound block_coordinate_linearity_and_recovery is_projective_tensor_power IteratedIdealBounds)
variable {n g r : ℕ} {𝔲 : is_admissible_matrix.Sub r} {D : ApproximateRootTranslations n} {ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ} {τ : WittCoordinateLift g} {x y : complex_coordinate_condition n ℝ} {a : upper_half_plane_relation g ℝ}

theorem trace_transpose_mul_pos {ι κ : Type} [Fintype ι] [Fintype κ] {Q : Matrix ι ι ℝ} (h : Q.PosDef) {V : Matrix ι κ ℝ} (z : V ≠ 0) :
    0 < (Vᵀ * Q * V).trace := by
  obtain ⟨j, c⟩ : ∃ j, V.col j ≠ 0 := by_contra fun c => z (Matrix.ext fun i j => congrFun (not_not.1 fun q => c ⟨j, q⟩) i)
  rw [Matrix.mul_assoc]
  exact Finset.sum_pos' (fun j _ => h.posSemidef.dotProduct_mulVec_nonneg (V.col j)) ⟨j, Finset.mem_univ j, h.dotProduct_mulVec_pos c⟩
theorem central_specialization_eq_zero (h : PlaceSpecialization a) (c : ∀ b, PlaceSpecialization b → a * b = b * a) : a = 0 := matrix_ext_of_eval_eq fun u => by
  have j := J_squared (Fin g) ℝ
  have e := c (vecMulVec u u * J (Fin g) ℝ) (by simp [PlaceSpecialization, J_transpose, mul_assoc])
  have e' : a * vecMulVec u u + vecMulVec u u * aᵀ = 0 := by
    rw [PlaceSpecialization] at h
    linear_combination (norm := noncomm_ring) (a * vecMulVec u u + vecMulVec u u * aᵀ) * j - e * J (Fin g) ℝ - vecMulVec u u * h * J (Fin g) ℝ
  have := congrArg (fun A => u ⬝ᵥ A *ᵥ a *ᵥ u) e'
  simp only [add_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul,
    zero_mulVec, dotProduct_zero, dotProduct_mulVec u aᵀ, vecMul_transpose] at this
  have p : ∀ w : SiegelGeometry.power_series_order_ideal g → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  obtain q | q := mul_eq_zero.1 (show (a *ᵥ u) ⬝ᵥ (a *ᵥ u) * (u ⬝ᵥ u) = 0 by
    nlinarith [mul_nonneg (p (a *ᵥ u)) (p u), mul_self_nonneg (u ⬝ᵥ a *ᵥ u)]) <;> simp [dotProduct_self_eq_zero.1 q]
theorem zero_off_diagonal_block_formula (c : ℝ) (a : upper_half_plane_relation g ℝ) : bounded_aeval_of_common_denominator c a (0 : is_projective_tensor_power g r ℝ) 0 =
    reindex (is_admissible_matrix.spe_100 g r) (is_admissible_matrix.spe_100 g r) (fromBlocks a 0 0 (fromBlocks (-c • 1) 0 0 (c • 1))) := by simp [bounded_aeval_of_common_denominator, is_admissible_matrix.eval_sum_elim_eq_algebra_map_mul]
theorem real_block_specialization {q a' : upper_half_plane_relation g ℝ} (e : aᵀ * q = -(q * a')) (c : ℝ) :
    (bounded_aeval_of_common_denominator c a (0 : is_projective_tensor_power g r ℝ) 0)ᵀ * reindex (is_admissible_matrix.spe_100 g r) (is_admissible_matrix.spe_100 g r) (fromBlocks q 0 0 1) =
      -(reindex (is_admissible_matrix.spe_100 g r) (is_admissible_matrix.spe_100 g r) (fromBlocks q 0 0 1) * bounded_aeval_of_common_denominator (-c) a' 0 0) := by
  simp only [zero_off_diagonal_block_formula, transpose_submatrix, reindex_apply, submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply]
  ext i j
  obtain ⟨i | i | i, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective i <;> obtain ⟨j | j | j, rfl⟩ := (is_admissible_matrix.spe_100 g r).surjective j <;> simp [e]
def period_representation_condition_1 (ρ : complex_coordinate_condition n ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ) (τ : WittCoordinateLift g) (y : complex_coordinate_condition n ℝ) : Prop := τ ∈ exi_130 g ∧ exi_111 ρ ℝ y = bounded_aeval_of_common_denominator 0 ((2 : ℝ)⁻¹ • complex_of_rooted_direction_system τ) 0 0
namespace Int_100
variable (P : Int_100 𝔲 D ρ)
include P
theorem gram_form_eq_quadratic_of_sum {Q : upper_half_plane_relation (g + r) ℝ} (h : Q.PosDef) : ∃ H : transform_compatible n ℝ, H.PosDef ∧
    ∀ x x', (exi_111 ρ ℝ x)ᵀ * Q = -(Q * exi_111 ρ ℝ x') → (ad D.L ℝ x)ᵀ * H = -(H * ad D.L ℝ x') := by
  obtain ⟨H, e⟩ : ∃ H : transform_compatible n ℝ, ∀ u v, u ⬝ᵥ H *ᵥ v = ((exi_111 ρ ℝ u)ᵀ * Q * exi_111 ρ ℝ v * Q⁻¹).trace :=
    ⟨of fun i j => ((minpoly_eq_of_monic_irreducible ℝ (ρ (Pi.single i 1)))ᵀ * Q * minpoly_eq_of_monic_irreducible ℝ (ρ (Pi.single j 1)) * Q⁻¹).trace, fun u v => by
      simp only [span_image_injective_comp, transpose_sum, transpose_smul, Finset.sum_mul, smul_mul_assoc, trace_sum, trace_smul]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, trace_sum, trace_smul, dotProduct, mulVec, of_apply,
        smul_eq_mul, mul_comm (v _)]⟩
  have s : Qᵀ = Q := h.1
  have s' : Q⁻¹ᵀ = Q⁻¹ := h.inv.1
  have i := mul_nonsing_inv Q h.det_pos.ne'.isUnit
  have i' := mul_eq_one_comm.1 i
  refine ⟨H, PosDef.of_dotProduct_mulVec_pos ((conjTranspose_eq_transpose_of_trivial _).trans (exists_endomorphism_of_transcendence_basis fun u v => ?_)) fun u z => ?_,
    fun x x' q => exists_endomorphism_of_transcendence_basis fun u v => ?_⟩
  · rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm, e, e, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, s, s']
    rw [trace_mul_comm, mul_assoc _ Q]
  · let f := reindexAlgEquiv ℝ ℝ (finSumFinEquiv (m := g + r) (n := g + r))
    have := LT.A.height_bound_of_valuation_bounds (Q := f Q) (A := f (exi_111 ρ ℝ u)) (B := f (-(Q⁻¹ * (exi_111 ρ ℝ u)ᵀ * Q))) (h.submatrix finSumFinEquiv.symm.injective)
      (by rw [show (f (exi_111 ρ ℝ u))ᵀ = f (exi_111 ρ ℝ u)ᵀ from rfl, ← map_mul, ← map_mul, ← map_neg, mul_neg, neg_neg, ← mul_assoc, ← mul_assoc, i,
        one_mul]) fun c => z (P.minor_rank_condition ((f.map_eq_zero_iff.1 c).trans (map_zero _).symm))
    rw [← map_mul, show ∀ A, (f A).trace = A.trace from fun A => Equiv.sum_comp finSumFinEquiv.symm fun i => A i i, mul_neg, trace_neg,
      neg_neg_iff_pos, mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc] at this
    rwa [star_trivial, e]
  · rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, e, e, P.minor_transform_mul_reverse, P.minor_transform_mul_reverse,
      eq_neg_iff_add_eq_zero, ← trace_add, ← sub_eq_zero.2 (trace_mul_comm ((exi_111 ρ ℝ u)ᵀ * Q * exi_111 ρ ℝ v * Q⁻¹) (exi_111 ρ ℝ x)ᵀ), ← trace_sub,
      transpose_sub, transpose_mul, transpose_mul]
    generalize (exi_111 ρ ℝ u)ᵀ = U, (exi_111 ρ ℝ x)ᵀ = X, Q⁻¹ = Q' at *
    refine congrArg trace ?_
    linear_combination (norm := noncomm_ring) U * q * exi_111 ρ ℝ v * Q' - U * Q * exi_111 ρ ℝ v * (Q' * q * Q' - Q' * X * i - i' * exi_111 ρ ℝ x' * Q')
theorem integral_factor_of_commuting_transform (M : block_coordinate_linearity_and_recovery) (l : coefficientNorm_1) (h : period_representation_condition_1 ρ τ y) : PrincipalPartBasis D y := by
  obtain ⟨deformed_anticommutator, xs, tripotent_period_estimate, -⟩ := (l g).1 τ h.1
  have e := h.2
  rw [SiegelGeometry.finite_type_of_open_fiber_point] at tripotent_period_estimate
  generalize complex_of_rooted_direction_system τ = X at deformed_anticommutator xs tripotent_period_estimate e
  have indexed_univariate_polynomial : ∀ {κ : Type} (B : Matrix (SiegelGeometry.power_series_order_ideal g) κ ℝ), X * (X * B) = -B := fun B => by
    rw [← Matrix.mul_assoc, deformed_anticommutator, Matrix.neg_mul, Matrix.one_mul]
  have exi_122 : ∀ {x c a v S}, exi_111 ρ ℝ x = bounded_aeval_of_common_denominator c a v S →
      exi_111 ρ ℝ (ad D.L ℝ y *ᵥ x) = bounded_aeval_of_common_denominator 0 ((2 : ℝ)⁻¹ • (X * a - a * X)) ((2 : ℝ)⁻¹ • (X * v)) 0 := fun q => by
    rw [P.lie_bracket_block_formula M e q]; simp [bilinear_operation_bound, smul_sub]
  have exists_rational_intertwiner_of_weight_vanishing : ∀ {x c a}, exi_111 ρ ℝ x = bounded_aeval_of_common_denominator c a 0 0 → exi_111 ρ ℝ (affine_map_intertwines D.L y *ᵥ x) = bounded_aeval_of_common_denominator c (-(X * a * X)) 0 0 := fun q => by
    rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, map_add, map_smul, exi_122 (exi_122 q), q, smul_bounded_aeval M,
      block_matrix_add M, parameters_eq_of_evaluation_eq M]
    simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, indexed_univariate_polynomial, deformed_anticommutator]
    exact ⟨by simp, by rw [mul_neg_one]; module, by simp, by simp⟩
  have frame_residual := (P.symmetric_shear_conjugation M).2 ⟨_, _, e⟩
  refine ⟨frame_residual, fun x m => ?_, ⟨fun i => ∑ j, minpoly_eq_of_monic_irreducible ℝ (ρ (Pi.single i 1)) (is_admissible_matrix.spe_100 g r (.inr (.inl j))) (is_admissible_matrix.spe_100 g r (.inr (.inr j))),
    fun v m => ?_⟩, fun s m => P.minor_rank_condition ?_⟩
  · obtain ⟨c, a, q⟩ := (P.symmetric_shear_conjugation M).1 m
    refine ⟨P.minor_rank_condition ?_, fun x0 k => ?_⟩
    · rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec, map_neg, exi_122 (exi_122 (exi_122 q)), exi_122 q, common_denominator_neg M,
        parameters_eq_of_evaluation_eq M]
      simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_assoc, indexed_univariate_polynomial, deformed_anticommutator, mul_neg, neg_mul, mul_one]
      exact ⟨by simp, by module, by simp, by simp⟩
    obtain ⟨H, hp, ha⟩ := P.gram_form_eq_quadratic_of_sum (Q := reindex (is_admissible_matrix.spe_100 g r) (is_admissible_matrix.spe_100 g r) (fromBlocks (-(J (Fin g) ℝ * X)) 0 0 1)) (PosDef.submatrix
      (PosDef.of_dotProduct_mulVec_pos (isHermitian_fromBlocks_iff.2 ⟨tripotent_period_estimate.1, by simp, by simp, isHermitian_one⟩) fun u z => by
        rw [star_trivial, fromBlocks_mulVec, dotProduct_block]
        simp only [zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
        by_cases c : u ∘ Sum.inl = 0
        · simpa [c] using PosDef.one.dotProduct_mulVec_pos (x := u ∘ Sum.inr) fun d => z (funext (Sum.rec (congrFun c) (congrFun d)))
        · exact add_pos_of_pos_of_nonneg (tripotent_period_estimate.dotProduct_mulVec_pos c) (PosDef.one.posSemidef.dotProduct_mulVec_nonneg _))
      (is_admissible_matrix.spe_100 g r).symm.injective)
    have uniform_bound_self_adjoint_integral_matrix := (P.map_aeval_eq_zero_of_ker_le M q).1
    obtain ⟨z, rfl, q'⟩ : ∃ z, x = z - c • derivation_valuation_bound_mono ℝ D.w ∧ exi_111 ρ ℝ z = bounded_aeval_of_common_denominator 0 a 0 0 := ⟨x + c • derivation_valuation_bound_mono ℝ D.w, by simp, by
      rw [map_add, map_smul, q, P.signed_coordinate_entry_1 M, smul_bounded_aeval M, block_matrix_add M]; simp⟩
    have a1 := ha z (affine_map_intertwines D.L y *ᵥ z) (by
      rw [q', exists_rational_intertwiner_of_weight_vanishing q']
      simpa using real_block_specialization (r := r) (a' := -(X * a * X)) (by
        rw [PlaceSpecialization] at uniform_bound_self_adjoint_integral_matrix; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * deformed_anticommutator * a * X - uniform_bound_self_adjoint_integral_matrix * X) 0)
    have a2 := ha (derivation_valuation_bound_mono ℝ D.w) (-derivation_valuation_bound_mono ℝ D.w) (by
      rw [map_neg, P.signed_coordinate_entry_1 M, common_denominator_neg M]; simpa using real_block_specialization (r := r) (a := 0) (a' := 0) (by simp) (-1))
    have t : ∀ u, (affine_map_intertwines D.L y *ᵥ u) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w = u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w := fun u => by
      rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, add_dotProduct, smul_dotProduct, bracket_orthogonal_weight, smul_zero, add_zero]
    have shifted_commutator_sandwich_eq_zero : z ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w = 0 := by
      have u := hp.det_pos.ne'.isUnit
      have := t z
      rw [dot_killing_mul_vec_eq_trace_2 z, ← trace_transpose, transpose_mul, ← mul_nonsing_inv_cancel_right H (_ * _) u, mul_assoc _ _ H, a1, mul_neg,
        ← mul_assoc, a2, ad_neg_2, mul_neg, neg_neg, neg_mul, trace_neg, mul_assoc H, trace_mul_comm, nonsing_inv_mul_cancel_left _ _ u,
        ← dot_killing_mul_vec_eq_trace_2, scaled_pairing_comm (derivation_valuation_bound_mono ℝ D.w), t] at this
      linarith
    have mul_106 : c * (derivation_valuation_bound_mono ℝ D.w ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ derivation_valuation_bound_mono ℝ D.w) = 0 := by simpa [shifted_commutator_sandwich_eq_zero] using k
    have exists_ring_maps_with_nilpotent_images : affine_map_intertwines D.L y *ᵥ derivation_valuation_bound_mono ℝ D.w = derivation_valuation_bound_mono ℝ D.w := P.minor_rank_condition (by rw [exists_rational_intertwiner_of_weight_vanishing (P.signed_coordinate_entry_1 M), P.signed_coordinate_entry_1 M]; simp)
    have := LT.A.height_bound_of_valuation_bounds hp a1 fun c0 => x0 (by
      obtain rfl : a = 0 := central_specialization_eq_zero uniform_bound_self_adjoint_integral_matrix fun b hb => by
        obtain ⟨u, p⟩ := P.exists_theta_mem_mul_with_smul_identity M 0 hb 0 isSymm_zero
        have := P.lie_bracket_block_formula M q' p
        rw [c0, zero_mulVec, map_zero, ← denominator_at_zero M, parameters_eq_of_evaluation_eq M] at this
        exact sub_eq_zero.1 this.2.1.symm
      refine P.minor_rank_condition (q.trans (.trans ((parameters_eq_of_evaluation_eq M).2 ⟨(mul_eq_zero.1 mul_106).symm.imp_left fun ad_mul_vec_eq_inclusion_mul_ad_mul_projection => ?_, rfl, rfl, rfl⟩)
        ((denominator_at_zero M).trans (map_zero _).symm)))
      obtain ⟨u, p⟩ := P.exists_theta_mem_mul_with_smul_identity M (0 : ℝ) span_products_eq_prod_span 0 isSymm_one
      have := P.lie_bracket_block_formula M (P.signed_coordinate_entry_1 M) p
      rw [show ad D.L ℝ (derivation_valuation_bound_mono ℝ D.w) = 0 from by_contra fun c1 => (LT.A.height_bound_of_valuation_bounds hp a2 c1).ne (by
        rw [← dot_killing_mul_vec_eq_trace_2, mulVec_neg, dotProduct_neg, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, neg_zero]), zero_mulVec, map_zero, ← denominator_at_zero M, parameters_eq_of_evaluation_eq M] at this
      exact by_contra fun tendsto_inv_pow_at_top_zero => by simpa [bilinear_operation_bound] using congrFun (congrFun this.2.2.2 ⟨0, Nat.pos_of_ne_zero tendsto_inv_pow_at_top_zero⟩) ⟨0, Nat.pos_of_ne_zero tendsto_inv_pow_at_top_zero⟩)
    rw [← dot_killing_mul_vec_eq_trace_2] at this
    change _ ⬝ᵥ (_ * affine_map_intertwines D.L y) *ᵥ _ < 0
    rw [← mulVec_mulVec, mulVec_sub, mulVec_smul, exists_ring_maps_with_nilpotent_images, mulVec_sub, dotProduct_sub, mulVec_smul, dotProduct_smul, k, sub_dotProduct,
      smul_dotProduct, scaled_pairing_comm (derivation_valuation_bound_mono ℝ D.w), t, shifted_commutator_sandwich_eq_zero]
    simpa using this
  · obtain ⟨V, q⟩ := (P.pow_ratio_bounds_of_mul_eq M).1 m
    refine ⟨P.minor_rank_condition ?_, fun v0 => ?_⟩
    · rw [smul_mulVec, pow_two, ← mulVec_mulVec, map_smul, map_neg, exi_122 (exi_122 q), q, common_denominator_neg M, smul_bounded_aeval M, parameters_eq_of_evaluation_eq M]
      exact ⟨by simp, by simp, by rw [Matrix.mul_smul, indexed_univariate_polynomial]; module, by simp⟩
    have := trace_transpose_mul_pos tripotent_period_estimate (V := V) fun c => v0 (P.minor_rank_condition (by rw [q, c, denominator_at_zero M, map_zero]))
    refine this.trans_eq (.trans ?_ (?_ : ∑ j, exi_111 ρ ℝ (ad D.L ℝ v *ᵥ ad D.L ℝ y *ᵥ v) (is_admissible_matrix.spe_100 g r (.inr (.inl j)))
      (is_admissible_matrix.spe_100 g r (.inr (.inr j))) = _))
    · simp only [P.lie_bracket_block_formula M q (exi_122 q), assembled_matrix_lower_block]
      refine congrArg trace ?_
      simp only [bilinear_operation_bound, transpose_smul, transpose_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc Vᵀ,
        eq_neg_of_add_eq_zero_left xs, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
      module
    · simp only [span_image_injective_comp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Finset.sum_mul]
      exact Finset.sum_comm.trans (by simp only [mul_comm])
  · obtain ⟨S, q⟩ := (P.prod_ratio_le_of_pointwise_le M).1 m
    rw [exi_122 q, map_zero, ← denominator_at_zero M]; simp
end Int_100
end ArithmeticMatrix.matrix_analytic_at
