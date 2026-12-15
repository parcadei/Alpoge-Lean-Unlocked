import P.AuxiliaryPolynomialBounds_M62117
import P.HomogeneousEvalNormalize_M99616
import P.ExistsIntermediateFieldWithIndepGenera_M79667
import P.ExistsAdjoinCoeffsOfValuationCover_M99347

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
open finite_scale_index finite_scale_index.IsHypersurfacePresentation Matrix Complex finite_scale_index.L finite_scale_index.polynomial_differentiation_condition_1 finite_scale_index.polynomial_differentiation_condition_1.U finite_scale_index.is_adjoint_weight_basis.analytic_line_restriction Submodule
open Module.End (eigenspace mem_eigenspace_iff)
open scoped finite_scale_index.N.monodromy_comparison_condition
variable {H D : IsHypersurfacePresentation} {φ : Matrix (Fin D.n) (Fin H.n) ℚ}

theorem exists_intermediate_field_with_indep_generators {m : ℕ} (S : Subfield ℂ) (ρ : complex_coordinate_condition H.n ℂ →ₗ[ℂ] transform_compatible m ℂ) (h : ∀ u v, ρ (ad H.L ℂ u *ᵥ v) = ρ u * ρ v - ρ v * ρ u) {y : complex_coordinate_condition H.n ℂ}
    (c : ad H.L ℂ y ^ 3 = -ad H.L ℂ y) : (ρ y * ρ y).trace ∈ S := by
  have ev : ∀ μ v, v ≠ 0 → ρ y *ᵥ v = μ • v → I * μ ∈ S := fun μ v v0 e => by
    let W := ⨆ ν ∈ {ν | I * (ν - μ) ∈ S}, eigenspace (ρ y).mulVecLin ν
    have m : ∀ ν w, I * (ν - μ) ∈ S → ρ y *ᵥ w = ν • w → w ∈ W := fun ν w a b =>
      mem_iSup_of_mem ν (mem_iSup_of_mem a (mem_eigenspace_iff.2 b))
    obtain ⟨P, p1, p2⟩ := proj W
    have pp : P * P = P := by simpa using p2 1 fun _ k => by rwa [one_mulVec]
    have sh : ∀ x a, I * a ∈ S → ad H.L ℂ y *ᵥ x = a • x → P * ρ x * P = ρ x * P := fun x a s k => p2 _ fun w u =>
      (iSup₂_le fun ν n w u => m (ν + a) (ρ x *ᵥ w) (by rw [add_sub_right_comm, mul_add]; exact add_mem n s) (by
        have := h y x
        rw [k, map_smul, eq_sub_iff_add_eq] at this
        rw [mulVec_mulVec, ← this, add_mulVec, smul_mulVec, ← mulVec_mulVec, show ρ y *ᵥ w = ν • w from mem_eigenspace_iff.1 u,
          mulVec_smul, add_smul, add_comm]) : W ≤ W.comap (ρ x).mulVecLin) u
    have st : ∀ x, P * ρ x * P = ρ x * P := fun x => by
      have k := congrArg (· *ᵥ x) c
      simp only [pow_three, ← mulVec_mulVec, neg_mulVec] at k
      have s : ∀ a : ℂ, a * a = -1 → I * a ∈ S → _ := fun a q s => sh (ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x + a • ad H.L ℂ y *ᵥ x) a s (by
        rw [mulVec_add, k, mulVec_smul, smul_add, smul_smul, q, neg_one_smul, add_comm])
      have s0 := sh (x + ad H.L ℂ y *ᵥ ad H.L ℂ y *ᵥ x) 0 (by simp) (by rw [mulVec_add, k, add_neg_cancel, zero_smul])
      have s1 := s I I_mul_I (by simp)
      have s2 := s (-I) (by simp) (by simp)
      simp only [map_add, map_smul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc] at s0 s1 s2
      linear_combination (norm := module) s0 - (2⁻¹ : ℂ) • s1 - (2⁻¹ : ℂ) • s2
    have t0 : (ρ y * P).trace = 0 := eq_zero_of_orthogonal_brackets ((traceLinearMap _ ℂ ℂ).comp ((LinearMap.mulRight ℂ P).comp ρ)) (fun u v => by
      change trace (ρ _ * P) = 0
      rw [h, sub_mul, trace_sub, mul_assoc, mul_assoc, ← st v, ← st u, mul_assoc P, mul_assoc P, ← mul_assoc, ← mul_assoc (ρ v),
        trace_mul_comm, sub_self]) y
    have t1 : P.trace = Module.finrank ℂ W := (trace_toLin'_eq P).symm.trans (LinearMap.IsProj.trace
      ⟨fun x => (p1 _).1 ((mulVec_mulVec ..).trans (congrArg (· *ᵥ x) pp)), fun x k => (p1 x).2 k⟩)
    have t2 : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Module.finrank_pos_iff_exists_ne_zero.2
      ⟨⟨v, m μ v (by simp) e⟩, fun k => v0 (congrArg Subtype.val k)⟩).ne'
    have matrix_submodule_bound_combined : (ρ y * P - μ • P).trace ∈ S.toAddSubgroup.comap (AddMonoidHom.mulLeft I) := by
      rw [trace_eq_sum_roots_charpoly]
      refine multiset_sum_mem _ fun ν k => by_contra fun n => ?_
      obtain ⟨w, wei_121, k⟩ := coordinate_derivative_of_simple_root.1 k
      have n0 : ν ≠ 0 := fun z => n (z ▸ zero_mem _)
      have f : P *ᵥ w = w := smul_right_injective _ n0 (show ν • _ = ν • _ by
        rw [← mulVec_smul, ← k, mulVec_mulVec, mul_sub, ← mul_assoc, st, mul_smul_comm, pp])
      rw [sub_mulVec, ← mulVec_mulVec, smul_mulVec, f, sub_eq_iff_eq_add, ← add_smul] at k
      exact wei_121 (disjoint_def.1 ((Module.End.eigenspaces_iSupIndep (ρ y).mulVecLin).disjoint_biSup (x := ν + μ)
        (y := {ν | I * (ν - μ) ∈ S}) fun z => n (by simpa using z)) w (mem_eigenspace_iff.2 k) ((p1 w).1 f))
    rw [trace_sub, t0, trace_smul, t1] at matrix_submodule_bound_combined
    have := S.div_mem (neg_mem (show I * _ ∈ S from matrix_submodule_bound_combined)) (natCast_mem S (Module.finrank ℂ W))
    rwa [zero_sub, mul_neg, neg_neg, smul_eq_mul, ← mul_assoc, mul_div_cancel_right₀ _ t2] at this
  rw [trace_eq_sum_roots_charpoly]
  refine multiset_sum_mem _ fun ν k => ?_
  obtain ⟨w, wei_121, k⟩ := coordinate_derivative_of_simple_root.1 k
  obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self ν
  have : I * s ∈ S := by
    by_cases z : ρ y *ᵥ w + s • w = 0
    · simpa using ev (-s) w wei_121 (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left z)
    · exact ev s _ z (by rw [mulVec_add, mulVec_mulVec, k, mulVec_smul, smul_add, smul_smul, add_comm])
  rw [show s * s = -(I * s * (I * s)) by linear_combination s * s * I_mul_I]
  exact neg_mem (mul_mem this this)
theorem exists_rat_of_ad_cube (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) {y : complex_coordinate_condition H.n ℝ} (c : ad H.L ℝ y ^ 3 = -ad H.L ℝ y) :
    ∃ q : ℚ, (exists_positive_trace_ratio φ *ᵥ y) ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ exists_positive_trace_ratio φ *ᵥ y = q := by
  have hc : ∀ Z, ad D.L ℂ ((exists_positive_trace_ratio φ).map ofReal *ᵥ Z) * (exists_positive_trace_ratio φ).map ofReal = (exists_positive_trace_ratio φ).map ofReal * ad H.L ℂ Z := fun Z => by
    obtain ⟨u, v, rfl⟩ := weighted_monomial_mem Z
    have r : ∀ x, ad D.L ℂ (block_mem_lie_algebra_iff (exists_positive_trace_ratio φ *ᵥ x)) * (exists_positive_trace_ratio φ).map ofReal = (exists_positive_trace_ratio φ).map ofReal * ad H.L ℂ (block_mem_lie_algebra_iff x) :=
      fun x => by rw [ad_complexification, ad_complexification, ← of_real_matrix_mul_1, ← of_real_matrix_mul_1, homogeneous_eval_normalize a]
    rw [mulVec_add, mulVec_smul, ad_add_3, ad_add_3, ad_smul_of_comm_ring, ad_smul_of_comm_ring, ← complexify_mul_vec_1, ← complexify_mul_vec_1]
    exact intertwines_add (r u) (intertwine_smul I (r v))
  obtain ⟨q, e⟩ := exists_intermediate_field_with_indep_generators (Rat.castHom ℂ).fieldRange (matrix_to_derivation_polynomial D.L ℂ ∘ₗ ((exists_positive_trace_ratio φ).map ofReal).mulVecLin) (fun u v =>
    (congrArg (ad D.L ℂ) (intertwine_mul_vec (hc u) v).symm).trans (ad_mul_vec_eq_commutator _ _)) (y := block_mem_lie_algebra_iff y) (by
      rw [ad_complexification]; exact (map_pow ofRealHom.mapMatrix _ 3).symm.trans ((congrArg _ c).trans (map_neg ofRealHom.mapMatrix _)))
  refine ⟨q, ofReal_injective ?_⟩
  change (q : ℂ) = (ad D.L ℂ (_ *ᵥ _) * ad D.L ℂ (_ *ᵥ _)).trace at e
  rw [dot_killing_mul_vec_eq_trace_2, ofReal_ratCast, e, ← complexify_mul_vec_1, ad_complexification, ← of_real_matrix_mul_1]
  simp [trace]
theorem real_ring_condition : trace_determinant_and_coordinate_identities := fun H D φ s a => by
  have u := (killing_det_ne_zero (R := ℚ) H.mem).isUnit
  obtain ⟨ω, e⟩ : ∃ ω, finite_scale_index.scaled_mul_mem_filtration H.L ℚ * ω = φᵀ * finite_scale_index.scaled_mul_mem_filtration D.L ℚ * φ := ⟨_, mul_nonsing_inv_cancel_left _ _ u⟩
  have w : ω ∈ finite_scale_index.W.matrix_sequence_congruence H := fun z => ((isUnit_iff_isUnit_det _).2 u).mul_left_cancel (by
    rw [← mul_assoc, ← mul_assoc, e, ← neg_inj, ← neg_mul (_ * _) ω, ← transpose_ad_mul_eq_neg_mul_ad, mul_assoc _ _ ω, e, Matrix.mul_assoc _ φ, a,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, a, transpose_mul, Matrix.mul_assoc φᵀ,
      Matrix.mul_assoc φᵀ _ᵀ, transpose_ad_mul_eq_neg_mul_ad, Matrix.mul_neg, Matrix.neg_mul])
  obtain ⟨r, f, p, f1, -⟩ := finite_scale_index.polynomial_differentiation_condition_1.A.exists_hypersurface_presentation H
  obtain ⟨i, n⟩ : ∃ i, f i *ᵥ H.y₀ ≠ 0 := by_contra fun k => s.1 (by
    rw [← one_mulVec H.y₀, ← f1, sum_mulVec]; exact Finset.sum_eq_zero fun i _ => by_contra fun n => k ⟨i, n⟩)
  obtain ⟨c, hc⟩ := (p i).2.2.2 _ (is_adjoint_weight_basis.Int_101.polynomial_condition_of_trace w)
  have valuation_det_le_of_span : ad H.L ℝ (f i *ᵥ H.y₀) ^ 3 = -ad H.L ℝ (f i *ᵥ H.y₀) := by
    rw [(p i).1.ad, Commute.mul_pow ((p i).1 _).symm, H.mem.1, pow_three, (p i).2.1, (p i).2.1, mul_neg]
  have com_109 := (matrix_reduction_of_auxiliary_bounds analytic_on_complex_ball.P.exists_bounded_polynomial_coefficients).quadratic_form_pos n
  rw [is_adjoint_weight_basis.LocalMatrixAlgebraData.quadratic_form_of_zero_bracket (show ad H.L ℝ H.y₀ *ᵥ _ = 0 by rw [mulVec_mulVec, (p i).1, ← mulVec_mulVec, ad_mul_vec_self_1, mulVec_zero])] at com_109
  replace hc : exists_positive_trace_ratio ω *ᵥ f i *ᵥ H.y₀ = c • f i *ᵥ H.y₀ := by rw [mulVec_mulVec, hc, smul_mulVec]
  generalize f i *ᵥ H.y₀ = y at n valuation_det_le_of_span com_109 hc
  obtain ⟨q, h⟩ := exists_rat_of_ad_cube a valuation_det_le_of_span
  obtain ⟨q', h'⟩ := exists_rat_of_ad_cube (φ := (1 : transform_compatible H.n ℚ)) (fun x => by simp) valuation_det_le_of_span
  rw [trace_ratio_one, one_mulVec] at h'
  replace h : y ⬝ᵥ ((exists_positive_trace_ratio φ)ᵀ * finite_scale_index.scaled_mul_mem_filtration D.L ℝ * exists_positive_trace_ratio φ) *ᵥ y = q := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec y, vecMul_transpose, h]
  rw [← is_adjoint_weight_basis.LocalMatrixAlgebraData.form_matrix_rat_cast, show (exists_positive_trace_ratio φ)ᵀ = exists_positive_trace_ratio φᵀ from rfl, ← matrix_transform_mul_1,
    ← matrix_transform_mul_1, ← e, matrix_transform_mul_1, is_adjoint_weight_basis.LocalMatrixAlgebraData.form_matrix_rat_cast, ← mulVec_mulVec, hc, mulVec_smul, dotProduct_smul, h'] at h
  obtain rfl : c = (q / q' : ℚ) := by
    rw [Rat.cast_div]; exact eq_div_of_mul_eq (h' ▸ neg_ne_zero.1 com_109.ne') h
  refine ⟨q / q', ?_⟩
  rw [← e, show ω = (q / q') • 1 from sub_eq_zero.1 (by_contra fun z => n (Top.IntegralMatrices_2.real_mul_vec_injective_of_full_rank (LinearMap.ker_eq_bot.2 (is_adjoint_weight_basis.LocalMatrixAlgebraData.eq_zero_of_commuting_and_kernel s
    (is_adjoint_weight_basis.LocalMatrixAlgebraData.combine_coordinate_families w fun x => by simp) z)) (show exists_positive_trace_ratio _ *ᵥ y = exists_positive_trace_ratio _ *ᵥ 0 by
      rw [sub_eq_add_neg, ← neg_smul, is_adjoint_weight_basis.LocalMatrixAlgebraData.matrix_transfer_add, is_adjoint_weight_basis.LocalMatrixAlgebraData.real_matrix_map_smul, trace_ratio_one, add_mulVec, hc, smul_mulVec, one_mulVec, mulVec_zero,
        Rat.cast_neg, neg_smul, add_neg_cancel]))), mul_smul_comm, mul_one]

end PolynomialMethods.AdjointGeneratingTriple.polynomial_identity_property_1
