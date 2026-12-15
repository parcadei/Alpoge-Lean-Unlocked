import P.RationalBoxApproximation_M68904
import P.LieWeightGenerator_M65558
import P.MemHomogeneousSystem_M78420

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.RootCorootAxioms
open Matrix NumberField valuative_approximation
open L (SurjectiveParabolicLieEndomorphism affine_map_intertwines ad_mul_vec_eq_neg_swap ad_smul_of_comm_ring ad_sub_1 ad_add_3 ad_sum_1 ad_zero_2 scaled_pairing_comm transpose_ad_mul_eq_neg_mul_ad)
open E (Equ_100)
open polynomial_differentiation_condition_1 (com_124 quadratic_forms_eq_sum_embeddings)
open W (aeval_eq_zero_iff_of_prime_relation)

section
variable {n m : ℕ} {L : IntegralLieBracket n} {L₁ : IntegralLieBracket m} {T : Submodule ℂ (complex_coordinate_condition n ℂ)} (R : EquivariantProjection L T) {e ε π : transform_compatible n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : LieBracketRetractConditions L L₁ J J' ε) {Y : complex_coordinate_condition m ℂ} {u : complex_coordinate_condition n ℂ}
def hermitian_pairing_eq_twice_norm_sq (L : IntegralLieBracket n) (π : transform_compatible n ℂ) (u : complex_coordinate_condition n ℂ) : ℂ := u ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ π *ᵥ u
theorem map_hermitian_pairing (σ : ℂ ≃+* ℂ) : σ (hermitian_pairing_eq_twice_norm_sq L π u) = hermitian_pairing_eq_twice_norm_sq L (π.map σ) (σ ∘ u) := by simp [hermitian_pairing_eq_twice_norm_sq, dotProduct, mulVec, scaled_mul_mem_filtration, map_sum]
theorem exists_integral_regular_representation (k : Fin R.m) (a b : complex_coordinate_condition n ℂ) : (R.π (R.polynomial_family_relation_of_det_bound k) *ᵥ a) ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ b = a ⬝ᵥ scaled_mul_mem_filtration L ℂ *ᵥ R.π k *ᵥ b := by
  rw [mulVec_mulVec, ← transpose_intertwines_killing_form, ← mulVec_mulVec, dotProduct_mulVec a, vecMul_transpose]
theorem valuation_pairing_le (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (v : Val ℂ) {b r : ℝ} (exi_122 : 0 ≤ b) (tendsto_inv_pow_at_top_zero : 0 ≤ r) (h : SeparatingLevelCoordinates v b π) (q : Ari_100 v r u) :
    v.ν (hermitian_pairing_eq_twice_norm_sq L π u) ≤ r * (1 * (b * r)) := log_sum_le_weighted_fibre_sum Finset.univ (by positivity) fun i _ => (map_mul v.ν _ _).trans_le (mul_le_mul (q i)
  (SeparatingLevelCoordinates.exi_110 (A := scaled_mul_mem_filtration L ℂ) (fun _ _ => (valuation_condition_of_degree_bounds 2).2.1 v _ (isIntegral_intCast _)) (h.exi_110 q exi_122 tendsto_inv_pow_at_top_zero) one_pos.le (by positivity) i) (v.ν.nonneg _) tendsto_inv_pow_at_top_zero)
theorem valuation_matrix_approximation (d : (scaled_mul_mem_filtration L ℂ).det ≠ 0) {x : complex_coordinate_condition n ℂ} (t : x - e *ᵥ x ∈ T) (k : Fin R.m) (h : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (R.z j) * e = 0)
    (o : hermitian_pairing_eq_twice_norm_sq L (R.π k) u ≠ 0) : ad L ℂ x * R.π k = R.π k * ad L ℂ x := by
  have a : ∀ j, R.π j *ᵥ u ≠ 0 → ad L ℂ (e *ᵥ x) * R.π j = 0 := fun j w => matrix_ext_of_eval_eq fun y => by
    obtain ⟨c, q⟩ := exists_smul_eq_projection R j y
    rw [← mulVec_mulVec, ← q, mulVec_smul, ad_mul_vec_eq_neg_swap, mulVec_mulVec, h j w, zero_mulVec, neg_zero, smul_zero, zero_mulVec]
  have b : R.π k * ad L ℂ (e *ᵥ x) = 0 := ((isUnit_iff_isUnit_det _).2 d.isUnit).mul_right_eq_zero.1 (by
    rw [← mul_assoc, ← transpose_intertwines_killing_form, mul_assoc, ← neg_neg (scaled_mul_mem_filtration L ℂ * _), ← transpose_ad_mul_eq_neg_mul_ad, mul_neg, ← mul_assoc, ← transpose_mul,
      a _ fun w => o (by rw [hermitian_pairing_eq_twice_norm_sq, ← exists_integral_regular_representation, w, zero_dotProduct]), transpose_zero, zero_mul, neg_zero])
  rw [← sub_add_cancel x (e *ᵥ x), ad_add_3, add_mul, mul_add, b, ad_mul_vec_eq_sum_root_projections R k t, root_projection_commutator R k t,
    a k fun w => o (by rw [hermitian_pairing_eq_twice_norm_sq, w, mulVec_zero, dotProduct_zero])]
include p
theorem quadratic_form_pullback : hermitian_pairing_eq_twice_norm_sq L π (J' *ᵥ Y) = Y ⬝ᵥ scaled_mul_mem_filtration L₁ ℂ *ᵥ J *ᵥ π *ᵥ J' *ᵥ Y := by rw [scaled_pairing_comm, jacobian_matrix_identity p, scaled_pairing_comm, hermitian_pairing_eq_twice_norm_sq]
theorem matrix_factor_eq_of_mul_eq {ι : Matrix (Fin m) (Fin n) ℂ} (h : J * J' * ι = J) : J' * ι = ε := by
  rw [← p.c, ← p.a, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc J, h]
theorem hermitian_pairing_invariant {x : complex_coordinate_condition m ℂ} {t : GL (Fin m) ℂ} (h : SurjectiveParabolicLieEndomorphism L₁ t.1) (c : ∀ M, M * ad L₁ ℂ x = ad L₁ ℂ x * M → M * t.1 = t.1 * M)
    (q : ad L ℂ (J' *ᵥ x) * π = π * ad L ℂ (J' *ᵥ x)) : hermitian_pairing_eq_twice_norm_sq L π (J' *ᵥ t.1 *ᵥ Y) = hermitian_pairing_eq_twice_norm_sq L π (J' *ᵥ Y) := by
  have := congrArg (· *ᵥ Y) (c (J * π * J') (matrix_ext_of_eval_eq fun y => by
    simp only [← mulVec_mulVec]; rw [symmetric_lift_of_box p, ad_intertwine_mul_vec p, mulVec_mulVec _ π, ← q, ← mulVec_mulVec]))
  simp only [← mulVec_mulVec] at this
  rw [quadratic_form_pullback p, quadratic_form_pullback p, this, ← vecMul_transpose t.1 Y, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h.scaled_mul_mem_filtration t.mul_inv]
theorem nil' (h : IsNilpotent (ad L₁ ℂ Y)) {w : complex_coordinate_condition n ℂ} {c : ℂ} (wei_121 : w ≠ 0) (q : ad L ℂ (J' *ᵥ Y) *ᵥ w = c • w) : c = 0 := by
  by_cases z : J *ᵥ w = 0
  · rw [ad_mul_vec_eq_neg_swap, ← adjoint_intertwining_apply p, z, ad_zero_2, zero_mulVec, mulVec_zero, neg_zero, eq_comm, smul_eq_zero] at q
    exact q.resolve_right wei_121
  · exact aeval_zero_of_universal_vanishing h z (by rw [ad_intertwine_mul_vec p, q, mulVec_smul])
theorem ad_annihilates_of_nilpotent_projection (z : BoundedThetaHom R e) (h : IsNilpotent (ad L₁ ℂ Y))
    (q : ∀ j, ad L ℂ (R.z j) * e ≠ 0 → ∀ a ∈ T, (R.π j * J' * ad L₁ ℂ Y * J) *ᵥ a = 0) :
    (∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0) ∧ ad L ℂ (J' *ᵥ Y) * e = 0 := by
  have a : ∀ j, R.π j *ᵥ J' *ᵥ Y ≠ 0 → ad L ℂ (R.z j) * e = 0 := fun j w => by_contra fun o => by
    have t : R.c j ∈ T := (R.co j).1
    have := q j o _ t
    simp only [← mulVec_mulVec] at this
    rw [ad_mul_vec_eq_neg_swap, mulVec_neg, mulVec_neg, adjoint_intertwining_apply p, theta_polynomial_criterion R t, exists_rescaled_parameter_bounds, neg_eq_zero, smul_eq_zero] at this
    exact this.elim two_ne_zero w
  have t := (R.dec (J' *ᵥ Y)).1
  have b : ad L ℂ (J' *ᵥ Y - ∑ k, R.π k *ᵥ J' *ᵥ Y) * e = ad L ℂ (J' *ᵥ Y) * e := by
    rw [ad_sub_1, ad_sum_1, sub_mul, Finset.sum_mul, Finset.sum_eq_zero fun k _ => ?_, sub_zero]
    obtain ⟨c, w⟩ := exists_smul_eq_projection R k (J' *ᵥ Y)
    by_cases o : R.π k *ᵥ J' *ᵥ Y = 0
    · rw [o, ad_zero_2, zero_mul]
    · rw [← w, ad_smul_of_comm_ring, smul_mul_assoc, a k o, smul_zero]
  refine ⟨a, b ▸ matrix_ext_of_eval_eq fun y => (mulVec_mulVec _ _ _).symm.trans ((rational_matrix_bound_base R z (LinearMap.ker (mulVecLin _)) (R.isolate_weight_component _ t).1
    (fun k w => (((R.isolate_weight_component _ t).2 k).1).trans ?_) y).trans (zero_mulVec y).symm)⟩
  have := congrArg (· *ᵥ R.z k) b
  simp only [← mulVec_mulVec, w] at this
  rw [nil' p h (R.proj_comp_smul_add k).1 (this.symm.trans ((R.isolate_weight_component _ t).2 k).1), zero_smul]
theorem embedding_norm_bound_of_galois_bounds {x r : complex_coordinate_condition m ℝ} (hx : x ∈ homogeneous_system_of_integral_extension L₁) (t : J' *ᵥ block_mem_lie_algebra_iff x ∈ T) (a : J.map exists_alg_equiv_of_fixed_values = J) (a' : J'.map exists_alg_equiv_of_fixed_values = J') (k : Fin R.m)
    (c : (R.π k).map exists_alg_equiv_of_fixed_values = R.π (R.polynomial_family_relation_of_det_bound k)) : ‖hermitian_pairing_eq_twice_norm_sq L (R.π k) (J' *ᵥ block_mem_lie_algebra_iff r)‖ ≤ r ⬝ᵥ (-(scaled_mul_mem_filtration L₁ ℝ * affine_map_intertwines L₁ x)) *ᵥ r ∧
      (hermitian_pairing_eq_twice_norm_sq L (R.π k) (J' *ᵥ block_mem_lie_algebra_iff r) = 0 → R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r = 0) := by
  have s : star (block_mem_lie_algebra_iff r) = block_mem_lie_algebra_iff r := funext fun i => Complex.conj_ofReal _
  have i : R.π k *ᵥ J' *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r = R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r := by
    rw [mulVec_mulVec _ J' J, p.a, mulVec_mulVec, mulVec_mulVec, projector_mul_projector_eq R k p.e, ← mulVec_mulVec, mulVec_mulVec _ ε, p.c]
  have M : (-(scaled_mul_mem_filtration L₁ ℝ * affine_map_intertwines L₁ x)).map Complex.ofReal = -(scaled_mul_mem_filtration L₁ ℂ * affine_map_intertwines L₁ (block_mem_lie_algebra_iff x)) := by
    change Complex.ofRealHom.mapMatrix _ = _
    rw [affine_map_intertwines, affine_map_intertwines, two_smul, two_smul, map_neg, map_mul, map_add, map_add, map_one, map_pow, finite_scale_index.L.complex_filtration_equals_real_image, finite_scale_index.L.ad_complexification]; rfl
  rw [quadratic_form_pullback p]
  have b := ad_intertwine_mul_vec p (block_mem_lie_algebra_iff x) (R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r)
  have o : star (block_mem_lie_algebra_iff r - J *ᵥ R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r) ⬝ᵥ scaled_mul_mem_filtration L₁ ℂ *ᵥ J *ᵥ R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r = 0 := by
    rw [star_sub, show star (J *ᵥ _) = _ from comp_mul_vec_eq_map_mul_vec exists_alg_equiv_of_fixed_values _ _, comp_mul_vec_eq_map_mul_vec, comp_mul_vec_eq_map_mul_vec, show exists_alg_equiv_of_fixed_values ∘ block_mem_lie_algebra_iff r = _ from s, s, a, a', c, sub_dotProduct,
      jacobian_matrix_identity p, exists_integral_regular_representation, i, ← quadratic_form_pullback p, hermitian_pairing_eq_twice_norm_sq, sub_self]
  rw [mulVec_mulVec _ (ad L ℂ _), ad_mul_vec_eq_sum_root_projections R k t, smul_mulVec, mulVec_smul] at b
  obtain ⟨w, hw⟩ : ∃ w, w = J *ᵥ R.π k *ᵥ J' *ᵥ block_mem_lie_algebra_iff r := ⟨_, rfl⟩
  rw [← hw] at b o i ⊢
  obtain ⟨μ, q, u⟩ : ∃ μ : ℂ, scaled_mul_mem_filtration L₁ ℂ *ᵥ w = μ • (-(scaled_mul_mem_filtration L₁ ℂ * affine_map_intertwines L₁ (block_mem_lie_algebra_iff x))) *ᵥ w ∧ ‖μ‖ = 1 := by
    obtain rfl | wei_121 := eq_or_ne w 0
    · exact ⟨1, by simp, norm_one⟩
    obtain ⟨μ, q⟩ : ∃ μ : ℂ, affine_map_intertwines L₁ (block_mem_lie_algebra_iff x) *ᵥ w = μ • w := ⟨1 + 2 * R.α k (J' *ᵥ block_mem_lie_algebra_iff x) * R.α k (J' *ᵥ block_mem_lie_algebra_iff x), by
      rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, b, mulVec_smul, b, smul_smul, smul_smul, add_smul,
        one_smul]⟩
    have h : μ * μ = 1 := smul_left_injective ℂ wei_121 (show _ • w = _ • w by
      rw [mul_smul, ← q, ← mulVec_smul, ← q, mulVec_mulVec, finite_scale_index.L.intertwiner_mul_self (finite_scale_index.L.ad_cube_eq_neg hx), one_mulVec, one_smul])
    exact ⟨-μ, by rw [neg_mulVec, neg_smul_neg, ← mulVec_mulVec, q, mulVec_smul, smul_smul, h, one_smul], by
      rw [norm_neg]; exact (mul_self_eq_one_iff.1 h).elim (· ▸ norm_one) (· ▸ (norm_neg _).trans norm_one)⟩
  have := norm_pairing_le_of_orthogonal (r := r ⬝ᵥ (-(scaled_mul_mem_filtration L₁ ℝ * affine_map_intertwines L₁ x)) *ᵥ r) (finite_scale_index.L.constant_coeff_pos_of_quadratic hx.2) (q.trans (congrArg (μ • · *ᵥ w) M.symm)) u o (by
    rw [s, ← finite_scale_index.L.complexify_mul_vec_1]; simp only [dotProduct, block_mem_lie_algebra_iff, Complex.ofReal_sum, Complex.ofReal_mul]; rfl)
  rw [s] at this
  exact ⟨this.1, fun z => by rw [← i, this.2 z, mulVec_zero, mulVec_zero]⟩
end
theorem exists_prime_vanishing_ideal_1 {D D₁ : IsHypersurfacePresentation} {F : Equ_100} {ε : transform_compatible D.n ℂ} {q : ℕ} (b : Int_101 D D₁ F ε q) {w : complex_coordinate_condition D₁.n ℂ}
    (h : ∀ σ : ℂ ≃+* ℂ, b.J'.map σ *ᵥ w = 0) : w = 0 := by
  rw [← one_mulVec w, ← b.rat.2.2.2.2.2, sum_mulVec]
  exact Finset.sum_eq_zero fun σ _ => by rw [valuation_matrix_mul, ← mulVec_mulVec, h, mulVec_zero]

variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s} (κ : IntegralHypersurfaceExtension τ c₁ C C' q₁)
theorem norm_sq_mul_pow_le_sum_of_squares (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (v : Val ℂ) {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r) {U : complex_coordinate_condition κ.D₁.n ℂ} (h : Ari_100 v r U) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    v.ν (hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ U)) ≤ (v.ν q₁)⁻¹ ^ 3 * r ^ 2 :=
  have exi_122 := inv_nonneg.2 (v.ν.nonneg q₁)
  (valuation_pairing_le valuation_condition_of_degree_bounds v exi_122 (mul_nonneg exi_122 tendsto_inv_pow_at_top_zero) (separating_coordinates_map (.refl ℂ) valuation_condition_of_degree_bounds v (s.definable_coordinate_bounds.2.1.pr j).2.1 κ.num.1 κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1)
    ((separating_coordinates_map σ valuation_condition_of_degree_bounds v κ.b.rat.2.2.2.1 dvd_rfl κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1).exi_110 h exi_122 tendsto_inv_pow_at_top_zero)).trans_eq (by ring)
theorem ad_product_vanishing (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) {l : IntegralFieldRealization} (m : l ∈ τ.𝓛) {y : complex_coordinate_condition κ.D₁.n ℚ_[l]} {r : ℝ} (tendsto_inv_pow_at_top_zero : 0 ≤ r)
    (h : (∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ ((τ.v l).κ ∘ y) ≠ 0 → ad D.L ℂ (s.R'.z j) * i.e = 0) ∧
      ad D.L ℂ (κ.b.J' *ᵥ ((τ.v l).κ ∘ y)) * i.e = 0)
    (sp : ad κ.D₁.L ℚ_[l] y * (κ.d l m).e = 0 → Ari_100 (exists_homogeneous_polynomial_over_algebra l) r ((κ.d l m).t₀⁻¹.1 *ᵥ y)) (σ : ℂ ≃+* ℂ) (j : Fin s.R'.m) :
    (τ.v l).ν (hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ ((τ.v l).κ ∘ y))) ≤ ((τ.v l).ν q₁)⁻¹ ^ 3 * r ^ 2 := by
  have transcendence_basis_specialization_step := (κ.on l m).2.2.2.2.2.2
  generalize κ.d l m = d at *
  generalize τ.v l = v at *
  have p := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have integral_projection_criterion : ∀ σ ρ, characters_agree_on_domain i.F σ ρ → κ.b.J'.map σ = κ.b.J'.map ρ := fun σ ρ a => Matrix.ext fun x y => a _ (κ.b.rat.2.1 x y)
  have U := norm_sq_mul_pow_le_sum_of_squares κ valuation_condition_of_degree_bounds v.toVal tendsto_inv_pow_at_top_zero (U := v.κ ∘ (d.t₀⁻¹.1 *ᵥ y)) fun k => (v.nm _).trans_le (sp (matrix_ext_of_eval_eq fun w => Adj_101.sub_mem_of_equal_images v.κ (by
    rw [zero_mulVec, Adj_101.torsion_valuation_of_unit_order]
    refine exists_prime_vanishing_ideal_1 κ.b fun σ => ?_
    by_cases bounded_polynomial_projection : ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain i.F σ ρ
    · obtain ⟨ρ, bounded_polynomial_projection, a⟩ := bounded_polynomial_projection
      rw [integral_projection_criterion σ ρ a, ← show ρ ∘ v.κ ∘ _ = v.κ ∘ _ from funext fun k => bounded_polynomial_projection _, ← comp_mul_vec_eq_map_mul_vec, comp_mul_vec_eq_map_mul_vec v.κ, valuation_matrix_mul, map_matrix_ad, mulVec_mulVec,
        ← Matrix.mul_assoc, p.intertwines_adjoint_action, Matrix.mul_assoc, transcendence_basis_specialization_step.on.2.1, ← Matrix.mul_assoc, h.2, Matrix.zero_mul, zero_mulVec, Adj_101.torsion_valuation_of_unit_order]
    · rw [← d.cut.2.2.1, ← mul_assoc, ← d.cut.1, mul_assoc, ← mulVec_mulVec, comp_mul_vec_eq_map_mul_vec, mulVec_mulVec, (transcendence_basis_specialization_step.off σ bounded_polynomial_projection).1,
        zero_mulVec])) k)
  obtain ⟨t, polynomial_atlas_data, t1, t2⟩ := Adj_101.tor ((Adj_101.integral_realization_comp_iff v.κ).2 d.ty.1.conjugate_matrix_action_bound.2.1) (u := (l.1 : ℂ) ^ (τ.a l : ℤ))
    (zpow_ne_zero _ (Nat.cast_ne_zero.2 l.2.ne_zero))
  have := Adj_101.integral_realization_induction d.ty.1.conjugate_matrix_action_bound.2.1 (fun y => t.1 *ᵥ (v.κ ∘ y) = v.κ ∘ (d.t₀.1 *ᵥ y)) (by rw [mulVec_zero, Adj_101.torsion_valuation_of_unit_order, mulVec_zero])
    (fun x y a b => by rw [mulVec_add, Adj_101.comp_add_pointwise, Adj_101.comp_add_pointwise, mulVec_add, a, b]) (fun k _ y a => by
      rw [t1 k _ ((Adj_101.mul_vec_mem_weight_space v.κ).2 a), d.tt.2.2 k y a, Adj_101.valuation_subring_smul, map_zpow₀, map_natCast, _root_.zpow_mul]) (d.t₀⁻¹.1 *ᵥ y)
  simp only [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
  by_cases bounded_polynomial_projection : ∃ ρ, v.DirectSumDecomposition ρ ∧ characters_agree_on_domain i.F σ ρ
  · obtain ⟨ρ, bounded_polynomial_projection, a⟩ := bounded_polynomial_projection
    obtain ⟨k, hk⟩ := (s.definable_coordinate_bounds.2.1.pr j).2.2.2.2.2 ρ.symm
    rw [integral_projection_criterion σ ρ a, ← show ρ ∘ v.κ ∘ y = v.κ ∘ y from funext fun k => bounded_polynomial_projection _, ← comp_mul_vec_eq_map_mul_vec,
      show s.R'.π j = (s.R'.π k).map ρ from Matrix.ext fun x y => by simp [← hk], ← map_hermitian_pairing, v.iso ρ bounded_polynomial_projection]
    by_cases o : hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π k) (κ.b.J' *ᵥ (v.κ ∘ y)) = 0
    · rw [o, map_zero]; positivity
    rw [← this, hermitian_pairing_invariant p (Adj_101.mem_weight_space_iff.1 polynomial_atlas_data).1 t2 (valuation_matrix_approximation s.R' (L.killing_det_ne_zero D.mem) ?_ k h.1 o)]
    · exact U (.refl ℂ) k
    rw [transcendence_basis_specialization_step.on.2.2.2]
    obtain w | w := τ.sum_vanishes_iff_on_uniqueness_sets.mem.2.2.2.2 <;> rw [w]
    exacts [Submodule.span_mono (Set.image_mono s.mul_ad_eq_zero_of_weights.2.1) s.mul_ad_eq_zero_of_weights.1.mu.2.2.2.2.1, (sub_self τ.x).symm ▸ zero_mem _]
  · rw [← this, hermitian_pairing_invariant (p.map σ) (Adj_101.mem_weight_space_iff.1 polynomial_atlas_data).1 t2 (by
      rw [← d.cut.2.2.2.1, comp_mul_vec_eq_map_mul_vec, mulVec_mulVec, (transcendence_basis_specialization_step.off σ bounded_polynomial_projection).1, zero_mulVec, ad_zero_2, zero_mul, mul_zero])]
    exact U σ j

theorem scaled_from_cols_weight_le (weighted_monomial_mem : tagged_matrix_inverse_separation_condition) (intermediate_field_comparison_holds : intermediate_field_comparison_2) (valuation_condition_of_degree_bounds : kernel_generator_valuation_condition_1) (quadratic_form_eq_neg_trace : differential_regularity) : scalar_extension_condition_1 := by
  intro c c₁
  refine (weighted_monomial_mem c₁).imp fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e padic_value_prime_zpow pa cont_diff_at_smul_fderiv_apply
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := fderiv_block_component s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := lie_bracket_retract_conditions κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1
  have q0 := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1
  have coordinate_local_weight : com_124 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) := map_matrix_ad (Rat.castHom ℂ) y'
  have log_growth_bound_1 : IsNilpotent (ad κ.D₁.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))) := coordinate_local_weight ▸ padic_value_prime_zpow.map (Rat.castHom ℂ).mapMatrix
  have ce := ad_annihilates_of_nilpotent_projection s.R' p (specialize_integer_variables s quadratic_form_eq_neg_trace) log_growth_bound_1 (coordinate_local_weight ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) = κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') := fun σ =>
    (comp_mul_vec_eq_map_mul_vec σ _ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => embedding_norm_bound_of_galois_bounds s.R' (p.map σ) (r := cartier_operator_of_perfect_field y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1.2.2.2.1 _ s.definable_coordinate_bounds.2.1.pt.1.1)) (by
      rw [IntegralHypersurfaceExtension.x', aeval_eq_zero_iff_of_prime_relation, L.complexify_mul_vec_1, show Matrix.map _ Complex.ofReal = (finite_type_countable_fibre_relations ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [finite_type_countable_fibre_relations],
        mulVec_mulVec, ← valuation_matrix_mul, matrix_factor_eq_of_mul_eq p κ.b.sec_103.2.2.2.1]
      exact mem_of_pairing_eq_zero s.R' (p.map σ).e (L.mem_cell_iff_scaled_bounds.2 fun φ =>
        L.mem_real_span_of_rational_duals.1 s.definable_coordinate_bounds.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (chain_of_injective_reindexing s κ.b.rat.1 σ) (chain_of_injective_reindexing s κ.b.rat.2.1 σ) k (s.definable_coordinate_bounds.2.1.pr k).2.2.2.2.1
  have nonarchimedean_sum_le_one_mul : ∀ (l : IntegralFieldRealization) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [Adj_101.inv_padic_norm_eq_prime_pow _ h]; exact one_le_pow₀ (exists_quartic_decomposition l)
    have h_loc_19286 : Ari_100 (exists_homogeneous_polynomial_over_algebra l) 1 (Rat.castHom ℚ_[l] ∘ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have specialize_coefficients : Rat.castHom ℚ_[l] ∘ y' = (admissible_polynomial_family_estimate l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y) := e ▸ comp_mul_vec_eq_map_mul_vec _ _ _
    rw [show block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, polynomial_degree_bound_1, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine ad_product_vanishing κ valuation_condition_of_degree_bounds m (by positivity) ce (fun z => monomial_circuit_antitone (sp l m k ((κ.on l m).2.2.1 ▸ polynomial_degree_bound_1) _ z ?_) ?_) σ j
      · rw [specialize_coefficients, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ SeparatingLevelCoordinates.exi_110 kK.1.2.1.1 h_loc_19286 one_pos.le one_pos.le
      · rw [pow_mul', ← Adj_101.inv_padic_norm_eq_prime_pow (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine norm_sq_mul_pow_le_sum_of_squares κ valuation_condition_of_degree_bounds _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [specialize_coefficients]
      refine (SeparatingLevelCoordinates.exi_110 ((tr.2.2 l).1 m).1 h_loc_19286 (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← one_le_mul_frobenius_valuation (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have mat_105 : ∀ k, (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      exi_104 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π j) (κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (mat_105 k)
        (exi_104 (A := scaled_mul_mem_filtration D.L ℂ) (fun _ _ => intCast_mem _ _) (exi_104 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.definable_coordinate_bounds.2.1.pr j).2.2.1 a b)) mat_105) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * hermitian_pairing_eq_twice_norm_sq D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y')) := fun φ => by
      obtain ⟨σ, h⟩ := indexed_polynomial_row.EventuallyRingHom.exists_complex_automorphism_between_embeddings (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.definable_coordinate_bounds.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [map_hermitian_pairing, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ quadratic_forms_eq_sum_embeddings κ.D₁ κ.x' (cartier_operator_of_perfect_field y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := intermediate_field_comparison_holds _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * quadratic_forms_eq_sum_embeddings κ.D₁ κ.x' (cartier_operator_of_perfect_field y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (nonarchimedean_sum_le_one_mul ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) cont_diff_at_smul_fderiv_apply Module.finrank_pos.ne').not_ge this)
  have t := pow_mul_mem_of_span_mul_le s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ block_mem_lie_algebra_iff (cartier_operator_of_perfect_field y') = 0 := L.eq_zero_of_ad_eq_zero D.mem (matrix_ext_on_generators s.R' (fun b w => by rw [zero_mulVec, (s.R'.isolate_weight_component _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.isolate_weight_component _ t).2 k).1, nil' p log_growth_bound_1 (s.R'.proj_comp_smul_add k).1 ((s.R'.isolate_weight_component _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (exists_prime_vanishing_ideal_1 κ.b fun σ => by rw [← sY, u, Adj_101.torsion_valuation_of_unit_order]) k))
  have : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y = 0 := by rw [← one_mulVec (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end finite_scale_index.finitary_prime_condition.RootCorootAxioms
