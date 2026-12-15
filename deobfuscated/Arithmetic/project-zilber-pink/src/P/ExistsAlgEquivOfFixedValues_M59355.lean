import P.PadicComplexValuation_M83859
import P.ExpMulExpNeg_M62028
import P.FgAdjoinAndIsTranscendenceBasis_M67993
import P.HomogeneousSumEqModIffAevalEq_M31669

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.LT.A
open Matrix finite_scale_index.L finite_scale_index.Lie Complex Filter Topology
open NormedSpace (exp)
variable {n r : ℕ} {L : IntegralLieBracket n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}

open scoped Matrix.Norms.Operator in
theorem exp_mul_vec_of_eigenvector {M : transform_compatible n ℝ} {v : complex_coordinate_condition n ℝ} {a : ℝ} (h : M *ᵥ v = a • v) : exp M *ᵥ v = Real.exp a • v := by
  have p : ∀ s : ℕ, M ^ s *ᵥ v = a ^ s • v := fun s => by
    induction s with
    | zero => simp
    | succ s k => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, k, smul_smul, pow_succ']
  have b := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map (mulVec.addMonoidHomLeft v)
    (continuous_id.matrix_mulVec continuous_const)
  rw [Real.exp_eq_exp_ℝ]
  refine b.unique ?_
  convert (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) a).smul_const v using 2 with s
  show (_ • M ^ s) *ᵥ v = _
  rw [smul_mulVec, p, smul_assoc]

theorem valuation_comparison_of_relations {y u k w : complex_coordinate_condition n ℝ} {c μ : ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) (a1 : ad L ℝ y *ᵥ k = 0) (a2 : ad L ℝ u *ᵥ k = w)
    (a3 : ad L ℝ u *ᵥ w = (4 * c) • k) (le_one_sub_inv_mul : ad L ℝ u *ᵥ y = μ • w) (iterate_two_pow_le_ack : ad L ℝ y *ᵥ ad L ℝ y *ᵥ w = -w) (com_109 : k ≠ 0)
    (c0 : c ≠ 0) : 0 < c ∧ ∀ p q : ℝ, 0 < p → p ^ 2 - 4 * c * q ^ 2 = 1 → y + μ • ((p - 1) • k + q • w) ∈ prime_quotient_substitution_relations L y := by
  have c1 : 0 < c := by
    have evr_100 := (fiber_matrix_pos_def h).dotProduct_mulVec_pos com_109
    have blm_100 := (fiber_matrix_pos_def h).posSemidef.dotProduct_mulVec_nonneg w
    have def_100 := ad_skew_adjoint (L := L) u k w
    rw [star_trivial, finite_scale_index.L.finite_type_of_open_fiber_point, neg_mulVec, ← mulVec_mulVec, dotProduct_neg] at evr_100 blm_100
    rw [show affine_map_intertwines L y *ᵥ w = -w from adjoint_condition_iff.2 iterate_two_pow_le_ack, mulVec_neg, dotProduct_neg, neg_neg] at blm_100
    rw [affine_map_intertwines, add_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, a1, mulVec_zero, smul_zero, add_zero, one_mulVec] at evr_100
    rw [a2, a3, mulVec_smul, dotProduct_smul, smul_eq_mul] at def_100
    exact c0.symm.lt_of_le (by_contra fun z => by nlinarith [not_le.1 z])
  refine ⟨c1, fun p q p0 e => ?_⟩
  obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, a ≠ 0 ∧ 4 * c = a * a :=
    ⟨_, (Real.sqrt_pos.2 (by positivity)).ne', (Real.mul_self_sqrt (by positivity)).symm⟩
  rw [ha] at a3 e
  have ρ : 0 < p + a * q := by_contra fun z => by nlinarith [not_lt.1 z]
  have d := exp_ad_mem ((Real.log (p + a * q) / a) • u) (mem_connectedComponentIn h : y ∈ prime_quotient_substitution_relations L y)
  have f : ∀ (b : ℝ) v, ad L ℝ u *ᵥ v = (b * a) • v →
      exp (ad L ℝ ((Real.log (p + a * q) / a) • u)) *ᵥ v = Real.exp (b * Real.log (p + a * q)) • v := fun b v s =>
    exp_mul_vec_of_eigenvector (by rw [ad_smul_of_comm_ring, smul_mulVec, s, smul_smul]; congr 1; field_simp)
  have pair_eq_code_of_equality := f 0 (y - μ • k) (by rw [mulVec_sub, mulVec_smul, a2, le_one_sub_inv_mul]; simp)
  have f1 := f 1 (a • k + w) (by rw [mulVec_add, mulVec_smul, a2, a3]; module)
  have f2 := f (-1) (a • k - w) (by rw [mulVec_sub, mulVec_smul, a2, a3]; module)
  rw [zero_mul, Real.exp_zero, mulVec_sub, mulVec_smul] at pair_eq_code_of_equality
  rw [one_mul, Real.exp_log ρ, mulVec_add, mulVec_smul] at f1
  rw [neg_one_mul, Real.exp_neg, Real.exp_log ρ, mulVec_sub, mulVec_smul,
    inv_eq_of_mul_eq_one_right (show (p + a * q) * (p - a * q) = 1 by linear_combination e)] at f2
  convert d using 1
  refine smul_right_injective _ a0 ?_
  beta_reduce
  linear_combination (norm := module) -(a • pair_eq_code_of_equality) - (μ / 2) • f1 - (μ / 2) • f2

theorem complexification_add (x y : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (x + y) = block_mem_lie_algebra_iff x + block_mem_lie_algebra_iff y := funext fun _ => ofReal_add _ _
theorem complexify_vector_neg (x : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (-x) = -block_mem_lie_algebra_iff x := funext fun _ => ofReal_neg _
theorem complexification_real_smul_1 (a : ℝ) (x : complex_coordinate_condition n ℝ) : block_mem_lie_algebra_iff (a • x) = (a : ℂ) • block_mem_lie_algebra_iff x := funext fun _ => ofReal_mul _ _
theorem rational_function_derivation_identity {y : complex_coordinate_condition n ℝ} {e f h : complex_coordinate_condition n ℂ} {c : ℝ} {μ : ℤ} (hy : y ∈ homogeneous_system_of_integral_extension L) (lie_generators_eq_smul : B L e f = h) (he : B L h e = (2 : ℂ) • e)
    (hf : B L h f = -(2 : ℂ) • f) (matrix_transform_bound_mono_1 : S exists_alg_equiv_of_fixed_values e = (c : ℂ) • f) (sh : S exists_alg_equiv_of_fixed_values h = -h) (ye : B L (block_mem_lie_algebra_iff y) e = (I * μ) • e)
    (adic_matrix_lifting_of_estimates : B L (block_mem_lie_algebra_iff y) f = -(I * μ) • f) (h0 : h ≠ 0) (c0 : c ≠ 0) (m0 : μ ≠ 0) : (μ : ℂ) ^ 2 = 1 ∧ 0 < c ∧ ∀ p q : ℝ, 0 < p →
      p ^ 2 - 4 * c * q ^ 2 = 1 → ∃ y' ∈ prime_quotient_substitution_relations L y, block_mem_lie_algebra_iff y' = block_mem_lie_algebra_iff y + (μ * I / 2) • ((p - 1 : ℂ) • h - (2 * q : ℂ) • (e - (c : ℂ) • f)) := by
  have sf : S exists_alg_equiv_of_fixed_values ((c : ℂ) • f) = e := by rw [← matrix_transform_bound_mono_1, subspace_image_involution]
  have m1 : (μ : ℂ) ^ 2 = 1 := by
    have := congrArg (· *ᵥ e) (ad_cube_eq_neg hy)
    simp only [pow_three, ← mulVec_mulVec, neg_mulVec, ← bracket_eq_ad_mul_vec_1, ye, map_smul, smul_smul, ← neg_smul] at this
    have := smul_left_injective ℂ (fun z : e = 0 => h0 (by rw [← lie_generators_eq_smul, z]; simp)) this
    exact mul_left_cancel₀ (mul_ne_zero I_ne_zero (Int.cast_ne_zero.2 m0)) (by linear_combination -this + I * μ ^ 3 * I_sq)
  obtain ⟨u, hu⟩ := logarithmic_size_estimate (x := e + (c : ℂ) • f) (by rw [map_add, matrix_transform_bound_mono_1, sf, add_comm])
  obtain ⟨k, hk⟩ := logarithmic_size_estimate (x := I • h) (by rw [map_smul_semilinear, sh, mem_even_theta]; simp)
  obtain ⟨w, hw⟩ := logarithmic_size_estimate (x := (-2 * I) • (e - (c : ℂ) • f)) (by rw [map_smul_semilinear, map_sub, matrix_transform_bound_mono_1, sf, mem_even_theta]; simp; module)
  have gradient_eq_fderiv_sum : B L f e = -h := by rw [prod_linear_combinations_eq_det_smul, lie_generators_eq_smul]
  have common_divisor_coordinates := (prod_linear_combinations_eq_det_smul e h).trans (congrArg _ he)
  have exists_support_pairing := (prod_linear_combinations_eq_det_smul f h).trans (congrArg _ hf)
  have specialize_coefficients := (prod_linear_combinations_eq_det_smul e _).trans (congrArg _ ye)
  have exists_map_of_commuting_action := (prod_linear_combinations_eq_det_smul f _).trans (congrArg _ adic_matrix_lifting_of_estimates)
  have yh : B L (block_mem_lie_algebra_iff y) h = 0 := by rw [← lie_generators_eq_smul, eval_complexity_bound, ye, adic_matrix_lifting_of_estimates]; simp
  have := valuation_comparison_of_relations (u := u) (k := k) (w := w) (c := c) (μ := μ / 2) hy (block_map_injective ?_) (block_map_injective ?_) (block_map_injective ?_) (block_map_injective ?_) (block_map_injective ?_)
    (fun z => smul_ne_zero I_ne_zero h0 (by rw [← hk, z]; rfl)) c0
  · refine ⟨m1, this.1, fun p q a b => ⟨_, this.2 p q a b, ?_⟩⟩
    simp only [complexification_add, complexification_real_smul_1, hk, hw]
    push_cast; module
  all_goals simp only [coordinates_ad_mul_vec, complexification_real_smul_1, complexify_vector_neg, hu, hk, hw, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply, lie_generators_eq_smul, gradient_eq_fderiv_sum,
    common_divisor_coordinates, exists_support_pairing, specialize_coefficients, exists_map_of_commuting_action, ye, adic_matrix_lifting_of_estimates, yh, fderiv_chart_comp_symm]
  · rw [smul_zero]; rfl
  · module
  · push_cast; module
  · push_cast; module
  · have : (I * μ) ^ 2 = -1 := by rw [mul_pow, m1, I_sq, mul_one]
    linear_combination (norm := module) this • ((-2 * I) • (e - (c : ℂ) • f))

variable (L) in
def X (w : complex_coordinate_condition n ℂ) : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ := LinearMap.id + B L w + (2 : ℂ)⁻¹ • B L w ∘ₗ B L w
variable (L) in
def growth_ideal (w : complex_coordinate_condition n ℂ) : Prop := ∀ v, B L w (B L w (B L w v)) = 0
section
variable {w z v : complex_coordinate_condition n ℂ}
theorem variable_eq_sum_inverse_subst (w v : complex_coordinate_condition n ℂ) : X L w v = v + B L w v + (2 : ℂ)⁻¹ • B L w (B L w v) := rfl
theorem action_preserves_bracket (N : growth_ideal L w) (u v : complex_coordinate_condition n ℂ) : X L w (B L u v) = B L (X L w u) (X L w v) := by
  have d := eval_complexity_bound (L := L) w
  simp only [variable_eq_sum_inverse_subst]
  unfold growth_ideal at N
  generalize B L w = D at *
  have a := N (B L u v)
  simp only [d, map_add] at a
  simp only [N, map_zero, LinearMap.zero_apply] at a
  have b := congrArg D a
  simp only [d, map_add, N, map_zero, LinearMap.zero_apply] at b
  simp only [d, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  linear_combination (norm := module) -((6 : ℂ)⁻¹ • a) - (24 : ℂ)⁻¹ • b
theorem opposite_actions_cancel (N : growth_ideal L w) (v : complex_coordinate_condition n ℂ) : X L w (X L (-w) v) = v := by
  simp only [variable_eq_sum_inverse_subst, map_add, map_neg, map_smul, LinearMap.neg_apply, N v, N (B L w v), map_zero]
  module
theorem directional_derivative_eq_mul_variable (σ : InvariantTensorStabilizer) (w v : complex_coordinate_condition n ℂ) : S σ (X L w v) = X L (S σ w) (S σ v) := by
  simp only [variable_eq_sum_inverse_subst, map_add, map_smul_semilinear, action_map_binary_operation, map_inv₀, map_ofNat]
theorem bracket_action_commute_of_bracket_zero (h : B L z w = 0) (v : complex_coordinate_condition n ℂ) : B L z (X L w v) = X L w (B L z v) := by
  have : ∀ v, B L z (B L w v) = B L w (B L z v) := fun v => by rw [eval_complexity_bound, h]; simp
  simp only [variable_eq_sum_inverse_subst, map_add, map_smul, this]
theorem variable_mem_neg_weight {W : Submodule ℂ (complex_coordinate_condition n ℂ)} (s : Lie.Sub L W) (a : w ∈ W) (b : v ∈ W) : X L w v ∈ W :=
  add_mem (add_mem b (s _ a _ b)) (W.smul_mem _ (s _ a _ (s _ a _ b)))
theorem generated_algebra_closed_under_action (a : GeneratedFunctionAlgebra E w) (b : GeneratedFunctionAlgebra E v) : GeneratedFunctionAlgebra E (X L w v) :=
  (b.add (a.exists_integral_commutator_expansion b)).add ((a.exists_integral_commutator_expansion (a.exists_integral_commutator_expansion b)).smul (inv_mem (ofNat_mem E 2)))
theorem growth_ideal.smul (N : growth_ideal L w) (c : ℂ) : growth_ideal L (c • w) := fun v => by simp only [map_smul, LinearMap.smul_apply, N v, smul_zero]
theorem growth_ideal.exists_alg_equiv_of_fixed_values (N : growth_ideal L w) (σ : InvariantTensorStabilizer) : growth_ideal L (S σ w) := fun v => by rw [← action_symm_cancel σ v, ← action_map_binary_operation, ← action_map_binary_operation, ← action_map_binary_operation, N, map_zero]
theorem growth_of_negative_imaginary_weight {y : complex_coordinate_condition n ℝ} (h : y ∈ homogeneous_system_of_integral_extension L) (e : B L (block_mem_lie_algebra_iff y) w = -I • w) : growth_ideal L w := fun v => by
  have k := ad_corrected_block_eq_commutator (L := L) (block_mem_lie_algebra_iff y) w
  rw [show corrected_block_apply L (block_mem_lie_algebra_iff y) *ᵥ w = w by rw [corrected_block_apply, smul_mulVec, ← bracket_eq_ad_mul_vec_1, e, smul_smul]; simp] at k
  have c := coordinate_condition_of_mem h
  unfold valuation_two_family_condition at c
  have := (eventually_plane_integral_estimate (H := -corrected_block_apply L (block_mem_lie_algebra_iff y)) (W := ad L ℂ w) (by linear_combination (norm := noncomm_ring) -c)
    (by linear_combination (norm := noncomm_ring) k)).2.2
  rw [bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, bracket_eq_ad_mul_vec_1, mulVec_mulVec, mulVec_mulVec, ← pow_three', this, zero_mulVec]
end

section
variable {e f h v : complex_coordinate_condition n ℂ} {c x l : ℂ} (lie_generators_eq_smul : B L e f = h) (hf : B L h f = -(2 : ℂ) • f) (hl : l * (1 - c * x ^ 2) = 1)
include lie_generators_eq_smul hf hl
theorem exists_root_action_scalar (N : growth_ideal L f) {m : ℂ} (ev : B L e v = 0) (wed_100 : B L h v = m • v) :
    ∃ t : ℂ, X L (x • e) (X L ((x * l * c) • f) v) = t • X L ((c * x) • f) (X L ((x * l) • e) v) := by
  have w : ∀ (a : ℂ) u, B L h u = a • u → B L h (B L f u) = (a - 2) • B L f u := fun a u k => by
    rw [eval_complexity_bound, hf, k, map_smul, map_smul, LinearMap.smul_apply]; module
  have s1 : B L e (B L f v) = m • v := by rw [eval_complexity_bound, lie_generators_eq_smul, wed_100, ev, map_zero, add_zero]
  have s2 : B L e (B L f (B L f v)) = (2 * m - 2) • B L f v := by rw [eval_complexity_bound, lie_generators_eq_smul, w _ _ wed_100, s1, map_smul]; module
  have mul_vec_eq_zero_of_det_ne_zero : (3 * (m - 2)) • B L f (B L f v) = 0 := by
    rw [← map_zero (B L e), ← N v, eval_complexity_bound e, lie_generators_eq_smul, w _ _ (w _ _ wed_100), s2, map_smul]; module
  simp only [variable_eq_sum_inverse_subst, map_add, map_smul, LinearMap.smul_apply, ev, s1, s2, map_zero, smul_zero, add_zero]
  by_cases a : m = 2
  · exact ⟨l ^ 2, by subst a; match_scalars <;> grind⟩
  have determinant_product_equations_of_fintype := (smul_eq_zero.1 mul_vec_eq_zero_of_det_ne_zero).resolve_left (mul_ne_zero three_ne_zero (sub_ne_zero.2 a))
  rw [determinant_product_equations_of_fintype, map_zero] at s2
  by_cases b : m = 1
  · exact ⟨l, by subst b; rw [determinant_product_equations_of_fintype]; match_scalars <;> grind⟩
  have map_zeta_ratio_inv_action := (smul_eq_zero.1 s2.symm).resolve_left fun k => b (by linear_combination k / 2)
  rw [map_zeta_ratio_inv_action, map_zero] at s1
  exact ⟨1, by simp only [map_zeta_ratio_inv_action, ← s1, map_zero, smul_zero, add_zero, one_smul]⟩
theorem grading_compatibility_of_conjugation (he : B L h e = (2 : ℂ) • e) :
    X L (x • e) (X L ((x * l * c) • f) f) = (1 - c * x ^ 2) ^ 2 • X L ((c * x) • f) (X L ((x * l) • e) f) ∧
    X L ((c * x) • f) (X L ((x * l) • e) h) = (2 * l - 1) • h - (2 * (x * l)) • (e - c • f) := by
  have gradient_eq_fderiv_sum : B L f e = -h := by rw [prod_linear_combinations_eq_det_smul, lie_generators_eq_smul]
  have common_divisor_coordinates := (prod_linear_combinations_eq_det_smul e h).trans (congrArg _ he)
  have exists_support_pairing := (prod_linear_combinations_eq_det_smul f h).trans (congrArg _ hf)
  simp only [variable_eq_sum_inverse_subst, map_add, map_neg, map_smul, LinearMap.smul_apply, lie_generators_eq_smul, gradient_eq_fderiv_sum, common_divisor_coordinates, exists_support_pairing, fderiv_chart_comp_symm, map_zero, smul_zero, add_zero, neg_zero]
  constructor <;> match_scalars <;> grind
end

theorem field_condition_of_integral_corrections {t : ℝ} {p : ℝ → Prop} (h : ∀ᶠ x in 𝓝 t, p x) : ∃ q : ℚ, (q : ℝ) ≠ t ∧ p q := by
  obtain ⟨a, b, ⟨c, d⟩, e⟩ := mem_nhds_iff_exists_Ioo_subset.1 h
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_rat_btwn d
  exact ⟨q, bracket_quadratic_form_le.ne', e ⟨c.trans bracket_quadratic_form_le, definable_formula_exists_arrays⟩⟩
theorem level_presentation_criterion {ι : Type} (T : Finset ι) (t κ : ι → ℝ) {t₀ infinite_place_bounds_1 : ℝ} (k : 0 < infinite_place_bounds_1) : ∃ s q : ℚ, 1 < infinite_place_bounds_1 * (s / (t₀ - q)) ^ 2 ∧
    ∀ σ ∈ T, t σ ≠ t₀ → |κ σ * (s / (t σ - q)) ^ 2| < 1 := by
  obtain ⟨s, s0, hs⟩ := field_condition_of_integral_corrections (t := 0) (p := fun s => ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - t₀) ^ 2)
    ((eventually_all_finset T).2 fun σ _ => eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt (by fun_prop)
      continuousAt_const (by simpa using sq_pos_of_ne_zero (sub_ne_zero.2 d)))
  have a : ∀ᶠ q in 𝓝 t₀, (t₀ - q) ^ 2 < infinite_place_bounds_1 * s ^ 2 := ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
    (by simpa using mul_pos k (sq_pos_of_ne_zero s0))
  have b : ∀ᶠ q in 𝓝 t₀, ∀ σ ∈ T, t σ ≠ t₀ → |κ σ| * s ^ 2 < (t σ - q) ^ 2 := (eventually_all_finset T).2 fun σ m =>
    eventually_imp_distrib_left.2 fun d => ContinuousAt.eventually_lt continuousAt_const (by fun_prop) (hs σ m d)
  obtain ⟨q, q0, h1, h2⟩ := field_condition_of_integral_corrections (a.and b)
  refine ⟨s, q, ?_, fun σ m d => ?_⟩
  · rwa [div_pow, ← mul_div_assoc, one_lt_div (sq_pos_of_ne_zero (sub_ne_zero.2 q0.symm))]
  · rw [abs_mul, abs_sq, div_pow, ← mul_div_assoc]
    exact (div_lt_one (lt_of_le_of_lt (by positivity) (h2 σ m d))).2 (h2 σ m d)

end finite_scale_index.LT.A
