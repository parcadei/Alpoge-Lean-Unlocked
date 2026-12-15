import P.ExistsBoundedReductionOfLocalBounds_M42699

open MvPolynomial Filter Topology Matrix
open scoped InnerProductSpace

namespace SmoothHypersurfaces_1.centralizes_rational_vector

theorem observable_filtration_of_binary_height_bound.low {E : Type} [NormedAddCommGroup E] (x y : E) {b : ℝ} (h : ‖y‖ ≤ b) : ‖x‖ ^ 2 - 2 * ‖x‖ * b ≤ ‖x + y‖ ^ 2 := by
  have a := abs_norm_sub_norm_le x (-y)
  rw [norm_neg, sub_neg_eq_add] at a
  have c := (sq_abs _).ge.trans (pow_le_pow_left₀ (abs_nonneg _) a 2)
  linarith [mul_le_mul_of_nonneg_left h (norm_nonneg x), sq_nonneg ‖y‖]

theorem observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq {n : ℕ} (F : GeneratedDegreeBound n) : 0 ≤ size F := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem observable_filtration_of_binary_height_bound.norm_sq_mul_pow_le_sum_of_squares (sl : SearchEncodingBounds) {n : ℕ} (d : ℕ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : GeneratedDegreeBound n →ₗ[ℂ] E) :
    ∃ c ≥ (0 : ℝ), ∀ ξ : GeneratedDegreeBound n, ξ.IsHomogeneous d → ‖f ξ‖ ≤ c * size ξ := by
  obtain ⟨s, -, h⟩ := (sl n d).2.1
  refine ⟨∑ α ∈ s, ‖f (monomial α 1)‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ m => ?_⟩
  rw [congrArg f (h ξ m).1, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left ((sl n d).1 ξ ξ 1 α).1 (norm_nonneg _)

theorem observable_filtration_of_binary_height_bound.adjoint_commutator_estimate (eigenvalue_valuation_eq_of_integral_left_mul : bounded_reduction_derivative_condition) {r : ℕ} (T R N : Matrix (Fin r) (Fin r) ℂ) (s : ℂ) {b : ℝ} (n : ‖exi_110 N‖ = 1) (h : ‖exi_110 R‖ ≤ b * ‖s‖ ^ 2) :
    ‖exi_110 (Tᴴ * N - N * Tᴴ)‖ ^ 2 * ‖s‖ ^ 2 - 4 * b * ‖exi_110 (Tᴴ * N - N * Tᴴ)‖ * ‖s‖ ^ 3 ≤ ‖exi_110 ((s • T + R)ᴴ * N - N * (s • T + R)ᴴ)‖ ^ 2 := by
  have e : (s • T + R)ᴴ * N - N * (s • T + R)ᴴ = star s • (Tᴴ * N - N * Tᴴ) + (Rᴴ * N - N * Rᴴ) := by
    rw [conjTranspose_add, conjTranspose_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have a := ((eigenvalue_valuation_eq_of_integral_left_mul r).2 Rᴴ N).2.1
  have c := ((eigenvalue_valuation_eq_of_integral_left_mul r).2 N Rᴴ).2.1
  rw [((eigenvalue_valuation_eq_of_integral_left_mul r).2 R R).2.2.1, n] at a c
  have l : ‖exi_110 (Rᴴ * N - N * Rᴴ)‖ ≤ 2 * (b * ‖s‖ ^ 2) := by
    rw [map_sub]
    linarith [norm_sub_le (exi_110 (Rᴴ * N)) (exi_110 (N * Rᴴ))]
  rw [e, map_add, map_smul]
  refine le_trans (le_of_eq ?_) (observable_filtration_of_binary_height_bound.low _ _ l)
  rw [norm_smul, norm_star]
  ring

theorem matrix_bound_of_analytic_hypotheses : bounded_reduction_derivative_condition → SearchEncodingBounds → multilinear_bounds_and_analyticity → bounded_reduction_analytic_differentiability → local_reduction_derivative_condition → vector_family_growth_condition := by
  intro eigenvalue_valuation_eq_of_integral_left_mul sl scaled_det_eq_of_mem_span eta_100 derivative_transformed_section n d r θ hg p Φ ξ η t₀ N κ h_loc_15490 cont_diff_at_smul_fderiv_apply h_arg_8506 definable_eq symmetric_shear_conjugation hN e0 hκ
  obtain ⟨F, hF⟩ : ∃ F, Φ t₀ = F := ⟨_, rfl⟩
  obtain ⟨s1, -, mul_vec_eq_zero_of_det_ne_zero, determinant_product_equations_of_pos⟩ := sl n d
  obtain ⟨hη, C₀, h₀⟩ := (determinant_product_equations_of_pos Φ t₀ h_loc_15490).2.2 η definable_eq
  have arithmetic_parameter_bound_3 : IsForm_1 d (Φ t₀) := ⟨h_loc_15490.2.self_of_nhds, cont_diff_at_smul_fderiv_apply⟩
  rw [hF] at symmetric_shear_conjugation hN e0 hκ h₀ arithmetic_parameter_bound_3
  obtain ⟨B₁, B₂, C, δ, C0, δ0, fr⟩ := hg.frame F arithmetic_parameter_bound_3
  obtain ⟨c, c0, hc⟩ := observable_filtration_of_binary_height_bound.norm_sq_mul_pow_le_sum_of_squares sl d (exi_110 ∘ₗ θ F)
  have h_loc_21168 : CompatibleValuedDerivations d (fun t => Φ t - F) t₀ := ⟨fun α => by simpa only [coeff_sub] using (h_loc_15490.1 α).fun_sub analyticAt_const, h_loc_15490.2.mono fun t h => h.sub arithmetic_parameter_bound_3.1⟩
  let w : Fin p → Matrix (Fin r) (Fin r) ℂ →ₗ[ℂ] ℂ := fun a => innerₛₗ ℂ (exi_110 (N a)) ∘ₗ exi_110
  obtain ⟨K, hK⟩ : ∃ K, K = |C₀| + size η := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = ∑ b, size (ξ b t₀) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ∑ a, 4 * (c * |C₀|) * ‖exi_110 ((θ F η)ᴴ * N a - N a * (θ F η)ᴴ)‖ := ⟨_, rfl⟩
  have K0 : 0 ≤ K := hK ▸ add_nonneg (abs_nonneg _) (observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq η)
  have h_loc_19327 : 0 ≤ L := hL ▸ add_nonneg (Finset.sum_nonneg fun _ _ => observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq _) zero_le_one
  have entry_condition : 0 ≤ Q := hQ ▸ Finset.sum_nonneg fun _ _ => by positivity
  have ev : ∀ M e : ℝ, 0 < e → ∀ᶠ t in 𝓝 t₀, M * ‖t - t₀‖ < e := fun M e h =>
    (Continuous.tendsto' (f := fun t => M * ‖t - t₀‖) (by fun_prop) t₀ 0 (by simp)).eventually_lt_const h
  have h_loc_1471 : ∀ᶠ t in 𝓝 t₀, ∀ b, (ξ b t).IsHomogeneous d ∧ size (ξ b t - ξ b t₀) < 1 := eventually_all.2 fun b => (h_arg_8506 b).2.and
    (((mul_vec_eq_zero_of_det_ne_zero ℂ _ (ξ b) _ (h_arg_8506 b).2.self_of_nhds (h_arg_8506 b).2).1 (determinant_product_equations_of_pos _ t₀ (h_arg_8506 b)).1).eventually_lt_const one_pos)
  refine derivative_transformed_section p (fun t a b => w a (θ F (ξ b t)) + w a (B₁ (Φ t - F) (ξ b t)) + w a (B₂ (Φ t - F) (Φ t - F) (ξ b t))) _ t₀ κ
    (r * (C * K ^ 3 * L) + (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)))
    (fun a b => (scaled_det_eq_of_mem_span n d (w a ∘ₗ θ F) (B₁.compr₂ (w a)) (B₂.compr₂ (LinearMap.llcomp ℂ _ _ _ (w a)))).2 _ _ t₀ h_loc_21168 (h_arg_8506 b)) (by simpa only [hF] using symmetric_shear_conjugation) ?_ ?_
  · simp only [hF, sub_self, map_zero, LinearMap.zero_apply, add_zero]
    exact e0
  filter_upwards [h₀, h_loc_21168.2, h_loc_1471, ev 1 1 one_pos, ev K δ δ0, ev (C * K ^ 3) 1 one_pos, ev (c * K) 1 one_pos] with t a1 a2 a3 le_one_sub_inv_mul iterate_two_pow_le_ack iterate_ack_le_higher_ack a7
  obtain ⟨ζ, hζ⟩ : ∃ ζ, Φ t = F + ζ := ⟨_, (add_sub_cancel _ _).symm⟩
  simp only [hζ, add_sub_cancel_left] at a1 a2 ⊢
  generalize t - t₀ = s at *
  have u0 := norm_nonneg s
  rw [one_mul] at le_one_sub_inv_mul
  have evr_100 := a1.trans (mul_le_mul_of_nonneg_right (le_abs_self C₀) (sq_nonneg _))
  have h_le_8508 : size ζ ≤ K * ‖s‖ := by
    have := (s1 (ζ - s • η) (s • η) 1 0).2.1
    rw [sub_add_cancel, (s1 η η s 0).2.2] at this
    rw [hK]
    linarith [mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 le_one_sub_inv_mul.le two_ne_zero) (abs_nonneg C₀)]
  have unit_equation_ratio_height_le : C * size ζ ^ 3 ≤ C * K ^ 3 * ‖s‖ ^ 3 := by
    rw [mul_assoc, ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq ζ) h_le_8508 3) C0
  have conjugate_field_at : ‖exi_110 (θ F ζ)‖ ≤ c * K * ‖s‖ := (hc ζ a2).trans ((mul_le_mul_of_nonneg_left h_le_8508 c0).trans_eq (mul_assoc _ _ _).symm)
  have integral_base_of_positive_level : ‖exi_110 (θ F ζ)‖ ^ 4 ≤ (c * K) ^ 4 * ‖s‖ ^ 3 := (pow_le_pow_left₀ (norm_nonneg _) conjugate_field_at 4).trans ((mul_pow _ _ _).trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one u0 le_one_sub_inv_mul.le (by norm_num)) (by positivity)))
  obtain ⟨U, V, du, cl⟩ := fr ζ a2 (h_le_8508.trans_lt iterate_two_pow_le_ack)
  have lo := eta_100 r p _ U V N (fun b => θ (F + ζ) (ξ b t)) _ du (fun a => ⟨by obtain ⟨x, e⟩ := (hN a).2; exact e ▸ hg.comm F ζ x arithmetic_parameter_bound_3, (hN a).1⟩)
    (mul_nonneg C0 (pow_nonneg (observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq ζ) 3)) (unit_equation_ratio_height_le.trans ((mul_le_mul_of_nonneg_left (pow_le_of_le_one u0 le_one_sub_inv_mul.le three_ne_zero) (by positivity)).trans iterate_ack_le_higher_ack.le)) (conjugate_field_at.trans a7.le)
  have p1 : 0 ≤ r * (C * K ^ 3 * L) * ‖s‖ ^ 3 := by positivity
  have p2 : 0 ≤ (Q + p * (6 * (C * K ^ 3) + 2 * (c * K) ^ 4)) * ‖s‖ ^ 3 := by positivity
  refine ⟨_, fun a b => ?_, le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)) lo⟩
  · have x : size (ξ b t) ≤ L := by
      have := (s1 (ξ b t₀) (ξ b t - ξ b t₀) 1 0).2.1
      rw [add_sub_cancel] at this
      linarith [(a3 b).2, Finset.single_le_sum (fun b _ => observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq (ξ b t₀)) (Finset.mem_univ b)]
    have y := ((eigenvalue_valuation_eq_of_integral_left_mul r).2 _ 0).2.2.2.2.2 _ fun i j => (cl _ (a3 b).1 i j).trans (mul_le_mul unit_equation_ratio_height_le x (observable_filtration_of_binary_height_bound.localized_indicator_weight_sub_eq _) (by positivity))
    have v := norm_inner_le_norm (𝕜 := ℂ) (exi_110 (N a)) (exi_110 (Vᴴ * θ (F + ζ) (ξ b t) * U - (θ F (ξ b t) + B₁ ζ (ξ b t) + B₂ ζ ζ (ξ b t))))
    rw [(hN a).1, one_mul] at v
    rw [← map_add, ← map_add]
    refine ((congrArg norm (map_sub (w a) _ _).symm).trans_le (v.trans y)).trans ?_
    linarith
  · have e : θ F ζ = s • θ F η + θ F (ζ - s • η) := by rw [map_sub, map_smul, add_sub_cancel]
    have x := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => observable_filtration_of_binary_height_bound.adjoint_commutator_estimate eigenvalue_valuation_eq_of_integral_left_mul (θ F η) (θ F (ζ - s • η)) (N a) s (hN a).1
      ((hc _ (a2.sub ((homogeneousSubmodule (Fin n) ℂ d).smul_mem s hη))).trans ((mul_le_mul_of_nonneg_left evr_100 c0).trans_eq (mul_assoc _ _ _).symm))
    rw [← e, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← hQ] at x
    linarith [mul_le_mul_of_nonneg_right hκ (sq_nonneg ‖s‖), mul_le_mul_of_nonneg_left unit_equation_ratio_height_le (p.cast_nonneg (α := ℝ)), mul_le_mul_of_nonneg_left integral_base_of_positive_level (p.cast_nonneg (α := ℝ))]

end SmoothHypersurfaces_1.centralizes_rational_vector
