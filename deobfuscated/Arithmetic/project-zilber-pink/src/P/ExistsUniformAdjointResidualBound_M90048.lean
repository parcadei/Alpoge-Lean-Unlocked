import P.AdjointInvariantProjector_M89331
import P.HeightGrowthBoundsMono_M77963
import P.ExistsUniformValuationBoundOfIsAlgebra_M06671
import P.DehomogenizationCoefficientSpec_M90307

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.AnalyticCoordinates.PolynomialMatrixEvaluation_2
open Matrix finite_scale_index adjoint_mem_and_neg_eigenvalue Filter Metric holds_after_finite_extension.AnalyticMap_3

theorem nz (x : ℤ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem galois_valuation_estimate (x : ℝ) : ∀ᶠ b : ℕ in atTop, x ≤ b := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
theorem ev {n : ℕ} (C : ℝ) (e : ℕ) : ∀ᶠ b : ℕ in atTop, ∀ y : complex_coordinate_condition n ℝ, C * (1 + ‖y‖) ^ e ≤ multivariate_polynomial_condition_29.exi_101 b y := by
  filter_upwards [eventually_ge_atTop (e + 1), galois_valuation_estimate C] with b l k y
  refine le_trans ?_ (multivariate_polynomial_condition_29.scaled_norm_pow_le l)
  rw [mul_pow]
  exact mul_le_mul (k.trans (le_self_pow₀ (Nat.one_le_cast.2 (by omega)) e.succ_ne_zero))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg y)) e.le_succ) (by positivity) (by positivity)
theorem exists_exponential_counting_parameters {T j y w : ℝ} (adjoint_relation_of_local_coordinates : 0 ≤ T) (eventually_eq_of_equal_invariants : 0 ≤ j) (frame_residual : 0 ≤ y) (wei_121 : 0 ≤ w) (h : w ≤ T * (j + y + w))
    (l : 2 * T * ((1 + j) * (1 + y)) ≤ 1) : w ≤ 1 := by
  have a := mul_nonneg adjoint_relation_of_local_coordinates eventually_eq_of_equal_invariants
  have b := mul_nonneg adjoint_relation_of_local_coordinates frame_residual
  have c := mul_nonneg a frame_residual
  linarith [mul_le_mul_of_nonneg_right (show 2 * T ≤ 1 by linarith) wei_121]

section
variable {n : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
include blo_104
theorem exists_uniform_adjoint_residual_bound : ∃ C : ℝ, 0 < C ∧ ∀ (b : complex_coordinate_condition n ℝ) (ε : ℝ), 0 < ε → ε ≤ 1 → (1 + ε) • b ∈ Lie.exists_ball_differentiable_scaled_chart L J →
    ∀ y, ε * ‖y‖ ≤ C * ‖y - ad L ℝ b *ᵥ y‖ := by
  obtain ⟨s, s0, hs⟩ := involution_compression blo_104.2
  obtain ⟨B, constantZero_1, hB⟩ := smooth_bilinear_compact_bound (matrix_family_bilinear_form L J)
  refine ⟨2 * B / s, by positivity, fun b ε e0 e1 h y => ?_⟩
  have ist_101 := adjoint_quadratic_contraction blo_104 h y
  have ite_101 : 0 ≤ matrix_family_bilinear_form L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (independent_sum_matrix_estimate _ _).symm ▸ blo_104.2.posSemidef.dotProduct_mulVec_nonneg _
  have ite_102 := (le_abs_self _).trans (hB y (y - ad L ℝ b *ᵥ y))
  have fou_104 : s * ‖y‖ ^ 2 ≤ matrix_family_bilinear_form L J y y := (independent_sum_matrix_estimate y y).symm ▸ hs y
  simp only [holds_after_finite_extension.AnalyticMap_3.ad_smul_of_comm_ring, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    matrix_bilinear_form_comm blo_104 (ad L ℝ b *ᵥ y) y] at ist_101 ite_101 ite_102
  rw [div_mul_eq_mul_div, le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * ‖y - ad L ℝ b *ᵥ y‖ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ite_102 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left fou_104 e0.le,
    mul_le_mul_of_nonneg_left e1 p]
theorem exists_eval_growth_lipschitz : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.exists_ball_differentiable_scaled_chart L J, ∀ b' ∈ Lie.exists_ball_differentiable_scaled_chart L J, C * (1 + ‖Lie.projective_residue_value L J b‖) ^ 2 * ‖b' - b‖ ≤ 1 →
    ‖Lie.projective_residue_value L J b' - Lie.projective_residue_value L J b‖ ≤ 1 := by
  obtain ⟨a, a0, h⟩ := exi_145 blo_104 finite_scale_index.L.dehomogenization_coefficient_spec
  obtain ⟨C, C0, k⟩ := exists_uniform_adjoint_residual_bound blo_104
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := exists_ad_norm_bound L
  obtain ⟨δ, d0, d1, adjoin_bound_of_polynomial_relation⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ a := ⟨min 1 a, by positivity, min_le_left _ _, min_le_right _ _⟩
  refine ⟨2 * (C * A * (1 + ‖J‖)) / δ, by positivity, fun b m b' m' l => ?_⟩
  have e := exists_scaled_comparison_maps m
  have e' := exists_scaled_comparison_maps m'
  have h := h b m
  generalize Lie.projective_residue_value L J b = y at *
  generalize Lie.projective_residue_value L J b' = y' at *
  have n0 := norm_nonneg y
  have k := k b (δ / (1 + ‖y‖)) (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (h _ (by positivity) (by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right adjoin_bound_of_polynomial_relation n0])) (y' - y)
  have q : y' - y - ad L ℝ b *ᵥ (y' - y) = ad L ℝ (b' - b) *ᵥ (J + y + (y' - y)) := by
    rw [show ad L ℝ (b' - b) = ad L ℝ b' - ad L ℝ b from map_sub (Sym_100.B.matrix_to_derivation_polynomial L ℝ) b' b]
    simp only [sub_mulVec, mulVec_add, mulVec_sub]
    linear_combination e' - e
  rw [q, div_mul_eq_mul_div, div_le_iff₀ (by positivity), ← le_div_iff₀' d0] at k
  refine exists_exponential_counting_parameters (T := C * A * ‖b' - b‖ * (1 + ‖y‖) / δ) (by positivity) (norm_nonneg J) n0 (norm_nonneg _) (k.trans ?_)
    (le_of_eq_of_le (by ring) l)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hA _ _).trans
    (mul_le_mul_of_nonneg_left norm_add₃_le (by positivity))) C0.le) (by positivity)) d0.le).trans_eq (by ring)
end

theorem block_diagonal_adjoint {D : IsHypersurfacePresentation} (c : holds_after_finite_extension.HomogeneousConePresentation D) : ∀ᶠ b : ℕ in atTop, ∀ y ∈ D.X, ‖c.cd y‖ ≤ b ∧
    ∀ v ∈ closedBall (c.cd y) (exists_uniform_valuation_bound_of_is_algebraic b ‖y‖)⁻¹, v ∈ c.Ω ∧ ‖c.pt v - y‖ ≤ 1 := by
  obtain ⟨δ, d0, -, hδ⟩ := inv_product_pos_and_le_inv_mul_pow c L.lie_norm_bound L.lie_matrix_norm_bound L.dehomogenization_coefficient_spec
  obtain ⟨C, C0, hC⟩ := exists_eval_growth_lipschitz D.mem
  obtain ⟨R, hR⟩ := c.op.2.2.1.exists_norm_le
  obtain ⟨E, -, hE⟩ := (LinearMap.toContinuousLinearMap (holds_after_finite_extension.NaturalScalarFamilyCondition.real_coordinate_map D.n ∘ₗ c.B.mulVecLin.restrictScalars ℝ)).bound
  filter_upwards [ev (n := D.n) (2 / δ) 1, ev (n := D.n) (C * E) 2, galois_valuation_estimate R] with b h1 h2 h3 y m
  obtain ⟨m1, dot_product_singleton_words, -⟩ := c.bij.2 y m
  refine ⟨(hR _ m1).trans h3, fun v k => ?_⟩
  have r : multivariate_polynomial_condition_29.exi_101 b y * ‖v - c.cd y‖ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 k) multivariate_polynomial_condition_29.annihilator_bound_pos.le).trans_eq (mul_inv_cancel₀ multivariate_polynomial_condition_29.annihilator_bound_pos.ne')
  have o : v ∈ c.Ω := hδ _ m1 (by
    have := (mul_le_mul_of_nonneg_right (h1 y) (norm_nonneg _)).trans r
    rw [pow_one, mul_assoc, div_mul_eq_mul_div, div_le_one d0] at this
    rw [mem_ball_iff_norm, dot_product_singleton_words, lt_div_iff₀ (by positivity)]
    linarith)
  have u := exists_integral_adjoint_separator c L.lie_norm_bound L.lie_matrix_norm_bound m1
  have u' := exists_integral_adjoint_separator c L.lie_norm_bound L.lie_matrix_norm_bound o
  have := hC _ u.1 _ u'.1
  rw [← u.2, ← u'.2, dot_product_singleton_words, ← map_sub, ← mulVec_sub] at this
  exact ⟨o, this ((mul_le_mul_of_nonneg_left (hE (v - c.cd y)) (by positivity)).trans (le_of_eq_of_le (by ring)
    ((mul_le_mul_of_nonneg_right (h2 y) (norm_nonneg _)).trans r)))⟩
theorem form_nonneg_of_mem {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} (h : y ∈ D.X) (e : complex_coordinate_condition D.n ℂ) : 0 ≤ exi_107 D y e :=
  have q : ∀ x, 0 ≤ x ⬝ᵥ D.exists_exponential_summability y *ᵥ x := (analytic_on_complex_ball.P.field_range_le_of_ratios_generate h).2.posSemidef.dotProduct_mulVec_nonneg
  (add_nonneg (q fun i => (e i).re) (q fun i => (e i).im)).trans_eq (by
    simp [exi_107, dotProduct, mulVec, Finset.mul_sum, Finset.sum_add_distrib])

theorem analytic_bound_of_height_hypotheses (c2 : analytic_matrix_data.monic_division_continuity_condition) (tr : analytic_derivative_condition_23) (dyadic_quadratic_valuation_bound : exists_locus_preserving_involution) : global_valuation_condition_6 := fun D => by
  obtain ⟨K⟩ := c2 D
  obtain ⟨c, h⟩ := lie_matrix_subgroup.Int_100.differential_of_graded_generators D
  obtain ⟨e, Ψ, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := dyadic_quadratic_valuation_bound D
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop 65536, eventually_ge_atTop D.n, eventually_ge_atTop c, galois_valuation_estimate ‖D.y₀‖, block_diagonal_adjoint K.toHomogeneousConePresentation,
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun k => nz |D.L.c i j k|,
    eventually_all.2 fun i => eventually_all.2 fun p => (galois_valuation_estimate ‖K.A p i‖).and (galois_valuation_estimate ‖K.B i p‖),
    eventually_all.2 fun i => eventually_all.2 fun j => (galois_valuation_estimate ‖e i j‖).and (galois_valuation_estimate ‖Ψ i j‖)] with b l1 exists_square_decomposition_of_quartic exi_119 exists_affine_fourth_power_repr count_le_succ_height_mul_pi height_succ_le_pow_two base_le_threshold h_loc_10482
  refine ⟨⟨⟨l1, exists_square_decomposition_of_quartic, height_succ_le_pow_two⟩, fun β z ρ m a t u => lie_matrix_subgroup.Int_100.eqv_mono (m (mem_ball_self (pos_of_mem_ball u))) (m u) (pow_le_pow_right₀
    ((one_le_div (sub_pos.2 (mem_ball_iff_norm.1 u))).2 (sub_le_self _ (norm_nonneg _))) exi_119) (h β z ρ m a t u), fun y m y₁ m₁ v =>
      (tr D y m y₁ m₁ v).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast l1) (form_nonneg_of_mem m _))⟩, ⟨exists_affine_fourth_power_repr, base_le_threshold⟩, count_le_succ_height_mul_pi, e, Ψ, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, h_loc_10482⟩

end PolynomialMethods.AnalyticCoordinates.PolynomialMatrixEvaluation_2
