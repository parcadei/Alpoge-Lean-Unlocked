import P.PolynomialExpressionBoundMapOfMonomial_M96892
import P.ExistsBoundedRadicalCertificate_M20819

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.holds_after_finite_extension.AnalyticMap_3
open Matrix Complex Filter Topology Metric Sym_100.B finite_scale_index.holds_after_finite_extension.NaturalScalarFamilyCondition finite_scale_index.holds_after_finite_extension.completion_submodule finite_scale_index.holds_after_finite_extension.AnalyticDifferentiation_5 SiegelGeometry.holds_for_admissible_forms is_admissible_matrix.holds_for_admissible_forms

lemma smooth_bilinear_compact_bound {n : ℕ} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (f : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℝ →ₗ[ℝ] W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖f x y‖ ≤ C * ‖x‖ * ‖y‖ :=
  let g := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ f)
  ⟨‖g‖ + 1, by positivity, fun x y => (g.le_opNorm₂ x y).trans (by gcongr; exact (lt_add_one _).le)⟩

lemma involution_compression {n : ℕ} {Q : transform_compatible n ℝ} (h : Q.PosDef) : ∃ s : ℝ, 0 < s ∧ ∀ x, s * ‖x‖ ^ 2 ≤ x ⬝ᵥ Q *ᵥ x := by
  obtain ⟨s, s0, hs⟩ := (Sym_100.MatrixTopology_1.con_100 (X := ℝ) (V := complex_coordinate_condition n ℝ) (E := {q | q.2 ⬝ᵥ Q *ᵥ q.2 ≤ q.1 * ‖q.2‖ ^ 2})
    (isClosed_le (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)) (by fun_prop))
    (fun x v s h => by
      change (s • v) ⬝ᵥ _ *ᵥ (s • v) ≤ x * ‖s • v‖ ^ 2
      rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, smul_eq_mul, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs, mul_left_comm, pow_two s]
      exact mul_le_mul_of_nonneg_left h (mul_self_nonneg _)) (x₀ := 0)
    fun u k => by_contra fun u0 => (h.dotProduct_mulVec_pos u0).not_ge (le_of_le_of_eq k (zero_mul _))).exists_gt
  refine ⟨s, s0, fun x => (le_total _ _).elim id fun k => ?_⟩
  rw [hs x k]; simp

section
variable {n : ℕ} {L : IntegralLieBracket n} {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L)
lemma exists_ad_norm_bound (L : IntegralLieBracket n) : ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖ad L ℝ x *ᵥ y‖ ≤ C * ‖x‖ * ‖y‖ :=
  smooth_bilinear_compact_bound (toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial L ℝ)
variable (L J) in
def matrix_family_bilinear_form : complex_coordinate_condition n ℝ →ₗ[ℝ] complex_coordinate_condition n ℝ →ₗ[ℝ] ℝ := toBilin' (Lie.finite_type_of_open_fiber_point L J)
lemma independent_sum_matrix_estimate (x y : complex_coordinate_condition n ℝ) : matrix_family_bilinear_form L J x y = x ⬝ᵥ Lie.finite_type_of_open_fiber_point L J *ᵥ y := toBilin'_apply' _ _ _
lemma exists_scaled_comparison_maps {b : complex_coordinate_condition n ℝ} (h : b ∈ Lie.exists_ball_differentiable_scaled_chart L J) :
    Lie.projective_residue_value L J b - ad L ℝ b *ᵥ Lie.projective_residue_value L J b = J + ad L ℝ b *ᵥ J := by
  have : (1 - ad L ℝ b) *ᵥ Lie.projective_residue_value L J b = (1 + ad L ℝ b) *ᵥ J := by
    rw [Lie.projective_residue_value, mulVec_mulVec, mul_nonsing_inv_cancel_left _ _ (exists_adjoin_coeffs_of_valuation_cover h).isUnit]
  rwa [sub_mulVec, add_mulVec, one_mulVec, one_mulVec] at this
lemma ad_smul_of_comm_ring (s : ℝ) (x y : complex_coordinate_condition n ℝ) : ad L ℝ (s • x) *ᵥ y = s • ad L ℝ x *ᵥ y := by
  rw [ad_eq_structure_matrix, map_smul, smul_mulVec, ← ad_eq_structure_matrix]
include blo_104
lemma matrix_bilinear_form_comm (x y : complex_coordinate_condition n ℝ) : matrix_family_bilinear_form L J x y = matrix_family_bilinear_form L J y x := by
  rw [independent_sum_matrix_estimate, independent_sum_matrix_estimate, dotProduct_mulVec, ← mulVec_transpose, show (Lie.finite_type_of_open_fiber_point L J)ᵀ = Lie.finite_type_of_open_fiber_point L J from blo_104.2.1, dotProduct_comm]
lemma ad_self_adjoint {b : complex_coordinate_condition n ℝ} (h : b ∈ Lie.pp L J) (x y : complex_coordinate_condition n ℝ) : matrix_family_bilinear_form L J (ad L ℝ b *ᵥ x) y = matrix_family_bilinear_form L J x (ad L ℝ b *ᵥ y) := by
  rw [independent_sum_matrix_estimate, independent_sum_matrix_estimate, mulVec_mulVec, ← sym blo_104 h, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
lemma adjoint_quadratic_contraction {b : complex_coordinate_condition n ℝ} (h : b ∈ Lie.exists_ball_differentiable_scaled_chart L J) (x : complex_coordinate_condition n ℝ) : matrix_family_bilinear_form L J (ad L ℝ b *ᵥ x) (ad L ℝ b *ᵥ x) ≤ matrix_family_bilinear_form L J x x := by
  have : 0 ≤ x ⬝ᵥ _ *ᵥ x := h.2.posSemidef.dotProduct_mulVec_nonneg x
  rwa [← mulVec_mulVec, ← independent_sum_matrix_estimate, sub_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, map_sub, ← ad_self_adjoint blo_104 h.1, sub_nonneg] at this

theorem up (norm_sq_mul_pow_le_sum_of_squares : Bornology.IsBounded (Lie.exists_ball_differentiable_scaled_chart L J)) : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ Lie.exists_ball_differentiable_scaled_chart L J, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    (1 + ε) • b ∈ Lie.exists_ball_differentiable_scaled_chart L J → ε * ‖Lie.projective_residue_value L J b‖ ≤ C := by
  obtain ⟨R, local_pair_relation, hR⟩ := norm_sq_mul_pow_le_sum_of_squares.exists_pos_norm_le
  obtain ⟨s, s0, hs⟩ := involution_compression blo_104.2
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := exists_ad_norm_bound L
  obtain ⟨B, constantZero_1, hB⟩ := smooth_bilinear_compact_bound (matrix_family_bilinear_form L J)
  refine ⟨2 * (B * (‖J‖ + A * R * ‖J‖ + 1)) / s, by positivity, fun b hb ε e0 e1 h => ?_⟩
  have e := exists_scaled_comparison_maps hb
  generalize Lie.projective_residue_value L J b = y at *
  have j : ‖J + ad L ℝ b *ᵥ J‖ ≤ ‖J‖ + A * R * ‖J‖ + 1 := (norm_add_le _ _).trans
    ((add_le_add le_rfl ((hA _ _).trans (by gcongr; exact hR b hb))).trans (lt_add_one _).le)
  have ist_101 := adjoint_quadratic_contraction blo_104 h y
  have ite_101 : 0 ≤ matrix_family_bilinear_form L J (y - (1 + ε) • ad L ℝ b *ᵥ y) (y - (1 + ε) • ad L ℝ b *ᵥ y) :=
    (independent_sum_matrix_estimate _ _).symm ▸ blo_104.2.posSemidef.dotProduct_mulVec_nonneg _
  have ite_102 := ((le_abs_self _).trans (hB y _)).trans (mul_le_mul_of_nonneg_left j (by positivity))
  have fou_104 : s * ‖y‖ ^ 2 ≤ matrix_family_bilinear_form L J y y := (independent_sum_matrix_estimate y y).symm ▸ hs y
  rw [← e] at ite_102
  simp only [ad_smul_of_comm_ring, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    matrix_bilinear_form_comm blo_104 (ad L ℝ b *ᵥ y) y] at ist_101 ite_101 ite_102
  rw [le_div_iff₀ s0]
  rcases (norm_nonneg y).eq_or_lt with z | z
  · rw [← z, mul_zero, zero_mul]; positivity
  refine le_of_mul_le_mul_left ?_ z
  have p : 0 ≤ B * ‖y‖ * (‖J‖ + A * R * ‖J‖ + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left ite_102 (by linarith : 0 ≤ 1 + ε), mul_le_mul_of_nonneg_left fou_104 e0.le,
    mul_le_mul_of_nonneg_left e1 p]

theorem exi_145 (fr : Lie.dehomogenization_coeff_spec_1) : ∃ c : ℝ, 0 < c ∧ ∀ b ∈ Lie.exists_ball_differentiable_scaled_chart L J, ∀ ε : ℝ, 0 < ε → ε * ‖Lie.projective_residue_value L J b‖ < c →
    (1 + ε) • b ∈ Lie.exists_ball_differentiable_scaled_chart L J := by
  obtain ⟨s, s0, hs⟩ := involution_compression blo_104.2
  obtain ⟨A, exists_preimage_of_mem_degree_zero, hA⟩ := smooth_bilinear_compact_bound ((toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial L ℝ) ∘ₗ
    ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))).mulVecLin)
  obtain ⟨B, constantZero_1, hB⟩ := smooth_bilinear_compact_bound (matrix_family_bilinear_form L J)
  refine ⟨s / (2 * A * B), by positivity, fun b hb ε e0 h => ?_⟩
  obtain ⟨m, t, c, f, k, -⟩ := fr n L J blo_104 _ (Submodule.smul_mem _ (1 + ε) hb.1)
  refine k.2 fun a => not_le.1 fun t1 => ?_
  obtain ⟨-, c0, cp, curve_point_vanishing_of_fiber_hypotheses⟩ := f.pos a
  rw [pow_three, ← mulVec_mulVec, ← mulVec_mulVec] at curve_point_vanishing_of_fiber_hypotheses
  have cont_diff_at_smul_fderiv_apply : ∀ x, (∀ a', a' ≠ a → ad L ℝ (c a') *ᵥ x = 0) → (1 + ε) • ad L ℝ b *ᵥ x = t a • ad L ℝ (c a) *ᵥ x :=
    fun x hx => by
      rw [← ad_smul_of_comm_ring, f.sum, ad_eq_structure_matrix, map_sum, sum_mulVec, Finset.sum_eq_single a (fun a' _ e => by
        rw [← ad_eq_structure_matrix, ad_smul_of_comm_ring, hx a' e, smul_zero]) (fun e => (e (Finset.mem_univ a)).elim), ← ad_eq_structure_matrix, ad_smul_of_comm_ring]
  obtain ⟨e, he⟩ : ∃ e, e = ad L ℝ (c a) *ᵥ J + ad L ℝ (c a) *ᵥ ad L ℝ (c a) *ᵥ J := ⟨_, rfl⟩
  have e1 : ad L ℝ (c a) *ᵥ e = e := by rw [he, mulVec_add, curve_point_vanishing_of_fiber_hypotheses, add_comm]
  have e2 := cont_diff_at_smul_fderiv_apply e fun a' d => by
    have u : ad L ℝ (c a') *ᵥ ad L ℝ (c a) *ᵥ J = 0 := (f.mul_vec_eq_zero_iff_of_intertwining a' a d).2
    have := ad_mul_vec_eq_commutator (L := L) (c a') (c a)
    rw [show ad L ℝ (c a') *ᵥ c a = 0 from (f.mul_vec_eq_zero_iff_of_intertwining a' a d).1, ad_eq_structure_matrix, map_zero, eq_comm, sub_eq_zero] at this
    rw [he, mulVec_add, u, mulVec_mulVec, this, ← mulVec_mulVec, u, mulVec_zero, add_zero]
  have spe_100 : matrix_family_bilinear_form L J e e = 2 * matrix_family_bilinear_form L J J e := by
    conv_lhs => congr; rw [he]
    rw [map_add, LinearMap.add_apply, ad_self_adjoint blo_104 cp, ad_self_adjoint blo_104 cp, ad_self_adjoint blo_104 cp, e1, e1, two_mul]
  have finite_prime_condition_of_max_valuation_diff : ((2 : ℝ)⁻¹ • (ad L ℝ J * (1 - (1 + (2 : ℝ) • ad L ℝ J ^ 2)))) *ᵥ e = c a := by
    have exists_rational_intertwiner_of_weight_vanishing : ∀ x, (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ ad L ℝ (c a) *ᵥ x =
        -(ad L ℝ (c a) *ᵥ (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ x) := fun x => by
      rw [mulVec_mulVec, involution_anticommutes_ad blo_104 cp, neg_mulVec, mulVec_mulVec]
    have z : ad L ℝ J *ᵥ J = 0 := by linear_combination (norm := module) (2 : ℝ)⁻¹ • ad_mul_vec_eq_neg_swap (L := L) J J
    have symplectic_pairing_from_rows : (1 + (2 : ℝ) • ad L ℝ J ^ 2) *ᵥ J = J := by
      rw [add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, z, mulVec_zero, smul_zero, add_zero]
    rw [smul_mulVec, ← mulVec_mulVec, sub_mulVec, one_mulVec, he, mulVec_add, exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing, exists_rational_intertwiner_of_weight_vanishing, symplectic_pairing_from_rows, mulVec_neg, neg_neg,
      add_sub_add_right_eq_sub, sub_neg_eq_add, mulVec_add, ad_mul_vec_eq_neg_swap (c a), mulVec_neg, mem_pp_iff.1 cp]
    module
  have n0 : 0 < ‖e‖ := norm_pos_iff.2 fun z => c0 (by rw [← finite_prime_condition_of_max_valuation_diff, z, mulVec_zero])
  have n1 : 1 ≤ A * ‖e‖ := le_of_mul_le_mul_right (by
    have := hA e e
    change ‖ad L ℝ (_ *ᵥ e) *ᵥ e‖ ≤ _ at this
    rw [finite_prime_condition_of_max_valuation_diff, e1] at this
    rwa [one_mul]) n0
  rw [e1] at e2
  have ist_101 := adjoint_quadratic_contraction blo_104 hb ((1 + ε) • e)
  have ite_101 := congrArg (fun x => matrix_family_bilinear_form L J x ((1 + ε) • e)) (exists_scaled_comparison_maps hb)
  have ite_102 := hB (Lie.projective_residue_value L J b) e
  have fou_104 : s * ‖e‖ ^ 2 ≤ matrix_family_bilinear_form L J e e := (independent_sum_matrix_estimate e e).symm ▸ hs e
  rw [mulVec_smul, e2] at ist_101
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, ad_self_adjoint blo_104 hb.1, mulVec_smul, e2] at ite_101
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at ist_101 ite_101
  generalize Lie.projective_residue_value L J b = y at *
  have p : 0 < matrix_family_bilinear_form L J e e := lt_of_lt_of_le (by positivity) fou_104
  have matrix_submodule_bound_combined : t a * t a ≤ (1 + ε) * (1 + ε) := le_of_mul_le_mul_right (by linarith) p
  have t2 : t a ≤ 1 + ε := by nlinarith
  have iterate_five_apply : (1 + ε - t a) * matrix_family_bilinear_form L J y e ≤ ε * (B * ‖y‖ * ‖e‖) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)).trans (mul_le_mul (by linarith) ite_102 (abs_nonneg _) e0.le)
  have iterate_six_apply : s * ‖e‖ ≤ 2 * (ε * (B * ‖y‖)) := le_of_mul_le_mul_right (by nlinarith) n0
  rw [lt_div_iff₀ (by positivity)] at h
  nlinarith [mul_le_mul_of_nonneg_left iterate_six_apply exists_preimage_of_mem_degree_zero.le, mul_le_mul_of_nonneg_left n1 s0.le]
end

variable {D : IsHypersurfacePresentation} (c : HomogeneousConePresentation D)
lemma left : ∃ F : complex_coordinate_condition D.n ℂ →ₗ[ℂ] Fin c.N → ℂ, (∀ v, F (c.B *ᵥ v) = v) ∧ ∀ y ∈ D.X, F (D.co D.y₀ y) = c.cd y := by
  obtain ⟨F, hF⟩ := c.B.mulVecLin.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 c.op.2.2.2.1)
  exact ⟨F, LinearMap.congr_fun hF, fun y h => by rw [← (c.bij.2 y h).2.2]; exact LinearMap.congr_fun hF _⟩
lemma lower_right_block {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : D.co D.y₀ (c.pt v) = c.B *ᵥ v := by
  rw [← (c.bij.2 _ (c.bij.1 v h).1).2.2, (c.bij.1 v h).2]

theorem integral_of_derivation_valuation_bounds (cont_diff_at_transition : analytic_derivative_criterion) (f : complex_coordinate_condition D.n ℝ → ℂ) : D.DifferentiablePointGerm f ↔ AnalyticOnNhd ℂ (fun v => f (c.pt v)) c.Ω := by
  obtain ⟨F, -, hF⟩ := left c
  refine ⟨fun ⟨φ, a, b⟩ => cont_diff_at_transition _ _ _ c.op.1 ((a.comp (fun v _ => (polynomial_expression_bound_map_of_monomials c.B.mulVecLin v).differentiableAt.differentiableWithinAt)
    fun v h => ⟨_, (c.bij.1 v h).1, lower_right_block c h⟩).congr fun v h => (b _ (c.bij.1 v h).1).trans (congrArg φ (lower_right_block c h))),
    fun h => ⟨fun ξ => f (c.pt (F ξ)), ?_, fun y hy => by beta_reduce; rw [hF y hy, (c.bij.2 y hy).2.1]⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  exact ((h _ (c.bij.2 y hy).1).comp_of_eq (polynomial_expression_bound_map_of_monomials F _) (hF y hy)).differentiableAt.differentiableWithinAt

variable (hc : Lie.bounded_convex_lie_chart_laws) (ce : Lie.matrix_extension_property)
include hc ce
lemma exists_integral_adjoint_separator {v : Fin c.N → ℂ} (h : v ∈ c.Ω) : real_coordinate_map _ (c.B *ᵥ v) ∈ Lie.exists_ball_differentiable_scaled_chart D.L D.y₀ ∧
    c.pt v = Lie.projective_residue_value D.L D.y₀ (real_coordinate_map _ (c.B *ᵥ v)) := by
  obtain ⟨b, hb, e1, e2⟩ := exists_bounded_integral_realization hc ce base_point_mem_1 (c.bij.1 v h).1
  rw [← lower_right_block c h, e2, Lie.hermitian_pairing_eq_twice_norm_sq, real_part_complex_decomposition]
  exact ⟨hb, e1⟩
lemma mem_domain_of_image_mem {v : Fin c.N → ℂ} (h : real_coordinate_map _ (c.B *ᵥ v) ∈ Lie.exists_ball_differentiable_scaled_chart D.L D.y₀) : v ∈ c.Ω := by
  have m := c.bij.2 _ ((hc _ D.L D.y₀ D.mem).1.mapsTo h)
  exact c.op.2.2.2.1 (m.2.2.trans (((ce D _ base_point_mem_1).2.2 _ h).1.trans (exists_positive_component_lift (by
    rw [← c.op.2.2.2.2, ← mulVec_mulVec]; exact complex_structure_negative_projection D.mem _)).2)) ▸ m.1

theorem norm_point_monomial_phase : MonomialPhaseOperator c.Ω fun v => ‖c.pt v‖ := by
  obtain ⟨C, C0, h⟩ := up D.mem (hc _ D.L D.y₀ D.mem).2.2.1
  obtain ⟨R, local_pair_relation, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨C * (R + 1), 1, by positivity, fun v r p q s => ?_⟩
  have m := s (mem_ball_self p)
  have := h _ (exists_integral_adjoint_separator c hc ce m).1 (r / (R + 1)) (by positivity) ((div_le_self p.le (by linarith)).trans q) (by
    rw [← map_smul, ← mulVec_smul]
    refine (exists_integral_adjoint_separator c hc ce (s ?_)).1
    rw [add_smul, one_smul, mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left ((hR v m).trans_lt (lt_add_one R)) p)
  beta_reduce
  rwa [(exists_integral_adjoint_separator c hc ce m).2, pow_one, ← div_eq_mul_inv, le_div_iff₀' p, ← div_le_iff₀ (by positivity), ← div_mul_eq_mul_div]

theorem inv_product_pos_and_le_inv_mul_pow (fr : Lie.dehomogenization_coeff_spec_1) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ v ∈ c.Ω, ball v (δ / (1 + ‖c.pt v‖)) ⊆ c.Ω := by
  obtain ⟨a, a0, h⟩ := exi_145 D.mem fr
  obtain ⟨r, tendsto_inv_pow_at_top_zero, s⟩ := Metric.isOpen_iff.1 c.op.1 0 (mem_domain_of_image_mem c hc ce (by
    rw [mulVec_zero, map_zero]
    exact zero_mem_scaled_chart D.mem))
  refine ⟨min (r * a / (1 + a)) 1, by positivity, min_le_right _ _, fun v m x hx => ?_⟩
  have n := norm_nonneg (c.pt v)
  obtain ⟨ε, he⟩ : ∃ ε, ε = a / (1 + ‖c.pt v‖) := ⟨_, rfl⟩
  have e0 : 0 < ε := by rw [he]; positivity
  have e1 : ε ≤ a := he ▸ div_le_self a0.le (by linarith)
  have m1 : (1 + ε) • v ∈ c.Ω := mem_domain_of_image_mem c hc ce (by
    rw [mulVec_smul, map_smul]
    refine h _ (exists_integral_adjoint_separator c hc ce m).1 ε e0 ?_
    rw [← (exists_integral_adjoint_separator c hc ce m).2, he, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    exact mul_lt_mul_of_pos_left (by linarith) a0)
  have dot_product_singleton_words : ((1 + ε) / ε) • (x - v) ∈ c.Ω := s (by
    have := (mem_ball_iff_norm.1 hx).trans_le (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity))
    rw [div_right_comm, mul_div_assoc, ← he, lt_div_iff₀' (by positivity)] at this
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ e0]
    exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans_lt this)
  have := c.op.2.1 m1 dot_product_singleton_words (show 0 ≤ (1 + ε)⁻¹ by positivity) (show 0 ≤ ε / (1 + ε) by positivity) (by field_simp)
  rwa [smul_smul, smul_smul, inv_mul_cancel₀ (by positivity), div_mul_div_cancel₀ (by positivity), div_self e0.ne',
    one_smul, one_smul, add_sub_cancel] at this

omit c in
theorem exists_scalar_matrix (cont_diff_at_transition : analytic_derivative_criterion) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection : analytic_differential_hypothesis_6) : analytic_on_complex_ball.analytic_curve_norm_growth_bound := fun D β m a => by
  obtain ⟨c⟩ := ex hc ce cont_diff_at_transition D
  obtain ⟨F, -, hF⟩ := left c
  obtain ⟨C, k, h⟩ := (norm_point_monomial_phase c hc ce).map_of_equiv_add_smul ad_mul_vec_eq_inclusion_mul_ad_mul_projection c.op.2.1 c.op.1 (β := fun u => F (D.co D.y₀ (β u)))
    (fun u hu => ((polynomial_expression_bound_map_of_monomials F _).comp (a u hu)).differentiableAt.differentiableWithinAt)
    fun u hu => by beta_reduce; rw [hF _ (m hu)]; exact (c.bij.2 _ (m hu)).1
  exact ⟨C, k, fun u hu => by have := h u hu; rwa [hF _ (m hu), (c.bij.2 _ (m hu)).2.1] at this⟩

omit c in
theorem is_integral_quotient_of_prime_tests (fr : Lie.dehomogenization_coeff_spec_1) (cont_diff_at_transition : analytic_derivative_criterion) : uniform_valuative_condition := fun D c => by
  obtain ⟨δ, d0, d1, hδ⟩ := inv_product_pos_and_le_inv_mul_pow c hc ce fr
  obtain ⟨R, -, hR⟩ := c.op.2.2.1.exists_pos_norm_le
  refine ⟨{ carrier := {F | AnalyticOnNhd ℂ F c.Ω ∧ MonomialPhaseOperator c.Ω fun v => ‖F v‖}
            mul_mem' := fun a b => ⟨a.1.mul b.1, (a.2.mul b.2 fun _ => norm_nonneg _).mono fun _ _ => norm_mul_le _ _⟩
            add_mem' := fun a b => ⟨a.1.add b.1, (a.2.add b.2).mono fun _ _ => norm_add_le _ _⟩
            algebraMap_mem' := fun s => ⟨analyticOnNhd_const, MonomialPhaseOperator.const ‖s‖⟩ }, fun F => ?_, fun F h z =>
    ⟨fun v m => ((ContinuousLinearMap.apply ℂ ℂ z).analyticAt _).comp (h.1.fderiv v m),
      h.2.derivation_complexity_bound c.op.1 h.1.differentiableOn z⟩, fun p => ⟨fun v _ => polynomial_expression_bound_map_of_monomials (LinearMap.proj (R := ℂ) (φ := fun _ => ℂ) p) v,
      (MonomialPhaseOperator.const R).mono fun v m => (norm_le_pi_norm v p).trans (hR v m)⟩, integral_of_derivation_valuation_bounds c cont_diff_at_transition⟩
  have e : Set.EqOn F (fun v => F (c.cd (c.pt v))) c.Ω := fun v m => congrArg F (c.bij.1 v m).2.symm
  refine and_congr ((analyticOnNhd_congr c.op.1 e).trans (integral_of_derivation_valuation_bounds c cont_diff_at_transition fun y => F (c.cd y)).symm)
    ⟨fun ⟨C, k, _, h⟩ => ⟨C * δ⁻¹ ^ k, k, fun y hy => ?_⟩, fun ⟨C, k, h⟩ =>
      ((MonomialPhaseOperator.const C).mul (((MonomialPhaseOperator.const 1).add (norm_point_monomial_phase c hc ce)).pow (fun _ => by positivity) k) fun _ => by positivity).mono
        fun v m => (congrArg _ (e m)).trans_le (h _ (c.bij.1 v m).1)⟩
  have n := norm_nonneg (c.pt (c.cd y))
  have := h _ _ (by positivity) ((div_le_self d0.le (by linarith)).trans d1) (hδ _ (c.bij.2 y hy).1)
  rwa [inv_div, div_eq_mul_inv, mul_comm _ δ⁻¹, mul_pow, ← mul_assoc, (c.bij.2 y hy).2.1] at this

end finite_scale_index.holds_after_finite_extension.AnalyticMap_3
