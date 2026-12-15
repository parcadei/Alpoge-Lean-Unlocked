import P.PairedRepresentationBounds_M00384
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem inverse_quadratic_form_bound {n : Type} [Fintype n] [DecidableEq n] (pol_105 AnalyticPolynomials_1 : Matrix n n ℝ) (h0 : pol_105.PosDef) (h1 : AnalyticPolynomials_1.PosDef)
    (κ : ℝ) (hκ : 0 < κ) (h : ∀ y, y ⬝ᵥ pol_105 *ᵥ y ≤ κ * (y ⬝ᵥ AnalyticPolynomials_1 *ᵥ y)) (p : n → ℝ) :
    p ⬝ᵥ AnalyticPolynomials_1⁻¹ *ᵥ p ≤ κ * (p ⬝ᵥ pol_105⁻¹ *ᵥ p) := by
  have e1 : AnalyticPolynomials_1 *ᵥ (AnalyticPolynomials_1⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h1.det_pos.ne'.isUnit, one_mulVec]
  have e0 : pol_105 *ᵥ (pol_105⁻¹ *ᵥ p) = p := by
    rw [mulVec_mulVec, mul_nonsing_inv _ h0.det_pos.ne'.isUnit, one_mulVec]
  generalize AnalyticPolynomials_1⁻¹ *ᵥ p = y at e1 ⊢
  generalize pol_105⁻¹ *ᵥ p = z at e0 ⊢
  have hs : pol_105ᵀ = pol_105 := by simpa using h0.isHermitian.eq
  have e2 : z ⬝ᵥ pol_105 *ᵥ y = p ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]
  have spe_100 := h0.posSemidef.dotProduct_mulVec_nonneg (y - κ • z)
  have finite_prime_condition_of_max_valuation_diff := h y
  rw [e1, dotProduct_comm y p] at finite_prime_condition_of_max_valuation_diff
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_comm y p, dotProduct_comm z p] at spe_100
  have integral_polynomial_hypothesis_of_aux_conditions : κ * (p ⬝ᵥ y) ≤ κ * (κ * (p ⬝ᵥ z)) := by nlinarith
  exact le_of_mul_le_mul_left integral_polynomial_hypothesis_of_aux_conditions hκ

theorem period_quadratic_form_decomposition (τ : WittCoordinateLift g) (hs : τ.IsSymm) (a b : Fin g → ℝ) : norm_kernel_descent τ (Sum.elim a b) =
    (a - τ.map re *ᵥ b) ⬝ᵥ (τ.map im)⁻¹ *ᵥ (a - τ.map re *ᵥ b) + b ⬝ᵥ τ.map im *ᵥ b := by
  have hX : (τ.map re)ᵀ = τ.map re := by rw [← transpose_map, hs.eq]
  have e : ∀ z, b ⬝ᵥ τ.map re *ᵥ z = (τ.map re *ᵥ b) ⬝ᵥ z := fun z => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hX]
  unfold norm_kernel_descent finite_type_of_open_fiber_point complex_of_rooted_direction_system
  rw [neg_mulVec, ← mulVec_mulVec, Matrix.J, fromBlocks_mulVec, fromBlocks_mulVec, dotProduct_neg,
    sumElim_dotProduct_sumElim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, zero_mulVec, neg_mulVec, one_mulVec, add_mulVec, ← mulVec_mulVec,
    zero_add, add_zero, dotProduct_add, dotProduct_neg, e, mulVec_sub, dotProduct_sub, sub_dotProduct]
  ring

theorem sym_is_symmetric (v : invariant_forms_submodule g) : (sym v).IsSymm := by
  ext i j
  simp only [transpose_apply, sym, of_apply]
  by_cases h1 : i ≤ j <;> by_cases h2 : j ≤ i
  · obtain rfl := le_antisymm h1 h2
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · exact absurd (le_of_not_ge h1) h2

theorem sym_sub_lift (v : invariant_forms_submodule g) (S : WittCoordinateLift g) (hS : S.IsSymm) : sym (v - scalar_tower_polynomial_comparison S) = sym v - S := by
  ext i j
  simp only [sym, scalar_tower_polynomial_comparison, of_apply, Matrix.sub_apply, Pi.sub_apply]
  split_ifs
  · rfl
  · rw [hS.apply]

theorem kernel_norm_invariant_under_transform (tensor_valuation_bound : holds_for_admissible_forms.continuous_derivative_bound_3) (γ : GermExpressionBound g) (v : invariant_forms_submodule g) (wed_100 : v ∈ weight_submonoid g) (x : power_series_order_ideal g → ℝ) :
    norm_kernel_descent (sym (act_on_analytic_coordinates γ v)) (integral_matrix_over_ring ℝ γ *ᵥ x) = norm_kernel_descent (sym v) x := by
  have e : complex_of_rooted_direction_system (sym (act_on_analytic_coordinates γ v)) = period_relation_action ℝ γ (complex_of_rooted_direction_system (sym v)) := ((tensor_valuation_bound g).2.2 γ).2 v wed_100
  have hm : ∀ a b : upper_half_plane_relation g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have e1 : integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ = 1 := by
    unfold integral_matrix_over_ring
    rw [← hm, ← Submonoid.coe_mul, inv_mul_cancel]
    exact Matrix.map_one _ (by simp) (by simp)
  have blo_104 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  have e2 : (integral_matrix_over_ring ℝ γ)ᵀ * J (Fin g) ℝ * integral_matrix_over_ring ℝ γ = J (Fin g) ℝ := by
    unfold integral_matrix_over_ring
    rw [← blo_104, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]
  unfold norm_kernel_descent finite_type_of_open_fiber_point
  rw [e, ← vecMul_transpose, ← dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, mulVec_mulVec]
  congr 2
  unfold period_relation_action
  calc _ = -((integral_matrix_over_ring ℝ γ)ᵀ * J (Fin g) ℝ * integral_matrix_over_ring ℝ γ * complex_of_rooted_direction_system (sym v) * (integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ)) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = _ := by rw [e1, e2, Matrix.mul_one]

theorem kernel_harnack_bound (harnack_imaginary_part : analytic_derivative_condition_13) (a : HasComplexityBound g) (ha : a.projective_chart_valuation_estimate) (t : ℂ) (ht : t ∈ ball a.c a.R) (p : Fin g → ℝ) :
    norm_kernel_descent (sym (a.β t)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * norm_kernel_descent (sym (a.β a.c)) (Sum.elim p 0) ∧
    norm_kernel_descent (sym (a.β a.c)) (Sum.elim p 0) ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * norm_kernel_descent (sym (a.β t)) (Sum.elim p 0) := by
  obtain ⟨hR, han, hm⟩ := ha
  have hr : 0 < a.R - ‖t - a.c‖ := by simpa [dist_eq_norm] using ht
  have hκ : 0 < (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) := by positivity
  have hP : ∀ u ∈ ball a.c a.R, ((sym (a.β u)).map im).PosDef := fun u hu => (hm hu).2
  have key : ∀ y : Fin g → ℝ,
      y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β t)).map im *ᵥ y) ∧
      y ⬝ᵥ (sym (a.β t)).map im *ᵥ y ≤ (a.R + ‖t - a.c‖) / (a.R - ‖t - a.c‖) * (y ⬝ᵥ (sym (a.β a.c)).map im *ᵥ y) := by
    intro y
    by_cases hy : y = 0
    · simp [hy]
    have has_fderiv_at_im_of_has_deriv_at : ∀ u, (∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j).im = y ⬝ᵥ (sym (a.β u)).map im *ᵥ y := by
      intro u
      simp [dotProduct, mulVec]
    have hd : ∀ i j, DifferentiableOn ℂ (fun u => sym (a.β u) i j) (ball a.c a.R) := by
      intro i j
      simp only [sym, of_apply]
      split_ifs
      · exact differentiableOn_pi.1 han.differentiableOn _
      · exact differentiableOn_pi.1 han.differentiableOn _
    have := harnack_imaginary_part (fun u => ∑ i, (y i : ℂ) * ∑ j, sym (a.β u) i j * y j) a.c a.R
      (DifferentiableOn.fun_sum fun i _ => (DifferentiableOn.fun_sum fun j _ => (hd i j).mul_const _).const_mul _)
      (fun u hu => by
        change 0 < Complex.im _
        rw [has_fderiv_at_im_of_has_deriv_at]
        simpa using (hP u hu).dotProduct_mulVec_pos hy) t ht
    simp only [has_fderiv_at_im_of_has_deriv_at] at this
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hr, le_div_iff₀ hr]
    constructor <;> linarith [this.1, this.2]
  simp only [period_quadratic_form_decomposition _ (sym_is_symmetric _), mulVec_zero, sub_zero, dotProduct_zero, add_zero]
  exact ⟨inverse_quadratic_form_bound _ _ (hP _ (mem_ball_self hR)) (hP _ ht) _ hκ (fun y => (key y).1) p,
    inverse_quadratic_form_bound _ _ (hP _ ht) (hP _ (mem_ball_self hR)) _ hκ (fun y => (key y).2) p⟩

theorem exists_symmetric_mul_vec (p q : Fin g → ℝ) (tan_101 : q ≠ 0) : ∃ S : Matrix (Fin g) (Fin g) ℝ, S.IsSymm ∧ S *ᵥ q = p := by
  have hn : q ⬝ᵥ q ≠ 0 := fun h => tan_101 (dotProduct_self_eq_zero.1 h)
  refine ⟨(q ⬝ᵥ q)⁻¹ • (vecMulVec p q + vecMulVec q p) - ((p ⬝ᵥ q) / (q ⬝ᵥ q) ^ 2) • vecMulVec q q, ?_, ?_⟩
  · ext i j
    simp only [transpose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, smul_eq_mul]
    ring
  · have e : ∀ a b : Fin g → ℝ, vecMulVec a b *ᵥ q = (b ⬝ᵥ q) • a := by
      intro a b
      ext i
      simp [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [sub_mulVec, smul_mulVec, smul_mulVec, add_mulVec, e, e, e]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    field_simp
    ring

theorem polynomial_differentiation : analytic_derivative_condition_4 := by
  intro _ deriv_eq_sub_base_value tensor_valuation_bound harnack_imaginary_part g a ha t ht x
  have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (i | i) <;> rfl
  generalize x ∘ Sum.inl = p at hx
  generalize x ∘ Sum.inr = q at hx
  subst hx
  by_cases tan_101 : q = 0
  · subst tan_101
    exact kernel_harnack_bound harnack_imaginary_part a ha t ht p
  obtain ⟨S, hS, h_loc_16225⟩ := exists_symmetric_mul_vec p q tan_101
  have hSc : (S.map ofReal).IsSymm := hS.map _
  have has_fderiv_at_im_of_has_deriv_at : ∀ τ : WittCoordinateLift g, (τ - S.map ofReal).map im = τ.map im := fun τ => by ext i j; simp
  have twisted_real_part_cosine_bound : ∀ τ : WittCoordinateLift g, (τ - S.map ofReal).map re = τ.map re - S := fun τ => by ext i j; simp
  have hmem : ∀ v ∈ weight_submonoid g, v - scalar_tower_polynomial_comparison (S.map ofReal) ∈ weight_submonoid g := fun v wed_100 =>
    ⟨sym_is_symmetric _, by rw [sym_sub_lift _ _ hSc, has_fderiv_at_im_of_has_deriv_at]; exact wed_100.2⟩
  let γ : GermExpressionBound g := SymplecticGroup.symJ (Fin g) ℤ
  have hγ : integral_matrix_over_ring ℝ γ *ᵥ Sum.elim 0 q = Sum.elim (-q) 0 := by
    have blo_104 : integral_matrix_over_ring ℝ γ = J (Fin g) ℝ := by
      ext (i | i) (j | j) <;> simp [integral_matrix_over_ring, γ, Matrix.J, Matrix.one_apply]
    rw [blo_104, Matrix.J, fromBlocks_mulVec]
    simp [neg_mulVec]
  have wed_100 : ∀ v ∈ weight_submonoid g, norm_kernel_descent (sym v) (Sum.elim p q) = norm_kernel_descent (sym (act_on_analytic_coordinates γ (v - scalar_tower_polynomial_comparison (S.map ofReal)))) (Sum.elim (-q) 0) := by
    intro v wed_100
    rw [← hγ, kernel_norm_invariant_under_transform tensor_valuation_bound γ _ (hmem v wed_100), period_quadratic_form_decomposition _ (sym_is_symmetric _), period_quadratic_form_decomposition _ (sym_is_symmetric _), sym_sub_lift _ _ hSc, has_fderiv_at_im_of_has_deriv_at, twisted_real_part_cosine_bound,
      sub_mulVec, h_loc_16225, zero_sub, neg_sub]
  have h_loc_2816 : HasComplexityBound.projective_chart_valuation_estimate ⟨a.c, a.R, fun u => act_on_analytic_coordinates γ (a.β u - scalar_tower_polynomial_comparison (S.map ofReal))⟩ :=
    ⟨ha.1, ((tensor_valuation_bound g).2.2 γ).1.comp (ha.2.1.sub analyticOnNhd_const) fun u hu => hmem _ (ha.2.2 hu),
      fun u hu => ((deriv_eq_sub_base_value g).2.2.2 γ _ (hmem _ (ha.2.2 hu))).2.1⟩
  have := kernel_harnack_bound harnack_imaginary_part _ h_loc_2816 t ht (-q)
  rw [← wed_100 _ (ha.2.2 ht), ← wed_100 _ (ha.2.2 (mem_ball_self ha.1))] at this
  exact this

end SiegelGeometry.weighted_degree_sequence_condition
