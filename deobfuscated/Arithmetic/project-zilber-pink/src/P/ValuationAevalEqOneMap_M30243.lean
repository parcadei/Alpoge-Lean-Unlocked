import P.PolynomialDifferentiation_M79329
set_option autoImplicit false
noncomputable section
namespace SiegelGeometry.weighted_degree_sequence_condition
open Matrix Complex Filter Topology Metric
open SiegelGeometry.holds_for_admissible_forms (coordinate_linear_map_2 invariant_forms_submodule sym scalar_tower_polynomial_comparison weight_submonoid act_on_analytic_coordinates lift_paired_indices integral_matrix_over_ring period_relation_action EquivariantFiltrationFamily conjugate_point_condition exists_rational_matrix_polynomials InvariantPrincipalOpenData matrix_point_compatibility exists_integral_lift_of_integer RelatedMatrixImages)
open MvPolynomial (eval)
variable {g : ℕ}

theorem integral_matrix_mul_2 (γ δ : GermExpressionBound g) : integral_matrix_over_ring ℝ (γ * δ) = integral_matrix_over_ring ℝ γ * integral_matrix_over_ring ℝ δ := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem real_matrix_map_one : integral_matrix_over_ring ℝ (1 : GermExpressionBound g) = 1 := Matrix.map_one _ (by simp) (by simp)
theorem integral_matrix_preserves_symplectic_form (γ : GermExpressionBound g) : (integral_matrix_over_ring ℝ γ)ᵀ * J (Fin g) ℝ * integral_matrix_over_ring ℝ γ = J (Fin g) ℝ := by
  have hm : ∀ a b : upper_half_plane_relation g ℤ, (a * b).map (Int.cast : ℤ → ℝ) = a.map Int.cast * b.map Int.cast :=
    fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  have blo_104 : (J (Fin g) ℤ).map (Int.cast : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
  unfold integral_matrix_over_ring
  rw [← blo_104, ← transpose_map, ← hm, ← hm, SymplecticGroup.mem_iff'.1 γ.2]

theorem norm_kernel_action_invariant (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) (x : power_series_order_ideal g → ℝ) :
    norm_kernel_descent (arithmeticAction_1 γ.1 τ) (integral_matrix_over_ring ℝ γ *ᵥ x) = norm_kernel_descent τ x := by
  have e0 : toR (exists_derivation_over_algebraic_extension γ.1) = integral_matrix_over_ring ℝ γ := by ext i j; simp [toR, exists_derivation_over_algebraic_extension, integral_matrix_over_ring]
  have e1 : integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ = 1 := by rw [← integral_matrix_mul_2, inv_mul_cancel, real_matrix_map_one]
  have e := (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ).1).2 τ hτ).2.1
  rw [← (exists_square_decomposition_of_quartic g).1, e0, inv_eq_left_inv e1] at e
  have spe_100 : (integral_matrix_over_ring ℝ γ)ᵀ * (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) * integral_matrix_over_ring ℝ γ) = finite_type_of_open_fiber_point τ := by
    unfold finite_type_of_open_fiber_point
    rw [e]
    calc _ = -((integral_matrix_over_ring ℝ γ)ᵀ * J (Fin g) ℝ * integral_matrix_over_ring ℝ γ * complex_of_rooted_direction_system τ * (integral_matrix_over_ring ℝ γ⁻¹ * integral_matrix_over_ring ℝ γ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, integral_matrix_preserves_symplectic_form, Matrix.mul_one]
  unfold norm_kernel_descent
  rw [← spe_100, mulVec_mulVec, ← mulVec_mulVec x (integral_matrix_over_ring ℝ γ)ᵀ, dotProduct_mulVec x, vecMul_transpose]

theorem normalized_inverse_data_of_pos_def {n : Type} [Fintype n] [DecidableEq n] (Q : Matrix n n ℝ) (hQ : Q.PosDef) (B : ℝ)
    (h : ∀ i, Q i i ≤ B) : has_normalized_inverse_data B Q := by
  intro i j
  have hs : Q j i = Q i j := by simpa using hQ.isHermitian.apply i j
  have h1 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 + Pi.single j 1)
  have h2 := hQ.posSemidef.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
  simp only [star_trivial, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, single_dotProduct, one_mul,
    mulVec_single_one, Pi.add_apply, Pi.sub_apply, col_apply, hs] at h1 h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [h i, h j]

theorem normalized_inverse_mul_symplectic (B : ℝ) (A : upper_half_plane_relation g ℝ) (h : has_normalized_inverse_data B A) : has_normalized_inverse_data B (J (Fin g) ℝ * A) := by
  rintro (i | i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inr i) j
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h (.inl i) j

theorem normalized_inverse_mul_symplectic_form (B : ℝ) (A : upper_half_plane_relation g ℝ) (h : has_normalized_inverse_data B A) : has_normalized_inverse_data B (A * J (Fin g) ℝ) := by
  rintro i (j | j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inr j)
  · simpa [Matrix.J, Matrix.mul_apply, Matrix.one_apply] using h i (.inl j)

theorem norm_kernel_single (τ : WittCoordinateLift g) (i : power_series_order_ideal g) : norm_kernel_descent τ (Pi.single i 1) = finite_type_of_open_fiber_point τ i i := by simp [norm_kernel_descent]

theorem kernel_norm_single_le (τ : WittCoordinateLift g) (B : ℝ) (h : has_normalized_inverse_data B (complex_of_rooted_direction_system τ)) (i : power_series_order_ideal g) : norm_kernel_descent τ (Pi.single i 1) ≤ B := by
  rw [norm_kernel_single]
  exact (neg_le_abs _).trans (normalized_inverse_mul_symplectic B _ h i i)

theorem coordinate_sq_le_kernel (l1 : coefficientNorm_1) (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) (B : ℝ) (h : has_normalized_inverse_data B (complex_of_rooted_direction_system τ)) (y : power_series_order_ideal g → ℝ) (i : power_series_order_ideal g) :
    0 < B ∧ y i ^ 2 ≤ B * norm_kernel_descent τ y := by
  obtain ⟨h1, -, hP, -⟩ := (l1 g).1 τ hτ
  have hB : 0 < B := lt_of_lt_of_le (by rw [norm_kernel_single]; exact hP.diag_pos) (kernel_norm_single_le τ B h i)
  have e : finite_type_of_open_fiber_point τ * -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) = 1 := by
    unfold finite_type_of_open_fiber_point
    rw [neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (complex_of_rooted_direction_system τ), h1, neg_one_mul, Matrix.mul_neg, J_squared, neg_neg]
  have e0 : finite_type_of_open_fiber_point τ *ᵥ (-(complex_of_rooted_direction_system τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) = Pi.single i 1 := by rw [mulVec_mulVec, e, one_mulVec]
  have hz : (-(complex_of_rooted_direction_system τ * J (Fin g) ℝ) *ᵥ Pi.single i 1) i ≤ B := by
    rw [mulVec_single_one]
    exact (neg_le_abs _).trans (normalized_inverse_mul_symplectic_form B _ h i i)
  generalize -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) *ᵥ Pi.single i 1 = z at e0 hz
  have hs : (finite_type_of_open_fiber_point τ)ᵀ = finite_type_of_open_fiber_point τ := by simpa using hP.isHermitian.eq
  have e2 : z ⬝ᵥ finite_type_of_open_fiber_point τ *ᵥ y = y i := by rw [dotProduct_mulVec, ← mulVec_transpose, hs, e0]; simp
  have spe_100 := hP.posSemidef.dotProduct_mulVec_nonneg (B • y - y i • z)
  simp only [star_trivial, mulVec_sub, mulVec_smul, e0, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, e2, dotProduct_single, mul_one, Pi.sub_apply, Pi.smul_apply] at spe_100
  refine ⟨hB, le_of_mul_le_mul_left ?_ hB⟩
  unfold norm_kernel_descent
  nlinarith [mul_le_mul_of_nonneg_left hz (sq_nonneg (y i))]

theorem quadratic_norm_descent_bound (l1 : coefficientNorm_1) (τ τ' : WittCoordinateLift g) (hτ' : τ' ∈ exi_130 g) (B μ : ℝ) (A : upper_half_plane_relation g ℝ) (hμ : 0 ≤ μ) (h : has_normalized_inverse_data B (complex_of_rooted_direction_system τ))
    (h' : has_normalized_inverse_data B (complex_of_rooted_direction_system τ')) (hA : ∀ x, norm_kernel_descent τ' (A *ᵥ x) ≤ μ ^ 2 * norm_kernel_descent τ x) (C : ℝ) (hC : 1 ≤ C) : has_normalized_inverse_data (C * B * μ) A := by
  intro i j
  obtain ⟨hB, h1⟩ := coordinate_sq_le_kernel l1 τ' hτ' B h' (A *ᵥ Pi.single j 1) i
  have h2 := (hA (Pi.single j 1)).trans (mul_le_mul_of_nonneg_left (kernel_norm_single_le τ B h j) (sq_nonneg μ))
  have h3 : A i j ^ 2 ≤ (B * μ) ^ 2 := by
    have e : (A *ᵥ Pi.single j 1) i = A i j := by simp
    rw [e] at h1
    nlinarith [mul_le_mul_of_nonneg_left h2 hB.le]
  have h4 := abs_le_of_sq_le_sq' h3 (by positivity)
  have h5 : B * μ ≤ C * B * μ := by rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hC
  rw [Real.norm_eq_abs]
  exact (abs_le.2 h4).trans h5

theorem normalized_inverse_of_bound (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) (B : ℝ) (hB : 1 ≤ B) (h : has_normalized_inverse_data B (complex_of_rooted_direction_system τ)) : has_normalized_inverse_data ((g + 1) * B ^ 2) τ := by
  have hY : has_normalized_inverse_data B (τ.map im) := by
    refine normalized_inverse_data_of_pos_def _ hτ.2 B fun i => le_trans ?_ (kernel_norm_single_le τ B h (.inr i))
    have e : (Pi.single (.inr i) 1 : power_series_order_ideal g → ℝ) = Sum.elim (0 : Fin g → ℝ) (Pi.single i 1) := by
      ext (j | j) <;> simp [Pi.single_apply]
    have := hτ.2.inv.posSemidef.dotProduct_mulVec_nonneg (0 - τ.map re *ᵥ Pi.single i 1)
    rw [star_trivial] at this
    rw [e, period_quadratic_form_decomposition τ hτ.1]
    refine le_add_of_nonneg_of_le this (le_of_eq ?_)
    simp
  intro i j
  have e : τ.map re = τ.map re * (τ.map im)⁻¹ * τ.map im := by
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hτ.2.det_pos.ne'.isUnit, Matrix.mul_one]
  have hX : |(τ i j).re| ≤ g * B ^ 2 := by
    have e1 : (τ i j).re = ∑ k, (τ.map re * (τ.map im)⁻¹) i k * τ.map im k j := congrFun (congrFun e i) j
    rw [e1]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (B ^ 2) fun k _ => ?_).trans (by simp))
    rw [abs_mul, sq]
    exact mul_le_mul (h (.inl i) (.inl k)) (hY k j) (abs_nonneg _) (by linarith)
  have hY' : |(τ i j).im| ≤ B := hY i j
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  nlinarith

theorem valuation_aeval_eq_one_map : paired_representation_differential_bound := by
  intro l1 exists_square_decomposition_of_quartic g
  have hC : (1 : ℝ) ≤ g + 1 := by simp
  have hn : ∀ τ ∈ exi_130 g, ∀ x, 0 ≤ norm_kernel_descent τ x := fun τ hτ x =>
    ((l1 g).1 τ hτ).2.2.1.posSemidef.dotProduct_mulVec_nonneg x
  have hx : ∀ (γ : GermExpressionBound g) (x : power_series_order_ideal g → ℝ), integral_matrix_over_ring ℝ γ *ᵥ (integral_matrix_over_ring ℝ γ⁻¹ *ᵥ x) = x := fun γ x => by
    rw [mulVec_mulVec, ← integral_matrix_mul_2, mul_inv_cancel, real_matrix_map_one, one_mulVec]
  have int_109 : ∀ (γ : GermExpressionBound g) (B : ℝ), has_normalized_inverse_data B (integral_matrix_over_ring ℝ γ) → has_normalized_inverse_data B γ.1 := fun γ B h i j => by
    rw [← Int.norm_cast_real]
    exact h i j
  refine ⟨g + 1, hC, fun τ hτ => ⟨fun γ x => norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ x, normalized_inverse_of_bound τ hτ, fun x => by simp, fun τ' hτ' =>
    ⟨fun B μ A hμ h h' hA => quadratic_norm_descent_bound l1 τ τ' hτ' B μ A hμ h h' hA _ hC, fun κ hκ hE =>
      ⟨fun x => (hE x).symm, fun κ' hκ' x => ⟨?_, ?_⟩, fun κ' τ'' hκ' hle_121 x => ⟨?_, ?_⟩, fun γ x => ?_,
        fun B h => ?_, fun B γ e h => ⟨int_109 _ _ ?_, int_109 _ _ ?_⟩⟩⟩⟩⟩
  · exact (hE x).1.trans (mul_le_mul_of_nonneg_right hκ' (hn τ hτ x))
  · exact (hE x).2.trans (mul_le_mul_of_nonneg_right hκ' (hn τ' hτ' x))
  · refine (hle_121 x).1.trans ((mul_le_mul_of_nonneg_left (hE x).1 hκ').trans (le_of_eq ?_))
    ring
  · refine (hE x).2.trans ((mul_le_mul_of_nonneg_left (hle_121 x).2 (by linarith)).trans (le_of_eq ?_))
    ring
  · change norm_kernel_descent _ _ ≤ κ * norm_kernel_descent _ _ ∧ norm_kernel_descent _ _ ≤ κ * norm_kernel_descent _ _
    rw [← hx γ x, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ' hτ']
    exact hE _
  · have e : complex_of_rooted_direction_system τ' = J (Fin g) ℝ * finite_type_of_open_fiber_point τ' := by
      unfold finite_type_of_open_fiber_point
      rw [Matrix.mul_neg, ← Matrix.mul_assoc, J_squared, neg_one_mul, neg_neg]
    rw [e]
    refine normalized_inverse_mul_symplectic _ _ (normalized_inverse_data_of_pos_def _ ((l1 g).1 τ' hτ').2.2.1 _ fun i => ?_)
    rw [← norm_kernel_single]
    exact (hE _).1.trans (mul_le_mul_of_nonneg_left (kernel_norm_single_le τ B h i) (by linarith))
  · refine quadratic_norm_descent_bound l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    have h1 : norm_kernel_descent τ _ ≤ κ * norm_kernel_descent τ' _ := (hE (integral_matrix_over_ring ℝ γ *ᵥ x)).2
    rw [e, norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))
  · refine quadratic_norm_descent_bound l1 τ τ hτ B κ _ (by linarith) h h (fun x => ?_) _ hC
    rw [← norm_kernel_action_invariant exists_square_decomposition_of_quartic γ τ hτ, hx, ← e]
    exact (hE x).1.trans (mul_le_mul_of_nonneg_right (by nlinarith) (hn τ hτ x))

end SiegelGeometry.weighted_degree_sequence_condition
