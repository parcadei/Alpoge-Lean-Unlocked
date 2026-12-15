import P.ConvexEquivariantParametrization_M57706
import P.AdjoinGeneratorComparison_M84995
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R : Type} [CommRing R] (A B : upper_half_plane_relation g R) (M : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) R)
theorem subst_mul_3 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (A * B) = norm_sq_mul_pow_le_sum_of_squares (Fin r) A * norm_sq_mul_pow_le_sum_of_squares (Fin r) B := blockDiagonal_mul (fun _ => A) fun _ => B
theorem transpose_block_extension : (norm_sq_mul_pow_le_sum_of_squares (Fin r) A)ᵀ = norm_sq_mul_pow_le_sum_of_squares (Fin r) Aᵀ := blockDiagonal_transpose _
theorem subst_one_eq_map : norm_sq_mul_pow_le_sum_of_squares (Fin r) (1 : upper_half_plane_relation g R) = 1 := blockDiagonal_one
theorem matrix_transform_neg : norm_sq_mul_pow_le_sum_of_squares (Fin r) (-A) = -norm_sq_mul_pow_le_sum_of_squares (Fin r) A := blockDiagonal_neg fun _ => A
theorem subst_map {S : Type} [CommRing S] (φ : R →+* S) : (norm_sq_mul_pow_le_sum_of_squares (Fin r) A).map φ = norm_sq_mul_pow_le_sum_of_squares (Fin r) (A.map φ) :=
  blockDiagonal_map _ _ (map_zero φ)
theorem mul_vec_flatten_1 (w : is_admissible_matrix.is_projective_tensor_power g r R) : norm_sq_mul_pow_le_sum_of_squares (Fin r) A *ᵥ valuation_nat_eq_one_of_comap_eq w = valuation_nat_eq_one_of_comap_eq (A * w) := by
  funext ⟨i, j⟩
  simp [mulVec, dotProduct, Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, valuation_nat_eq_one_of_comap_eq, Matrix.mul_apply]
theorem commutes_with_blocks : norm_sq_mul_pow_le_sum_of_squares (Fin r) A * M = M * norm_sq_mul_pow_le_sum_of_squares (Fin r) A ↔ ∀ p : Fin r × Fin r,
    A * M.submatrix (·, p.1) (·, p.2) = M.submatrix (·, p.1) (·, p.2) * A := by
  have e1 : ∀ i j i' j', (norm_sq_mul_pow_le_sum_of_squares (Fin r) A * M) (i, j) (i', j') = (A * M.submatrix (·, j) (·, j')) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, Matrix.mul_apply]
  have e2 : ∀ i j i' j', (M * norm_sq_mul_pow_le_sum_of_squares (Fin r) A) (i, j) (i', j') = (M.submatrix (·, j) (·, j') * A) i i' := fun i j i' j' => by
    simp [Fintype.sum_prod_type, norm_sq_mul_pow_le_sum_of_squares, blockDiagonal_apply, Matrix.mul_apply]
  exact ⟨fun h p => Matrix.ext fun i i' => by rw [← e1, h, e2], fun h => Matrix.ext fun ⟨i, j⟩ ⟨i', j'⟩ => by
    rw [e1, e2, h (j, j')]⟩
end
theorem trace_eq_nat_le_finrank {κ : Type} [Fintype κ] [DecidableEq κ] {e : Matrix κ κ ℝ} (h : e * e = e) : e.trace ≤ Fintype.card κ := by
  have h1 : IsIdempotentElem (toLin' e) := by rw [IsIdempotentElem, Module.End.mul_eq_comp, ← toLin'_mul, h]
  rw [← trace_toLin'_eq, (LinearMap.IsIdempotentElem.isProj_range _ h1).trace, ← Module.finrank_fintype_fun_eq_card ℝ]
  exact_mod_cast Submodule.finrank_le _

theorem witt_matrix_of_period_cone (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {D P} (h : witt_matrix_condition (r := r) τ D P) (γ : GermExpressionBound g) :
    witt_matrix_condition (arithmeticAction_1 γ.1 τ) D (norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 * P * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1) := by
  have ist_101 : ∀ γ : GermExpressionBound g, γ.1 * γ⁻¹.1 = 1 := fun γ => congrArg Subtype.val (mul_inv_cancel γ)
  have ite_101 : norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1 * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 = 1 := by
    rw [← subst_mul_3, show γ⁻¹.1 * γ.1 = 1 from congrArg Subtype.val (inv_mul_cancel γ), subst_one_eq_map]
  have ite_102 : ∀ γ : GermExpressionBound g, (norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1)ᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (J _ ℤ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J _ ℤ) * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1 := fun γ => by
    rw [transpose_block_extension, ← subst_mul_3, ← subst_mul_3, ← mul_one (_ * J _ ℤ), ← ist_101 γ, ← mul_assoc, SymplecticGroup.mem_iff'.1 γ.2]
  refine ⟨h.1, ?_, ?_, ?_⟩
  · rw [mul_assoc, ← mul_assoc _ (_ * P), ← mul_assoc _ _ P, ite_101, one_mul, mul_assoc, ← mul_assoc P, h.2.1, smul_mul_assoc,
      mul_smul_comm, mul_assoc]
  · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, ite_102, ← mul_assoc Pᵀ, h.2.2.1, mul_assoc, ← mul_assoc, ite_102, inv_inv]
    simp only [mul_assoc]
  · let φ := (Rat.castHom ℝ).comp (Int.castRingHom ℚ)
    have h4 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) * P.map φ = P.map φ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) := h.2.2.2
    have fou_104 := congrArg (·.map φ) ite_101
    simp only [Matrix.map_mul, subst_map, Matrix.map_one _ (map_zero φ) (map_one φ)] at fou_104
    show norm_sq_mul_pow_le_sum_of_squares (Fin r) _ * (_ : Matrix _ _ ℤ).map φ = (_ : Matrix _ _ ℤ).map φ * norm_sq_mul_pow_le_sum_of_squares (Fin r) _
    rw [(exists_square_decomposition_of_quartic g).1, (((exists_square_decomposition_of_quartic g).2.2.2 _ ((exists_square_decomposition_of_quartic g).2.1 γ).1).2 τ hτ).2.1, show toR (exists_derivation_over_algebraic_extension γ.1) = γ.1.map φ from rfl,
      inv_eq_right_inv (B := γ⁻¹.1.map φ) (by rw [← Matrix.map_mul, ist_101, Matrix.map_one _ (map_zero φ) (map_one φ)]),
      Matrix.map_mul, Matrix.map_mul, subst_map, subst_map, subst_mul_3, subst_mul_3]
    simp only [mul_assoc]
    rw [← mul_assoc (norm_sq_mul_pow_le_sum_of_squares _ (γ⁻¹.1.map φ)), ← mul_assoc (norm_sq_mul_pow_le_sum_of_squares _ (γ⁻¹.1.map φ)), fou_104, one_mul, one_mul, ← mul_assoc (norm_sq_mul_pow_le_sum_of_squares _ (complex_of_rooted_direction_system τ)), h4,
      mul_assoc]

theorem exists_polynomial_bound_for_reduced_periods (fr : finite_place_chordal_distance_properties.Frame) (g r : ℕ) {c₀ : ℝ} (c0 : 0 < c₀) : ∃ f, period_coordinate_list.Poly f ∧ ∀ τ : WittCoordinateLift g, Med_100 c₀ τ →
    ∀ D P, witt_matrix_condition (r := r) τ D P → ∀ i j, |P i j| ≤ (f D : ℕ) := by
  obtain ⟨c', hc', determinant_product_equations_of_pos⟩ := fr.integral_polynomial_data_1 g c₀ c0
  have hc := lt_min hc' one_pos
  obtain ⟨C, det_102⟩ := fr.polynomial_field_data (power_series_order_ideal g × Fin r) _ (pow_pos hc 2)
  refine ⟨_, (period_coordinate_list.Poly.const ⌈C⌉₊).mul ((period_coordinate_list.Poly.analytic_at_matrix_of.mul (period_coordinate_list.Poly.analytic_at_matrix_of.mul (.const (Fintype.card (power_series_order_ideal g × Fin r))))).add (.const 1)),
    fun τ hτ D P h i j => ?_⟩
  have w := ((fr.root_relations _ (Fin r) _ _ _ hc ((fr.root_relations _ (Fin r) _ _ _ hc' (determinant_product_equations_of_pos τ hτ).1).1 _ hc (min_le_left _ _))).2 1 (fun _ => 1)
    ⟨isSymm_one, fun _ => one_pos, fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp, fun m => by
      simp only [one_mul, one_mulVec, sq]
      exact mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => mul_self_nonneg _) (min_le_right _ _)⟩).1
  rw [show kroneckerMap (· * ·) (finite_type_of_open_fiber_point τ) (1 : Matrix (Fin r) (Fin r) ℝ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) from kronecker_one _] at w
  have u : IsUnit (norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ)).det := isUnit_det_of_right_inverse (B := norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ)⁻¹) (by
    rw [← subst_mul_3, mul_nonsing_inv _ (by rw [((fr.coefficient_norm_4 g).1 τ hτ.1).2.2.2.1]; exact isUnit_one), subst_one_eq_map])
  have tm : ∀ A B : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, real_matrix_of_int (A * B) = real_matrix_of_int A * real_matrix_of_int B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have h2 := congrArg real_matrix_of_int h.2.1
  have h3 := congrArg real_matrix_of_int h.2.2.1
  have h4 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) * MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) = MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (complex_of_rooted_direction_system τ) := h.2.2.2
  rw [show MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P) = real_matrix_of_int P by ext; simp [MatrixSubmoduleGeometry.exists_positive_trace_ratio, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le, real_matrix_of_int]] at h4
  rw [tm, show real_matrix_of_int ((D : ℤ) • P) = (D : ℝ) • real_matrix_of_int P from Matrix.ext fun i j =>
    (Int.cast_mul (D : ℤ) (P i j)).trans (by rw [Int.cast_natCast]; rfl)] at h2
  rw [tm, tm, show real_matrix_of_int (norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℤ)) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (J (Fin g) ℝ) from (subst_map _ (Int.castRingHom ℝ)).trans
    (congrArg _ (by ext (i | i) (j | j) <;> simp [J, Matrix.one_apply])), show real_matrix_of_int Pᵀ = (real_matrix_of_int P)ᵀ from rfl] at h3
  have h5 : (real_matrix_of_int P)ᵀ * norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (finite_type_of_open_fiber_point τ) * real_matrix_of_int P := by
    rw [finite_type_of_open_fiber_point, matrix_transform_neg, subst_mul_3, mul_neg, neg_mul, ← mul_assoc, h3, mul_assoc, mul_assoc, h4]
  have padic_field_derivation : (0 : ℝ) < D := by exact_mod_cast h.1
  have abv_100 := trace_eq_nat_le_finrank (e := (D : ℝ)⁻¹ • real_matrix_of_int P) (by rw [smul_mul_assoc, mul_smul_comm, h2, inv_smul_smul₀ padic_field_derivation.ne'])
  rw [trace_smul, smul_eq_mul, inv_mul_le_iff₀ padic_field_derivation] at abv_100
  have := det_102 _ _ (D * (D * Fintype.card (power_series_order_ideal g × Fin r)) + 1) {P} w (by positivity) (by
    rintro _ rfl
    rw [h5, trace_mul_comm, mul_assoc, nonsing_inv_mul_cancel_left _ _ u, h2, trace_smul, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_left abv_100 padic_field_derivation.le).trans (le_add_of_nonneg_right zero_le_one)) P rfl (by
    rw [mul_assoc, h5, nonsing_inv_mul_cancel_left _ _ u]; exact Submodule.subset_span ⟨P, rfl, rfl⟩) i j
  exact_mod_cast this.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil C) (by positivity))

theorem matrix_submodule_bound_2 : matrix_submodule_index_bound := by
  rintro ⟨fr, -⟩ g r
  obtain ⟨c₀, c0, red⟩ := fr.valuation_reduction_2 g
  obtain ⟨f, hf, H⟩ := exists_polynomial_bound_for_reduced_periods fr g r c0
  obtain ⟨l1, ⟨𝔰, s1, s2⟩, -, exists_affine_fourth_power_repr, -⟩ := fr.exponential_coordinates g
  obtain ⟨f', hf', H'⟩ := period_coordinate_list.exists_polynomial_index_bound 𝔰.toSubmodule
  have k := period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal g))
  obtain ⟨e, he⟩ := (hf'.comp ((k.mul ((period_coordinate_list.Poly.const 1).mul hf)).add (k.mul (hf.mul (.const 1))))).add
    ((period_coordinate_list.local_estimate_polynomial (power_series_order_ideal g × Fin r)).comp (hf.add (period_coordinate_list.Poly.analytic_at_matrix_of.mul (.const 1))))
  refine ⟨e, fun τ hτ D P h => ?_⟩
  obtain ⟨γ, hγ⟩ := red τ hτ
  have h' := witt_matrix_of_period_cone fr.hL2 hτ h γ
  have finite_type_countable_fibre_relations : ∀ A B : Matrix (power_series_order_ideal g × Fin r) (power_series_order_ideal g × Fin r) ℤ, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (A * B) = MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le A * MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le B := fun A B =>
    Matrix.map_mul (f := Int.castRingHom ℚ)
  have analytic_action_of_algebraic_data : ∀ A : upper_half_plane_relation g ℤ, MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le (norm_sq_mul_pow_le_sum_of_squares (Fin r) A) = norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension A) := fun A => subst_map A (Int.castRingHom ℚ)
  have ist_101 : norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1) * norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ.1) = 1 := by
    rw [← subst_mul_3, ← period_coordinate_list.inverse_matrix_mul_self, nonsing_inv_mul _ (SymplecticGroup.symplectic_det ((fr.hL2 g).2.1 γ).1), subst_one_eq_map]
  have ite_101 : ∀ w, ThetaLevelHypotheses D (norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 * P * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1) (exists_derivation_over_algebraic_extension γ.1 * w) ↔ ThetaLevelHypotheses D P w := fun w => by
    rw [ThetaLevelHypotheses, ThetaLevelHypotheses, ← mul_vec_flatten_1, mulVec_mulVec, finite_type_countable_fibre_relations, finite_type_countable_fibre_relations, analytic_action_of_algebraic_data, analytic_action_of_algebraic_data, mul_assoc, ist_101, mul_one, ← mulVec_mulVec, ← mulVec_smul]
    refine ⟨fun a => ?_, congrArg _⟩
    have := congrArg (norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1) *ᵥ ·) a
    simpa only [mulVec_mulVec _ (norm_sq_mul_pow_le_sum_of_squares (Fin r) (exists_derivation_over_algebraic_extension γ⁻¹.1)), ist_101, one_mulVec] using this
  generalize norm_sq_mul_pow_le_sum_of_squares (Fin r) γ.1 * P * norm_sq_mul_pow_le_sum_of_squares (Fin r) γ⁻¹.1 = P' at h' ite_101
  have ib : rational_matrix_size_bound (f D) (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P') := ⟨P', H _ hγ D P' h', rfl⟩
  obtain ⟨𝔷, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := exists_affine_fourth_power_repr (Set.range fun p : Fin r × Fin r => (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2))
  simp only [Set.forall_mem_range] at map_zeta_ratio_inv_action determinant_product_equations_of_fintype
  let ψ : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] (power_series_order_ideal g × Fin r → ℚ) := toLin' (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) ∘ₗ (matrix_equiv_prod_fun ℚ).toLinearMap
  have hB : ∀ w, w ∈ LinearMap.ker ψ ↔ ThetaLevelHypotheses D P' w := fun w => by
    show (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq w = 0 ↔ _
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, ThetaLevelHypotheses]
  refine ⟨γ, 𝔷 ⊓ 𝔰, LinearMap.ker ψ, ⟨hγ.1, fun A hA => (s1 A).1 hA.2, ?_⟩, fun a ha w hw => (hB _).2 ?_,
    period_coordinate_list.finite_index_span_condition_mono (H' 𝔷.toSubmodule _ ⟨{l | ∃ (p : Fin r × Fin r) (x y : power_series_order_ideal g), l = entryLinearMap ℚ ℚ x y ∘ₗ
      (LinearMap.mulRight ℚ ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2)) -
        LinearMap.mulLeft ℚ ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P').submatrix (·, p.1) (·, p.2)))}, ?_, fun A => (map_zeta_ratio_inv_action A).trans ⟨?_, fun k p => ?_⟩⟩)
      ((Nat.le_add_right _ _).trans (he D)),
    period_coordinate_list.finite_index_span_condition_mono (period_coordinate_list.finite_index_span_of_local_estimate ⟨Set.range fun p => LinearMap.proj p ∘ₗ ψ, ?_, fun w => ?_⟩) ((Nat.le_add_left _ _).trans (he D)),
    fun w => (hB _).trans (ite_101 w)⟩
  · rw [← sInf_pair, l1, iInf_pair]
    exact ⟨(determinant_product_equations_of_fintype _).2 ((commutes_with_blocks _ (MatrixSubmoduleGeometry.exists_positive_trace_ratio (MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P'))).1 h'.2.2.2), (s2 _).2 ((fr.coefficient_norm_4 g).1 _ hγ.1).2.1⟩
  · rw [ThetaLevelHypotheses, ← mul_vec_flatten_1, mulVec_mulVec, ← (commutes_with_blocks _ _).2 ((map_zeta_ratio_inv_action a).1 ha.1), ← mulVec_mulVec, (hB w).1 hw, mulVec_smul]
  · rintro _ ⟨p, x, y, rfl⟩
    exact period_coordinate_list.bounded_matrix_iff.2 fun i j => period_coordinate_list.bounded_matrix_iff.1 (((period_coordinate_list.rational_size_single_one i j).mul (ib.sub' (·, p.1) (·, p.2))).fg_adjoin_and_is_transcendence_basis
      ((ib.sub' (·, p.1) (·, p.2)).mul (period_coordinate_list.rational_size_single_one i j))) x y
  · rintro k _ ⟨p, x, y, rfl⟩
    exact congrFun₂ (sub_eq_zero.2 (k p)) x y
  · exact sub_eq_zero.1 (Matrix.ext fun x y => k _ ⟨p, x, y, rfl⟩)
  · rintro _ ⟨p, rfl⟩
    refine period_coordinate_list.bounded_matrix_iff.2 fun i j => (period_coordinate_list.bounded_matrix_iff.1 (ib.fg_adjoin_and_is_transcendence_basis (period_coordinate_list.rational_matrix_size_one.smul D)) p (i, j)).imp fun z hz => ⟨hz.1, hz.2.trans ?_⟩
    show _ = ((MatrixSubmoduleGeometry.pairing_condition_of_abs_det_le P' - (D : ℚ) • 1) *ᵥ valuation_nat_eq_one_of_comap_eq (single i j 1)) p
    rw [show valuation_nat_eq_one_of_comap_eq (single i j (1 : ℚ)) = Pi.single (i, j) 1 from funext fun q => by
      simp [valuation_nat_eq_one_of_comap_eq, single, Pi.single_apply, Prod.ext_iff, eq_comm], mulVec_single_one]
    rfl
  · rw [Set.forall_mem_range]; exact funext_iff

end is_admissible_matrix.PointedDifferentialAlgebra
