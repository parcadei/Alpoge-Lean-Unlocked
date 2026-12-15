import P.ExistsBoundedAnnihilatorOfAeval_M58032

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.mv_polynomial_continuity_condition
open Matrix Complex SiegelGeometry

variable {g r : ℕ}

def reindex_sum_matrix {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) : Matrix (Fin (g + r)) (Fin (g + r)) R :=
  reindex finSumFinEquiv finSumFinEquiv A
def quotient_curve_label (T : WittCoordinateLift (g + r)) : WittCoordinateLift r := T.submatrix (Fin.natAdd g) (Fin.natAdd g)

theorem matrix_ext_fin_sum {R : Type} {A B : Matrix (Fin (g + r)) (Fin (g + r)) R}
    (h : ∀ x y, A (finSumFinEquiv x) (finSumFinEquiv y) = B (finSumFinEquiv x) (finSumFinEquiv y)) : A = B := by
  ext i j
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  exact h x y

theorem reindex_sum_matrix_apply {R : Type} (A : Matrix (Fin g ⊕ Fin r) (Fin g ⊕ Fin r) R) (x y : Fin g ⊕ Fin r) :
    reindex_sum_matrix A (finSumFinEquiv x) (finSumFinEquiv y) = A x y := by simp [reindex_sum_matrix]

theorem reindex_from_blocks_components (a : WittCoordinateLift g) (b : Matrix (Fin g) (Fin r) ℂ) (c : Matrix (Fin r) (Fin g) ℂ) (d : WittCoordinateLift r) :
    local_component_lifting (reindex_sum_matrix (fromBlocks a b c d)) = a ∧ adjoint_conjugate_bracket_coordinates (reindex_sum_matrix (fromBlocks a b c d)) = b ∧ quotient_curve_label (reindex_sum_matrix (fromBlocks a b c d)) = d :=
  ⟨Matrix.ext fun i j => reindex_sum_matrix_apply _ (.inl i) (.inl j), Matrix.ext fun i j => reindex_sum_matrix_apply _ (.inl i) (.inr j),
    Matrix.ext fun i j => reindex_sum_matrix_apply _ (.inr i) (.inr j)⟩

theorem symm_eq_reindex_blocks {T : WittCoordinateLift (g + r)} (hT : T.IsSymm) : T = reindex_sum_matrix (fromBlocks (local_component_lifting T) (adjoint_conjugate_bracket_coordinates T) (adjoint_conjugate_bracket_coordinates T)ᵀ (quotient_curve_label T)) :=
  matrix_ext_fin_sum fun x y => by
    rw [reindex_sum_matrix_apply]
    rcases x with i | i <;> rcases y with j | j
    exacts [rfl, rfl, hT.apply _ _, rfl]

section
variable {l m n : Type} [Fintype m]
theorem real_matrix_map_mul (A : Matrix l m ℝ) (B : Matrix m n ℝ) : exists_nonzero_twisted_power_sum (A * B) = exists_nonzero_twisted_power_sum A * exists_nonzero_twisted_power_sum B := Matrix.map_mul (f := ofRealHom)
theorem re_mul_real_matrix (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * exists_nonzero_twisted_power_sum B).map re = A.map re * B := by
  ext i j; simp [exists_nonzero_twisted_power_sum, Matrix.mul_apply, re_sum]
theorem imaginary_mul_real_matrix (A : Matrix l m ℂ) (B : Matrix m n ℝ) : (A * exists_nonzero_twisted_power_sum B).map im = A.map im * B := by
  ext i j; simp [exists_nonzero_twisted_power_sum, Matrix.mul_apply, im_sum]
theorem im_real_transpose_mul (A : Matrix m l ℝ) (B : Matrix m n ℂ) : ((exists_nonzero_twisted_power_sum A)ᵀ * B).map im = Aᵀ * B.map im := by
  ext i j; simp [exists_nonzero_twisted_power_sum, Matrix.mul_apply, im_sum]
end

theorem derivation_matrix_mul_2 (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℂ) : derivation_to_triples τ * v = v.toRows₁ - τ * v.toRows₂ := by
  conv_lhs => rw [← fromRows_toRows v]
  rw [derivation_to_triples, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, sub_eq_add_neg]

theorem real_period_coordinate_product (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) : (derivation_to_triples τ * exists_nonzero_twisted_power_sum v).map re = v.toRows₁ - τ.map re * v.toRows₂ := by
  rw [derivation_matrix_mul_2, ← re_mul_real_matrix]; ext i j; rfl

theorem imaginary_period_coordinate_product (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) : (derivation_to_triples τ * exists_nonzero_twisted_power_sum v).map im = -(τ.map im * v.toRows₂) := by
  rw [derivation_matrix_mul_2, ← imaginary_mul_real_matrix]; ext i j; exact zero_sub _

theorem mul_elliptic_parameter_eq_block {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : derivation_to_triples (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) = adjoint_conjugate_bracket_coordinates T := by
  have hu : IsUnit ((local_component_lifting T).map im).det := hT.2.2.det_pos.ne'.isUnit
  have h1 := real_period_coordinate_product (local_component_lifting T) (elliptic_quotient_parameter T)
  have h2 := imaginary_period_coordinate_product (local_component_lifting T) (elliptic_quotient_parameter T)
  conv_rhs at h1 => rw [elliptic_quotient_parameter, toRows₁_fromRows, toRows₂_fromRows, Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel]
  conv_rhs at h2 => rw [elliptic_quotient_parameter, toRows₂_fromRows, Matrix.mul_neg, neg_neg, mul_nonsing_inv_cancel_left _ _ hu]
  exact Matrix.ext fun i j => Complex.ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

theorem add_block_eq_reconstruct {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) (S : WittCoordinateLift r) : T + idempotent_glue_mul g S = field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T + S) := by
  rw [field_range_le_of_ratios_generate, mul_elliptic_parameter_eq_block hT, is_semisimple_ad_of_commuting, add_right_comm, add_sub_cancel_right]
  refine matrix_ext_fin_sum fun x y => ?_
  rw [Matrix.add_apply, show idempotent_glue_mul g S = reindex_sum_matrix _ from rfl, reindex_sum_matrix_apply, ← reindex_sum_matrix, reindex_sum_matrix_apply]
  rcases x with i | i <;> rcases y with j | j
  exacts [add_zero _, add_zero _, (add_zero _).trans (hT.1.apply _ _), rfl]

theorem transpose_cross_sum_is_symm (V Z : Matrix (Fin g) (Fin r) ℂ) : ((2 : ℂ)⁻¹ • (Vᵀ * Z + Zᵀ * V)).IsSymm :=
  IsSymm.smul (by rw [IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose,
    add_comm]) _

theorem period_coordinate_reconstruction {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r} (hs : s.IsSymm) :
    field_range_le_of_ratios_generate τ v s ∈ theta_coordinate_value_pow_four_transform g r ∧ local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ ∧ elliptic_quotient_parameter (field_range_le_of_ratios_generate τ v s) = v ∧ is_semisimple_ad_of_commuting (field_range_le_of_ratios_generate τ v s) = s := by
  have h1 : local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ := (reindex_from_blocks_components _ _ _ _).1
  have h2 : adjoint_conjugate_bracket_coordinates (field_range_le_of_ratios_generate τ v s) = derivation_to_triples τ * exists_nonzero_twisted_power_sum v := (reindex_from_blocks_components _ _ _ _).2.1
  have h3 : elliptic_quotient_parameter (field_range_le_of_ratios_generate τ v s) = v := by
    rw [elliptic_quotient_parameter, h1, h2, real_period_coordinate_product, imaginary_period_coordinate_product, Matrix.mul_neg, nonsing_inv_mul_cancel_left _ _ hτ.2.det_pos.ne'.isUnit,
      Matrix.mul_neg, sub_neg_eq_add, sub_add_cancel, neg_neg, fromRows_toRows]
  refine ⟨⟨(hτ.1.fromBlocks rfl (hs.sub (transpose_cross_sum_is_symm _ _))).submatrix _, (congrArg (· ∈ exi_130 g) h1).mpr hτ⟩, h1, h3, ?_⟩
  rw [is_semisimple_ad_of_commuting, h2, h3, ← quotient_curve_label, show quotient_curve_label (field_range_le_of_ratios_generate τ v s) = _ from (reindex_from_blocks_components _ _ _ _).2.2, sub_add_cancel]

theorem mem_cone_iff_im_pos_def {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : T ∈ exi_130 (g + r) ↔ ((is_semisimple_ad_of_commuting T).map im).PosDef := by
  have hY : ((local_component_lifting T).map im).PosDef := hT.2.2
  have e1 : T.map im = (fromBlocks ((local_component_lifting T).map im) ((adjoint_conjugate_bracket_coordinates T).map im) ((adjoint_conjugate_bracket_coordinates T).map im)ᴴ ((quotient_curve_label T).map im)).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm := by
    conv_lhs => rw [symm_eq_reindex_blocks hT.1, reindex_sum_matrix, reindex_apply, ← submatrix_map, fromBlocks_map]
    rfl
  have e2 : (is_semisimple_ad_of_commuting T).map im = (quotient_curve_label T).map im - ((adjoint_conjugate_bracket_coordinates T).map im)ᴴ * ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im := by
    have h1 := im_real_transpose_mul (elliptic_quotient_parameter T).toRows₂ (adjoint_conjugate_bracket_coordinates T)
    have h2 := imaginary_mul_real_matrix (adjoint_conjugate_bracket_coordinates T)ᵀ (elliptic_quotient_parameter T).toRows₂
    have h3 : (((local_component_lifting T).map im)⁻¹)ᵀ = ((local_component_lifting T).map im)⁻¹ := hY.inv.isHermitian
    conv_rhs at h1 => rw [elliptic_quotient_parameter, toRows₂_fromRows, transpose_neg, transpose_mul, h3, Matrix.neg_mul]
    conv_rhs at h2 => rw [elliptic_quotient_parameter, toRows₂_fromRows, Matrix.mul_neg, ← Matrix.mul_assoc, transpose_map]
    ext i j
    have h4 := congrFun (congrFun h1 i) j
    have h5 := congrFun (congrFun h2 i) j
    rw [conjTranspose_eq_transpose_of_trivial]
    simp only [Matrix.map_apply, Matrix.neg_apply] at h4 h5
    simp only [is_semisimple_ad_of_commuting, quotient_curve_label, Matrix.map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_im,
      inv_mul_eq_div, div_ofNat_im, h4, h5]
    ring
  haveI := hY.isUnit.invertible
  have k : ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ), A.PosDef ↔ A.PosSemidef ∧ A.det ≠ 0 :=
    fun A => ⟨fun h => ⟨h.posSemidef, h.det_pos.ne'⟩, fun h => h.1.posDef_iff_det_ne_zero.2 h.2⟩
  rw [show T ∈ exi_130 (g + r) ↔ (T.map im).PosDef from and_iff_right hT.1, k, k, e1, e2, posSemidef_submatrix_equiv,
    det_submatrix_equiv_self, hY.fromBlocks₁₁, det_fromBlocks₁₁, invOf_eq_nonsing_inv,
    mul_ne_zero_iff_left hY.det_pos.ne']

theorem stacked_period_matrix_submatrix (τ : WittCoordinateLift g) (Z : Matrix (Fin g) (Fin r) ℂ) (Z' : Matrix (Fin r) (Fin g) ℂ) (W : WittCoordinateLift r) :
    stacked_period_matrix (reindex_sum_matrix (fromBlocks τ Z Z' W)) = (fromBlocks (stacked_period_matrix τ) (fromRows Z 0) (fromRows Z' 0) (fromRows W 1)).submatrix
      (spe_100 g r).symm finSumFinEquiv.symm := by
  have e : (1 : WittCoordinateLift (g + r)) = reindex_sum_matrix (fromBlocks 1 0 0 1) := by rw [fromBlocks_one, reindex_sum_matrix, reindex_apply, submatrix_one_equiv]
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := finSumFinEquiv.surjective j
  rw [submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, stacked_period_matrix, e]
  rcases x with (i | i) | i | i
  · exact (reindex_sum_matrix_apply _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_apply _ (.inl i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_apply _ (.inr i) y).trans (by cases y <;> rfl)
  · exact (reindex_sum_matrix_apply _ (.inr i) y).trans (by cases y <;> rfl)

theorem valuation_comparison_of_linear_forms {γ : upper_half_plane_relation g ℂ} {τ τ' d : WittCoordinateLift g} (hτ : τ'.IsSymm) (h : γ * stacked_period_matrix τ = stacked_period_matrix τ' * d) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) :
    rel_index_bound_and_finite_cover γ (exists_nonzero_twisted_power_sum v) s * stacked_period_matrix (reindex_sum_matrix (r := r) (fromBlocks τ 0 0 0)) =
      stacked_period_matrix (field_range_le_of_ratios_generate τ' v s) * reindex_sum_matrix (fromBlocks d (exists_nonzero_twisted_power_sum v.toRows₂) 0 1) := by
  rw [field_range_le_of_ratios_generate, ← reindex_sum_matrix, stacked_period_matrix_submatrix, stacked_period_matrix_submatrix, rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, reindex_sum_matrix, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv,
    fromBlocks_multiply, fromBlocks_multiply, show exists_nonzero_twisted_power_sum v.toRows₂ = (exists_nonzero_twisted_power_sum v).toRows₂ from rfl]
  generalize exists_nonzero_twisted_power_sum v = V
  have e1 : (derivation_to_triples τ' * V)ᵀ = -(Vᵀ * J (Fin g) ℂ * stacked_period_matrix τ') := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_neg, derivation_to_triples, stacked_period_matrix, J, transpose_fromCols, fromBlocks_mul_fromRows,
      transpose_neg, hτ.eq, fromRows_neg]
    simp
  have e2 : stacked_period_matrix τ' * V.toRows₂ + fromRows (derivation_to_triples τ' * V) 0 = V := by
    rw [derivation_matrix_mul_2, stacked_period_matrix, fromRows_mul, Matrix.one_mul]
    ext (i | i) j <;> simp
  have spe_100 : Vᵀ * J (Fin g) ℂ * V = V.toRows₂ᵀ * (derivation_to_triples τ' * V) - (derivation_to_triples τ' * V)ᵀ * V.toRows₂ := by
    have finite_prime_condition_of_max_valuation_diff : Vᵀ * J (Fin g) ℂ * (fromRows (derivation_to_triples τ' * V) 0 : is_projective_tensor_power g r ℂ) = V.toRows₂ᵀ * (derivation_to_triples τ' * V) := by
      generalize derivation_to_triples τ' * V = Z
      conv_lhs => rw [← fromRows_toRows V]
      rw [Matrix.mul_assoc, J, fromBlocks_mul_fromRows, transpose_fromRows, fromCols_mul_fromRows]
      simp
    rw [← finite_prime_condition_of_max_valuation_diff, e1, Matrix.neg_mul, sub_neg_eq_add, Matrix.mul_assoc _ (stacked_period_matrix τ'), ← Matrix.mul_add, add_comm, e2]
  congr 2
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, h]
  · rw [fromRows_zero, Matrix.mul_zero, fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_one, e2, Matrix.mul_zero,
      zero_add, zero_add]
  · rw [fromRows_zero, Matrix.mul_zero, Matrix.mul_zero, fromRows_mul, fromRows_mul, Matrix.zero_mul, Matrix.zero_mul,
      e1, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc _ γ, h, Matrix.mul_assoc _ (stacked_period_matrix τ')]
  · rw [fromRows_zero, Matrix.mul_zero, zero_add, fromBlocks_mul_fromRows, fromRows_mul, spe_100]
    ext (i | i) j
    · simp; ring
    · simp

theorem mul_stacked_period_matrix {G : ℕ} (A : upper_half_plane_relation G ℂ) (T : WittCoordinateLift G) :
    A * stacked_period_matrix T = fromRows (A.toBlocks₁₁ * T + A.toBlocks₁₂) (A.toBlocks₂₁ * T + A.toBlocks₂₂) := by
  conv_lhs => rw [← fromBlocks_toBlocks A]
  rw [stacked_period_matrix, fromBlocks_mul_fromRows, Matrix.mul_one, Matrix.mul_one]

theorem upper_half_plane_action_of_period_eq {G : ℕ} {α : upper_half_plane_relation G ℚ} {T T' k k' : WittCoordinateLift G} (hk : IsUnit k.det) (hk' : IsUnit k'.det)
    (h : α.map (Rat.cast : ℚ → ℂ) * stacked_period_matrix T * k = stacked_period_matrix T' * k') : upper_half_plane_action α T = T' := by
  rw [mul_stacked_period_matrix, stacked_period_matrix, fromRows_mul, fromRows_mul, Matrix.one_mul] at h
  obtain ⟨h1, h2⟩ := fromRows_inj h
  rw [← h2, det_mul] at hk'
  rw [← h2, ← Matrix.mul_assoc] at h1
  rw [upper_half_plane_action, ((isUnit_iff_isUnit_det k).2 hk).mul_right_cancel h1,
    mul_nonsing_inv_cancel_right _ _ (isUnit_of_mul_isUnit_left hk')]

theorem map_symplectic_matrix_1 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) : (J (Fin g) R).map f = J (Fin g) S := by
  ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]

theorem map_block_transform (γ : upper_half_plane_relation g ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) (f : ℚ →+* ℂ) :
    (rel_index_bound_and_finite_cover γ b c).map f = rel_index_bound_and_finite_cover (γ.map f) (b.map f) (c.map f) := by
  rw [rel_index_bound_and_finite_cover, rel_index_bound_and_finite_cover, ← map_symplectic_matrix_1 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) ℚ * γ = A
  generalize bᵀ * J (Fin g) ℚ * b = B
  ext i j
  obtain ⟨x, rfl⟩ := (spe_100 g r).surjective i
  obtain ⟨y, rfl⟩ := (spe_100 g r).surjective j
  rcases x with i | i | i <;> rcases y with j | j | j <;> simp [eval_sum_elim_eq_algebra_map_mul, one_apply, apply_ite (Rat.cast : ℚ → ℂ)]

theorem exists_lift_of_arithmetic_action (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) {γ : upper_half_plane_relation g ℚ}
    (hγ : γ ∈ symplecticGroup (Fin g) ℚ) (b : is_projective_tensor_power g r ℚ) (c : IteratedIdealBounds r ℚ) : upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) (field_range_le_of_ratios_generate τ v s) =
      field_range_le_of_ratios_generate (upper_half_plane_action γ τ) (toR γ * v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * v))) := by
  have hs := (((exists_square_decomposition_of_quartic g).2.2.2 γ hγ).2 τ hτ).1
  have hd : IsUnit ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂).det := by
    by_contra hc
    have h := hs.2.det_pos
    rw [upper_half_plane_action, nonsing_inv_apply_not_isUnit _ hc, Matrix.mul_zero, Matrix.map_zero _ zero_im] at h
    rcases isEmpty_or_nonempty (Fin g) with h0 | h0
    · exact hc (by rw [det_isEmpty]; exact isUnit_one)
    · exact h.ne' det_zero
  have h1 : γ.map (Rat.castHom ℂ) * stacked_period_matrix τ = stacked_period_matrix (upper_half_plane_action γ τ) *
      ((γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₁ * τ + (γ.map (Rat.cast : ℚ → ℂ)).toBlocks₂₂) := by
    rw [mul_stacked_period_matrix, stacked_period_matrix, fromRows_mul, Matrix.one_mul, upper_half_plane_action, nonsing_inv_mul_cancel_right _ _ hd]; rfl
  have h2 : γ.map (Rat.castHom ℂ) ∈ symplecticGroup (Fin g) ℂ := by
    rw [SymplecticGroup.mem_iff, ← map_symplectic_matrix_1 (Rat.castHom ℂ), ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      SymplecticGroup.mem_iff.1 hγ]
  have hk : ∀ (d : WittCoordinateLift g) (u : Matrix (Fin g) (Fin r) ℂ), IsUnit d.det → IsUnit (reindex_sum_matrix (fromBlocks d u 0 1)).det :=
    fun d u h => by rwa [reindex_sum_matrix, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]
  have q : ∀ {m n : Type} (A : Matrix m n ℚ), exists_nonzero_twisted_power_sum (exists_positive_trace_ratio A) = A.map (Rat.castHom ℂ) := fun A => by
    ext i j; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]
  have bracket_quadratic_form_le : exists_nonzero_twisted_power_sum (toR γ * v) = γ.map (Rat.castHom ℂ) * exists_nonzero_twisted_power_sum v := by rw [real_matrix_map_mul, ← q]; rfl
  have definable_formula_exists_arrays : exists_nonzero_twisted_power_sum (bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * v)) = bilinear_operation_bound (b.map (Rat.castHom ℂ)) (γ.map (Rat.castHom ℂ) * exists_nonzero_twisted_power_sum v) := by
    rw [← bracket_quadratic_form_le, ← q, bilinear_operation_bound, bilinear_operation_bound, ← map_symplectic_matrix_1 ofRealHom]
    generalize toR γ * v = w
    refine (Matrix.map_sub _ ofReal_sub _ _).trans ?_
    rw [← exists_nonzero_twisted_power_sum, ← exists_nonzero_twisted_power_sum, real_matrix_map_mul, real_matrix_map_mul, real_matrix_map_mul, real_matrix_map_mul]
    rfl
  refine upper_half_plane_action_of_period_eq (hk 1 (exists_nonzero_twisted_power_sum v.toRows₂) (by simp)) (hk _ (exists_nonzero_twisted_power_sum (toR γ * v + exists_positive_trace_ratio b).toRows₂) hd) ?_
  rw [Matrix.mul_assoc, ← valuation_comparison_of_linear_forms hτ.1 ((Matrix.one_mul _).trans (Matrix.mul_one _).symm), ← valuation_comparison_of_linear_forms hs.1 h1,
    ← Matrix.mul_assoc, show (rel_index_bound_and_finite_cover γ b c).map (Rat.cast : ℚ → ℂ) = _ from map_block_transform γ b c (Rat.castHom ℂ),
    (((dot_product_singleton_words g r).1 ℂ).2.2 _ h2 _ _).2.1, Matrix.mul_one, ← definable_formula_exists_arrays, ← bracket_quadratic_form_le, ← q b, ← q c]
  congr 2 <;> ext i j <;> simp [exists_nonzero_twisted_power_sum] <;> ring

theorem det_den_eq_det_block_den (dot_product_singleton_words : matrix_translation_half_bound) (γ : GermExpressionBound (g + r)) (h : laurent_series_compatible γ) (T : WittCoordinateLift (g + r)) :
    (den γ.1 T).det = (den (algebraic_descent_of_valuation_tests γ.1) (local_component_lifting T)).det := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (dot_product_singleton_words g r).2.2.1 γ h
  have k : ∀ x y, ((γ.1 (spe_100 g r x) (spe_100 g r y) : ℤ) : ℚ) = _ := fun x y => congrFun (congrFun e (spe_100 g r x)) (spe_100 g r y)
  have h1 : ∀ i j, γ.1 (.inr (Fin.castAdd r i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inl (.inr i)) (.inr (.inl j))).trans (by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]))
  have h2 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inl j))).trans (by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]))
  have h3 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inl (Fin.natAdd g j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inl j))).trans (by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]))
  have h4 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.castAdd r j)) = 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inl (.inr j))).trans (by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul]))
  have h5 : ∀ i j, γ.1 (.inr (Fin.natAdd g i)) (.inr (Fin.natAdd g j)) = if i = j then 1 else 0 := fun i j =>
    Int.cast_injective (α := ℚ) ((k (.inr (.inr i)) (.inr (.inr j))).trans (by simp [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, one_apply]))
  have e1 : den γ.1 T = reindex_sum_matrix (fromBlocks (den (algebraic_descent_of_valuation_tests γ.1) (local_component_lifting T)) (adjoint_conjugate_bracket_coordinates (den γ.1 T)) 0 1) := matrix_ext_fin_sum fun x y => by
    rw [reindex_sum_matrix_apply]
    rcases x with i | i <;> rcases y with j | j
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h1, algebraic_descent_of_valuation_tests, local_component_lifting]
    · rfl
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h4]
    · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, h2, h3, h5, one_apply]
  rw [e1, reindex_sum_matrix, det_reindex_self, det_fromBlocks_zero₂₁, det_one, mul_one]

theorem continuous_at_gram_of_coordinates : ContinuousOn elliptic_quotient_parameter (theta_coordinate_value_pow_four_transform g r) ∧ ContinuousOn is_semisimple_ad_of_commuting (theta_coordinate_value_pow_four_transform g r) := by
  have t : Continuous fun T : theta_coordinate_value_pow_four_transform g r => local_component_lifting T.1 := continuous_subtype_val.matrix_submatrix _ _
  have z : Continuous fun T : theta_coordinate_value_pow_four_transform g r => adjoint_conjugate_bracket_coordinates T.1 := continuous_subtype_val.matrix_submatrix _ _
  have w : Continuous fun T : theta_coordinate_value_pow_four_transform g r => quotient_curve_label T.1 := continuous_subtype_val.matrix_submatrix _ _
  have y := t.matrix_map continuous_im
  have y' : Continuous fun T : theta_coordinate_value_pow_four_transform g r => ((local_component_lifting T.1).map im)⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (y.matrix_det.inv₀ fun T => T.2.2.2.det_pos.ne').smul y.matrix_adjugate
  have u := y'.matrix_mul (z.matrix_map continuous_im)
  have v : Continuous fun T : theta_coordinate_value_pow_four_transform g r => elliptic_quotient_parameter T.1 := continuous_matrix fun i j => by
    rcases i with i | i
    · exact ((z.matrix_map continuous_re).matrix_elem i j).sub
        (((t.matrix_map continuous_re).matrix_mul u).matrix_elem i j)
    · exact (u.matrix_elem i j).neg
  have v2 : Continuous fun T : theta_coordinate_value_pow_four_transform g r => exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T.1).toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v.matrix_elem (.inr i) j)
  have s1 : Continuous fun T : theta_coordinate_value_pow_four_transform g r => (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T.1).toRows₂)ᵀ * adjoint_conjugate_bracket_coordinates T.1 + (adjoint_conjugate_bracket_coordinates T.1)ᵀ * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T.1).toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  exact ⟨continuousOn_iff_continuous_restrict.2 v,
    continuousOn_iff_continuous_restrict.2 (w.add (s1.const_smul (2 : ℂ)⁻¹))⟩

theorem continuous_block_assembly : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => field_range_le_of_ratios_generate p.1 p.2.1 p.2.2 := by
  have v0 : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => p.2.1 := continuous_snd.fst
  have v1 : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => (exists_nonzero_twisted_power_sum p.2.1).toRows₁ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inl i) j)
  have v2 : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => exists_nonzero_twisted_power_sum p.2.1.toRows₂ :=
    continuous_matrix fun i j => continuous_ofReal.comp (v0.matrix_elem (.inr i) j)
  have z : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => derivation_to_triples p.1 * exists_nonzero_twisted_power_sum p.2.1 := by
    simp only [derivation_matrix_mul_2]
    exact v1.sub (continuous_fst.matrix_mul v2)
  have s1 : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r =>
      (exists_nonzero_twisted_power_sum p.2.1.toRows₂)ᵀ * (derivation_to_triples p.1 * exists_nonzero_twisted_power_sum p.2.1) + (derivation_to_triples p.1 * exists_nonzero_twisted_power_sum p.2.1)ᵀ * exists_nonzero_twisted_power_sum p.2.1.toRows₂ :=
    (v2.matrix_transpose.matrix_mul z).add (z.matrix_transpose.matrix_mul v2)
  have s2 : Continuous fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => p.2.2 - (2 : ℂ)⁻¹ •
      ((exists_nonzero_twisted_power_sum p.2.1.toRows₂)ᵀ * (derivation_to_triples p.1 * exists_nonzero_twisted_power_sum p.2.1) + (derivation_to_triples p.1 * exists_nonzero_twisted_power_sum p.2.1)ᵀ * exists_nonzero_twisted_power_sum p.2.1.toRows₂) :=
    continuous_snd.snd.sub (s1.const_smul (2 : ℂ)⁻¹)
  exact (continuous_fst.matrix_fromBlocks z z.matrix_transpose s2).matrix_reindex _ _

theorem analytic_continuation_of_analytic_map (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (m1 : block_coordinate_linearity_and_recovery) (dot_product_singleton_words : matrix_translation_half_bound) : exists_action_period_matrix_bound := by
  intro g r
  have h0 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, field_range_le_of_ratios_generate (local_component_lifting T) (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) = T := fun T hT => by
    have := add_block_eq_reconstruct hT 0
    rw [add_zero, idempotent_glue_mul, fromBlocks_zero, reindex_apply, submatrix_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at this
    exact this.symm
  have h1 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (is_semisimple_ad_of_commuting T).IsSymm := fun T hT => (hT.1.submatrix _).add (transpose_cross_sum_is_symm _ _)
  refine ⟨fun T hT => ⟨h0 T hT, h1 T hT, mem_cone_iff_im_pos_def hT, add_block_eq_reconstruct hT⟩, fun τ hτ v s hs => ?_, det_den_eq_det_block_den dot_product_singleton_words, continuous_at_gram_of_coordinates.1, continuous_at_gram_of_coordinates.2,
    continuous_block_assembly, fun c hc T hT => ?_⟩
  · obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := period_coordinate_reconstruction hτ v hs
    exact ⟨a1, a2, a3, le_one_sub_inv_mul, fun γ hγ b c _ => exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words hτ v s hγ b c⟩
  obtain ⟨γ₀, hr⟩ := hc (local_component_lifting T) hT.2
  obtain ⟨b, hb⟩ : ∃ b : is_projective_tensor_power g r ℤ, ∀ i j, |(toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (b.map Int.cast)) i j| ≤ 1 :=
    ⟨Matrix.of fun i j => -round ((toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T) i j), fun i j => by
      simp only [exists_positive_trace_ratio, Matrix.add_apply, Matrix.map_apply, Matrix.of_apply, Rat.cast_intCast, Int.cast_neg, Rat.cast_neg,
        ← sub_eq_add_neg]
      exact (abs_sub_round _).trans (by norm_num)⟩
  have hk : ((2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T)).IsSymm :=
    ((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _
  obtain ⟨γ, h, s, e, hx⟩ := (dot_product_singleton_words g r).2.2.2 γ₀ b _ (((h1 T hT).map re).add hk)
  have hs : s.IsSymm := by
    obtain ⟨γ', -, b', s', hs', e'⟩ := (((dot_product_singleton_words g r).1 ℚ).1 _).1 ((dot_product_singleton_words g r).2.2.1 γ h).1
    have k := fun x y => congrFun (congrFun (e.symm.trans e') (spe_100 g r x)) (spe_100 g r y)
    obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j => by
      simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul] using k (.inl i) (.inr (.inr j))
    rwa [show s = s' from Matrix.ext fun i j => by simpa [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul] using k (.inr (.inl i)) (.inr (.inr j))]
  have complex_linear_part_basis := exists_lift_of_arithmetic_action exists_square_decomposition_of_quartic dot_product_singleton_words (τ := local_component_lifting T) hT.2 (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) ((exists_square_decomposition_of_quartic g).2.1 γ₀).1 (b.map Int.cast) s
  rw [h0 T hT, ← e, ← (exists_square_decomposition_of_quartic _).1, ← (exists_square_decomposition_of_quartic _).1] at complex_linear_part_basis
  obtain ⟨a1, a2, a3, le_one_sub_inv_mul⟩ := period_coordinate_reconstruction hr.1 (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T + exists_positive_trace_ratio (b.map Int.cast))
    (s := is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio s + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T)))
    ((h1 T hT).add (IsSymm.map ((hs.map _).add hk) ofReal))
  refine ⟨γ, h, ?_⟩
  rw [complex_linear_part_basis]
  refine ⟨a1, by rwa [a2], by rwa [a3], fun i j => ?_⟩
  rw [le_one_sub_inv_mul]
  refine le_trans (le_of_eq (congrArg abs ?_)) ((hx i j).trans (by norm_num))
  generalize (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (b.map Int.cast)) (toR (exists_derivation_over_algebraic_extension γ₀.1) * elliptic_quotient_parameter T) = B
  simp only [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio, Matrix.add_apply, Matrix.map_apply, add_re, ofReal_re]
  ring

end is_admissible_matrix.mv_polynomial_continuity_condition
