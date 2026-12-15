import P.MatrixBoundsOfEntrywiseApprox_M16195

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.exponential_coordinate_list
open Matrix Complex SiegelGeometry Module is_admissible_matrix.analytic_matrix_data
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {R n : Type} [Field R]
def extend_paired_rows (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) : Matrix (power_series_order_ideal (g + r)) n R :=
  (fromRows p (fromRows q t)).submatrix (spe_100 g r).symm id

omit [Field R] in
theorem extend_paired_rows_apply (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) (x y) :
    extend_paired_rows p q t (spe_100 g r x) y = fromRows p (fromRows q t) x y := by simp [extend_paired_rows]

omit [Field R] in
theorem matrix_eq_of_coordinate_agreement {A B : Matrix (power_series_order_ideal (g + r)) n R} (h : ∀ x y, A (spe_100 g r x) y = B (spe_100 g r x) y) : A = B := by
  ext i j
  obtain ⟨i, rfl⟩ := (spe_100 g r).surjective i
  exact h i j

omit [Field R] in
theorem extend_paired_rows_injective {p p' : Matrix (power_series_order_ideal g) n R} {q t q' t' : Matrix (Fin r) n R} (h : extend_paired_rows p q t = extend_paired_rows p' q' t') :
    p = p' ∧ q = q' ∧ t = t' := by
  have k := fun x y => (extend_paired_rows_apply p q t x y).symm.trans
    ((congrFun (congrFun h (spe_100 g r x)) y).trans (extend_paired_rows_apply p' q' t' x y))
  exact ⟨Matrix.ext fun x y => k (.inl x) y, Matrix.ext fun x y => k (.inr (.inl x)) y,
    Matrix.ext fun x y => k (.inr (.inr x)) y⟩

theorem smul_extend_paired_rows (s : R) (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) :
    s • extend_paired_rows p q t = extend_paired_rows (s • p) (s • q) (s • t) := matrix_eq_of_coordinate_agreement fun x y => by
  rw [Matrix.smul_apply, extend_paired_rows_apply, extend_paired_rows_apply]
  rcases x with x | x | x <;> rfl

theorem extend_paired_rows_add (p p' : Matrix (power_series_order_ideal g) n R) (q t q' t' : Matrix (Fin r) n R) :
    extend_paired_rows p q t + extend_paired_rows p' q' t' = extend_paired_rows (p + p') (q + q') (t + t') := matrix_eq_of_coordinate_agreement fun x y => by
  rw [Matrix.add_apply, extend_paired_rows_apply, extend_paired_rows_apply, extend_paired_rows_apply]
  rcases x with x | x | x <;> rfl

theorem block_mul_paired_rows (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (v' : Matrix (Fin r) (power_series_order_ideal g) R) (S c d : is_admissible_matrix.IteratedIdealBounds r R)
    (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) :
    eval_sum_elim_eq_algebra_map_mul a v v' S c d * extend_paired_rows p q t = extend_paired_rows (a * p + v * t) (v' * p + (c * q + S * t)) (d * t) := by
  rw [eval_sum_elim_eq_algebra_map_mul, extend_paired_rows, reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows, fromRows_mul, extend_paired_rows]
  congr 1
  ext (x | x | x) y <;> simp

theorem block_matrix_mul_extended_rows (c : R) (a : upper_half_plane_relation g R) (v : is_projective_tensor_power g r R) (S : is_admissible_matrix.IteratedIdealBounds r R) (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) :
    bounded_aeval_of_common_denominator c a v S * extend_paired_rows p q t = extend_paired_rows (a * p + v * t) (-(vᵀ * J (Fin g) R * p) - c • q + S * t) (c • t) := by
  rw [bounded_aeval_of_common_denominator, block_mul_paired_rows]
  simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.neg_mul, neg_smul, sub_eq_add_neg, add_assoc]

theorem symplectic_action_on_paired_rows (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : is_admissible_matrix.IteratedIdealBounds r R) (p : Matrix (power_series_order_ideal g) n R) (q t : Matrix (Fin r) n R) :
    rel_index_bound_and_finite_cover γ b c * extend_paired_rows p q t = extend_paired_rows (γ * p + b * t)
      (-(bᵀ * J (Fin g) R * γ * p) + (q + (c - (2 : R)⁻¹ • (bᵀ * J (Fin g) R * b)) * t)) t := by
  rw [rel_index_bound_and_finite_cover, block_mul_paired_rows]
  simp only [Matrix.one_mul, Matrix.neg_mul]

theorem bilinear_zero_and_self (p : is_projective_tensor_power g r R) : bilinear_operation_bound p 0 = 0 := map_zero (tensor_power_pairing g r R p)
theorem bilinear_zero_left_1 (p : is_projective_tensor_power g r R) : bilinear_operation_bound 0 p = 0 := by simp [bilinear_operation_bound]

theorem map_block_transform {S : Type} [Field S] (f : R →+* S) (γ : upper_half_plane_relation g R) (b : is_projective_tensor_power g r R) (c : is_admissible_matrix.IteratedIdealBounds r R) :
    (rel_index_bound_and_finite_cover γ b c).map f = rel_index_bound_and_finite_cover (γ.map f) (b.map f) (c.map f) := by
  refine matrix_eq_of_specialization_eq fun x y => ?_
  simp only [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, Matrix.map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rw [← map_symplectic_matrix_1 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  generalize bᵀ * J (Fin g) R * γ = w
  generalize bᵀ * J (Fin g) R * b = w'
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [one_apply, apply_ite f, map_ofNat]

theorem map_mem_symplectic_group {S : Type} [Field S] (f : R →+* S) {γ : upper_half_plane_relation g R} (h : γ ∈ symplecticGroup (Fin g) R) :
    γ.map f ∈ symplecticGroup (Fin g) S := by
  rw [SymplecticGroup.mem_iff] at h ⊢
  rw [← map_symplectic_matrix_1 f, ← transpose_map, ← Matrix.map_mul, ← Matrix.map_mul, h]
end

theorem cast_add_ne_nat_add (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun h => by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

theorem period_block_formula {T : WittCoordinateLift (g + r)} (h : T.IsSymm) :
    (stacked_period_matrix T).submatrix id (Fin.castAdd r) = extend_paired_rows (stacked_period_matrix (local_component_lifting T)) (adjoint_conjugate_bracket_coordinates T)ᵀ 0 := matrix_eq_of_coordinate_agreement fun x y => by
  rw [extend_paired_rows_apply]
  rcases x with (x | x) | x | x <;> simp [stacked_period_matrix, spe_100, local_component_lifting, adjoint_conjugate_bracket_coordinates, one_apply, h.apply, (cast_add_ne_nat_add _ _).symm]

theorem stacked_period_last_columns_eq_extended_rows (T : WittCoordinateLift (g + r)) : (stacked_period_matrix T).submatrix id (Fin.natAdd g) =
    extend_paired_rows (fromRows (adjoint_conjugate_bracket_coordinates T) 0) (T.submatrix (Fin.natAdd g) (Fin.natAdd g)) 1 := matrix_eq_of_coordinate_agreement fun x y => by
  rw [extend_paired_rows_apply]
  rcases x with (x | x) | x | x <;> simp [stacked_period_matrix, spe_100, adjoint_conjugate_bracket_coordinates, one_apply, cast_add_ne_nat_add]

theorem low_matrix_eq_extended_rows (R : Type) [Field R] : (Matrix.of fun a j => low R g j a) = extend_paired_rows (0 : is_projective_tensor_power g r R) 1 0 :=
  matrix_eq_of_coordinate_agreement fun x y => by
    rw [extend_paired_rows_apply]
    rcases x with (x | x) | x | x <;> simp [low, spe_100, Pi.single_apply, one_apply, cast_add_ne_nat_add]

theorem map_extended_rows {n : Type} (p : Matrix (power_series_order_ideal g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    exists_alg_equiv_of_fixed_values (extend_paired_rows p q t) = extend_paired_rows (exists_alg_equiv_of_fixed_values p) (exists_alg_equiv_of_fixed_values q) (exists_alg_equiv_of_fixed_values t) := matrix_eq_of_coordinate_agreement fun x y => by
  rw [exists_alg_equiv_of_fixed_values, Matrix.map_apply, extend_paired_rows_apply, extend_paired_rows_apply]
  rcases x with x | x | x <;> rfl

theorem projection_fixes_complexification {m n : Type} (A : Matrix m n ℝ) : exists_alg_equiv_of_fixed_values (exists_nonzero_twisted_power_sum A) = exists_nonzero_twisted_power_sum A := by ext; simp [exists_alg_equiv_of_fixed_values, exists_nonzero_twisted_power_sum]

theorem elliptic_parameter_row_product {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : adjoint_conjugate_bracket_coordinates T = exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₁ - local_component_lifting T * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂ := by
  have k := mul_nonsing_inv_cancel_left ((local_component_lifting T).map im) ((adjoint_conjugate_bracket_coordinates T).map im)
    ((isUnit_iff_isUnit_det _).1 (show ((local_component_lifting T).map im).PosDef from h.2.2).isUnit)
  rw [elliptic_quotient_parameter, toRows₁_fromRows, toRows₂_fromRows]
  generalize ((local_component_lifting T).map im)⁻¹ * (adjoint_conjugate_bracket_coordinates T).map im = V at k
  ext a b
  have := congrFun (congrFun k a) b
  apply Complex.ext
  · simp [exists_nonzero_twisted_power_sum, Matrix.mul_apply]
  · simpa [exists_nonzero_twisted_power_sum, Matrix.mul_apply] using this.symm

theorem lift_eq_from_rows (v : is_projective_tensor_power g r ℝ) : exists_nonzero_twisted_power_sum v = fromRows (exists_nonzero_twisted_power_sum v.toRows₁) (exists_nonzero_twisted_power_sum v.toRows₂) := by
  ext (i | i) j <;> rfl

theorem symplectic_pairing_from_rows {n k : Type} (p q : Matrix (Fin g) n ℂ) (x y : Matrix (Fin g) k ℂ) :
    (fromRows p q)ᵀ * J (Fin g) ℂ * fromRows x y = qᵀ * x - pᵀ * y := by
  simp only [transpose_fromRows, J, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp [sub_eq_add_neg]

theorem lift_eq_neg_adjoint_transpose {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))ᵀ * J (Fin g) ℂ * stacked_period_matrix (local_component_lifting T) = -(adjoint_conjugate_bracket_coordinates T)ᵀ := by
  rw [elliptic_parameter_row_product h, lift_eq_from_rows (elliptic_quotient_parameter T), stacked_period_matrix, symplectic_pairing_from_rows, transpose_sub, transpose_mul, (show (local_component_lifting T).IsSymm from h.2.1).eq,
    Matrix.mul_one, neg_sub]

def U (T : WittCoordinateLift (g + r)) : upper_half_plane_relation (g + r) ℂ := rel_index_bound_and_finite_cover 1 (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (is_semisimple_ad_of_commuting T)
def lift_period_matrix (T : WittCoordinateLift (g + r)) : upper_half_plane_relation (g + r) ℂ := bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) (I • exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T) - exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T))
  ((2 * I) • is_semisimple_ad_of_commuting T - (2 : ℂ)⁻¹ • exists_nonzero_twisted_power_sum (bilinear_operation_bound (elliptic_quotient_parameter T) (complex_of_rooted_direction_system (local_component_lifting T) * elliptic_quotient_parameter T)))

def complex_block_matrix (T : WittCoordinateLift (g + r)) : upper_half_plane_relation (g + r) ℂ := bounded_aeval_of_common_denominator I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) 0 0

theorem paired_rows_complex_transform {n : Type} (T : WittCoordinateLift (g + r)) (p : Matrix (power_series_order_ideal g) n ℂ) (q t : Matrix (Fin r) n ℂ) :
    complex_block_matrix T * extend_paired_rows p q t = extend_paired_rows (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * p) (-I • q) (I • t) := by
  rw [complex_block_matrix, block_matrix_mul_extended_rows]
  simp

theorem symplectic_period_pairing {n : Type} (T : WittCoordinateLift (g + r)) (p : Matrix (power_series_order_ideal g) n ℂ) (q : Matrix (Fin r) n ℂ) :
    U T * extend_paired_rows p q 0 = extend_paired_rows p (q - (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))ᵀ * J (Fin g) ℂ * p) 0 := by
  rw [U, symplectic_action_on_paired_rows]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_zero, add_zero, neg_add_eq_sub]

theorem extended_rows_eq_stacked_period_submatrix {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    U T * extend_paired_rows (-(stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂) : is_projective_tensor_power g r ℂ) 0 (1 : is_admissible_matrix.IteratedIdealBounds r ℂ) =
      (stacked_period_matrix T).submatrix id (Fin.natAdd g) := by
  rw [stacked_period_last_columns_eq_extended_rows]
  refine (symplectic_action_on_paired_rows 1 (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T)) (is_semisimple_ad_of_commuting T) _ 0 1).trans ?_
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.mul_neg, neg_neg, zero_add, ← Matrix.mul_assoc, lift_eq_neg_adjoint_transpose h]
  congr 1
  · rw [elliptic_parameter_row_product h, lift_eq_from_rows (elliptic_quotient_parameter T), stacked_period_matrix, fromRows_mul]
    ext (i | i) j <;> simp [neg_add_eq_sub]
  · rw [is_semisimple_ad_of_commuting, elliptic_parameter_row_product h, lift_eq_from_rows (elliptic_quotient_parameter T), symplectic_pairing_from_rows]
    simp only [transpose_sub, transpose_mul, (show (local_component_lifting T).IsSymm from h.2.1).eq, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.neg_mul, Matrix.mul_assoc]
    module

theorem period_matrix_intertwining_1 (l1 : coefficientNorm_1) (dot_product_singleton_words : matrix_translation_half_bound) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    U T * complex_block_matrix T = lift_period_matrix T * U T := by
  refine (((dot_product_singleton_words g r).1 ℂ).2.2 1 (one_mem _) _ _).2.2 I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) 0 0
    (finite_span_of_bounded_images ofRealHom ((l1 g).1 (local_component_lifting T) h.2).2.1) |>.trans ?_
  refine congrArg (· * U T) (block_matrix_congr (by simp) ?_ ?_)
  · simp only [real_matrix_map_mul, Matrix.one_mul, inv_one, Matrix.mul_one]
    abel
  · simp only [real_matrix_map_mul, transform_bilinear_operation, Matrix.one_mul, inv_one, Matrix.mul_one, bilinear_zero_and_self]
    abel

theorem lift_period_matrix_condition (l1 : coefficientNorm_1) (dot_product_singleton_words : matrix_translation_half_bound) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) : period_relation_condition T (lift_period_matrix T) := by
  have h_loc_12855 : exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T)) * stacked_period_matrix (local_component_lifting T) = I • stacked_period_matrix (local_component_lifting T) := (((l1 g).1 (local_component_lifting T) h.2).2.2.2.2 _).2 rfl
  have isolate_weight_component : ∀ {n : Type} (μ : ℂ) (X : Matrix (power_series_order_ideal (g + r)) n ℂ), complex_block_matrix T * X = μ • X →
      lift_period_matrix T * (U T * X) = μ • (U T * X) := fun μ X e => by
    rw [← Matrix.mul_assoc, ← period_matrix_intertwining_1 l1 dot_product_singleton_words h, Matrix.mul_assoc, e, Matrix.mul_smul]
  have e1 := isolate_weight_component I (extend_paired_rows (stacked_period_matrix (local_component_lifting T)) 0 0) (by rw [paired_rows_complex_transform, smul_extend_paired_rows]; simp [h_loc_12855])
  have e2 := isolate_weight_component I (extend_paired_rows (-(stacked_period_matrix (local_component_lifting T) * exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T).toRows₂) : is_projective_tensor_power g r ℂ) 0 (1 : is_admissible_matrix.IteratedIdealBounds r ℂ)) (by
    rw [paired_rows_complex_transform, smul_extend_paired_rows]
    simp [← Matrix.mul_assoc, h_loc_12855])
  have spe_100 := isolate_weight_component (-I) (extend_paired_rows (exists_alg_equiv_of_fixed_values (stacked_period_matrix (local_component_lifting T))) 0 0) (by
    have := congrArg exists_alg_equiv_of_fixed_values h_loc_12855
    rw [local_matrix_data_mul_1, projection_fixes_complexification, adjoint_smul_1, conj_I] at this
    rw [paired_rows_complex_transform, smul_extend_paired_rows]
    simp [this])
  have finite_prime_condition_of_max_valuation_diff := isolate_weight_component (-I) (extend_paired_rows (0 : is_projective_tensor_power g r ℂ) 1 0) (by rw [paired_rows_complex_transform, smul_extend_paired_rows]; simp)
  have k := congrArg exists_alg_equiv_of_fixed_values (lift_eq_neg_adjoint_transpose h)
  rw [local_matrix_data_mul_1, local_matrix_data_mul_1, show exists_alg_equiv_of_fixed_values (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))ᵀ = (exists_nonzero_twisted_power_sum (elliptic_quotient_parameter T))ᵀ from projection_fixes_complexification (elliptic_quotient_parameter T)ᵀ,
    show exists_alg_equiv_of_fixed_values (J (Fin g) ℂ) = J (Fin g) ℂ from map_symplectic_matrix_1 _] at k
  rw [symplectic_period_pairing, lift_eq_neg_adjoint_transpose h, zero_sub, neg_neg, ← period_block_formula h.1] at e1
  rw [extended_rows_eq_stacked_period_submatrix h] at e2
  rw [symplectic_period_pairing, k, show 0 - exists_alg_equiv_of_fixed_values (-(adjoint_conjugate_bracket_coordinates T)ᵀ) = exists_alg_equiv_of_fixed_values (adjoint_conjugate_bracket_coordinates T)ᵀ by ext; simp [exists_alg_equiv_of_fixed_values], ← local_matrix_data_pow_zero, ← map_extended_rows, ← period_block_formula h.1] at spe_100
  rw [symplectic_period_pairing, Matrix.mul_zero, sub_zero, ← low_matrix_eq_extended_rows] at finite_prime_condition_of_max_valuation_diff
  refine ⟨?_, fun i => funext fun a => congrFun (congrFun spe_100 a) i, fun j => funext fun a => congrFun (congrFun finite_prime_condition_of_max_valuation_diff a) j⟩
  ext a b
  induction b using Fin.addCases with
  | left b => exact congrFun (congrFun e1 a) b
  | right b => exact congrFun (congrFun e2 a) b

def NormalizedWeightCoordinates (T : WittCoordinateLift (g + r)) : Matrix (power_series_order_ideal (g + r)) (Fin (g + r)) ℂ := Matrix.of fun a =>
  Fin.addCases (fun i => star (stacked_period_matrix T a (Fin.castAdd r i))) fun j => low ℂ g j a

theorem homogeneous_sum_expansion (T : WittCoordinateLift (g + r)) : exists_homogeneous_of_bounded_polynomial T = fromCols (stacked_period_matrix T) (NormalizedWeightCoordinates T) := rfl

theorem exists_period_matrix_eigenbasis (T : WittCoordinateLift (g + r)) (A : upper_half_plane_relation (g + r) ℂ) :
    period_relation_condition T A ↔ A * stacked_period_matrix T = I • stacked_period_matrix T ∧ A * NormalizedWeightCoordinates T = -I • NormalizedWeightCoordinates T := by
  refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ⟨fun i => funext fun a => ?_, fun j => funext fun a => ?_⟩⟩
  · ext a b
    induction b using Fin.addCases with
    | left b =>
      simp only [NormalizedWeightCoordinates, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left]
      exact congrFun (h.1 b) a
    | right b =>
      simp only [NormalizedWeightCoordinates, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right]
      exact congrFun (h.2 b) a
  · have := congrFun (congrFun h a) (Fin.castAdd r i)
    simp only [NormalizedWeightCoordinates, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_left] at this
    exact this
  · have := congrFun (congrFun h a) (Fin.natAdd g j)
    simp only [NormalizedWeightCoordinates, Matrix.mul_apply, Matrix.smul_apply, of_apply, Fin.addCases_right] at this
    exact this

theorem period_det_ne_zero {T : WittCoordinateLift (g + r)} {A : upper_half_plane_relation (g + r) ℂ} (h : period_relation_condition T A) : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0 := by
  obtain ⟨h1, h2⟩ := (exists_period_matrix_eigenbasis T A).1 h
  intro h0
  obtain ⟨x, x0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [homogeneous_sum_expansion, fromCols_mulVec] at hx
  have k := congrArg (A *ᵥ ·) hx
  simp only [mulVec_add, mulVec_mulVec, h1, h2, Matrix.smul_mulVec, mulVec_zero] at k
  have shifted_commutator_sandwich_eq_zero : stacked_period_matrix T *ᵥ (x ∘ Sum.inl) = 0 :=
    presentation_support_restriction (t := 2 * I) (by simp) (by linear_combination (norm := module) k + I • hx)
  rw [shifted_commutator_sandwich_eq_zero, zero_add] at hx
  have mul_106 : ∀ i, x (.inr (Fin.castAdd r i)) = 0 := fun i => by
    simpa [NormalizedWeightCoordinates, mulVec, dotProduct, Fin.sum_univ_add, stacked_period_matrix, low, one_apply, apply_ite (starRingEnd ℂ)] using
      congrFun hx (.inr (Fin.castAdd r i))
  apply x0
  funext a
  rcases a with a | a
  · simpa [stacked_period_matrix, fromRows_mulVec] using congrFun shifted_commutator_sandwich_eq_zero (.inr a)
  · induction a using Fin.addCases with
    | left i => exact mul_106 i
    | right j =>
      simpa [NormalizedWeightCoordinates, mulVec, dotProduct, Fin.sum_univ_add, mul_106, low, Pi.single_apply] using
        congrFun hx (.inl (Fin.natAdd g j))

theorem mem_graded_generators_iff {T : WittCoordinateLift (g + r)} (d : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (A : upper_half_plane_relation (g + r) ℂ) : period_relation_condition T A ↔ A = transfer_invariant_valuation_predicate T := by
  have e : A * exists_homogeneous_of_bounded_polynomial T = exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) ↔ period_relation_condition T A := by
    rw [exists_period_matrix_eigenbasis, homogeneous_sum_expansion, mul_fromCols, fromCols_mul_fromBlocks, fromCols_ext_iff]
    simp
  rw [← e, transfer_invariant_valuation_predicate]
  exact ⟨fun h => by rw [← h, mul_nonsing_inv_cancel_right _ _ d.isUnit],
    fun h => by rw [h, nonsing_inv_mul_cancel_right _ _ d.isUnit]⟩

theorem period_mul_complex_structure_1 {T : WittCoordinateLift (g + r)} (d : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) : derivation_to_triples T * transfer_invariant_valuation_predicate T = -I • derivation_to_triples T := by
  have : derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = -I • (derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T) := by
    rw [homogeneous_sum_expansion, mul_fromCols, derivation_mul_period_eq_zero_1, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [transfer_invariant_valuation_predicate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, this, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ d.isUnit]

theorem derivation_mul_period_eq_sub {G : ℕ} (T T' : WittCoordinateLift G) : derivation_to_triples T' * stacked_period_matrix T = T - T' := by
  simp [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, sub_eq_add_neg]

theorem eq_of_transfer_invariant {T T' : WittCoordinateLift (g + r)} (d : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) (d' : (exists_homogeneous_of_bounded_polynomial T').det ≠ 0) (e : transfer_invariant_valuation_predicate T = transfer_invariant_valuation_predicate T') : T = T' := by
  have h := Matrix.mul_assoc (derivation_to_triples T') (transfer_invariant_valuation_predicate T') (stacked_period_matrix T)
  rw [period_mul_complex_structure_1 d', ← e, ((exists_period_matrix_eigenbasis T _).1 ((mem_graded_generators_iff d _).2 rfl)).1, Matrix.smul_mul, Matrix.mul_smul, derivation_mul_period_eq_sub] at h
  exact sub_eq_zero.1 (presentation_support_restriction (t := 2 * I) (by simp) (by linear_combination (norm := module) -h))

theorem matrix_projector_formulas_mul {α β : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (k : map_matrix_projector_formulas β) : map_matrix_projector_formulas (α * β) :=
  ⟨mul_mem h.1 k.1, fun j => by rw [← mulVec_mulVec, k.2, h.2]⟩

theorem analytic_continuation_of_nondegenerate_matrix (l1 : coefficientNorm_1) (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) : upper_half_plane_action_laws := by
  intro g r
  have A : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, (exists_homogeneous_of_bounded_polynomial T).det ≠ 0 ∧ transfer_invariant_valuation_predicate T = lift_period_matrix T := fun T h =>
    ⟨period_det_ne_zero (lift_period_matrix_condition l1 dot_product_singleton_words h), ((mem_graded_generators_iff (period_det_ne_zero (lift_period_matrix_condition l1 dot_product_singleton_words h)) _).1 (lift_period_matrix_condition l1 dot_product_singleton_words h)).symm⟩
  have B : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ α, map_matrix_projector_formulas α → upper_half_plane_action α T ∈ theta_coordinate_value_pow_four_transform g r ∧ transfer_invariant_valuation_predicate (upper_half_plane_action α T) = is_admissible_matrix.toC α * transfer_invariant_valuation_predicate T * (is_admissible_matrix.toC α)⁻¹ := by
    intro T h α hα
    obtain ⟨γ, hγ, b, c, hc, rfl⟩ := (((dot_product_singleton_words g r).1 ℚ).1 α).1 hα
    obtain ⟨t1, t2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T h
    have matrix_submodule_bound_combined := ((ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T) (is_semisimple_ad_of_commuting T) t2).2.2.2.2 γ hγ b c hc
    rw [t1] at matrix_submodule_bound_combined
    obtain ⟨s1, s2, -⟩ := ((exists_square_decomposition_of_quartic g).2.2.2 γ hγ).2 (local_component_lifting T) h.2
    have bs : (bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)).IsSymm := by
      simp only [bilinear_operation_bound, Matrix.IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul,
        Matrix.mul_neg, Matrix.mul_assoc]
      abel
    obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, u4, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 _ s1 (toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b) _
      (t2.add (((hc.map (Rat.cast : ℚ → ℝ)).add (bs.smul (2 : ℝ)⁻¹)).map ofReal))
    have h_mem_471 : upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T ∈ theta_coordinate_value_pow_four_transform g r := matrix_submodule_bound_combined ▸ u1
    have h_le_3050 : local_component_lifting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = upper_half_plane_action γ (local_component_lifting T) := matrix_submodule_bound_combined ▸ mem_subfield_of_algebraic_sequence
    have h_loc_19155 : elliptic_quotient_parameter (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = toR γ * elliptic_quotient_parameter T + exists_positive_trace_ratio b := matrix_submodule_bound_combined ▸ triple_sub_one_mul_eq_zero
    have h_loc_15722 : is_semisimple_ad_of_commuting (upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T) = is_semisimple_ad_of_commuting T + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T)) := matrix_submodule_bound_combined ▸ u4
    have hd := SymplecticGroup.symplectic_det (map_mem_symplectic_group (Rat.castHom ℂ) hα.1)
    have hγ' : exists_nonzero_twisted_power_sum (toR γ) ∈ symplecticGroup (Fin g) ℂ := map_mem_symplectic_group (Rat.castHom ℂ) hγ
    have eα : is_admissible_matrix.toC (rel_index_bound_and_finite_cover γ b c) = rel_index_bound_and_finite_cover (exists_nonzero_twisted_power_sum (toR γ)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio b)) (exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c)) := map_block_transform (Rat.castHom ℂ) γ b c
    generalize upper_half_plane_action (rel_index_bound_and_finite_cover γ b c) T = T' at *
    obtain ⟨symmetric_shear_conjugation, -, exists_congruent_lift_of_small_coordinates⟩ := (dot_product_singleton_words g r).1 ℂ
    have shifted_commutator_sandwich_eq_zero : is_admissible_matrix.toC (rel_index_bound_and_finite_cover γ b c) * U T = U T' * rel_index_bound_and_finite_cover (exists_nonzero_twisted_power_sum (toR γ)) (0 : is_projective_tensor_power g r ℂ) 0 := by
      rw [eα, U, U, (exists_congruent_lift_of_small_coordinates _ hγ' _ _).2.1, (exists_congruent_lift_of_small_coordinates 1 (one_mem _) _ _).2.1, h_loc_19155, h_loc_15722, ← real_matrix_map_mul, ← transform_bilinear_operation]
      simp only [Matrix.mul_one, Matrix.one_mul, bilinear_zero_and_self, smul_zero, add_zero]
      generalize bilinear_operation_bound (exists_positive_trace_ratio b) (toR γ * elliptic_quotient_parameter T) = β
      generalize toR γ * elliptic_quotient_parameter T = w
      congr 1 <;> ext <;> simp [exists_nonzero_twisted_power_sum] <;> ring
    have mul_106 : rel_index_bound_and_finite_cover (exists_nonzero_twisted_power_sum (toR γ)) (0 : is_projective_tensor_power g r ℂ) 0 * complex_block_matrix T = complex_block_matrix T' * rel_index_bound_and_finite_cover (exists_nonzero_twisted_power_sum (toR γ)) (0 : is_projective_tensor_power g r ℂ) 0 := by
      rw [complex_block_matrix, complex_block_matrix, (exists_congruent_lift_of_small_coordinates _ hγ' _ _).2.2 I (exists_nonzero_twisted_power_sum (complex_of_rooted_direction_system (local_component_lifting T))) 0 0 (finite_span_of_bounded_images ofRealHom ((l1 g).1 (local_component_lifting T) h.2).2.1), h_le_3050, s2, real_matrix_map_mul,
        real_matrix_map_mul, inv_eq_right_inv (B := exists_nonzero_twisted_power_sum (toR γ)⁻¹) (by
          rw [← real_matrix_map_mul, mul_nonsing_inv _ (show IsUnit (toR γ).det from
            SymplecticGroup.symplectic_det (map_mem_symplectic_group (Rat.castHom ℝ) hγ))]
          exact Matrix.map_one _ ofReal_zero ofReal_one)]
      simp [bilinear_zero_and_self]
    have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : IsUnit (U T).det := SymplecticGroup.symplectic_det ((symmetric_shear_conjugation _).2 ⟨1, one_mem _, _, _, t2, rfl⟩).1
    have scaled_product_le_scaled_sq : lift_period_matrix T' * is_admissible_matrix.toC (rel_index_bound_and_finite_cover γ b c) * U T = is_admissible_matrix.toC (rel_index_bound_and_finite_cover γ b c) * lift_period_matrix T * U T := by
      rw [mul_assoc, shifted_commutator_sandwich_eq_zero, ← mul_assoc, ← period_matrix_intertwining_1 l1 dot_product_singleton_words h_mem_471, mul_assoc, ← mul_106, ← mul_assoc, ← shifted_commutator_sandwich_eq_zero, mul_assoc, period_matrix_intertwining_1 l1 dot_product_singleton_words h,
        mul_assoc]
    have connected_invariant_open_comparison := congrArg (· * (U T)⁻¹) scaled_product_le_scaled_sq
    simp only [mul_nonsing_inv_cancel_right _ _ ad_mul_vec_eq_inclusion_mul_ad_mul_projection] at connected_invariant_open_comparison
    refine ⟨h_mem_471, ?_⟩
    rw [(A T h).2, (A T' h_mem_471).2, ← connected_invariant_open_comparison]
    exact (mul_nonsing_inv_cancel_right _ _ hd).symm
  refine fun T h => ⟨(A T h).1, mem_graded_generators_iff (A T h).1, (A T h).2, fun α hα =>
    ⟨(B T h α hα).1, (B T h α hα).2, fun β hβ => ?_⟩⟩
  refine eq_of_transfer_invariant (A _ (B T h _ (matrix_projector_formulas_mul hβ hα)).1).1 (A _ (B _ (B T h α hα).1 β hβ).1).1 ?_
  rw [(B T h _ (matrix_projector_formulas_mul hβ hα)).2, (B _ (B T h α hα).1 β hβ).2, (B T h α hα).2, to_complex_mul, Matrix.mul_inv_rev]
  simp only [mul_assoc]

end is_admissible_matrix.exponential_coordinate_list
