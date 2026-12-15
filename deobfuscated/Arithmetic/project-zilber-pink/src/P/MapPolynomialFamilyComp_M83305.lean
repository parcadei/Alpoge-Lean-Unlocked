import P.ConvexEquivariantParametrization_M57706
import P.AdjoinGeneratorComparison_M84995
import P.DeterminantProductEquationsAdd_M23005
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
variable {g r : ℕ}
variable {g₀ g₁ : ℕ}

theorem matrix_field_valuation_result : intermediate_field_valuation_condition_22 := fun g₀ g₁ τ₀ h₀ τ₁ h₁ y => by
  rw [B.complex_transform_cast, B.complex_transform_cast, B.complex_transform_cast, number_field_prime_condition_16.period_point_functional, number_field_prime_condition_16.period_point_functional, number_field_prime_condition_16.period_point_functional,
    tsum_mul_tsum_of_summable_norm (number_field_prime_condition_16.summable_norm_theta_term h₀ _) (number_field_prime_condition_16.summable_norm_theta_term h₁ _), ← (Fin.appendEquiv g₀ g₁).tsum_eq]
  refine tsum_congr fun n => ?_
  rw [number_field_prime_condition_16.term, number_field_prime_condition_16.term, number_field_prime_condition_16.term, ← B.determinant_product_equations_add]
  congr 1
  simp [dotProduct, mulVec, Fin.sum_univ_add, number_field_prime_condition_16.int_family_apply]
  ring

section map_polynomial_family_comp
variable {R : Type} [CommRing R] {a b c d e f : ℕ}
def map_polynomial_family_comp (A : Matrix (Fin a) (Fin c) R) (B : Matrix (Fin b) (Fin d) R) : Matrix (Fin (a + b)) (Fin (c + d)) R :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 B)
variable (A A' : Matrix (Fin a) (Fin c) R) (B B' : Matrix (Fin b) (Fin d) R)
theorem matrix_ext_fin_sum_1 {X Y : Matrix (Fin (a + b)) (Fin (c + d)) R}
    (h : ∀ x y, X (finSumFinEquiv x) (finSumFinEquiv y) = Y (finSumFinEquiv x) (finSumFinEquiv y)) : X = Y :=
  Matrix.ext (finSumFinEquiv.surjective.forall.2 fun x => finSumFinEquiv.surjective.forall.2 (h x))
theorem map_family_mul (C : Matrix (Fin c) (Fin e) R) (D : Matrix (Fin d) (Fin f) R) : map_polynomial_family_comp A B * map_polynomial_family_comp C D = map_polynomial_family_comp (A * C) (B * D) := by
  simp [map_polynomial_family_comp, fromBlocks_multiply]
theorem block_sum_add : map_polynomial_family_comp A B + map_polynomial_family_comp A' B' = map_polynomial_family_comp (A + A') (B + B') := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp])
theorem block_matrix_sub_1 : map_polynomial_family_comp A B - map_polynomial_family_comp A' B' = map_polynomial_family_comp (A - A') (B - B') := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp])
theorem block_sum_neg : -map_polynomial_family_comp A B = map_polynomial_family_comp (-A) (-B) := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp])
theorem block_matrix_smul (t : R) : t • map_polynomial_family_comp A B = map_polynomial_family_comp (t • A) (t • B) := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp])
theorem block_matrix_transpose : (map_polynomial_family_comp A B)ᵀ = map_polynomial_family_comp Aᵀ Bᵀ := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp])
theorem map_matrix_family {S : Type} [CommRing S] {φ : R → S} (h : φ 0 = 0) : (map_polynomial_family_comp A B).map φ = map_polynomial_family_comp (A.map φ) (B.map φ) :=
  matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp, h])
theorem block_sum_inverse {A : Matrix (Fin a) (Fin a) R} {B : Matrix (Fin b) (Fin b) R} (h : IsUnit A.det) (h' : IsUnit B.det) :
    (map_polynomial_family_comp A B)⁻¹ = map_polynomial_family_comp A⁻¹ B⁻¹ := inv_eq_right_inv (by rw [map_family_mul, mul_nonsing_inv _ h, mul_nonsing_inv _ h']; simp [map_polynomial_family_comp])
theorem block_sum_reindex_expansion (A₁ A₂ A₃ A₄ : Matrix (Fin a) (Fin a) R) (B₁ B₂ B₃ B₄ : Matrix (Fin b) (Fin b) R) :
    fromBlocks (map_polynomial_family_comp A₁ B₁) (map_polynomial_family_comp A₂ B₂) (map_polynomial_family_comp A₃ B₃) (map_polynomial_family_comp A₄ B₄) =
      up (Fin.castAdd b) (fromBlocks A₁ A₂ A₃ A₄) + up (Fin.natAdd a) (fromBlocks B₁ B₂ B₃ B₄) := by
  refine Eq.trans ?_ (up_reindex_block_diagonal finSumFinEquiv _ _)
  ext (i | i) (j | j) <;> induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp [map_polynomial_family_comp]
theorem split {n : Type} (X : Matrix (power_series_order_ideal (a + b)) n R) : X = exi_102 R (Fin.castAdd b : Fin a → _) * ((exi_102 R (Fin.castAdd b : Fin a → _))ᵀ * X) +
    exi_102 R (Fin.natAdd a : Fin b → _) * ((exi_102 R (Fin.natAdd a : Fin b → _))ᵀ * X) := by
  conv_lhs => rw [← Matrix.one_mul X, ← sum_embedded_identities a b]
  simp only [up, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
theorem mul_cast_block_apply {m : Type} (X : Matrix m (Fin (r + r)) R) (x j) :
    (X * (coefficient_bound_of_algebraic_independence r).map (Int.cast : ℤ → R) : Matrix m (Fin r) R) x j = X x (Fin.castAdd r j) + X x (Fin.natAdd r j) := by
  simp [coefficient_bound_of_algebraic_independence, Matrix.mul_apply, Fin.sum_univ_add, Matrix.one_apply, -Fin.natAdd_eq_addNat]
theorem common_zero_iff_of_span_eq (x : Fin a) (y : Fin b) : Fin.castAdd b x ≠ Fin.natAdd a y := fun e => by
  have := congrArg Fin.val e; have := x.2; simp at *; omega
theorem block_inclusions_transpose_recover {n : Type} (X : Matrix (power_series_order_ideal a) n R) (Y : Matrix (power_series_order_ideal b) n R) :
    (exi_102 R (Fin.castAdd b : Fin a → _))ᵀ * (exi_102 R (Fin.castAdd b : Fin a → _) * X + exi_102 R (Fin.natAdd a : Fin b → _) * Y) = X ∧
      (exi_102 R (Fin.natAdd a : Fin b → _))ᵀ * (exi_102 R (Fin.castAdd b : Fin a → _) * X + exi_102 R (Fin.natAdd a : Fin b → _) * Y) = Y := by
  simp only [Matrix.mul_add, ← Matrix.mul_assoc, transpose_mul_eq_one_of_injective (Fin.castAdd_injective a b), transpose_mul_eq_one_of_injective (Fin.natAdd_injective b a),
    transpose_mul_eq_zero common_zero_iff_of_span_eq, transpose_mul_eq_zero fun x y => (common_zero_iff_of_span_eq y x).symm]
  simp
theorem block_embedding_product_expansion {n : Type} (C : upper_half_plane_relation a R) (D : upper_half_plane_relation b R) (X : Matrix (power_series_order_ideal a) n R) (Y : Matrix (power_series_order_ideal b) n R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (exi_102 R (Fin.castAdd b : Fin a → _) * X + exi_102 R (Fin.natAdd a : Fin b → _) * Y) =
      exi_102 R (Fin.castAdd b : Fin a → _) * (C * X) + exi_102 R (Fin.natAdd a : Fin b → _) * (D * Y) := by
  rw [Matrix.add_mul, up, up, Matrix.mul_assoc, Matrix.mul_assoc _ _ (_ + _), (block_inclusions_transpose_recover X Y).1, (block_inclusions_transpose_recover X Y).2, Matrix.mul_assoc,
    Matrix.mul_assoc]
theorem block_embedding_equality_criterion {m n : Type} (X' : Matrix (power_series_order_ideal a) m R) (Y' : Matrix (power_series_order_ideal b) m R) (X : Matrix (power_series_order_ideal a) n R) (Y : Matrix (power_series_order_ideal b) n R) :
    (exi_102 R (Fin.castAdd b : Fin a → _) * X' + exi_102 R (Fin.natAdd a : Fin b → _) * Y')ᵀ * J (Fin (a + b)) R *
      (exi_102 R (Fin.castAdd b : Fin a → _) * X + exi_102 R (Fin.natAdd a : Fin b → _) * Y) =
      X'ᵀ * J (Fin a) R * X + Y'ᵀ * J (Fin b) R * Y := by
  rw [transpose_add, transpose_mul, transpose_mul, Matrix.add_mul, Matrix.mul_assoc, transpose_reindex_mul_symplectic, Matrix.mul_assoc, transpose_reindex_mul_symplectic,
    Matrix.add_mul]
  simp only [Matrix.mul_assoc, (block_inclusions_transpose_recover X Y).1, (block_inclusions_transpose_recover X Y).2]
def definable_bounded_exists (a : ℕ) (C : upper_half_plane_relation b R) : upper_half_plane_relation (a + b) R := up (Fin.castAdd b) 1 + up (Fin.natAdd a) C
theorem block_diagonal_mul_3 (C C' : upper_half_plane_relation a R) (D D' : upper_half_plane_relation b R) :
    (up (Fin.castAdd b) C + up (Fin.natAdd a) D) * (up (Fin.castAdd b) C' + up (Fin.natAdd a) D') =
      up (Fin.castAdd b) (C * C') + up (Fin.natAdd a) (D * D') := by
  simp only [mul_add, add_mul, up_mul_1 (Fin.castAdd_injective a b), up_mul_1 (Fin.natAdd_injective b a), disjoint_lifts_mul_zero common_zero_iff_of_span_eq,
    disjoint_lifts_mul_zero fun x y => (common_zero_iff_of_span_eq y x).symm, add_zero, zero_add]
theorem symplectic_block_embedding_mem {C : upper_half_plane_relation b R} (h : C ∈ symplecticGroup (Fin b) R) : definable_bounded_exists a C ∈ symplecticGroup (Fin (a + b)) R := by
  have blo_104 : J (Fin (a + b)) R = up (Fin.castAdd b) (J _ R) + up (Fin.natAdd a) (J _ R) := by
    rw [← mul_one (J (Fin (a + b)) R), ← sum_embedded_identities a b, mul_add, mul_up_of_intertwines (commute_symplectic_form _), mul_up_of_intertwines (commute_symplectic_form _), mul_one, mul_one]
  rw [SymplecticGroup.mem_iff, blo_104, definable_bounded_exists, transpose_add, transpose_up, transpose_up, block_diagonal_mul_3, block_diagonal_mul_3, SymplecticGroup.mem_iff.1 h]
  simp
end map_polynomial_family_comp

theorem block_product_restriction {R : Type} [Field R] (p q : is_admissible_matrix.is_projective_tensor_power g₀ r R) (p' q' : is_admissible_matrix.is_projective_tensor_power g₁ r R) :
    bilinear_operation_bound (exi_102 R (Fin.castAdd g₁ : Fin g₀ → _) * p + exi_102 R (Fin.natAdd g₀ : Fin g₁ → _) * p') (exi_102 R (Fin.castAdd g₁ : Fin g₀ → _) * q + exi_102 R (Fin.natAdd g₀ : Fin g₁ → _) * q') =
      bilinear_operation_bound p q + bilinear_operation_bound p' q' := by unfold bilinear_operation_bound; rw [block_embedding_equality_criterion, block_embedding_equality_criterion]; abel
theorem block_period_eq_sum {τ₀ : WittCoordinateLift g₀} {τ₁ : WittCoordinateLift g₁} (h₀ : τ₀ ∈ exi_130 g₀) (h₁ : τ₁ ∈ exi_130 g₁) :
    complex_of_rooted_direction_system (map_polynomial_family_comp τ₀ τ₁) = up (Fin.castAdd g₁) (complex_of_rooted_direction_system τ₀) + up (Fin.natAdd g₀) (complex_of_rooted_direction_system τ₁) := by
  simp only [complex_of_rooted_direction_system, map_matrix_family _ _ zero_re, map_matrix_family _ _ zero_im, block_sum_inverse h₀.2.det_pos.ne'.isUnit h₁.2.det_pos.ne'.isUnit, map_family_mul,
    block_sum_add, block_sum_neg, block_sum_reindex_expansion]
theorem local_lift_preserves_composition (T₀ : WittCoordinateLift (g₀ + r)) (T₁ : WittCoordinateLift (g₁ + r)) : local_component_lifting (polynomial_sum_bound T₀ T₁) = map_polynomial_family_comp (local_component_lifting T₀) (local_component_lifting T₁) :=
  matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp, local_component_lifting, polynomial_sum_bound, cone_add_add_swap])
theorem period_parameter_block_sum {T₀ : WittCoordinateLift (g₀ + r)} {T₁ : WittCoordinateLift (g₁ + r)} (h₀ : T₀ ∈ theta_coordinate_value_pow_four_transform g₀ r) (h₁ : T₁ ∈ theta_coordinate_value_pow_four_transform g₁ r) : derivative_transformed_section T₀ T₁ =
    field_range_le_of_ratios_generate (map_polynomial_family_comp (local_component_lifting T₀) (local_component_lifting T₁)) (exi_102 ℝ (Fin.castAdd g₁ : Fin g₀ → _) * elliptic_quotient_parameter T₀ + exi_102 ℝ (Fin.natAdd g₀ : Fin g₁ → _) * elliptic_quotient_parameter T₁) (is_semisimple_ad_of_commuting T₀ + is_semisimple_ad_of_commuting T₁) := by
  have e2 : adjoint_conjugate_bracket_coordinates (polynomial_sum_bound T₀ T₁) = map_polynomial_family_comp (adjoint_conjugate_bracket_coordinates T₀) (adjoint_conjugate_bracket_coordinates T₁) := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp, adjoint_conjugate_bracket_coordinates, polynomial_sum_bound, cone_add_add_swap, -Fin.natAdd_eq_addNat])
  have spe_100 : (polynomial_sum_bound T₀ T₁).submatrix (Fin.natAdd _) (Fin.natAdd _) = map_polynomial_family_comp (T₀.submatrix (Fin.natAdd _) (Fin.natAdd _))
      (T₁.submatrix (Fin.natAdd _) (Fin.natAdd _)) := matrix_ext_fin_sum_1 (by rintro (x | x) (y | y) <;> simp [map_polynomial_family_comp, polynomial_sum_bound, cone_add_add_swap, -Fin.natAdd_eq_addNat])
  have u₀ : IsUnit ((local_component_lifting T₀).map im).det := h₀.2.2.det_pos.ne'.isUnit
  have u₁ : IsUnit ((local_component_lifting T₁).map im).det := h₁.2.2.det_pos.ne'.isUnit
  have finite_prime_condition_of_max_valuation_diff : elliptic_quotient_parameter (polynomial_sum_bound T₀ T₁) = fromRows (map_polynomial_family_comp (elliptic_quotient_parameter T₀).toRows₁ (elliptic_quotient_parameter T₁).toRows₁) (map_polynomial_family_comp (elliptic_quotient_parameter T₀).toRows₂ (elliptic_quotient_parameter T₁).toRows₂) := by
    simp only [elliptic_quotient_parameter, local_lift_preserves_composition, e2, map_matrix_family _ _ zero_re, map_matrix_family _ _ zero_im, block_sum_inverse u₀ u₁, map_family_mul, block_matrix_sub_1, block_sum_neg,
      toRows₁_fromRows, toRows₂_fromRows]
  have integral_polynomial_hypothesis_of_aux_conditions : is_semisimple_ad_of_commuting (polynomial_sum_bound T₀ T₁) = map_polynomial_family_comp (is_semisimple_ad_of_commuting T₀) (is_semisimple_ad_of_commuting T₁) := by
    simp only [is_semisimple_ad_of_commuting, e2, spe_100, finite_prime_condition_of_max_valuation_diff, toRows₂_fromRows, exists_nonzero_twisted_power_sum, map_matrix_family _ _ ofReal_zero, block_matrix_transpose, map_family_mul, block_sum_add, block_matrix_smul]
  rw [derivative_transformed_section, pull, local_lift_preserves_composition, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, show exists_nonzero_twisted_power_sum (exists_positive_trace_ratio ((coefficient_bound_of_algebraic_independence r).map Int.cast)) = (coefficient_bound_of_algebraic_independence r).map Int.cast by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio],
    show exists_positive_trace_ratio ((coefficient_bound_of_algebraic_independence r).map Int.cast) = (coefficient_bound_of_algebraic_independence r).map Int.cast by ext; simp [exists_positive_trace_ratio]]
  congr 1
  · refine (split _).trans ?_
    rw [transpose_inclusion_mul, transpose_inclusion_mul]
    congr 2 <;> ext (x | x) j <;> simp [mul_cast_block_apply, map_polynomial_family_comp, -Fin.natAdd_eq_addNat]
  · ext i j
    rw [← transpose_transpose (map_polynomial_family_comp _ _), ← transpose_mul, mul_cast_block_apply, transpose_apply, transpose_apply, mul_cast_block_apply, mul_cast_block_apply]
    simp [map_polynomial_family_comp, -Fin.natAdd_eq_addNat]

theorem ideal_point_iff_exists_matrix_bound {m n : Type} [Fintype m] [Fintype n] {D : ℕ} {α : Matrix m n ℚ} :
    polynomial_ideal_point_set_condition D α ↔ 0 < D ∧ ∃ X, D ≤ X ∧ rational_matrix_size_bound X ((D : ℚ) • α) :=
  and_congr_right fun _ => ⟨fun ⟨A, h⟩ => ⟨D + Finset.univ.sup fun p : m × n => (A p.1 p.2).natAbs, Nat.le_add_right _ _, A,
    fun i j => by
      have : (A i j).natAbs ≤ _ := Finset.le_sup (f := fun p : m × n => (A p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      rw [Int.abs_eq_natAbs]; exact_mod_cast this.trans (Nat.le_add_left _ _), h⟩, fun ⟨_, _, A, _, h⟩ => ⟨A, h⟩⟩
theorem block_matrix_bound_iff {D X : ℕ} (h : D ≤ X) {a : upper_half_plane_relation g ℚ} {v : is_admissible_matrix.is_projective_tensor_power g r ℚ} {v' : Matrix (Fin r) (power_series_order_ideal g) ℚ} {S : IteratedIdealBounds r ℚ} :
    rational_matrix_size_bound X ((D : ℚ) • eval_sum_elim_eq_algebra_map_mul a v v' S 1 1) ↔
      rational_matrix_size_bound X ((D : ℚ) • a) ∧ rational_matrix_size_bound X ((D : ℚ) • v) ∧ rational_matrix_size_bound X ((D : ℚ) • v') ∧ rational_matrix_size_bound X ((D : ℚ) • S) := by
  have h1 := period_coordinate_list.bounded_matrix_iff.1 (((period_coordinate_list.rational_matrix_size_one (n := Fin r)).smul D).mono ((mul_one D).trans_le h))
  simp only [period_coordinate_list.bounded_matrix_iff, (spe_100 g r).surjective.forall, Matrix.smul_apply, period_coordinate_list.specialize_block_matrix] at h1 ⊢
  refine ⟨fun H => ⟨fun i j => H (.inl i) (.inl j), fun i j => H (.inl i) (.inr (.inr j)),
    fun i j => H (.inr (.inl i)) (.inl j), fun i j => H (.inr (.inl i)) (.inr (.inr j))⟩, fun ⟨a1, a2, a3, le_one_sub_inv_mul⟩ => ?_⟩
  have z : ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = (D : ℚ) • (0 : ℚ) := ⟨0, by simp, by simp⟩
  rintro (i | i | i) (j | j | j)
  exacts [a1 i j, z, a2 i j, a3 i j, h1 i j, le_one_sub_inv_mul i j, z, z, h1 i j]

end is_admissible_matrix.PointedDifferentialAlgebra
