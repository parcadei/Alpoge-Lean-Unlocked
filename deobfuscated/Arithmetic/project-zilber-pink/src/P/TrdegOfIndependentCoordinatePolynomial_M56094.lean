import P.ConvexEquivariantParametrization_M57706
import P.DistLeOfRareResidueError_M28198
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
variable {g r : ℕ}

section cont_diff_at_smul_fderiv_apply
variable {k m n : Type} {X Y : ℕ} {α β : Matrix m n ℚ}
theorem smod_iff_pow_dvd_sub : WeightedIrreducibilityBounds X α ↔ ∃ D : ℕ, 0 < D ∧ D ≤ X ∧ rational_matrix_size_bound X ((D : ℚ) • α) :=
  ⟨fun ⟨D, A, a, b, c, d⟩ => ⟨D, a, b, A, c, d⟩, fun ⟨D, a, b, A, c, d⟩ => ⟨D, A, a, b, c, d⟩⟩
theorem WeightedIrreducibilityBounds.mono (h : WeightedIrreducibilityBounds X α) (hX : X ≤ Y) : WeightedIrreducibilityBounds Y α :=
  let ⟨D, a, b, c⟩ := smod_iff_pow_dvd_sub.1 h; smod_iff_pow_dvd_sub.2 ⟨D, a, b.trans hX, c.mono hX⟩
theorem WeightedIrreducibilityBounds.localized_indicator_weight_sub_eq (h : WeightedIrreducibilityBounds X α) : 0 < X := let ⟨_, a, b, _⟩ := smod_iff_pow_dvd_sub.1 h; a.trans_le b
theorem weighted_bounds_of_matrix_size (h : rational_matrix_size_bound X α) (hX : 0 < X) : WeightedIrreducibilityBounds X α := smod_iff_pow_dvd_sub.2 ⟨1, one_pos, hX, by simpa using h⟩
def F (c X : ℕ) : ℕ := (c + 2) * (X * X)
theorem polynomial_sequence_compose (c : ℕ) {f : ℕ → ℕ} (h : period_coordinate_list.Poly f) : period_coordinate_list.Poly fun N => F c (f N) := (period_coordinate_list.Poly.const _).mul (h.mul h)
theorem indicator_transform_le_smul (c X : ℕ) : X ≤ F c X := (Nat.le_mul_self X).trans (Nat.le_mul_of_pos_left _ (by omega))
theorem WeightedIrreducibilityBounds.up (c : ℕ) (h : WeightedIrreducibilityBounds X α) : WeightedIrreducibilityBounds (F c X) α := h.mono (indicator_transform_le_smul c X)
theorem WeightedIrreducibilityBounds.mul [Fintype m] {c : ℕ} (hc : Fintype.card m ≤ c + 2) {α : Matrix k m ℚ} (h : WeightedIrreducibilityBounds X α) (h' : WeightedIrreducibilityBounds X β) :
    WeightedIrreducibilityBounds (F c X) (α * β) := by
  obtain ⟨D, a, b, e⟩ := smod_iff_pow_dvd_sub.1 h
  obtain ⟨D', a', b', e'⟩ := smod_iff_pow_dvd_sub.1 h'
  refine smod_iff_pow_dvd_sub.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := (e.mul e').mono (Nat.mul_le_mul_right _ hc)
  rwa [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Nat.cast_mul] at this
theorem WeightedIrreducibilityBounds.exi_106 (h : WeightedIrreducibilityBounds X α) : WeightedIrreducibilityBounds X (-α) := let ⟨D, a, b, c⟩ := smod_iff_pow_dvd_sub.1 h; smod_iff_pow_dvd_sub.2 ⟨D, a, b, smul_neg (D : ℚ) α ▸ c.exi_106⟩
theorem WeightedIrreducibilityBounds.trdeg_of_independent_coordinate_polynomials (h : WeightedIrreducibilityBounds X α) : WeightedIrreducibilityBounds X αᵀ := let ⟨D, a, b, c⟩ := smod_iff_pow_dvd_sub.1 h; smod_iff_pow_dvd_sub.2 ⟨D, a, b, c.trdeg_of_independent_coordinate_polynomials⟩
theorem WeightedIrreducibilityBounds.add (c : ℕ) (h : WeightedIrreducibilityBounds X α) (h' : WeightedIrreducibilityBounds X β) : WeightedIrreducibilityBounds (F c X) (α + β) := by
  obtain ⟨D, a, b, e⟩ := smod_iff_pow_dvd_sub.1 h
  obtain ⟨D', a', b', e'⟩ := smod_iff_pow_dvd_sub.1 h'
  refine smod_iff_pow_dvd_sub.2 ⟨D * D', Nat.mul_pos a a', (Nat.mul_le_mul b b').trans (Nat.le_mul_of_pos_left _ (by omega)), ?_⟩
  have := ((e.smul D').add (e'.smul D)).mono (Y := F c X) ((Nat.add_le_add (Nat.mul_le_mul_right _ b')
    (Nat.mul_le_mul_right _ b)).trans (by rw [← two_mul]; exact Nat.mul_le_mul_right _ (by omega)))
  rwa [smul_smul, smul_smul, mul_comm (D' : ℚ), ← smul_add, ← Nat.cast_mul] at this
theorem WeightedIrreducibilityBounds.fg_adjoin_and_is_transcendence_basis (c : ℕ) (h : WeightedIrreducibilityBounds X α) (h' : WeightedIrreducibilityBounds X β) : WeightedIrreducibilityBounds (F c X) (α - β) := sub_eq_add_neg α β ▸ h.add c h'.exi_106
end cont_diff_at_smul_fderiv_apply

theorem rational_relation_size_bound {g₀ : ℕ} (f : Fin g₀ → Fin g) : rational_matrix_size_bound 1 (exi_102 ℚ f) := period_coordinate_list.rational_matrix_size_one.sub' _ _
def dot_product_singleton_words (a b c d : ℚ) : upper_half_plane_relation 1 ℚ := fromBlocks (of fun _ _ => a) (of fun _ _ => b) (of fun _ _ => c) (of fun _ _ => d)
theorem symplectic_form_eq_two_by_two : J (Fin 1) ℚ = dot_product_singleton_words 0 (-1) 1 0 := by ext (x | x) (y | y) <;> simp [dot_product_singleton_words, J, Subsingleton.elim x y]
theorem one_eq_two_by_two : (1 : upper_half_plane_relation 1 ℚ) = dot_product_singleton_words 1 0 0 1 := by
  ext (x | x) (y | y) <;> obtain rfl := Subsingleton.elim x y <;> simp [dot_product_singleton_words]
theorem two_by_two_mul (a b c d a' b' c' d' : ℚ) : dot_product_singleton_words a b c d * dot_product_singleton_words a' b' c' d' =
    dot_product_singleton_words (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext (x | x) (y | y) <;> simp [dot_product_singleton_words, Matrix.mul_apply]
theorem two_by_two_transpose (a b c d : ℚ) : (dot_product_singleton_words a b c d)ᵀ = dot_product_singleton_words a c b d := by ext (x | x) (y | y) <;> rfl
theorem two_by_two_smul (t a b c d : ℚ) : t • dot_product_singleton_words a b c d = dot_product_singleton_words (t * a) (t * b) (t * c) (t * d) := by ext (x | x) (y | y) <;> rfl
theorem two_by_two_sub (a b c d a' b' c' d' : ℚ) : dot_product_singleton_words a b c d - dot_product_singleton_words a' b' c' d' = dot_product_singleton_words (a - a') (b - b') (c - c') (d - d') := by
  ext (x | x) (y | y) <;> rfl
theorem weighted_irreducibility_of_words {X D : ℕ} (h : 0 < D) (h' : D ≤ X) {a b c d : ℚ}
    (H : ∀ x ∈ [a, b, c, d], ∃ z : ℤ, |z| ≤ X ∧ (z : ℚ) = D * x) : WeightedIrreducibilityBounds X (dot_product_singleton_words a b c d) :=
  smod_iff_pow_dvd_sub.2 ⟨D, h, h', period_coordinate_list.bounded_matrix_iff.2 (by rintro (i | i) (j | j) <;> exact H _ (by simp [dot_product_singleton_words]))⟩

theorem exists_symplectic_inverse_pair {η : upper_half_plane_relation g ℚ} (h1 : η * η = η) (h2 : ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η) (i : Fin g)
    (ha : η (.inl i) (.inl i) ≠ 0) {X : ℕ} (hX : WeightedIrreducibilityBounds X η) : ∃ β β' : upper_half_plane_relation g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
      β' * β = 1 ∧ WeightedIrreducibilityBounds ((F (g + g))^[6] X) β ∧ WeightedIrreducibilityBounds ((F (g + g))^[6] X) β' ∧
      β * η * β' * exi_102 ℚ (fun _ : Fin 1 => i) = exi_102 ℚ (fun _ : Fin 1 => i) ∧
      ∀ (j : Fin g) (t : ℚ), j ≠ i → η * exi_102 ℚ (fun _ : Fin 1 => j) = t • exi_102 ℚ (fun _ : Fin 1 => j) →
        β' * exi_102 ℚ (fun _ : Fin 1 => j) = exi_102 ℚ fun _ : Fin 1 => j := by
  have ist_101 := transpose_mul_eq_one_of_injective (R := ℚ) (f := fun _ : Fin 1 => i) (Function.injective_of_subsingleton _)
  have ite_101 := commute_symplectic_form (R := ℚ) (fun _ : Fin 1 => i)
  have ite_102 := transpose_reindex_mul_symplectic (R := ℚ) (fun _ : Fin 1 => i)
  have fou_104 := fun (j : Fin g) (h : j ≠ i) => transpose_mul_eq_zero (R := ℚ) (f := fun _ : Fin 1 => i) (h := fun _ : Fin 1 => j)
    fun _ _ => h.symm
  have iterate_five_apply : (exi_102 ℚ fun _ : Fin 1 => i)ᵀ * (η * exi_102 ℚ fun _ : Fin 1 => i) = η (.inl i) (.inl i) • 1 := by
    rw [mul_selection_matrix, transpose_inclusion_mul]
    have a1 := congrFun₂ h2 (.inl i) (.inl i)
    have a2 := congrFun₂ h2 (.inr i) (.inr i)
    have a3 := congrFun₂ h2 (.inl i) (.inr i)
    simp [Matrix.mul_apply, J, Matrix.one_apply] at a1 a2 a3
    ext (x | x) (y | y) <;> simp [Subsingleton.elim x y] <;> linarith
  have s0 := weighted_bounds_of_matrix_size ((rational_relation_size_bound fun _ : Fin 1 => i).mono hX.localized_indicator_weight_sub_eq) hX.localized_indicator_weight_sub_eq
  have s1 := weighted_bounds_of_matrix_size ((period_coordinate_list.rational_matrix_size_one (n := power_series_order_ideal g)).mono hX.localized_indicator_weight_sub_eq) hX.localized_indicator_weight_sub_eq
  obtain ⟨D, d1, d2, d3⟩ := smod_iff_pow_dvd_sub.1 hX
  obtain ⟨z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ := period_coordinate_list.bounded_matrix_iff.1 d3 (.inl i) (.inl i)
  rw [Matrix.smul_apply, smul_eq_mul] at determinant_product_equations_of_fintype
  generalize η (.inl i) (.inl i) = a at ha iterate_five_apply determinant_product_equations_of_fintype
  generalize (exi_102 ℚ fun _ : Fin 1 => i) = ι at *
  have z0 : z ≠ 0 := fun e => mul_ne_zero (Nat.cast_ne_zero.2 d1.ne') ha (by rw [← determinant_product_equations_of_fintype, e, Int.cast_zero])
  have unit_equation_ratio_height_le : ((z.sign * D : ℤ) : ℚ) = z.natAbs * a⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ ha, Int.cast_mul, Int.cast_natCast, mul_assoc, ← determinant_product_equations_of_fintype, Nat.cast_natAbs]
    exact_mod_cast Int.sign_mul_self_eq_abs z
  have four_tuple_coordinates : |z.sign * D| ≤ X := by rw [abs_mul, Int.abs_sign_of_ne_zero z0]; simpa using d2
  have hm : ∀ x ∈ [0, 1, -1, a⁻¹, -a⁻¹], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = z.natAbs * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨|z|, by simpa using map_zeta_ratio_inv_action, by simp⟩, ⟨-|z|, by simpa using map_zeta_ratio_inv_action, by simp⟩, ⟨_, four_tuple_coordinates, unit_equation_ratio_height_le⟩,
      ⟨-_, (abs_neg _).trans_le four_tuple_coordinates, by rw [Int.cast_neg, unit_equation_ratio_height_le, mul_neg]⟩, by simp⟩
  have hn : ∀ x ∈ [0, 1, -1, a, -a], ∃ y : ℤ, |y| ≤ X ∧ (y : ℚ) = D * x := by
    simp only [List.forall_mem_cons]
    exact ⟨⟨0, by simp, by simp⟩, ⟨D, by simpa using d2, by simp⟩, ⟨-D, by simpa using d2, by simp⟩, ⟨_, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩,
      ⟨-_, (abs_neg _).trans_le map_zeta_ratio_inv_action, by rw [Int.cast_neg, determinant_product_equations_of_fintype, mul_neg]⟩, by simp⟩
  have h_loc_6351 : z.natAbs ≤ X := by rw [Int.abs_eq_natAbs] at map_zeta_ratio_inv_action; exact_mod_cast map_zeta_ratio_inv_action
  obtain ⟨m, m', n, n', cont_diff_at_smul_fderiv_apply, exists_bounded_lie_data_of_finite_index, exists_unit_intertwiner_2, h_arg_10014, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, eval_zero_combination_eq_sq⟩ : ∃ m m' n n' : upper_half_plane_relation 1 ℚ, WeightedIrreducibilityBounds X m ∧ WeightedIrreducibilityBounds X m' ∧ WeightedIrreducibilityBounds X n ∧ WeightedIrreducibilityBounds X n' ∧
      mᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m' ∧ m'ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * m ∧ a • m = n ∧ a • m' = n' ∧ m' * n = 1 ∧
      (1 - n') * (1 - n) = 1 := by
    refine ⟨dot_product_singleton_words 0 (-a⁻¹) 1 1, dot_product_singleton_words 1 a⁻¹ (-1) 0, dot_product_singleton_words 0 (-1) a a, dot_product_singleton_words a 1 (-a) 0,
      weighted_irreducibility_of_words (Int.natAbs_pos.2 z0) h_loc_6351 fun x hx => hm x (by grind), weighted_irreducibility_of_words (Int.natAbs_pos.2 z0) h_loc_6351 fun x hx => hm x (by grind),
      weighted_irreducibility_of_words d1 d2 fun x hx => hn x (by grind), weighted_irreducibility_of_words d1 d2 fun x hx => hn x (by grind), ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [symplectic_form_eq_two_by_two, one_eq_two_by_two, two_by_two_mul, two_by_two_transpose, two_by_two_smul, two_by_two_sub] <;> congr 1 <;> simp [ha]
  have s2 := weighted_bounds_of_matrix_size ((period_coordinate_list.rational_matrix_size_one (n := power_series_order_ideal 1)).mono hX.localized_indicator_weight_sub_eq) hX.localized_indicator_weight_sub_eq
  have c1 : Fintype.card (power_series_order_ideal g) ≤ g + g + 2 := by simp
  have c2 : Fintype.card (power_series_order_ideal 1) ≤ g + g + 2 := by simp
  have h3 : ∀ M : Matrix (power_series_order_ideal g) (power_series_order_ideal 1) ℚ, η * (η * M) = η * M := fun M => by rw [← Matrix.mul_assoc, h1]
  obtain ⟨w, hw⟩ : ∃ w, w = η * ι * m - ι := ⟨_, rfl⟩
  obtain ⟨w', hw'⟩ : ∃ w', w' = m' * (ιᵀ * η) - ιᵀ := ⟨_, rfl⟩
  have ope_100 : WeightedIrreducibilityBounds _ w := hw ▸ ((hX.mul c1 s0).mul c2 (cont_diff_at_smul_fderiv_apply.up _)).fg_adjoin_and_is_transcendence_basis (g + g) ((s0.up _).up _)
  have h_le_2242 : WeightedIrreducibilityBounds _ w' := hw' ▸ ((exists_bounded_lie_data_of_finite_index.up _).mul c2 (s0.trdeg_of_independent_coordinate_polynomials.mul c1 hX)).fg_adjoin_and_is_transcendence_basis (g + g) ((s0.trdeg_of_independent_coordinate_polynomials.up _).up _)
  have exists_subst_hom_preserving_constant : ∀ n : upper_half_plane_relation 1 ℚ, WeightedIrreducibilityBounds X n → WeightedIrreducibilityBounds ((F (g + g))^[6] X) (1 - w * ((1 - n) * w')) := fun n h =>
    (((((s1.up _).up _).up _).up _).up _).fg_adjoin_and_is_transcendence_basis _ ((ope_100.up _).mul c2 ((((s2.fg_adjoin_and_is_transcendence_basis _ h).up _).up _).mul c2 h_le_2242))
  have a1 : wᵀ * J (Fin g) ℚ = J (Fin 1) ℚ * w' := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h2,
      ← Matrix.mul_assoc ιᵀ, ite_102, Matrix.mul_assoc, ← Matrix.mul_assoc mᵀ, e1, Matrix.mul_sub, Matrix.mul_assoc]
  have a2 : w'ᵀ * J (Fin 1) ℚ = J (Fin g) ℚ * w := by
    rw [hw, hw', transpose_sub, transpose_mul, transpose_mul, transpose_transpose, Matrix.sub_mul, Matrix.mul_assoc, e2,
      Matrix.mul_assoc, ← Matrix.mul_assoc ι, ← ite_101, Matrix.mul_assoc, ← Matrix.mul_assoc ηᵀ, h2, Matrix.mul_sub,
      Matrix.mul_assoc, Matrix.mul_assoc]
  have a3 : (1 - n')ᵀ * J (Fin 1) ℚ = J (Fin 1) ℚ * (1 - n) := by
    rw [← spe_100, ← finite_prime_condition_of_max_valuation_diff, transpose_sub, transpose_smul, sub_mul, smul_mul_assoc, e2, mul_sub, mul_smul_comm]; simp
  have le_one_sub_inv_mul : w' * (η * ι * m) = 1 - n := by
    rw [hw', ← Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_assoc m', Matrix.mul_assoc ιᵀ, h3, iterate_five_apply, sub_mul, mul_assoc,
      smul_one_mul, spe_100, integral_polynomial_hypothesis_of_aux_conditions]
  have iterate_two_pow_le_ack : w' * ι = n' - 1 := by
    rw [hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, iterate_five_apply, ist_101, mul_smul_comm, mul_one, finite_prime_condition_of_max_valuation_diff]
  have iterate_ack_le_higher_ack : w' * w = (1 - n) + (1 - n') := by rw [hw, Matrix.mul_sub, le_one_sub_inv_mul, iterate_two_pow_le_ack]; abel
  have h_loc_14860 := mul_eq_one_comm.1 eval_zero_combination_eq_sq
  have exists_uniform_quadratic_action_bound := exists_subst_hom_preserving_constant _ h_arg_10014
  have h_loc_10522 := exists_subst_hom_preserving_constant _ exists_unit_intertwiner_2
  generalize 1 - n = c' at *
  generalize 1 - n' = c at *
  have evr_100 : (1 - w * (c' * w')) * (1 - w * (c * w')) = 1 := by
    have : w * (c' * w') * (w * (c * w')) = w * ((c' * ((w' * w) * c)) * w') := by simp only [Matrix.mul_assoc]
    rw [sub_mul, mul_sub, mul_sub, this, iterate_ack_le_higher_ack, add_mul, h_loc_14860, mul_add, ← mul_assoc, h_loc_14860, Matrix.add_mul, Matrix.mul_add]
    simp
  have blm_100 : (1 - w * (c * w')) * (η * ι * m) = ι := by
    rw [Matrix.sub_mul, Matrix.mul_assoc w, Matrix.mul_assoc c, le_one_sub_inv_mul, eval_zero_combination_eq_sq, hw]; simp
  refine ⟨1 - w * (c * w'), 1 - w * (c' * w'), ?_, evr_100, ?_, ?_, ?_, fun j t hj h => ?_⟩
  · rw [transpose_sub, transpose_mul, transpose_mul, sub_mul, Matrix.mul_assoc, a1, Matrix.mul_assoc, ← Matrix.mul_assoc cᵀ, a3,
      Matrix.mul_assoc, ← Matrix.mul_assoc w'ᵀ, a2, mul_sub, Matrix.mul_assoc]
    simp
  · exact exists_uniform_quadratic_action_bound
  · exact h_loc_10522
  · have : (1 - w * (c' * w')) * ι = η * ι * m := by
      conv_lhs => rw [← blm_100, ← Matrix.mul_assoc, evr_100, Matrix.one_mul]
    rw [Matrix.mul_assoc, this, Matrix.mul_assoc, Matrix.mul_assoc η ι, h3, ← Matrix.mul_assoc η ι, blm_100]
  · rw [Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, hw', Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, h,
      Matrix.mul_smul, fou_104 j hj]
    simp

theorem intermediate_field_matrix_criterion_1 : tagged_matrix_inverse_separation_condition := fun g => by
  have c1 : Fintype.card (power_series_order_ideal g) ≤ g + g + 2 := by simp
  have H : ∀ S : Finset (Fin g), ∃ f, period_coordinate_list.Poly f ∧ ∀ (X : ℕ) (ε : upper_half_plane_relation g ℚ), WeightedIrreducibilityBounds X ε → ε * ε = ε →
      εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε → ∃ α ∈ symplecticGroup (Fin g) ℚ, ∃ η, WeightedIrreducibilityBounds (f X) α ∧ WeightedIrreducibilityBounds (f X) η ∧ η * η = η ∧
        ηᵀ * J (Fin g) ℚ = J (Fin g) ℚ * η ∧ α * ε = η * α ∧ ∀ j ∈ S, ∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          η * exi_102 ℚ (fun _ : Fin 1 => j) = t • exi_102 ℚ fun _ : Fin 1 => j := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨_, period_coordinate_list.Poly.analytic_at_matrix_of, fun X ε a b c => ⟨1, one_mem _, ε, weighted_bounds_of_matrix_size (period_coordinate_list.rational_matrix_size_one.mono a.localized_indicator_weight_sub_eq) a.localized_indicator_weight_sub_eq, a, b, c, by simp,
        by simp⟩⟩
    | insert i S hi ih =>
      obtain ⟨f, hf, ih⟩ := ih
      refine ⟨fun X => (F (g + g))^[9] (f X), by iterate 9 refine polynomial_sequence_compose _ ?_
                                                 exact hf, fun X ε a b c => ?_⟩
      obtain ⟨α, h1, η, h2, h3, h4, h5, abv_100, h7⟩ := ih X ε a b c
      obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨t, com_109, connected_invariant_open_comparison⟩, card_orthogonal_set_le⟩ : ∃ β β' : upper_half_plane_relation g ℚ, βᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β' ∧
          β' * β = 1 ∧ WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) β ∧ WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) β' ∧ (∃ t : ℚ, (t = 0 ∨ t = 1) ∧
          β * η * β' * exi_102 ℚ (fun _ : Fin 1 => i) = t • exi_102 ℚ (fun _ : Fin 1 => i)) ∧ ∀ j ∈ S,
            β' * exi_102 ℚ (fun _ : Fin 1 => j) = exi_102 ℚ fun _ : Fin 1 => j := by
        by_cases h0 : η (.inl i) (.inl i) = 0
        · obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_symplectic_inverse_pair (η := 1 - η) (by rw [sub_mul, mul_sub, mul_sub, h4]; simp)
            (by rw [transpose_sub, sub_mul, mul_sub, h5]; simp) i (by simp [h0])
            ((weighted_bounds_of_matrix_size (period_coordinate_list.rational_matrix_size_one.mono h3.localized_indicator_weight_sub_eq) h3.localized_indicator_weight_sub_eq).fg_adjoin_and_is_transcendence_basis (g + g) h3)
          refine ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨0, .inl rfl, ?_⟩, fun j hj => ?_⟩
          · rw [mul_sub, sub_mul, mul_one, mul_eq_one_comm.1 mul_106, Matrix.sub_mul, Matrix.one_mul, sub_eq_self] at connected_invariant_open_comparison
            rw [connected_invariant_open_comparison, zero_smul]
          · obtain ⟨t, -, ht⟩ := h7 j hj
            exact card_orthogonal_set_le j (1 - t) (fun e => hi (e ▸ hj)) (by rw [Matrix.sub_mul, ht, sub_smul]; simp)
        · obtain ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, card_orthogonal_set_le⟩ := exists_symplectic_inverse_pair h4 h5 i h0 (h3.up (g + g))
          exact ⟨β, β', shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, ⟨1, .inr rfl, by rw [connected_invariant_open_comparison, one_smul]⟩, fun j hj =>
            let ⟨t, _, ht⟩ := h7 j hj; card_orthogonal_set_le j t (fun e => hi (e ▸ hj)) ht⟩
      have h_loc_16044 : ∀ A : upper_half_plane_relation g ℚ, WeightedIrreducibilityBounds (f X) A → WeightedIrreducibilityBounds ((F (g + g))^[7] (f X)) A := fun A h =>
        ((((((h.up _).up _).up _).up _).up _).up _).up _
      have differential_generating_system_seven : β'ᵀ * J (Fin g) ℚ = J (Fin g) ℚ * β := by
        have := congrArg transpose shifted_commutator_sandwich_eq_zero
        rw [transpose_mul, transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_inj] at this
        exact this.symm
      have differential_generating_system_2 : ∀ M : upper_half_plane_relation g ℚ, β' * (β * M) = M := fun M => by rw [← mul_assoc, mul_106, one_mul]
      refine ⟨β * α, mul_mem (SymplecticGroup.mem_iff'.2 (by rw [shifted_commutator_sandwich_eq_zero, mul_assoc, mul_106, mul_one])) h1, β * η * β',
        (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul c1 (h_loc_16044 _ h2)).up _, (ad_mul_vec_eq_inclusion_mul_ad_mul_projection.mul c1 (h_loc_16044 _ h3)).mul c1 (scaled_product_le_scaled_sq.up _), ?_, ?_, ?_, fun j hj => ?_⟩
      · simp only [mul_assoc, differential_generating_system_2]; rw [← mul_assoc η η, h4]
      · rw [transpose_mul, transpose_mul, mul_assoc, mul_assoc, shifted_commutator_sandwich_eq_zero, ← mul_assoc ηᵀ, h5, mul_assoc, ← mul_assoc β'ᵀ, differential_generating_system_seven]
        simp only [mul_assoc]
      · simp only [mul_assoc, differential_generating_system_2, abv_100]
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact ⟨t, com_109, connected_invariant_open_comparison⟩
        · obtain ⟨t, a, ht⟩ := h7 j hj
          refine ⟨t, a, ?_⟩
          rw [Matrix.mul_assoc, card_orthogonal_set_le j hj, Matrix.mul_assoc, ht, Matrix.mul_smul]
          conv_lhs => rw [← card_orthogonal_set_le j hj, ← Matrix.mul_assoc, mul_eq_one_comm.1 mul_106, Matrix.one_mul]
  obtain ⟨f, hf, H⟩ := H Finset.univ
  obtain ⟨c, hc⟩ := polynomial_sequence_compose (g + g) hf
  refine ⟨c, fun X ε a b d => ?_⟩
  obtain ⟨α, h1, η, h2, -, -, -, abv_100, h7⟩ := H X ε a b d
  choose t t1 t2 using fun j => h7 j (Finset.mem_univ j)
  have e : η = diagonal fun x => t (Sum.elim id id x) := by
    ext x (y | y)
    · have := congrFun₂ ((mul_selection_matrix _ η).symm.trans (t2 y)) x (.inl 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [exi_102, Matrix.one_apply, h] using this
    · have := congrFun₂ ((mul_selection_matrix _ η).symm.trans (t2 y)) x (.inr 0)
      rw [diagonal_apply]; split_ifs with h <;> simpa [exi_102, Matrix.one_apply, h] using this
  refine ⟨_, (Finset.card_filter_le Finset.univ fun i => (t ∘ Tuple.sort t) i ≤ 0).trans (by simp),
    (exi_102 ℚ (Tuple.sort t))ᵀ * α, mul_mem (SymplecticGroup.mem_iff.2 ?_) h1,
    ((weighted_bounds_of_matrix_size ((rational_relation_size_bound _).mono h2.localized_indicator_weight_sub_eq) h2.localized_indicator_weight_sub_eq).trdeg_of_independent_coordinate_polynomials.mul c1 h2).mono (hc X), ?_⟩
  · rw [transpose_reindex_mul_symplectic, transpose_transpose, mul_assoc, transpose_mul_eq_one_of_injective (Tuple.sort t).injective, mul_one]
  · have := congrArg transpose (diagonal_mul_reindex (fun x => t (Sum.elim id id x)) (Tuple.sort t))
    rw [transpose_mul, transpose_mul, diagonal_transpose, diagonal_transpose] at this
    rw [mul_assoc, abv_100, e, ← mul_assoc, this, mul_assoc]
    congr 2
    have k : ∀ i : Fin g, t (Tuple.sort t i) =
        if (Finset.univ.filter fun i => (t ∘ Tuple.sort t) i ≤ 0).card ≤ (i : ℕ) then 1 else 0 := fun i => by
      have q := Tuple.lt_card_le_iff_apply_le_of_monotone (j := i) (a := 0) (Tuple.monotone_sort t)
      split_ifs with h
      · exact (t1 _).resolve_left fun e => h.not_gt (q.2 e.le)
      · exact (t1 _).resolve_right fun e => absurd (e.symm.trans_le (q.1 (not_le.1 h))) (by norm_num)
    funext x
    rcases x with x | x <;> exact k x

end is_admissible_matrix.PointedDifferentialAlgebra
