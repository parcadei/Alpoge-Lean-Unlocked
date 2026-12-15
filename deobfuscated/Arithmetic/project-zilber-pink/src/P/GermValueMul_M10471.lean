import P.MapPolynomialFamilyComp_M83305
import P.TrdegOfIndependentCoordinatePolynomial_M56094
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry
open is_admissible_matrix.complex_span_of_rational_vectors (norm_sq_mul_pow_le_sum_of_squares Ext)
open is_admissible_matrix.period_coordinate_list (rational_matrix_size_bound rational_box_approximation_of_definable_1 matrix_equiv_prod_fun analytic_growth_bound_of_local_estimates exists_bounded_integer_scaling BlockNormalFormConditions SmoothHypersurfaces_1)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem map_symplectic_form_rat_1 : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, Matrix.one_apply]
theorem matrix_condition_pow_zero : rational_matrix_size_bound 1 (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, Matrix.one_apply] <;> split_ifs <;> simp, map_symplectic_form_rat_1⟩
theorem germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem symplectic_block_bound {A : upper_half_plane_relation g ℚ} (h : A ∈ symplecticGroup (Fin g) ℚ) : A⁻¹ = -(J (Fin g) ℚ * Aᵀ * J (Fin g) ℚ) := by
  rw [SymplecticGroup.inv_eq_symplectic_inv A h, neg_mul, neg_mul]
section
variable {k m n : Type} {X Y D : ℕ} {A B : Matrix m n ℚ}
def has_normalized_inverse_data (X : ℕ) (A : Matrix m n ℚ) : Prop := ∀ i j, |A i j| ≤ X
theorem has_normalized_inverse_data.mul [Fintype m] {A : Matrix k m ℚ} (h : has_normalized_inverse_data X A) (h' : has_normalized_inverse_data Y B) : has_normalized_inverse_data (Fintype.card m * (X * Y)) (A * B) :=
  fun i j => (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((X : ℚ) * Y) fun l _ => by
    rw [abs_mul]; exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq (by simp))
theorem normalized_inverse_of_scaled_bound (h0 : 0 < D) (h : rational_matrix_size_bound X ((D : ℚ) • A)) : has_normalized_inverse_data X A := fun i j => by
  obtain ⟨z, h1, h2⟩ := period_coordinate_list.bounded_matrix_iff.1 h i j
  have h3 : |(z : ℚ)| ≤ X := by exact_mod_cast h1
  rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast] at h3
  exact (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast h0)).trans h3
theorem matrix_size_bound_of_normalized_inverse (h : rational_matrix_size_bound X ((D : ℚ) • A)) (h' : has_normalized_inverse_data Y A) : rational_matrix_size_bound (D * Y) ((D : ℚ) • A) := period_coordinate_list.bounded_matrix_iff.2 fun i j => by
  obtain ⟨z, -, h2⟩ := period_coordinate_list.bounded_matrix_iff.1 h i j
  refine ⟨z, ?_, h2⟩
  have : |(z : ℚ)| ≤ D * Y := by
    rw [h2, Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left (h' i j) (Nat.cast_nonneg _)
  exact_mod_cast this
end
theorem ideal_point_mul_left_right {D : ℕ} {α : upper_half_plane_relation g ℚ} (h : polynomial_ideal_point_set_condition D α) (A B : upper_half_plane_relation g ℤ) : polynomial_ideal_point_set_condition D (exists_derivation_over_algebraic_extension A * α * exists_derivation_over_algebraic_extension B) :=
  let ⟨h0, Z, int_109⟩ := h
  ⟨h0, A * Z * B, (germ_value_mul _ _).trans (by rw [germ_value_mul, show exists_derivation_over_algebraic_extension Z = _ from int_109, mul_smul_comm, smul_mul_assoc])⟩
theorem extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one

theorem exists_normalized_inverse_1 (fr : finite_place_chordal_distance_properties.Frame) (g : ℕ) : ∃ f, period_coordinate_list.Poly f ∧ ∀ α ∈ symplecticGroup (Fin g) ℚ, ∀ D, polynomial_ideal_point_set_condition D α →
    ∃ γ : GermExpressionBound g, has_normalized_inverse_data (f D) (exists_derivation_over_algebraic_extension γ.1 * α) := by
  obtain ⟨c₀, c0, red⟩ := fr.valuation_reduction_2 g
  obtain ⟨c, hc, determinant_product_equations_of_pos⟩ := fr.integral_polynomial_data_1 g c₀ c0
  refine ⟨_, (period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal g))).mul (((period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal g))).mul ((period_coordinate_list.Poly.const 1).mul
    (period_coordinate_list.Poly.analytic_at_matrix_of.mul (period_coordinate_list.Poly.const ⌈c⁻¹⌉₊)))).mul (.const 1)), fun α hα D hD => ?_⟩
  have e1 : ((I • 1 : WittCoordinateLift g).map im) = 1 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have e2 : ((I • 1 : WittCoordinateLift g).map re) = 0 := by ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
  have hi : (I • 1 : WittCoordinateLift g) ∈ exi_130 g := ⟨isSymm_one.smul I, e1 ▸ PosDef.one⟩
  obtain ⟨a1, -, a2⟩ := ((fr.hL2 g).2.2.2 α hα).2 _ hi
  obtain ⟨γ, hγ⟩ := red _ a1
  have s0 := ((fr.hL2 g).2.1 γ).1
  rw [(fr.hL2 g).1, ← a2 _ s0] at hγ
  have s1 := mul_mem s0 hα
  have s2 := ideal_point_mul_left_right hD γ.1 1
  rw [extension_map_one, mul_one] at s2
  refine ⟨γ, ?_⟩
  generalize exists_derivation_over_algebraic_extension γ.1 * α = A at *
  obtain ⟨padic_field_derivation, W, hW⟩ := ideal_point_mul_left_right s2 (J _ ℤ) (J _ ℤ)
  rw [map_symplectic_form_rat_1] at hW
  have tm : ∀ A B : upper_half_plane_relation g ℚ, toR (A * B) = toR A * toR B := fun A B => Matrix.map_mul (f := Rat.castHom ℝ)
  have spe_100 : finite_type_of_open_fiber_point (upper_half_plane_action A (I • 1)) = toR (J _ ℚ * A * J _ ℚ * (J _ ℚ * A * J _ ℚ)ᵀ) := by
    rw [finite_type_of_open_fiber_point, (((fr.hL2 g).2.2.2 A s1).2 _ hi).2.1, show complex_of_rooted_direction_system (I • 1 : WittCoordinateLift g) = J _ ℝ by simp [complex_of_rooted_direction_system, e1, e2, J],
      inv_eq_right_inv (B := toR A⁻¹) (by
        rw [← tm, mul_nonsing_inv _ (SymplecticGroup.symplectic_det s1)]; exact galois_equivariant_correspondence_growth.G.matrix_base_change_one), symplectic_block_bound s1,
      ← show toR (J _ ℚ) = J _ ℝ from galois_equivariant_correspondence_growth.G.base_change_symplectic_form g, ← tm, ← tm, ← tm]
    simp only [transpose_mul, J_transpose, mul_neg, neg_mul, neg_neg, mul_assoc]
    ext i j; simp [toR]
  obtain ⟨⟨-, tez_100, twm_100, -⟩, -⟩ := determinant_product_equations_of_pos _ hγ
  have analytic_tensor_entry := fun x => ((fr.coefficient_norm_4 g).1 _ hγ.1).2.2.1.diag_pos (i := x)
  rw [spe_100] at twm_100 analytic_tensor_entry
  have hA : A = J _ ℚ * (J _ ℚ * A * J _ ℚ) * J _ ℚ := by
    rw [← mul_assoc, ← mul_assoc, J_squared, mul_assoc, J_squared]; simp
  rw [hA]
  generalize J _ ℚ * A * J _ ℚ = N at *
  have analytic_bound_of_sum := normalized_inverse_of_scaled_bound (D := 1) one_pos (by simpa using matrix_condition_pow_zero (g := g))
  refine (analytic_bound_of_sum.mul fun x y => ?_).mul analytic_bound_of_sum
  have D1 : (0 : ℝ) < D := by exact_mod_cast padic_field_derivation
  have finite_prime_condition_of_max_valuation_diff : ∀ x, toR (N * Nᵀ) x x = ∑ y, (N x y : ℝ) ^ 2 := fun x => by simp [toR, Matrix.mul_apply, sq]
  have evr_100 : ∀ x, 1 ≤ (D : ℝ) ^ 2 * toR (N * Nᵀ) x x := fun x => by
    have integral_polynomial_hypothesis_of_aux_conditions : (D : ℝ) ^ 2 * toR (N * Nᵀ) x x = ((∑ y, W x y ^ 2 : ℤ) : ℝ) := by
      rw [finite_prime_condition_of_max_valuation_diff, Finset.mul_sum, Int.cast_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have : ((W x y : ℚ) : ℝ) = ((D * N x y : ℚ) : ℝ) := congrArg _ (congrFun₂ hW x y)
      push_cast at this ⊢
      rw [this, mul_pow]
    have := mul_pos (pow_pos D1 2) (analytic_tensor_entry x)
    rw [integral_polynomial_hypothesis_of_aux_conditions] at this ⊢
    exact_mod_cast this
  have blm_100 := fun x => (le_mul_of_one_le_right hc.le (evr_100 x)).trans ((mul_left_comm _ _ _).trans_le
    (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (twm_100 x x)) (sq_nonneg _)))
  have def_100 : c * (c * toR (N * Nᵀ) x x) ≤ (D : ℝ) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_abs_self _) hc.le).trans (twm_100 x x)) hc.le).trans ?_
    rcases x with i | i
    · exact (mul_inv_le_iff₀ (tez_100 (.inr i))).2 (blm_100 (.inr i))
    · exact (le_mul_inv_iff₀ (tez_100 (.inr i))).1 (blm_100 (.inl i))
  have par_102 := Finset.single_le_sum (f := fun y => (N x y : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ y)
  rw [← finite_prime_condition_of_max_valuation_diff] at par_102
  have auxiliary_height_bound : |(N x y : ℝ)| * c ≤ D := (abs_le_of_sq_le_sq' (by
    rw [mul_pow, sq_abs]; nlinarith [mul_le_mul_of_nonneg_left par_102 (sq_nonneg c)]) D1.le).2
  have polynomial_matrix_data_1 : |(N x y : ℝ)| ≤ D * ⌈c⁻¹⌉₊ :=
    ((le_mul_inv_iff₀ hc).2 auxiliary_height_bound).trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) D1.le)
  exact_mod_cast polynomial_matrix_data_1

theorem abs_half_shift_le {x x' y : ℚ} {K : ℕ} (h : |(x : ℝ) + x'| ≤ 1 / 2) (h' : |y| ≤ K) : |x' + x - 2⁻¹ * y| ≤ (1 + K : ℕ) := by
  rw [← Rat.cast_add, ← Rat.cast_abs, show (1 / 2 : ℝ) = ((1 / 2 : ℚ) : ℝ) by simp, Rat.cast_le, abs_le] at h
  rw [abs_le] at h' ⊢
  push_cast
  constructor <;> linarith [h.1, h.2, h'.1, h'.2]
theorem matrix_submodule_reduction : matrix_submodule_condition_32 := by
  rintro ⟨fr, -, -, ⟨m1, dot_product_singleton_words, -⟩, -⟩ g r
  obtain ⟨f, hf, H⟩ := exists_normalized_inverse_1 fr g
  obtain ⟨e, he⟩ := period_coordinate_list.Poly.analytic_at_matrix_of.mul ((hf.add (.const 1)).add (((period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal g))).mul
    ((period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal g) * (1 * 1))).mul hf)).add
      (.const (1 + Fintype.card (power_series_order_ideal g) * (Fintype.card (power_series_order_ideal g) * (1 * 1) * 1)))))
  refine ⟨e, fun α D hα hD => ?_⟩
  obtain ⟨a, ha, b, c, hc, rfl⟩ := (((dot_product_singleton_words g r).1 ℚ).1 α).1 hα
  obtain ⟨padic_field_derivation, X, x1, deformed_anticommutator⟩ := ideal_point_iff_exists_matrix_bound.1 hD
  obtain ⟨γ₀, h1⟩ := H a ha D (ideal_point_iff_exists_matrix_bound.2 ⟨padic_field_derivation, X, x1, ((block_matrix_bound_iff x1).1 deformed_anticommutator).1⟩)
  obtain ⟨b', h2⟩ : ∃ b' : is_admissible_matrix.is_projective_tensor_power g r ℤ, has_normalized_inverse_data 1 (b'.map Int.cast + exists_derivation_over_algebraic_extension γ₀.1 * b) :=
    ⟨of fun i j => -round ((exists_derivation_over_algebraic_extension γ₀.1 * b) i j), fun i j => by
      rw [Matrix.add_apply, map_apply, of_apply, Int.cast_neg, neg_add_eq_sub]
      exact (abs_sub_round _).trans (by norm_num)⟩
  obtain ⟨γ, hγ, c', h3, h4⟩ := (dot_product_singleton_words g r).2.2.2 γ₀ b' _ ((hc.add ((period_coordinate_list.transpose_bilinear_operation (m1 := m1) (v := b'.map Int.cast)
    (v' := exists_derivation_over_algebraic_extension γ₀.1 * b)).smul (2 : ℚ)⁻¹)).map (Rat.cast : ℚ → ℝ))
  refine ⟨γ, hγ, ?_⟩
  obtain ⟨-, Y, frame_residual, y⟩ := ideal_point_iff_exists_matrix_bound.1 (ideal_point_mul_left_right hD γ.1 1)
  rw [extension_map_one, mul_one] at y
  rw [h3, (((dot_product_singleton_words g r).1 ℚ).2.2 _ ((fr.hL2 g).2.1 γ₀).1 _ _).2.1, add_assoc] at y ⊢
  obtain ⟨mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := (block_matrix_bound_iff frame_residual).1 y
  have analytic_bound_of_sum := has_normalized_inverse_data.mul (A := _ᵀ) (fun i j => h2 j i) (normalized_inverse_of_scaled_bound (D := 1) one_pos (by simpa using matrix_condition_pow_zero (g := g)))
  have le := fun Z (h : Z ≤ _) => (Nat.mul_le_mul_left D h).trans (he D)
  have d1 := (mul_one D).symm.trans_le (le 1 (by omega))
  refine smod_iff_pow_dvd_sub.2 ⟨D, padic_field_derivation, d1, (block_matrix_bound_iff d1).2 ⟨(matrix_size_bound_of_normalized_inverse mixed_anticommutator_eq_scaled_delta h1).mono (le _ (by omega)), (matrix_size_bound_of_normalized_inverse y2 h2).mono (le _ (by omega)),
    (matrix_size_bound_of_normalized_inverse h_le_4472 fun i j => (abs_neg _).trans_le (analytic_bound_of_sum.mul h1 i j)).mono (le _ (le_add_left (Nat.le_add_right _ _))),
    (matrix_size_bound_of_normalized_inverse distinguished_value_2 fun i j => ?_).mono (le _ (le_add_left (Nat.le_add_left _ _)))⟩⟩
  exact abs_half_shift_le (h4 i j) (analytic_bound_of_sum.mul h2 i j)

theorem eq_of_transfer_invariant (number_field_polynomial_data_2 : upper_half_plane_action_laws) {T T' : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (h' : T' ∈ theta_coordinate_value_pow_four_transform g r) (e : transfer_invariant_valuation_predicate T = transfer_invariant_valuation_predicate T') : T = T' := by
  have om : ∀ T T' : WittCoordinateLift (g + r), derivation_to_triples T * stacked_period_matrix T' = T' - T := fun T T' => by
    rw [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
  have e1 : derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = -I • (derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T) := by
    rw [exists_homogeneous_of_bounded_polynomial, mul_fromCols, om, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  have e2 : derivation_to_triples T * transfer_invariant_valuation_predicate T = -I • derivation_to_triples T := by
    rw [transfer_invariant_valuation_predicate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e1, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ (number_field_polynomial_data_2 g r _ h).1.isUnit]
  have spe_100 : transfer_invariant_valuation_predicate T' * stacked_period_matrix T' = I • stacked_period_matrix T' := (((number_field_polynomial_data_2 g r _ h').2.1 _).2 rfl).1
  have finite_prime_condition_of_max_valuation_diff := Matrix.mul_assoc (derivation_to_triples T) (transfer_invariant_valuation_predicate T) (stacked_period_matrix T')
  rw [e2, e, spe_100, Matrix.smul_mul, Matrix.mul_smul, om, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at finite_prime_condition_of_max_valuation_diff
  exact (sub_eq_zero.1 (finite_prime_condition_of_max_valuation_diff.resolve_left fun k => I_ne_zero (by linear_combination -k / 2))).symm
theorem block_product_mul {R : Type} [CommRing R] (A B C D : upper_half_plane_relation (g + r) R) : sum_root_multiplicity_eq_degree A B * sum_root_multiplicity_eq_degree C D = sum_root_multiplicity_eq_degree (A * C) (B * D) := by
  simp only [sum_root_multiplicity_eq_degree, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
theorem matrix_pair_one_one {R : Type} [CommRing R] : sum_root_multiplicity_eq_degree (1 : upper_half_plane_relation (g + r) R) (1 : upper_half_plane_relation (g + r) R) = 1 := by
  simp only [sum_root_multiplicity_eq_degree, reindex_apply, fromBlocks_one, submatrix_one_equiv]
theorem map_matrix_pair {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (A B : upper_half_plane_relation (g + r) R) :
    (sum_root_multiplicity_eq_degree A B).map φ = sum_root_multiplicity_eq_degree (A.map φ) (B.map φ) := by
  rw [block_matrix_entry, block_matrix_entry, Matrix.map_add _ (map_add φ), map_matrix_up, map_matrix_up]
theorem projector_formulas_comp {α α' : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (h' : map_matrix_projector_formulas α') : map_matrix_projector_formulas (sum_root_multiplicity_eq_degree α α') := by
  have q : ∀ {g r : ℕ} {A : upper_half_plane_relation (g + r) ℚ}, (∀ j, A *ᵥ low ℚ g j = low ℚ g j) ↔ A * galois_equivariant_correspondence_growth.G.eventually_bounded_family_relation_of_mem_adjoin g r ℚ = galois_equivariant_correspondence_growth.G.eventually_bounded_family_relation_of_mem_adjoin g r ℚ := by
    intro g r A; simpa using galois_equivariant_correspondence_growth.G.transform_eq_iff_restriction_eq (A := A) (c := 1)
  have blo_104 : J (Fin ((g + g) + (r + r))) ℚ = sum_root_multiplicity_eq_degree (J _ ℚ) (J _ ℚ) := by
    rw [← mul_one (J (Fin ((g + g) + (r + r))) ℚ), ← matrix_pair_one_one, block_matrix_entry, block_matrix_entry, mul_add, mul_up_of_intertwines (commute_symplectic_form _), mul_up_of_intertwines (commute_symplectic_form _),
      mul_one]
  refine ⟨SymplecticGroup.mem_iff.2 ?_, q.2 ?_⟩
  · rw [blo_104, show (sum_root_multiplicity_eq_degree α α')ᵀ = sum_root_multiplicity_eq_degree αᵀ α'ᵀ by rw [block_matrix_entry, block_matrix_entry, transpose_add, transpose_up, transpose_up], block_product_mul, block_product_mul,
      SymplecticGroup.mem_iff.1 h.1, SymplecticGroup.mem_iff.1 h'.1]
  · conv_rhs => rw [← one_mul (galois_equivariant_correspondence_growth.G.eventually_bounded_family_relation_of_mem_adjoin _ _ ℚ), ← matrix_pair_one_one]
    simp only [block_matrix_entry, add_mul, integral_conjugation_bound (convex_parametrization_bool _), q.1 h.2, q.1 h'.2, one_mul]
theorem projector_formulas_mul {α β : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (h' : map_matrix_projector_formulas β) : map_matrix_projector_formulas (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩

theorem matrix_submodule_comparison : matrix_submodule_extension_condition := by
  rintro ⟨fr, -, -, ⟨m1, dot_product_singleton_words, ad_cube_apply_eq_ad_apply, number_field_polynomial_data_2, -, linear_independence_eq, -⟩, -⟩ card_budget_le exists_bounded_lattice_generators_1 g r
  obtain ⟨c, exists_bounded_lattice_generators_1⟩ := exists_bounded_lattice_generators_1 (g + g) (r + r)
  have k := period_coordinate_list.Poly.const (Fintype.card (power_series_order_ideal ((g + g) + (r + r))))
  have p := (period_coordinate_list.Poly.analytic_at_matrix_of.add (.const 2)).pow c
  obtain ⟨e, he⟩ := k.mul ((k.mul (p.mul .analytic_at_matrix_of)).mul (k.mul ((k.mul ((period_coordinate_list.Poly.const 1).mul p)).mul (.const 1))))
  refine ⟨e, fun α α' D 𝔲 Y T T' h h' ⟨padic_field_derivation, Z, int_109⟩ ⟨_, Z', hZ'⟩ _ ⟨𝔮, N, n1, power_growth_estimate_of_le_pow, ⟨δ, hδ, polynomial_bound_by_sixth_power⟩, eight_mul_sq_le_add_three_cube⟩ => ?_⟩
  have hμ := projector_formulas_comp h h'
  have h_loc_10896 := period_coordinate_list.is_unit_det_of_group_condition hμ
  have theta_coefficient_1 : ∀ {A : upper_half_plane_relation (g + r) ℚ}, map_matrix_projector_formulas A → is_admissible_matrix.toC A * (is_admissible_matrix.toC A)⁻¹ = 1 := fun {A} h =>
    mul_nonsing_inv _ ((Rat.castHom ℂ).map_det A ▸ (period_coordinate_list.is_unit_det_of_group_condition h).map (Rat.castHom ℂ))
  have act : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, ∀ T' ∈ theta_coordinate_value_pow_four_transform g r, upper_half_plane_action (sum_root_multiplicity_eq_degree α α') (polynomial_sum_bound T T') = polynomial_sum_bound (upper_half_plane_action α T) (upper_half_plane_action α' T') :=
    fun T a T' a' => by
      obtain ⟨evr_100, blm_100, -⟩ := (number_field_polynomial_data_2 g r T a).2.2.2 α h
      obtain ⟨def_100, par_102, -⟩ := (number_field_polynomial_data_2 g r T' a').2.2.2 α' h'
      have c1 := ((card_budget_le g r g r).1 _ _).1.2 ⟨a, a'⟩
      have c2 := ((card_budget_le g r g r).1 _ _).1.2 ⟨evr_100, def_100⟩
      obtain ⟨auxiliary_height_bound, polynomial_matrix_data_1, -⟩ := (number_field_polynomial_data_2 _ _ _ c1).2.2.2 _ hμ
      refine eq_of_transfer_invariant number_field_polynomial_data_2 auxiliary_height_bound c2 ?_
      rw [polynomial_matrix_data_1, ((card_budget_le g r g r).1 _ _).2.2 c1, ((card_budget_le g r g r).1 _ _).2.2 c2, blm_100, par_102,
        show is_admissible_matrix.toC (sum_root_multiplicity_eq_degree α α') = sum_root_multiplicity_eq_degree (is_admissible_matrix.toC α) (is_admissible_matrix.toC α') from map_matrix_pair (Rat.castHom ℂ) _ _,
        inv_eq_right_inv (B := sum_root_multiplicity_eq_degree (is_admissible_matrix.toC α)⁻¹ (is_admissible_matrix.toC α')⁻¹) (by rw [block_product_mul, theta_coefficient_1 h, theta_coefficient_1 h', matrix_pair_one_one]), block_product_mul, block_product_mul]
  obtain ⟨hT, hT'⟩ := ((card_budget_le g r g r).1 _ _).1.1 power_growth_estimate_of_le_pow.1
  obtain ⟨h_arg_4013, exists_alg_equiv_of_fixed_values⟩ := period_coordinate_list.exists_local_matrix_data_1 h_loc_10896 𝔮
  have exi_145 : polynomial_ideal_point_set_condition D (sum_root_multiplicity_eq_degree α α') := ⟨padic_field_derivation, sum_root_multiplicity_eq_degree Z Z', (map_matrix_pair (Int.castRingHom ℚ) _ _).trans (by
    erw [int_109, hZ']; rw [block_matrix_entry, block_matrix_entry, up_smul, up_smul, smul_add])⟩
  have hν := projector_formulas_mul hμ ((dot_product_singleton_words _ _).2.2.1 _ (galois_equivariant_correspondence_growth.G.admissible_inv hδ)).1
  obtain ⟨γ, hγ, cont_diff_at_smul_fderiv_apply⟩ := exists_bounded_lattice_generators_1 _ D hν (by simpa only [extension_map_one, one_mul] using ideal_point_mul_left_right exi_145 1 δ⁻¹.1)
  obtain ⟨E, inverse_matrix_relations, -, ib⟩ := smod_iff_pow_dvd_sub.1 (cont_diff_at_smul_fderiv_apply.mono (Nat.pow_le_pow_left (show D + 2 ≤ D + N + 2 by omega) c))
  refine ⟨h_arg_4013, (D + N + 2) ^ e, by push_cast; gcongr, act T hT T' hT' ▸ (((linear_independence_eq _ _ _ hμ).2.2.2 _ _ exists_alg_equiv_of_fixed_values).2.2 _ power_growth_estimate_of_le_pow.1).2.1 power_growth_estimate_of_le_pow,
    ⟨γ, hγ, fun A hA => ?_⟩, fun T₀ h0 T₁ h1 ad => ?_⟩
  · rw [← period_coordinate_list.conjugation_inverse_cancel h_loc_10896 A] at hA ⊢
    show period_coordinate_list.lie_expression_transform (sum_root_multiplicity_eq_degree α α') ((sum_root_multiplicity_eq_degree α α')⁻¹ * A * sum_root_multiplicity_eq_degree α α') ∈ _
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (polynomial_bound_by_sixth_power ((exists_alg_equiv_of_fixed_values _).2 hA)))
    rintro A ⟨a1, B, a2, a3⟩
    show sum_root_multiplicity_eq_degree α α' * A * (sum_root_multiplicity_eq_degree α α')⁻¹ ∈ Submodule.span ℚ _
    have decode_assignment : (E : ℚ) ≠ 0 := Nat.cast_ne_zero.2 inverse_matrix_relations.ne'
    refine (Submodule.smul_mem_iff _ (mul_ne_zero decode_assignment decode_assignment)).1 (Submodule.subset_span ⟨h_arg_4013.smul_mem _ ((exists_alg_equiv_of_fixed_values A).1 a1), ?_⟩)
    obtain ⟨B', evr_100, blm_100⟩ := ((ib.mul (period_coordinate_list.rational_matrix_size_bound.mono ⟨B, a2, a3⟩ (Nat.le_add_left N D))).mul
      ((matrix_condition_pow_zero.mul ib.trdeg_of_independent_coordinate_polynomials).mul matrix_condition_pow_zero).exi_106).mono (he (D + N))
    refine ⟨B', evr_100, blm_100.trans ?_⟩
    have h_loc_20604 := period_coordinate_list.is_unit_det_of_group_condition ((dot_product_singleton_words _ _).2.2.1 _ hδ).1
    rw [transpose_smul, mul_smul_comm, smul_mul_assoc (E : ℚ) (J _ ℚ * _), ← smul_neg,
      ← symplectic_block_bound (projector_formulas_mul ((dot_product_singleton_words _ _).2.2.1 _ hγ).1 hν).1, Matrix.mul_inv_rev, Matrix.mul_inv_rev, period_coordinate_list.inverse_matrix_mul_self, period_coordinate_list.inverse_matrix_mul_self, inv_inv,
      ← period_coordinate_list.inverse_matrix_mul_self δ]
    show _ = _ * ((E * E : ℚ) • (sum_root_multiplicity_eq_degree α α' * A * (sum_root_multiplicity_eq_degree α α')⁻¹)) * _
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc, nonsing_inv_mul_cancel_left _ _ h_loc_20604]
  · rw [← (((linear_independence_eq _ _ _ h).2.2.2 _ _ ((linear_independence_eq _ _ _ h).2.1 𝔲)).2.2 T hT).2.2.1] at h0
    obtain ⟨T₀, h0, rfl⟩ := h0
    obtain ⟨evr_100, -, blm_100⟩ := (number_field_polynomial_data_2 g r T₁ h1).2.2.2 _ (linear_independence_eq _ _ _ h').1
    have def_100 := blm_100 _ h'
    rw [mul_nonsing_inv _ (period_coordinate_list.is_unit_det_of_group_condition h'), ((fr.hL2 _).2.2.1 _).1] at def_100
    rw [def_100, ← (((linear_independence_eq _ _ _ h').2.2.2 _ _ ((linear_independence_eq _ _ _ h').2.2.1 𝔲 T' hT')).2.2 T' hT').2.2.1]
    refine ⟨_, eight_mul_sq_le_add_three_cube T₀ h0 _ evr_100 ?_, rfl⟩
    have par_102 := (((linear_independence_eq _ _ _ (linear_independence_eq _ _ _ hμ).1).2.2.2 _ _ (period_coordinate_list.rational_and_local_matrix_data_symm h_loc_10896 exists_alg_equiv_of_fixed_values)).2.2 _ ad.1).2.1 ad
    rwa [def_100, ← act _ h0.1 _ evr_100, ← ((number_field_polynomial_data_2 _ _ _ (((card_budget_le g r g r).1 _ _).1.2 ⟨h0.1, evr_100⟩)).2.2.2 _ hμ).2.2 _ (linear_independence_eq _ _ _ hμ).1,
      nonsing_inv_mul _ h_loc_10896, ((fr.hL2 _).2.2.1 _).1] at par_102

end is_admissible_matrix.PointedDifferentialAlgebra
