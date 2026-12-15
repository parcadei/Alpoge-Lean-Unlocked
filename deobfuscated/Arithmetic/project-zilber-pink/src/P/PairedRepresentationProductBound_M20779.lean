import P.ExistsIntermediateFieldDescent_M45589
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem normalizer_sup_subset (algebra_identity_eq_1 : annihilator_analytic_extension_condition) {𝔫 𝔪 : Lie (g + r)} {T : WittCoordinateLift (g + r)} (a : is_admissible_matrix.lie_subspace_compatible 𝔫 T) (b : is_admissible_matrix.lie_subspace_compatible 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔫 T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T) : is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses (𝔫 ⊔ 𝔪) T ⊆ is_admissible_matrix.analytic_sequence_of_auxiliary_hypotheses 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (algebra_identity_eq_1 g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((algebra_identity_eq_1 g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem commutator_mem_complex_span {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : upper_half_plane_relation g ℂ} (y : Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔞)
    (z : Z ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔟) : Y * Z - Z * Y ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔟 :=
  commutator_mem_extension (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem exists_lie_comap {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔠 ↔ up f x ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨lie_of_predicate (fun x => up f x ∈ 𝔩) (by rw [up_zero]; exact zero_mem _) (fun x y a b => by rw [frobenius_scaling_estimate]; exact add_mem a b)
      (fun c x a => by rw [up_smul]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [up_sub, ← up_mul_1 hf, ← up_mul_1 hf]; exact ad_mem_of_mem_derivation_residue a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [mem_complexification_iff, hc, map_up_matrix]⟩
theorem zero_on_embedded_indices {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : lie_index_condition f 𝔫) {n : upper_half_plane_relation (g + r) ℂ} (h : n ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [transpose_inclusion_mul] at b
    rw [mul_selection_matrix] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem up_zero_of_disjoint {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : upper_half_plane_relation g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (exi_102 R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, transpose_mul_eq_zero d]
  have b : up f A * exi_102 R h = 0 := by simp [up, Matrix.mul_assoc, transpose_mul_eq_zero fun x y => (d y x).symm]
  rw [transpose_inclusion_mul] at a
  rw [mul_selection_matrix] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem paired_representation_product_bound {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : upper_half_plane_relation g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (exi_102 R f)ᵀ * (X * exi_102 R h) = 0 := by rw [mul_selection_matrix, transpose_inclusion_mul]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (exi_102 R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem block_restriction_congruence (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : lie_index_condition (Fin.castAdd g₁) 𝔫) {W : WittCoordinateLift ((g₀ + g₁) + r)}
    (mem_sup_multiples_iff : W ∈ theta_coordinate_value_pow_four_transform (g₀ + g₁) r) {A : upper_half_plane_relation (g₀ + r) ℂ} (n : transfer_invariant_valuation_predicate W - up (ih r (Fin.castAdd g₁)) A ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔫) :
    complex_of_rooted_direction_system (local_component_lifting W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * complex_of_rooted_direction_system (local_component_lifting W) := by
  obtain ⟨v, S, -, e, -⟩ := exists_symmetric_transfer E mem_sup_multiples_iff
  have pu : ∀ x y, transfer_invariant_valuation_predicate W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      complex_of_rooted_direction_system (local_component_lifting W) x y := fun x y => congrFun (congrFun
    ((congrArg algebraic_descent_of_valuation_tests e).trans ((E.scaled_det_eq_of_mem_span.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := up_zero_of_disjoint (cast_add_ne_extended_index (r := r) fun (x : Fin g₁) (y : Fin g₀) => (zmod_cast_ne_of_lt_seven y x).symm) A
  have z : ∀ x y, complex_of_rooted_direction_system (local_component_lifting W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      complex_of_rooted_direction_system (local_component_lifting W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := zero_on_embedded_indices nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have mixed_anticommutator_eq_scaled_delta := paired_representation_product_bound fun x y => (z x y).1
  have y2 := paired_representation_product_bound fun x y => (z y x).2
  have o := eq_sub_of_add_eq (sum_embedded_identities (R := ℝ) g₀ g₁)
  rw [o] at mixed_anticommutator_eq_scaled_delta y2
  linear_combination (norm := noncomm_ring) mixed_anticommutator_eq_scaled_delta - y2

theorem matrix_submodule_property_3 : matrix_span_condition_1 := by
  intro E algebra_identity_eq_1 card_budget_le _ hD g₀ g₁ r T₀ h_loc_7208 T₁ T₁' N Y 𝔨 B h_loc_10035 B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := inj_of_index_embedding (r := r) hf
  have core_condition_22 := E.scaled_det_eq_of_mem_span.2.2.2.2.1
  have homogeneous_relation_matrix := ((card_budget_le g₀ r g₀ r).1 h_loc_7208 T₀).1.1 ad.1
  have nil := lie_index_condition_of_disjoint E t.1 hh zmod_cast_ne_of_lt_seven
  have base : ∀ X₀ ∈ theta_coordinate_value_pow_four_transform g₀ r, ∀ X₁ ∈ theta_coordinate_value_pow_four_transform g₁ r, transfer_invariant_valuation_predicate (derivative_transformed_section X₀ X₁) - up (ih r (Fin.castAdd g₁)) (transfer_invariant_valuation_predicate X₀) =
      up (ih r (Fin.natAdd g₀)) (transfer_invariant_valuation_predicate X₁ - I • is_admissible_matrix.toC (quotient_curve_label g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, up_sub, up_smul, ← complexify_up, quotient_curve_label, quotient_curve_label, embed_block_matrix, up_zero, Matrix.mul_zero]
    abel
  have nonarchimedean_sum_le_one_mul := (mem_pushforward_iff_exists_lift (inj_of_index_embedding hh)).2 ⟨_, up_mem_complex_span E t.1 a, base _ homogeneous_relation_matrix.2 _ a.1⟩
  have na' := (mem_pushforward_iff_exists_lift (inj_of_index_embedding hh)).2 ⟨_, up_mem_complex_span E t'.1 a', base _ homogeneous_relation_matrix.1 _ a'.1⟩
  have map_tensor_action_1 := ((hD g₀ g₁ r).1 _ homogeneous_relation_matrix.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ homogeneous_relation_matrix.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : WittCoordinateLift (G + r)}, X ∈ theta_coordinate_value_pow_four_transform G r → X' ∈ theta_coordinate_value_pow_four_transform G r →
      polynomial_sum_bound X X' ∈ theta_coordinate_value_pow_four_transform _ _ ∧ transfer_invariant_valuation_predicate (polynomial_sum_bound X X') = sum_root_multiplicity_eq_degree (transfer_invariant_valuation_predicate X) (transfer_invariant_valuation_predicate X') := fun x y =>
    ⟨((card_budget_le _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((card_budget_le _ r _ r).1 _ _).2.2 (((card_budget_le _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, cartier_operator_of_perfect_field⟩ := polynomial_expression_reindex hf nil (lie_index_condition_of_disjoint E t'.1 hh zmod_cast_ne_of_lt_seven) ad.2.1 (homogeneous_bound_prod_pow sz (Nat.le_add_left N₀ N))
    (finite_index_span_condition_mono (finite_index_span_lie_pushforward (inj_of_index_embedding hh) (finite_index_span_of_submodule_condition E t)) (Nat.le_add_right N N₀))
    (finite_index_span_condition_mono (finite_index_span_lie_pushforward (inj_of_index_embedding hh) (finite_index_span_of_submodule_condition E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' map_tensor_action_1).1, par, (gb ma' map_tensor_action_1).2 ▸ (cartier_operator_of_perfect_field _ _).2
    ⟨_, _, (gb homogeneous_relation_matrix.1 homogeneous_relation_matrix.2).2 ▸ ad.2.2, na', nonarchimedean_sum_le_one_mul⟩⟩, z, fun U ⟨mU, hU⟩ W mem_sup_multiples_iff add_lt_of_lt_1 => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (cartier_operator_of_perfect_field _ _).1 ((gb mU mem_sup_multiples_iff).2 ▸ add_lt_of_lt_1.2.2)
  have auxiliary_polynomial_substitution_1 := orthogonal_splitting_sup hu t.1.2.1
  have h_loc_24651 : bounded_doubled_coordinates g₀ L ≤ bounded_doubled_coordinates g₀ (𝔲 ⊔ L) := fun _ x =>
    ((exists_generated_affine_relation E).1 x).elim fun S s => (exists_generated_affine_relation E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, h_loc_13807⟩ : ∃ X' ∈ theta_coordinate_value_pow_four_transform g₀ r, transfer_invariant_valuation_predicate X' = A' ∧ transfer_invariant_valuation_predicate X' - transfer_invariant_valuation_predicate h_loc_7208 ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (exists_block_representation_1 E).1 hU
    have x : A' - transfer_invariant_valuation_predicate h_loc_7208 ∈ is_admissible_matrix.exists_uniform_bound_of_small_sq_integral (bounded_doubled_coordinates g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((exists_block_representation_1 E (g := g₀)).2 ⟨S, extend_matrix_subspace_mono le_sup_left s, rfl⟩)
        (mem_complexification_mono h_loc_24651 (descent_mem_subspace E t'.1 hh zmod_cast_ne_of_lt_seven (sub_mem na' n')))
      have e' := congrArg (exi_145 (ih r (Fin.castAdd g₁))) e
      rw [descent_transpose_action, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, descent_up hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (exists_block_representation_1 E).1 x
    obtain ⟨X', y, w⟩ := specialize_of_kernel_inclusion E homogeneous_relation_matrix.1 (symmetric_of_mem_extended_subspace auxiliary_polynomial_substitution_1 s')
    have : transfer_invariant_valuation_predicate X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, mem_span_variables_of_constant_coeff_zero, rfl⟩ : ∃ X ∈ theta_coordinate_value_pow_four_transform g₀ r, transfer_invariant_valuation_predicate X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W mem_sup_multiples_iff (block_restriction_congruence E nil mem_sup_multiples_iff n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := exists_symmetric_transfer E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (exists_block_representation_1 E).1 (descent_mem_subspace E t.1 hh zmod_cast_ne_of_lt_seven n)
    obtain ⟨X, x, w⟩ := specialize_of_kernel_inclusion E x₀ (s₁.sub (symmetric_of_mem_extended_subspace t.1.2.1 s₂))
    have spe_100 := congrArg (exi_145 (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, evaluation_descent zmod_cast_ne_of_lt_seven] at spe_100
    rw [map_sub, descent_up hi] at e₂ spe_100
    refine ⟨X, x, w.trans ?_⟩
    have := has_complexity_bound_subring (0 : ℂ) 0 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g₀ r ℂ) 0 S₁ S₂ E.scaled_det_eq_of_mem_span.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← spe_100]
    abel
  have h_loc_23815 := (fib X' ⟨mX', h_loc_13807⟩ X mem_span_variables_of_constant_coeff_zero ⟨(gb mX' mem_span_variables_of_constant_coeff_zero).1, ad.2.1, (gb mX' mem_span_variables_of_constant_coeff_zero).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, projection_eq_of_bracket_eq_zero⟩ := (core_condition_22 g₀ r).2.2 T₀ homogeneous_relation_matrix.2
  obtain ⟨bracket_quadratic_form_le, -, definable_formula_exists_arrays, eva_104, -, definable_exists_finite_coefficient_data⟩ := (core_condition_22 _ r).2.2 _ map_tensor_action_1
  have exists_factorial_unit_bound : ∀ x ∈ lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), rational_block_condition x := fun x y => galois_equivariant_correspondence_growth.G.theta_elimination_iff.2 ⟨0, (nil x y).1⟩
  have exists_spanning_field_generators : is_admissible_matrix.lie_subspace_compatible (lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (derivative_transformed_section T₀ T₁) := ⟨map_tensor_action_1, exists_factorial_unit_bound, fun x y => by
    have := add_mem (commutator_mem_complex_span (commutator_mem_of_pushforward hf nil p1.2.1) ((mem_pushforward_iff_exists_lift hi).2 ⟨_, p1.2.2, rfl⟩) (base_change_mem_complex_lie y))
      (commutator_mem_complex_span (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) nonarchimedean_sum_le_one_mul (base_change_mem_complex_lie y))
    convert this using 1
    noncomm_ring⟩
  have map_partial_sum : ∀ S : IteratedIdealBounds r ℚ, up (ih r (Fin.castAdd g₁)) (bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g₀ r ℚ) S) = bounded_aeval_of_common_denominator 0 0 0 S := fun S => by
    rw [embed_block_matrix, up_zero, Matrix.mul_zero]
  refine normalizer_sup_subset algebra_identity_eq_1 exists_spanning_field_generators (definable_formula_exists_arrays _ (definable_exists_finite_coefficient_data 𝔲 hu).1).1 (sup_le ((eva_104 _ exists_factorial_unit_bound).1 exists_spanning_field_generators) fun x y => mem_normalizer_iff_commutator.2 ?_)
    (fun x y => ⟨y.1, mem_complexification_mono le_sup_left (ins y).2⟩) ⟨mem_sup_multiples_iff, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (exists_generated_affine_relation E).1 y
    exact commutator_mem_of_pushforward hf nil (projection_eq_of_bracket_eq_zero 𝔲 hu).2.1.2.1 _ ((mem_lie_pushforward_iff hi).2 ⟨_, (exists_generated_affine_relation E).2 ⟨S, s, rfl⟩, (map_partial_sum S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := exists_lie_comap hi (lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ witt_lie_lift 𝔲 (derivative_transformed_section T₀ T₁))
  have l1 : lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ witt_lie_lift 𝔲 (derivative_transformed_section T₀ T₁) := le_sup_left
  have exists_square_decomposition_of_quartic : witt_lie_lift 𝔲 (derivative_transformed_section T₀ T₁) ≤ lie_pushforward (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have exi_119 : bounded_doubled_coordinates (g₀ + g₁) 𝔲 ≤ witt_lie_lift 𝔲 (derivative_transformed_section T₀ T₁) := le_sup_right
  have le : witt_lie_lift (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (mem_complexification_mono exists_square_decomposition_of_quartic (definable_exists_finite_coefficient_data 𝔲 hu).1.2.2) (mem_complexification_mono l1 nonarchimedean_sum_le_one_mul)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (exists_generated_affine_relation E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := block_matrix_add (0 : ℚ) 0 0 0 (0 : is_admissible_matrix.is_projective_tensor_power (g₀ + g₁) r ℚ) 0 S S' E.scaled_det_eq_of_mem_span.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [map_partial_sum, ← this]
    exact add_mem (exists_square_decomposition_of_quartic (exi_119 ((exists_generated_affine_relation E).2 ⟨S, s, rfl⟩))) (l1
      ((mem_lie_pushforward_iff (inj_of_index_embedding hh)).2 ⟨_, (mem_zero_block_iff E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [embed_block_matrix, up_zero, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (mem_complexification_mono le h_loc_23815)) (mem_complexification_mono l1 (sub_mem n nonarchimedean_sum_le_one_mul))
  convert this using 1
  rw [up_sub]
  abel
end is_admissible_matrix.PointedDifferentialAlgebra
