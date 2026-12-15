import P.PowLeSpanBoundedMonomials_M70442
import P.ComplexMatrixHypotheses_M44436

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PolynomialMethods.X
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.finitary_prime_condition.ArithmeticRepresentations
open Matrix NumberField Finset
open W (aeval_eq_zero_iff_of_prime_relation bounded_presentation_embedding)
open indexed_polynomial_row (coordinate_set_bound)
variable {D D' : IsHypersurfacePresentation} {i : GeneratedFunctionAlgebra D D'} {c q c₁ C C' q₁ : ℕ} {s : AbelianUniformizationData_1 i c q} {τ : LocalModelCompatibility s}
set_option maxHeartbeats 800000 in
def norm_sq_mul_pow_le_sum_of_squares {X : Prop} {α : Type} {P : α → Prop} (_ : X → ∃ a, P a) := P
def norm_mul_pow_le_of_norm_le {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
def even_theta_size_condition_1 [PolynomialMethods.T.Sc] [PolynomialMethods.T.Sized_1 IsHypersurfacePresentation] (S : DerivationEmbeddingInvariance) : Prop := ∀ D D' : IsHypersurfacePresentation, polynomial_differentiation_condition_1.has_valuation_pullback_bounds D → PolynomialMethods.T.determinant_product_equations ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 8) PolynomialMethods.T.WeightedIrreducibilityBounds fun c₁ : ℕ =>
  ∀ bounded_weighted_family_estimate r z, norm_mul_pow_le_of_norm_le (fun h : polynomial_differentiation_condition_1.even_theta_size_condition S ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D h.2 c₁) bounded_weighted_family_estimate r z → PolynomialMethods.T.determinant_product_equations ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 8) PolynomialMethods.T.WeightedIrreducibilityBounds fun n : ℕ =>
    ∀ j : ℕ, PolynomialMethods.T.determinant_product_equations ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 8) PolynomialMethods.T.WeightedIrreducibilityBounds
      (norm_sq_mul_pow_le_sum_of_squares fun h : norm_sq_mul_pow_le_sum_of_squares (fun h : indexed_polynomial_row.bounded_hypersurface_condition_2 ∧ polynomial_differentiation_condition_1.has_valuation_pullback_bounds D => h.1 D D' h.2) n => h j)
theorem matrix_condition_of_polynomial_field [PolynomialMethods.T.Sc] [PolynomialMethods.T.Sized_1 IsHypersurfacePresentation] [ReductionBounds] : ∀ S, T.hypersurface_size_condition_2 → T.sized_field_extension_condition → T.sized_field_height_bound → scale_step_realization → T.scalar_field_extension_condition → signed_level_valuation_size → T.hypersurface_field_condition_1 → T.scalar_field_descent_condition → T.local_coordinate_bound_of_large_subset → T.polynomial_scale_condition → even_theta_size_condition_1 S := by
  intro S exists_injective_matrix_extension h_arg_7298 modular_condition_of_integrality matrix_specialization_of_nonzero_coord finite_condition_of_coefficients set ordered_family_iso_of_conjugate_lattice modular_condition_of_local_coordinates eventually_mem_span_over_subring exists_local_derivation_coordinates D D' cr
  have h_loc_14320 : W.valuative_differential_condition D := let ⟨_, _, _, _, _, _, _, _, h⟩ := cr; h.cut.exists_limit_polynomial_system.1
  obtain ⟨a₁, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension D D' h_loc_14320
  obtain ⟨a₂, h_arg_7298⟩ := h_arg_7298 D D'
  obtain ⟨a₃, ordered_family_iso_of_conjugate_lattice⟩ := ordered_family_iso_of_conjugate_lattice D D'
  obtain ⟨c, hc⟩ : ∃ c, c = a₁ + a₂ + a₃ := ⟨_, rfl⟩
  have h_loc_10424 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model hc.le
  obtain ⟨n, BoundedProjectionData, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension c (by omega) (20 * c ^ 6)
  obtain ⟨OrthogonalParitySystem, h_arg_7298⟩ := h_arg_7298 c (by omega)
  obtain ⟨C₃, ordered_family_iso_of_conjugate_lattice⟩ := ordered_family_iso_of_conjugate_lattice c (by omega)
  obtain ⟨c₁, b₁, modular_condition_of_integrality⟩ := modular_condition_of_integrality D D' c n
  obtain ⟨b₂, modular_condition_of_local_coordinates⟩ := modular_condition_of_local_coordinates C₃ c c₁
  obtain ⟨b₃, eventually_mem_span_over_subring⟩ := eventually_mem_span_over_subring c c₁
  obtain ⟨C', modular_condition_of_integrality⟩ := modular_condition_of_integrality (b₁ + b₂ + b₃) (by omega)
  obtain ⟨k₁, modular_condition_of_local_coordinates⟩ := modular_condition_of_local_coordinates (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨k₂, eventually_mem_span_over_subring⟩ := eventually_mem_span_over_subring (b₁ + b₂ + b₃) C' (by omega)
  obtain ⟨coeff_add_2, finite_condition_of_coefficients⟩ := finite_condition_of_coefficients c₁
  have h_loc_12354 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds c) (Nat.mul (Nat.pow 1000 1) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_21400 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds n) (Nat.mul (Nat.pow 1000 2) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_19783 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds BoundedProjectionData) (Nat.mul (Nat.pow 1000 3) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_15449 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds OrthogonalParitySystem) (Nat.mul (Nat.pow 1000 4) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_10872 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds C₃) (Nat.mul (Nat.pow 1000 5) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_15805 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds c₁) (Nat.mul (Nat.pow 1000 6) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_13033 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds b₁) (Nat.mul (Nat.pow 1000 7) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_19680 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds b₂) (Nat.mul (Nat.pow 1000 8) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_19011 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds b₃) (Nat.mul (Nat.pow 1000 9) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_20797 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds C') (Nat.mul (Nat.pow 1000 10) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_13398 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds k₁) (Nat.mul (Nat.pow 1000 11) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_23467 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds k₂) (Nat.mul (Nat.pow 1000 12) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_16814 : PolynomialMethods.T.EtaleSolution ((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')) (PolynomialMethods.T.WeightedIrreducibilityBounds coeff_add_2) (Nat.mul (Nat.pow 1000 13) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  refine ⟨c₁, fun bounded_weighted_family_estimate r z exists_rational_intertwiner_of_weight_vanishing => ?_⟩
  refine ⟨n + c₁, fun j => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = k₁ + k₂ + 9 * c₁ ^ 2 + 4 := ⟨_, rfl⟩
  have h_loc_17086 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model hk.le
  obtain ⟨e₃, h₃⟩ : ∃ e, e = (7 * bounded_weighted_family_estimate + 1 + 1) * coeff_add_2 := ⟨_, rfl⟩
  have h_loc_22530 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model h₃.le
  obtain ⟨e₄, h₄⟩ : ∃ e, e = 1 + e₃ + C' + k * j + k := ⟨_, rfl⟩
  have h_loc_12002 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model h₄.le
  obtain ⟨e₅, h₅⟩ : ∃ e, e = (BoundedProjectionData + (C' + e₄)) * OrthogonalParitySystem * 3 := ⟨_, rfl⟩
  have h_loc_13961 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model h₅.le
  obtain ⟨cd, exists_local_derivation_coordinates⟩ := exists_local_derivation_coordinates e₅
  obtain ⟨e₆, h₆⟩ : ∃ e, e = ((BoundedProjectionData + 1 + 1) * C' + 1 + 1) * e₅ + cd * cd := ⟨_, rfl⟩
  have h_loc_12857 := PolynomialMethods.T.EtaleSolution.transfer_definable_iff_from_distinguished_model h₆.le
  have h_loc_24051 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds k) (Nat.mul (Nat.pow 1000 15) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_20018 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds e₃) (Nat.mul (Nat.pow 1000 16) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_7733 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds e₄) (Nat.mul (Nat.pow 1000 17) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_2497 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds e₅) (Nat.mul (Nat.pow 1000 18) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_4900 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds cd) (Nat.mul (Nat.pow 1000 19) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  have h_loc_10953 : PolynomialMethods.T.EtaleSolution ((((PolynomialMethods.T.WeightedIrreducibilityBounds D).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds D')).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds bounded_weighted_family_estimate)).eve_100 (PolynomialMethods.T.WeightedIrreducibilityBounds j)) (PolynomialMethods.T.WeightedIrreducibilityBounds e₆) (Nat.mul (Nat.pow 1000 20) (PolynomialMethods.T.arithmetic_function_family_of_intertwining 7)) := inferInstance
  refine ⟨e₆ + BoundedProjectionData + BoundedProjectionData * OrthogonalParitySystem + 3, fun y y' U U' t B β e e' ψ P gp ex exi_145 exists_ring_maps_with_nilpotent_images => ?_⟩
  obtain ⟨K, h_loc_12618, shifted_commutator_sandwich_eq_zero, mul_106, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension P
  refine ⟨K, h_loc_12618, by omega, fun p E x 𝔱 δ pp hP tor transfer_invariant_valuation_predicate => ?_⟩
  obtain ⟨transform_generated_degree, exists_injective_matrix_extension⟩ := exists_injective_matrix_extension y U t E x 𝔱 δ hP tor
  refine ⟨transform_generated_degree.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))),
    fun p' x' h_arg_1795 δ' N h_loc_7498 _ curve_point_vanishing_of_fiber_hypotheses exists_stabilizer_fixing_embeddings h_loc_20146 ir hN => ?_⟩
  obtain ⟨q, hq, ⟨s⟩⟩ := exists_injective_matrix_extension y' U' B β e e' ψ p p' x' h_arg_1795 δ' N gp ex exi_145 exists_ring_maps_with_nilpotent_images pp h_loc_7498 curve_point_vanishing_of_fiber_hypotheses transfer_invariant_valuation_predicate exists_stabilizer_fixing_embeddings h_loc_20146 ir hN
  have is_compatible_lie_extension : 0 < N := hN.1.1
  obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
  rw [← hW] at hq ⊢
  have polynomial_differentiation_condition_1 : 2 ≤ W := by omega
  rcases h_arg_7298 _ q s with h | ⟨τ₀, h⟩
  · exact Or.inl (h.trans ((pow_le_span_bounded_monomials hq _).trans (Nat.pow_le_pow_right (by omega) (by omega))))
  obtain ⟨τ, q₁, hq₁, h', ⟨κ⟩⟩ := modular_condition_of_integrality _ q s τ₀ shifted_commutator_sandwich_eq_zero
  replace h : N ≤ _ := h.trans (Nat.pow_le_pow_left (Nat.mul_le_mul hq h') _)
  have coordinate_linear_map_2 : τ.N ≤ N := Nat.le_of_dvd is_compatible_lie_extension (prod_prime_pow_dvd _ _ fun l m => (τ.pl l m).2.2.1)
  have adjoint_relation_of_local_coordinates : 0 < N.divisors.card := card_pos.2 ⟨1, Nat.one_mem_divisors.2 is_compatible_lie_extension.ne'⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (q₁ + W) * N.divisors.card * (Nat.log 2 N + 1) := ⟨_, rfl⟩
  have u1 : (q₁ + W) * N.divisors.card ≤ u := hu ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have mem_subfield_of_algebraic_sequence : q₁ + W ≤ u := (Nat.le_mul_of_pos_right _ adjoint_relation_of_local_coordinates).trans u1
  have u0 : 0 < u := by omega
  have up : ∀ {a b x}, x ≤ u → a ≤ b → x ^ a ≤ u ^ b := fun h l => (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right u0 l)
  by_cases exi_138 : τ.N ≤ u ^ e₄
  · left
    have h1 : N ^ 3 ≤ u ^ e₅ := h₅ ▸ pow_le_span_bounded_monomials (h.trans (pow_le_span_bounded_monomials (by
      rw [pow_add, pow_add]
      exact Nat.mul_le_mul (up (by omega) le_rfl) (Nat.mul_le_mul (up (by omega) le_rfl) exi_138)) _)) 3
    have h2 := (exists_local_derivation_coordinates (2 ^ Nat.log 2 N) (by positivity)).1
    rw [Nat.divisors_prime_pow Nat.prime_two, card_map, card_range] at h2
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (pow_le_span_bounded_monomials (add_le_pow_add_succ_1 polynomial_differentiation_condition_1 (hq₁.trans (pow_le_span_bounded_monomials (add_le_pow_add_succ_1 polynomial_differentiation_condition_1 hq
      (polynomial_differentiation_condition_1.trans_eq (pow_one W).symm)) _)) (pow_one W).ge) e₅) (exists_local_derivation_coordinates N is_compatible_lie_extension).1)
      (h2.trans (Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 is_compatible_lie_extension.ne')))
    rw [← mul_pow, ← mul_pow, ← hu] at h3
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) (by omega : e₆ ≤ _))
    rw [h₆, pow_add]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (truncated_cubic_coefficient_le polynomial_differentiation_condition_1 _))
    refine Nat.le_of_mul_le_mul_right (c := N * N) ?_ (by positivity)
    linarith
  right
  replace exi_138 := not_le.1 exi_138
  obtain ⟨lv, matrix_directional_derivative, R, R', r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds⟩ := matrix_specialization_of_nonzero_coord _ _ _ _ κ.g
  obtain ⟨𝒢, g1, g2⟩ := modular_condition_of_local_coordinates _ _ _ _ s τ q₁ κ
  obtain ⟨field_absolute_value, adjoin_image_eq_top_of_base_change⟩ := local_exponent_sum_sub_correction κ
  have n1 : κ.D₁.n ≤ c₁ := le_trans (Nat.le_add_right _ _) κ.num.2.1
  have lie_word_functional_list : κ.M ≤ N ^ 3 := (Nat.le_of_dvd (mul_pos (pow_pos κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 _) (pow_pos (by omega) _)) κ.num.2.2.2.2).trans (by
    rw [pow_succ' N 2]
    exact Nat.mul_le_mul ((up (by omega) (by omega)).trans (exi_138.le.trans coordinate_linear_map_2)) (Nat.pow_le_pow_left coordinate_linear_map_2 2))
  have eval_eq_zero_of_aeval_eq_zero_of_indep := κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1
  obtain ⟨⟨w, emb, -⟩, -⟩ := exists_rational_intertwiner_of_weight_vanishing κ.D₁ (finite_type_countable_fibre_relations ℚ κ.b.ι) (q₁ + 3) 3 κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.1 n1 ⟨let ⟨a, a0, a1, a2⟩ := eval_eq_zero_of_aeval_eq_zero_of_indep.1; ⟨a, a0, by omega, a2⟩,
    eval_eq_zero_of_aeval_eq_zero_of_indep.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1, eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.1.trans (by push_cast; omega), eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.2.2⟩ three_pos dvd_rfl (by omega)
  have AnalyticPolynomials_1 : u ≤ u ^ k := (pow_one u).ge.trans (up le_rfl (by omega))
  have eta_100 : ∀ m : ℕ, m ≤ 2 * N ^ (9 * c₁ ^ 2 + 3) → Real.log m ≤ (u ^ k : ℕ) := fun m h => hu ▸
    log_le_pow_of_le_twice_pow (le_trans (by omega) (Nat.le_mul_of_pos_right _ adjoint_relation_of_local_coordinates)) (by omega) h
  have := Nat.pow_le_pow_left n1 2
  refine ⟨κ.D₁, κ.g.Γ, κ.M, κ.b.trdeg_of_independent_coordinate_polynomials R, 𝒢, u ^ k, (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃, _, set _ _ _ _ _ κ.b s.mul_ad_eq_zero_of_weights.1.fa.2.2.1 _ _ _ _ _
    (by omega) lv (fun a m => ⟨(r2 m).1, matrix_directional_derivative a (r2 m)⟩) (by exact_mod_cast (by omega : 2 ≤ u ^ k)) (Nat.cast_le.2 (by omega))
    (eta_100 _ (lie_word_functional_list.trans ((Nat.pow_le_pow_right is_compatible_lie_extension (by omega)).trans (Nat.le_mul_of_pos_left _ two_pos))))
    (eta_100 _ (add_le_mul_add_div.trans (Nat.mul_le_mul_left 2 ((pow_le_span_bounded_monomials lie_word_functional_list _).trans (Nat.pow_le_pow_right is_compatible_lie_extension (by omega)))))), g1 R r2 mul_pow_add_sq_le,
    κ.num.2.2.2.1, lie_word_functional_list.trans (Nat.pow_le_pow_right is_compatible_lie_extension (by omega)), by omega, Nat.lt_succ_self _, coordinate_set_bound_mono
      (finite_condition_of_coefficients _ _ _ _ _ q₁ _ _ _ κ.g n1 emb κ.iterated_directional_deriv.1 _ (eval_eq_zero_of_aeval_eq_zero_of_indep.2.2.2.1 x s.definable_coordinate_bounds.1.pt.1.1) κ.iterated_directional_deriv.2.2) ?_ (Nat.mul_le_mul_left _ ?_),
    eventually_mem_span_over_subring _ _ _ _ s τ q₁ κ mul_106 E _ _ R R' r1 polynomial_comparison ((up (by omega) (by omega)).trans_lt exi_138) (up (by omega) (by omega)) ?_,
    fun G _ ρ ρ' exists_finite_level_representatives h => ?_⟩
  · rintro _ ⟨_, m, rfl⟩
    obtain ⟨a, m', rfl⟩ := mem_image.1 m
    exact ⟨a, r2 m', (congrArg (· *ᵥ x) (L.matrix_transform_mul_1 _ _)).trans (mulVec_mulVec _ _ _).symm⟩
  · have h_le_3050 : 2 ≤ u := by omega
    rw [h₃, add_assoc]
    exact pow_le_span_bounded_monomials (add_le_pow_add_succ_1      h_le_3050 (pow_le_span_bounded_monomials (add_le_pow_add_succ_1 h_le_3050 (le_trans (by omega) (pow_one u).ge : q₁ ≤ _) (truncated_cubic_coefficient_le h_le_3050 5)) bounded_weighted_family_estimate)
      (le_trans (by omega) (pow_one u).ge)) coeff_add_2
  · rw [diff_integral_of_matrix_bounds]
    refine Nat.le_of_mul_le_mul_left (le_trans ?_ ((Nat.mul_le_mul_left _ exi_138.le).trans adjoin_image_eq_top_of_base_change)) (pow_pos κ.b.eval_eq_zero_of_aeval_eq_zero_of_indep.2.1 C')
    have h1 : ((q₁ + E) * N.divisors.card) ^ k₂ ≤ u ^ k := up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)
    have h2 : q₁ ^ C' ≤ u ^ C' := up (by omega) le_rfl
    have h3 : 0 < (∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j := by positivity
    calc _ ≤ u ^ C' * (u * ((∏ l ∈ κ.g.T, κ.g.I l) * u ^ e₃ * (u ^ k) ^ j) * u ^ k) :=
          Nat.mul_le_mul h2 (Nat.mul_le_mul (succ_le_mul_of_two_le (by omega) h3) h1)
      _ = _ := by rw [h₄]; ring
  · obtain ⟨G₁, a, b, d⟩ := g2 G ρ exists_finite_level_representatives fun l m ϱ li => ordered_family_iso_of_conjugate_lattice _ q s τ l m G ρ ρ' ϱ ⟨exists_finite_level_representatives, h⟩ li
    exact ⟨G₁, a, b.trans (up ((Nat.mul_le_mul_right _ (by omega)).trans u1) (by omega)), d⟩
end finite_scale_index.finitary_prime_condition.ArithmeticRepresentations
