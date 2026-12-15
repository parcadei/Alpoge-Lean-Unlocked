import P.ExistsRightInverseMinorBound_M68760
set_option autoImplicit false

open w_arith.AbelianHeights_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.Neron_1 CanonicalHeights_1.P.ExtendedHeight
open scoped ENNReal NNReal Classical

theorem CanonicalHeights_1.P.height_estimate_of_dual_data (growth_ideal_of_square_eq_one : CanonicalHeights_1.matrix_height_bound_of_graded_vanishing) (am : w_arith.AbelianHeights_1.Dual.number_field_matrix_condition_17) (lattice_span_locus_mono : w_arith.AbelianHeights_1.Dual.exists_period_map_with_matching_kernel) (sh : w_arith.AbelianHeights_1.Dual.period_lattice_equivalence_exists) (padic_value_prime_zpow : w_arith.AbelianHeights_1.Dual.ValuedSubspaceAxioms) (al : w_arith.AbelianHeights_1.Dual.additive_lattice_condition)
    (norm_bound_operator_action : w_arith.AbelianHeights_1.Dual.integral_subgroup_condition) (sl : w_arith.AbelianHeights_1.Dual.extends_number_field_embedding) (cl : w_arith.AbelianHeights_1.Dual.padic_subfield_polynomial_continuity) (cp : w_arith.AbelianHeights_1.Dual.operator_matrix_transport_and_adjoint) (com_124 : w_arith.AbelianHeights_1.Dual.has_class_group_bound) (tendsto_coeff_sum_smul : w_arith.AbelianHeights_1.Dual.ideal_norm_bound)
    (galois_valuation_estimate : w_arith.AbelianHeights_1.Dual.derivation_iterate_bound) (norm_kronecker_eq_mul : CanonicalHeights_1.P.ExtendedHeight.ThresholdIndexedPath) : CanonicalHeights_1.dedekind_field_criterion := by
  obtain ⟨R, M₂, C₂, cont_diff_at_smul_fderiv_apply, hR⟩ := norm_kronecker_eq_mul
  intro K _ A m c s symmetric_shear_conjugation H tendsto_diagonal_of_uniform ω reg
  obtain ⟨local_pair_relation, integral_weight_condition, ReductionCompatible, h_loc_12532⟩ := hR A.dim
  have definable_vector_combination : ((C₂ (8 * A.dim) (R A.dim) + 1 : ℕ) : ℝ) ≤ (ack 31 A.dim : ℕ) := Nat.cast_le.2 (exi_138 symmetric_shear_conjugation h_loc_12532)
  clear h_loc_12532 hR
  generalize ack 31 A.dim = B at definable_vector_combination ⊢
  have nb := growth_ideal_of_square_eq_one _ s.e s.W s.κ s.ε s.θ s.dyadic_quadratic_valuation_bound _ H local_pair_relation integral_weight_condition tendsto_diagonal_of_uniform
  letI : Algebra base_field ℂ := s.e.toAlgebra
  have g1 : 0 < A.dim := Nat.pos_of_ne_zero symmetric_shear_conjugation
  have h_loc_17664 : NonvanishingHolomorphicLift s.X.Ω := am _ _ _ s.ε _ s.X.dyadic_quadratic_valuation_bound
  have scale_by_seven_fifths : NonvanishingHolomorphicLift s.W := am _ _ _ s.ε _ s.dyadic_quadratic_valuation_bound
  obtain ⟨n, u, n0, hu, hk⟩ := lattice_span_locus_mono K s.M A s.ε _ s.X s.π s.un.definable_vector_combination
  obtain ⟨T, hT⟩ := sh _ s.l s.X.Ω s.W s.π.ker s.φ u.ker s.X.dyadic_quadratic_valuation_bound.sg s.un.sg s.un.iso s.un.exists_theta_mem_mul_with_smul_identity s.finite_polynomial_system_estimate hu.low hk
  obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, x', φ₁, x₁, d, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, d0, card_orthogonal_set_le, differential_generating_system_seven⟩ := galois_valuation_estimate _ n _ local_pair_relation K A _ _ u s.W T g1 n0 integral_weight_condition h_loc_17664 scale_by_seven_fifths hu hT
  obtain ⟨L, _, _, b, y, F', _, _, ρ, ψ', t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, -⟩ := tendsto_coeff_sum_smul _ _ local_pair_relation s.W integral_weight_condition scale_by_seven_fifths Ψ x' ad_mul_vec_eq_inclusion_mul_ad_mul_projection (Nat.mul_pos (by omega) g1) (insert φ₁ (Finset.univ.image x₁))
  obtain ⟨φ', rfl⟩ := polynomial_criterion_of_valuation_reduction (Finset.mem_insert_self _ _)
  choose z hz using fun j => polynomial_criterion_of_valuation_reduction (Finset.mem_insert_of_mem (Finset.mem_image_of_mem x₁ (Finset.mem_univ j)))
  obtain rfl : ψ' ∘ z = x₁ := funext hz
  obtain ⟨⟨m', rfl, e⟩, -⟩ := (al L _ _).2 φ' z ((norm_bound_operator_action L _ Ψ b ψ' valuation_of_lie_reduction_1 _ φ' z).1.2 scaled_product_le_scaled_sq.1) fun h => scaled_product_le_scaled_sq.2.1 (by rw [h, map_zero])
  obtain rfl : (fun j => (m'.coord j).1) = z := funext e
  have a' := (embedding_norm_bound_of_galois_bounds al norm_bound_operator_action valuation_of_lie_reduction_1 m').2
  have r' : m'.Regular_1 := fun σ => by
    obtain ⟨τ, rfl⟩ := (sl L b).2.2.1 σ
    rw [← a']
    exact scaled_product_le_scaled_sq.2.2 τ
  have exists_subst_hom_preserving_constant := (cont_diff_at_smul_fderiv_apply _).2 _ local_pair_relation ReductionCompatible s.W scale_by_seven_fifths.1 L _ y t1 t2 matrix_submodule_bound_combined F' ρ integral_base_of_positive_level m' r' (com_124 L _ Ψ b ψ' valuation_of_lie_reduction_1 _ m' connected_invariant_open_comparison)
  have hb := nb L _ y t1
  have h0 : 0 ≤ 2 * Height.logHeight y / Module.finrank ℚ L := div_nonneg (mul_nonneg zero_le_two (Height.logHeight_nonneg y)) (Nat.cast_nonneg _)
  obtain ⟨h_loc_8340, h_loc_1730⟩ := embedding_norm_bound_of_galois_bounds al norm_bound_operator_action shifted_commutator_sandwich_eq_zero ω
  have n1 : ψ ω.coeff ≠ 0 := (map_ne_zero ψ).2 (annihilate_creation_prod_of_vanish ω)
  obtain ⟨f, lie_generators_eq_smul⟩ := (mul_106.2.2 _ _).1 ⟨h_loc_8340, n1, fun σ => by rw [h_loc_1730]; exact reg _⟩
  have prepend_two_weights := fun σ => (h_loc_1730 σ).symm.trans ((mul_106.2.2 _ _).2 f h_loc_8340 n1 lie_generators_eq_smul σ)
  have pair_eq_code_of_equality : f ≠ 0 := fun h => (reg _).1.ne' ((prepend_two_weights s.e).trans (by rw [h]; simp))
  refine mono ?_ (cp K _ F _ ψ shifted_commutator_sandwich_eq_zero L _ Ψ b ψ' valuation_of_lie_reduction_1 _ _ 8 ω m' (f ^ 8 * d) _ (by omega) (mul_ne_zero (pow_ne_zero _ pair_eq_code_of_equality) d0) reg r'
    (com_124 K _ F _ ψ shifted_commutator_sandwich_eq_zero _ ω (cl.1 F F (AlgHom.id _ _) _ φ₀ x₀ _ _ f mul_106.2.1 lie_generators_eq_smul)) (fun p => ?_) (fun σ => ?_) exists_subst_hom_preserving_constant)
  · push_cast at definable_vector_combination ⊢
    linarith [Nat.cast_nonneg (α := ℝ) (C₂ (8 * A.dim) (R A.dim))]
  · have e1 : weighted_local_height p (ψ ω.coeff) (fun j => ψ (ω.coord j)) = p.v f * weighted_local_height p φ₀ x₀ :=
      Eq.trans (by simp only [weighted_local_height, lie_generators_eq_smul]) ((padic_value_prime_zpow F F p _ φ₀ x₀).1 f pair_eq_code_of_equality)
    rw [e1, map_mul, map_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_assoc]
    exact mul_le_mul' le_rfl (card_orthogonal_set_le p)
  · rw [prepend_two_weights, ← a', map_mul, map_pow, nnnorm_mul, nnnorm_pow, ENNReal.coe_mul, ENNReal.coe_pow, mul_pow, mul_pow, mul_assoc, pow_right_comm]
    exact mul_le_mul' le_rfl (differential_generating_system_seven σ)
