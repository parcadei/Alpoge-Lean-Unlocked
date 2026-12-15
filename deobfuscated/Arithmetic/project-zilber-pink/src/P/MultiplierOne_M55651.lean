import P.ExistsCommonPeriodModIdeal_M09508

set_option autoImplicit false

noncomputable section
namespace is_admissible_matrix.integer_index_set
open Matrix Complex SiegelGeometry MvPolynomial is_admissible_matrix.subfield_descent
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem holomorphic_jacobi_add {Γ : Subgroup (GermExpressionBound g)} {f f' : WittCoordinateLift g → (Fin g → ℂ) → ℂ} (h : HolomorphicJacobiData Γ k m f) (h' : HolomorphicJacobiData Γ k m f') :
    HolomorphicJacobiData Γ k m (f + f') := by
  refine ⟨h.holo.add h'.holo, fun γ a τ b z => ?_, fun τ b z x y => ?_, fun γ c c0 => ?_⟩
  · simp only [Pi.add_apply, h.inv γ a τ b, h'.inv γ a τ b, mul_add]
  · show f τ _ + f' τ _ = _ * (f τ z + f' τ z)
    rw [h.exists_monic_annihilator_of_commute τ b, h'.exists_monic_annihilator_of_commute τ b, mul_add]
  · obtain ⟨C, hC⟩ := h.bdd γ c c0
    obtain ⟨C', hC'⟩ := h'.bdd γ c c0
    refine ⟨C + C', fun τ a b z => (norm_add_le _ _).trans ?_⟩
    rw [add_mul, add_mul]
    exact add_le_add (hC τ a b z) (hC' τ a b z)

theorem holomorphic_jacobi_sum {Γ : Subgroup (GermExpressionBound g)} {ι : Type} (s : Finset ι) {f : ι → WittCoordinateLift g → (Fin g → ℂ) → ℂ}
    (h : ∀ i ∈ s, HolomorphicJacobiData Γ k m (f i)) : HolomorphicJacobiData Γ k m (∑ i ∈ s, f i) :=
  Finset.sum_induction _ _ (fun _ _ => holomorphic_jacobi_add)
    ⟨differentiableOn_const 0, by simp, by simp, fun _ _ _ => ⟨0, by simp⟩⟩ h

theorem pairing_smul_single (μ : IteratedIdealBounds (n + 1) ℚ) (t : ℂ) : exists_galois_equivariant_injection μ (t • single 0 0 1) = eval_product_coeff_relation (μ 0 0 * t) := by
  rw [exists_galois_equivariant_injection, Matrix.mul_smul, trace_smul, trace_mul_single]
  simp [mul_comm]

theorem multiplier_one : eta_100 (1 : Fin n → ℂ) = 0 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> simp [eta_100, diagonal_apply]

theorem idempotent_gluing_product (p : height_parameters_1 g n) : exists_combined_theta_data p = exists_combined_theta_data (p.1, p.2.1, 1) + idempotent_glue_mul g (eta_100 p.2.2) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  simp only [exists_combined_theta_data, idempotent_glue_mul, multiplier_one, Matrix.add_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
  rcases i with i | i <;> rcases j with j | j <;> simp

theorem eval_shifted_monomial_1 (μ : IteratedIdealBounds (n + 1) ℚ) (α : Fin n → ℕ) (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) : exists_galois_equivariant_injection μ (eta_100 y) = ∏ j, y j ^ α j := by
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  simp only [exists_galois_equivariant_injection, eta_100, trace, diag_apply, mul_diagonal, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_zero,
    zero_add, Matrix.map_apply, h, eval_product_coeff_relation, Finset.mul_sum, exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  conv_rhs => rw [← exp_log (hy j), ← exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem automorphy_of_symmetric_lift (H : WeightedAutomorphyFactor) {γ : GermExpressionBound (g + (n + 1))} {γ₀ : GermExpressionBound g} {l : power_series_order_ideal g → ℤ} {κ} (d : padic_operator_condition γ γ₀ (commuting_span_involution_bound n l) κ) {τ : WittCoordinateLift g}
    (hτ : τ ∈ exi_130 g) (v : power_series_order_ideal g → ℝ) {s : WittCoordinateLift (n + 1)} (hs : s.IsSymm) : arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) s) =
      field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 τ) (commuting_span_involution_bound n (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (l i : ℝ))) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio κ) +
        (-(exists_integral_adjoint_separator (fun i => (l i : ℝ)) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v) : ℂ)) • single 0 0 1) := by
  have e : exists_positive_trace_ratio (nat_matrix_cast (commuting_span_involution_bound n l)) = commuting_span_involution_bound n fun i => (l i : ℝ) := by
    rw [nat_matrix_cast, exists_positive_trace_ratio, map_span_matrix _ Int.cast_zero, map_span_matrix _ Rat.cast_zero]
    simp
  rw [H.exists_lift_of_arithmetic_action hτ _ hs d, valuation_of_directional_difference, e, mul_column_eq_column_mul_vec_1, commuting_span_bound_add, bilinear_operation_bound, Matrix.mul_assoc, Matrix.mul_assoc, mul_column_eq_column_mul_vec_1 (J _ _), mul_column_eq_column_mul_vec_1 (J _ _),
    transpose_mul_eq_dot_single, transpose_mul_eq_dot_single, add_assoc]
  congr 2
  have := separator_swap (fun i => (l i : ℝ)) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v)
  rw [exists_integral_adjoint_separator] at this
  rw [this, exists_integral_adjoint_separator]
  ext i j
  simp only [exists_nonzero_twisted_power_sum, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply]
  split_ifs <;> simp
  ring

theorem exists_automorphy_operator (H : WeightedAutomorphyFactor) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (general_position_polynomial_transform : polynomial_differential_condition_6) (l : Sig_100 g M 𝒯) {Γ : Subgroup (GermExpressionBound g)} {extended_automorphy_subgroup : Subgroup (GermExpressionBound (g + (n + 1)))}
    (ex : ∀ γ₀ ∈ Γ, ∀ x : power_series_order_ideal g → ℤ, ∃ γ ∈ extended_automorphy_subgroup, padic_operator_condition γ γ₀ (commuting_span_involution_bound n x) 0) {μ : IteratedIdealBounds (n + 1) ℚ} {u : WittCoordinateLift (g + (n + 1)) → ℂ}
    (h : FourierJacobiConditions M (2 * k) μ u) (i : PositiveTraceInvolution extended_automorphy_subgroup k u) (hm : μ 0 0 = m) : HolomorphicJacobiData Γ k m fun τ z => u (exists_combined_theta_data (τ, z, 1)) := by
  have h_loc_8436 : ∀ τ ∈ exi_130 g, ∀ (v : power_series_order_ideal g → ℝ) (t : ℂ),
      u (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) (0 + t • single 0 0 1)) = eval_product_coeff_relation (m * t) * u (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) 0) := fun τ a v t => by
    rw [H.add_block_eq_reconstruct a _ isSymm_zero, h.idx _ (H.pow_mul_mem_of_span_mul_le a _ isSymm_zero) _ (is_symm_smul_single_zero_1 t), pairing_smul_single, hm, Rat.cast_natCast]
  have e0 : eval_product_coeff_relation 0 = 1 := by simp [eval_product_coeff_relation]
  have period_pairing_sequence : ∀ τ ∈ exi_130 g, ∀ v, transform_germ_unique m (fun τ z => u (exists_combined_theta_data (τ, z, 1))) τ v = u (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) 0) := fun τ a v => by
    rw [transform_germ_unique, combined_theta_data_apply, multiplier_one, h_loc_8436 τ a, mul_right_comm, ← eval_add_eq_mul, add_neg_cancel, e0, one_mul]
  have law : ∀ γ₀ ∈ Γ, ∀ (x : power_series_order_ideal g → ℤ), ∀ τ ∈ exi_130 g, ∀ v,
      u (field_range_le_of_ratios_generate (arithmeticAction_1 γ₀.1 τ) (commuting_span_involution_bound n (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v + fun i => (x i : ℝ))) 0) =
        eval_product_coeff_relation (m * (exists_integral_adjoint_separator (fun i => (x i : ℝ)) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ v) : ℝ)) * ((den γ₀.1 τ).det ^ k * u (field_range_le_of_ratios_generate τ (commuting_span_involution_bound n v) 0)) := by
    intro γ₀ a x τ b v
    obtain ⟨γ, p, d⟩ := ex γ₀ a x
    have := i γ p _ (H.pow_mul_mem_of_span_mul_le b (commuting_span_involution_bound n v) isSymm_zero)
    rw [H.derivation_cross_mul_of_cyclic d, H.local_component_lifting_recover b _ isSymm_zero, automorphy_of_symmetric_lift H d b v isSymm_zero,
      show (0 : WittCoordinateLift (n + 1)) + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (0 : IteratedIdealBounds (n + 1) ℚ)) = 0 by ext; simp [exists_nonzero_twisted_power_sum, exists_positive_trace_ratio],
      h_loc_8436 _ (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ b)] at this
    rw [← this, ← mul_assoc, ← eval_add_eq_mul, mul_neg, add_neg_cancel, e0, one_mul]
  refine ((general_position_polynomial_transform g).2 Γ k m _).2 ⟨h.integral_of_derivation_valuation_bounds.comp (f := fun (p : (Fin g → Fin g → ℂ) × (Fin g → ℂ)) i j =>
    exists_combined_theta_data (Matrix.of p.1, p.2, (1 : Fin n → ℂ)) i j) (Differentiable.differentiableOn (differentiable_pi.2 fun i =>
      differentiable_pi.2 fun j => ?_)) fun p a => (exists_power_transform_lift H general_position_polynomial_transform (p := (Matrix.of p.1, p.2, 1))
        ⟨a, fun _ => one_ne_zero⟩).1, fun γ a τ b v => ?_, fun τ b v x => ?_, fun γ c c0 => ?_⟩
  · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
    have bounded_polynomial_projection : ∀ a b, Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => commuting_span_involution_bound n p.2 a b := fun a b => by
      refine Fin.cases ?_ (fun b => ?_) b
      · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.2 a
        fun_prop
      · exact differentiable_const (0 : ℂ)
    simp only [exists_combined_theta_data, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
    rcases i with i | i <;> rcases j with j | j
    · show Differentiable ℂ fun p : (Fin g → Fin g → ℂ) × (Fin g → ℂ) => p.1 i j
      fun_prop
    · exact bounded_polynomial_projection i j
    · exact bounded_polynomial_projection j i
    · exact differentiable_const (eta_100 1 i j)
  · have := law γ a 0 τ b v
    rw [show (fun i => (((0 : power_series_order_ideal g → ℤ) i : ℤ) : ℝ)) = 0 by funext i; simp, add_zero, exists_integral_adjoint_separator, zero_dotProduct, ofReal_zero,
      mul_zero, e0, one_mul] at this
    rw [period_pairing_sequence _ (scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ b), period_pairing_sequence τ b, this]
  · have := law 1 Γ.one_mem x τ b v
    have d1 : den (1 : GermExpressionBound g).1 τ = 1 := by
      ext i j
      simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, one_apply]
    rw [scaled_corrections_mem_valuation_subring.one_matrix_action H.exists_square_decomposition_of_quartic, show toR (exists_derivation_over_algebraic_extension (1 : GermExpressionBound g).1) = 1 by ext i j; simp [toR, exists_derivation_over_algebraic_extension, one_apply, apply_ite], one_mulVec, d1,
      det_one, one_pow, one_mul] at this
    rw [period_pairing_sequence τ b, period_pairing_sequence τ b, this, exists_integral_adjoint_separator]
  · obtain ⟨C, C0, b⟩ := h.norm_sq_mul_pow_le_sum_of_squares
    choose D hD using fun x : FiniteRelationWitnesses g M => exists_rational_intertwiner_of_weight_vanishing g (fun i => ((x i : ℕ) : ℚ) / M) c c0
    obtain ⟨γ', d⟩ := H.exists_extension_of_transcendence_basis γ (0 : is_projective_tensor_power g (n + 1) ℤ) isSymm_zero fun i j => ⟨0, by simp [nat_matrix_cast]⟩
    refine ⟨C * ‖D‖ ^ (2 * k), fun τ t zero_free_polydisc_iff_ring_bifiltration v => ?_⟩
    have a := scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ t
    have t0 := H.pow_mul_mem_of_span_mul_le t (0 : is_projective_tensor_power g (n + 1) ℝ) isSymm_zero
    have n0 := H.finite_evaluation_moment_bound l d.admissible_on_group t0 k
    rw [H.local_lift_equivariant d t0, H.derivation_cross_mul_of_cyclic d, H.local_component_lifting_recover t _ isSymm_zero] at n0
    have n1 : ‖number_field_evaluation_estimate M τ‖ ≤ ‖D‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x =>
      (hD x _ t zero_free_polydisc_iff_ring_bifiltration).trans ((le_abs_self _).trans (norm_le_pi_norm D x))
    rw [period_pairing_sequence _ a]
    refine (b _ (H.pow_mul_mem_of_span_mul_le a _ isSymm_zero)).trans ?_
    rw [H.recover_semisimple_parameter a _ isSymm_zero, H.local_component_lifting_recover a _ isSymm_zero, equivariant_injection_zero, norm_one, mul_one, n0, mul_comm (‖_‖ ^ k),
      ← mul_assoc]
    gcongr

def indexed_series_transform (n d : ℕ) : Set (IteratedIdealBounds (n + 1) ℚ) := {μ | μ.IsSymm ∧ μ 0 0 = d / 2 ∧ ∀ j : Fin n, ∃ a : ℕ, μ j.succ j.succ = a / 2}

theorem indexed_transform_monodromy : MonodromySubspaceConditions (indexed_series_transform n) := by
  refine ⟨⟨isSymm_zero, by simp, fun _ => ⟨0, by simp⟩⟩, fun i j a x b y => ⟨x.1.add y.1, ?_, fun l => ?_⟩⟩
  · rw [Matrix.add_apply, x.2.1, y.2.1, Nat.cast_add, add_div]
  · obtain ⟨p, hp⟩ := x.2.2 l
    obtain ⟨q, hq⟩ := y.2.2 l
    exact ⟨p + q, by rw [Matrix.add_apply, hp, hq, Nat.cast_add, add_div]⟩

theorem indexed_series_transform_identity (H : WeightedAutomorphyFactor) (evr_100 : vector_submodule_of_matrix) (G : Num_100 g M c 𝒯) (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) :
    ∃ d₀ m₀ : ℕ, (∀ i, (fun T => D.θ T i) ∈ period_function_space_2 g M d₀ (indexed_series_transform n m₀)) ∧
      ∀ (s : ℂ) x, compare_compatible_matrix_images D.α (s • x) = s ^ d₀ • compare_compatible_matrix_images D.α x := by
  have : ∀ (o : analytic_index_space (n + 1)) i, ∃ a : ℕ, exi_110 o i * exi_110 o i = a := fun o i => by
    rcases o with _ | p
    · exact ⟨0, by simp [exi_110]⟩
    · simp only [exi_110, Option.elim]
      split_ifs
      exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose integral_field_realization_norm_of_coords h_loc_21909 using this
  obtain ⟨d₀, m₀, h⟩ : ∃ d₀ m₀ : ℕ, ∀ i, ∑ x ∈ (D.α i).support, D.α i x = d₀ ∧
      ∑ x ∈ (D.α i).support, D.α i x * integral_field_realization_norm_of_coords x.1 0 = m₀ := by
    rcases isEmpty_or_nonempty (Fin D.n) with e | ⟨⟨i₀⟩⟩
    · exact ⟨0, 0, fun i => e.elim i⟩
    refine ⟨_, _, fun i => ⟨(D.hom i i₀).1, Nat.cast_injective (R := ℚ) (a₂ := ∑ x ∈ (D.α i₀).support,
      D.α i₀ x * integral_field_realization_norm_of_coords x.1 0) ?_⟩⟩
    have := (D.hom i i₀).2 _ (Submodule.mem_span_singleton_self _)
    have e : ∀ y : Fin (n + 1) → ℚ, y ⬝ᵥ (single 0 0 1 : IteratedIdealBounds (n + 1) ℚ) *ᵥ y = y 0 * y 0 := fun y => by
      simp [dotProduct, mulVec, Matrix.single_apply, ite_and]
    simpa only [Finsupp.sum, e, h_loc_21909, Nat.cast_sum, Nat.cast_mul] using this
  refine ⟨d₀, m₀, fun i => ?_, fun s x => funext fun i => ?_⟩
  · have := prod_mem_period_space indexed_transform_monodromy (D.α i).support fun x _ => period_function_pow indexed_transform_monodromy ((fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks x).analytic_sequence_of_auxiliary_hypotheses (Q := indexed_series_transform n (integral_field_realization_norm_of_coords x.1 0))
      ⟨Matrix.IsSymm.ext fun a b => by simp [subfield_descent.exists_bounded_conjugate_cocharacter, mul_comm], by simp [subfield_descent.exists_bounded_conjugate_cocharacter, h_loc_21909], fun j => ⟨integral_field_realization_norm_of_coords x.1 j.succ, by
        simp [subfield_descent.exists_bounded_conjugate_cocharacter, h_loc_21909]⟩⟩) (D.α i x)
    simp only [mul_one, (h i).1, (h i).2] at this
    convert this using 1
    funext T
    simp [dist_le_of_observable_family_close.θ, compare_compatible_matrix_images, Finsupp.prod]
  · simp only [compare_compatible_matrix_images, Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_pow_eq_pow_sum, (h i).1]

theorem extended_automorphy_of_polynomial_condition (H : WeightedAutomorphyFactor) (st : polynomial_degree_condition_73) (exists_rational_intertwiner_of_weight_vanishing : extension_polynomial_relation_hypothesis) (evr_100 : vector_submodule_of_matrix) (general_position_polynomial_transform : polynomial_differential_condition_6) (G : Num_100 g M c 𝒯) (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯)
    (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) {Γ : Subgroup (GermExpressionBound g)} {extended_automorphy_subgroup : Subgroup (GermExpressionBound (g + (n + 1)))} (hP : ∀ γ ∈ extended_automorphy_subgroup, laurent_series_compatible γ)
    (ex : ∀ γ₀ ∈ Γ, ∀ x : power_series_order_ideal g → ℤ, ∃ γ ∈ extended_automorphy_subgroup, padic_operator_condition γ γ₀ (commuting_span_involution_bound n x) 0) {h : WittCoordinateLift (g + (n + 1)) → ℂ} (hh : h ∈ F.exists_valuation_comparison_family D.θ) :
    ∃ f ∈ bounded_germ_family Γ n, ∀ p ∈ exists_etale_algebra_of_polynomials g n, f p = 0 ↔ ∃ γ ∈ extended_automorphy_subgroup, h (arithmeticAction_1 γ.1 (exists_combined_theta_data p)) = 0 := by
  classical
  obtain ⟨k, P, hom, -, rfl⟩ := hh
  obtain ⟨d₀, m₀, t1, t2⟩ := indexed_series_transform_identity H evr_100 G combine_algebra_blocks D
  obtain ⟨e, e0, theta_valuation_criterion⟩ := wt H st G.field_tower_polynomial_criterion (θ := co (r := n + 1) M) fun T t x => coeff_none_eq_eval evr_100 t x
  obtain ⟨S, hS⟩ := combine_algebra_blocks.fin
  have w := period_function_pow indexed_transform_monodromy (homogeneous_eval_family indexed_transform_monodromy t1 hom) (2 * e)
  rw [mul_assoc] at w
  obtain ⟨j, Φ, a, b, d⟩ := automorphy_bound_of_finite_cosets H G.field_tower_polynomial_criterion hP (Γ₁ := iterated_ratio_analytic_criterion g (n + 1) M) (exists_finite_coset_representatives S.finite_toSet fun γ m =>
    ((hS γ (hP γ m)).2).imp fun _ x => ⟨x.1, x.2.2⟩) indexed_transform_monodromy w fun γ m T t => by
      obtain ⟨m1, dot_product_singleton_words⟩ := (combine_algebra_blocks.mem γ).1 m
      obtain ⟨s, -, hs⟩ := dot_product_singleton_words T t
      have : eval (s ^ d₀ • compare_compatible_matrix_images D.α (co M T)) P = (s ^ d₀) ^ k * eval (compare_compatible_matrix_images D.α (co M T)) P :=
        scaled_corrections_mem_valuation_subring.eval_homogeneous_mul_2 hom (RingHom.id ℂ) (s ^ d₀) _
      change eval (compare_compatible_matrix_images _ _) P ^ _ = _ * eval (compare_compatible_matrix_images _ _) P ^ _
      rw [pow_mul _ e, ← theta_valuation_criterion γ m1 dot_product_singleton_words T t s hs, hs, t2, this]
      ring
  obtain ⟨s, u, x, rfl⟩ := split H hP a (fun μ h => h.1) b
  have : ∀ μ : IteratedIdealBounds (n + 1) ℚ, ∃ α : Fin n → ℕ, μ ∈ s → ∀ j, μ j.succ j.succ = α j / 2 := fun μ => by
    by_cases m : μ ∈ s
    · choose α hα using (x μ m).1.2.2
      exact ⟨α, fun _ => hα⟩
    · exact ⟨0, fun k => absurd k m⟩
  choose α hα using this
  refine ⟨_, ⟨_, j * (e * (k * m₀)), s.image α, fun a => ∑ μ ∈ s.filter fun μ => α μ = a, fun τ z => u μ (exists_combined_theta_data (τ, z, 1)),
    fun a _ => holomorphic_jacobi_sum _ fun μ m => exists_automorphy_operator H exists_rational_intertwiner_of_weight_vanishing general_position_polynomial_transform G.field_tower_polynomial_criterion ex (x μ (Finset.mem_filter.1 m).1).2.1
      (x μ (Finset.mem_filter.1 m).1).2.2 (by
        rw [(x μ (Finset.mem_filter.1 m).1).1.2.1]
        push_cast
        ring), rfl⟩, fun p hp => Iff.trans (Eq.congr_left ?_) ((d _ (exists_power_transform_lift H general_position_polynomial_transform hp).1).trans (by simp [e0.ne']))⟩
  rw [Finset.sum_apply, ← Finset.sum_fiberwise_of_maps_to fun μ m => Finset.mem_image_of_mem α m]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ m => ?_
  obtain ⟨m1, rfl⟩ := Finset.mem_filter.1 m
  rw [idempotent_gluing_product p, (x μ m1).2.1.idx _ (exists_power_transform_lift H general_position_polynomial_transform (p := (p.1, p.2.1, 1)) ⟨hp.1, fun _ => one_ne_zero⟩).1 (eta_100 p.2.2)
    (isSymm_diagonal _), eval_shifted_monomial_1 μ _ (hα μ m1) hp.2, mul_comm]

end is_admissible_matrix.integer_index_set
