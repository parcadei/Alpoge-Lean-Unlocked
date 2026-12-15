import P.ExistsIntegralAdjointSeparator_M13985
import P.EtaleSolutionProductRatio_M07441

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.subfield_descent
open Matrix Complex SiegelGeometry MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {n M k m : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))}

theorem descent_one_1 : algebraic_descent_of_valuation_tests (1 : upper_half_plane_relation (g + r) ℤ) = 1 :=
  Matrix.submatrix_one _ (Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Fin.castAdd_injective _ _⟩)
def hat (H : WeightedAutomorphyFactor) (Γ : Subgroup (GermExpressionBound g)) (r : ℕ) : Subgroup (GermExpressionBound (g + r)) where
  carrier := {γ | laurent_series_compatible γ ∧ ∃ γ₀ ∈ Γ, γ₀.1 = algebraic_descent_of_valuation_tests γ.1}
  one_mem' := ⟨laurent_series_compatible.tendsto_of_flat_valuation_transfer, 1, Γ.one_mem, descent_one_1.symm⟩
  mul_mem' := by
    rintro γ δ ⟨a, γ₀, x, e⟩ ⟨b, δ₀, y, e'⟩
    exact ⟨laurent_series_compatible.mul a b, _, Γ.mul_mem x y, by rw [H.algebraic_descent_mul b a, ← e, ← e']; rfl⟩
  inv_mem' := by
    rintro γ ⟨a, γ₀, x, e⟩
    obtain ⟨δ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant (laurent_series_compatible.exi_104 a)
    have : δ₀ * γ₀ = 1 := Subtype.ext (by
      rw [show (δ₀ * γ₀).1 = δ₀.1 * γ₀.1 from rfl, e, ← H.projection_eq_of_decomposition d, ← H.algebraic_descent_mul a (laurent_series_compatible.exi_104 a), inv_mul_cancel]
      exact descent_one_1)
    exact ⟨laurent_series_compatible.exi_104 a, δ₀, by rw [eq_inv_of_mul_eq_one_left this]; exact Γ.inv_mem x, (H.projection_eq_of_decomposition d).symm⟩
theorem mem_hat_of_congruent_one (H : WeightedAutomorphyFactor) {Γ : Subgroup (GermExpressionBound g)} {N : ℕ} (hN : ∀ γ : GermExpressionBound g, congruent_at_prime N γ.1 1 → γ ∈ Γ) {γ : GermExpressionBound (g + r)}
    (p : laurent_series_compatible γ) (h : congruent_at_prime N (algebraic_descent_of_valuation_tests γ.1) 1) : γ ∈ hat H Γ r := by
  obtain ⟨γ₀, b, c, d⟩ := H.exists_approx_of_decomposition_invariant p
  exact ⟨p, γ₀, hN _ (by rwa [← H.projection_eq_of_decomposition d]), (H.projection_eq_of_decomposition d).symm⟩
theorem hat_condition_of_level_subgroup (H : WeightedAutomorphyFactor) {Γ : Subgroup (GermExpressionBound g)} {N : ℕ} (is_compatible_lie_extension : 0 < N) (hN : ∀ γ : GermExpressionBound g, congruent_at_prime N γ.1 1 → γ ∈ Γ) :
    germ_subgroup_condition (hat H Γ r) :=
  ⟨fun _ h => h.1, N, is_compatible_lie_extension, fun γ p h => mem_hat_of_congruent_one H hN p fun i j => by rw [← descent_one_1 (r := r)]; exact h _ _⟩
theorem analytic_level_subgroup_le_hat (H : WeightedAutomorphyFactor) (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯) {Γ : Subgroup (GermExpressionBound g)} {N : ℕ}
    (hN : ∀ γ : GermExpressionBound g, congruent_at_prime N γ.1 1 → γ ∈ Γ) (exists_monic_division_degree_bound : N ∣ M) : iterated_ratio_analytic_criterion g (n + 1) M ≤ hat H Γ (n + 1) := fun δ h =>
  mem_hat_of_congruent_one H hN ((combine_algebra_blocks.mem δ).1 h).1 (scaled_corrections_mem_valuation_subring.congruent_of_dvd (exists_monic_division_degree_bound.mul_left 2)
    ((combine_algebra_blocks.symplectic_phase_eq δ h).1.resolve_right fun a => n.succ_ne_zero a.1))

def eq_zero_of_pairing_vanishes (T : WittCoordinateLift (g + (n + 1))) : Fin g → ℂ := fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)
theorem block_period_projection_eq_first_column_scale (τ : WittCoordinateLift g) (V : is_projective_tensor_power g (n + 1) ℝ) (s : WittCoordinateLift (n + 1)) : eq_zero_of_pairing_vanishes (field_range_le_of_ratios_generate τ V s) = eve_101 τ fun i => V i 0 := by
  funext i
  simp only [eq_zero_of_pairing_vanishes, field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂]
  rfl
theorem block_period_diagonal_entry (τ : WittCoordinateLift g) (V : is_projective_tensor_power g (n + 1) ℝ) (s : WittCoordinateLift (n + 1)) :
    field_range_le_of_ratios_generate τ V s (Fin.natAdd g 0) (Fin.natAdd g 0) = s 0 0 - mem_of_automorphic_norm_identity τ fun i => V i 0 := by
  have a : ((exists_nonzero_twisted_power_sum V.toRows₂)ᵀ * (derivation_to_triples τ * exists_nonzero_twisted_power_sum V)) 0 0 = mem_of_automorphic_norm_identity τ fun i => V i 0 := rfl
  have b : ((derivation_to_triples τ * exists_nonzero_twisted_power_sum V)ᵀ * exists_nonzero_twisted_power_sum V.toRows₂) 0 0 = mem_of_automorphic_norm_identity τ fun i => V i 0 := dotProduct_comm _ _
  simp only [field_range_le_of_ratios_generate, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₂,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, a, b, smul_eq_mul]
  ring
theorem eval_add_eq_mul (a b : ℂ) : eval_product_coeff_relation (a + b) = eval_product_coeff_relation a * eval_product_coeff_relation b := scaled_corrections_mem_valuation_subring.determinant_product_equations_add a b
def exists_common_period_mod_ideal (m : ℕ) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) (T : WittCoordinateLift (g + (n + 1))) : ℂ :=
  f (local_component_lifting T) (eq_zero_of_pairing_vanishes T) * eval_product_coeff_relation (m * T (Fin.natAdd g 0) (Fin.natAdd g 0))
theorem transform_germ_factorization (H : WeightedAutomorphyFactor) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (V : is_projective_tensor_power g (n + 1) ℝ)
    {s : WittCoordinateLift (n + 1)} (hs : s.IsSymm) : exists_common_period_mod_ideal m f (field_range_le_of_ratios_generate τ V s) = transform_germ_unique m f τ (fun i => V i 0) * eval_product_coeff_relation (m * s 0 0) := by
  rw [exists_common_period_mod_ideal, H.local_component_lifting_recover hτ V hs, block_period_projection_eq_first_column_scale, block_period_diagonal_entry, transform_germ_unique, mul_assoc, ← eval_add_eq_mul]
  congr 2; ring
theorem single_matrix_character_eq_exponential (m : ℕ) (S : WittCoordinateLift (n + 1)) : exists_galois_equivariant_injection ((m : ℚ) • single 0 0 1) S = eval_product_coeff_relation (m * S 0 0) := by
  have : ((m : ℚ) • single 0 0 1 : IteratedIdealBounds (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = single 0 0 (m : ℂ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [exists_galois_equivariant_injection, this, trace_single_mul, smul_eq_mul]
theorem symplectic_entry_eq_dot_product {R : Type} [Field R] (p q : is_projective_tensor_power g (n + 1) R) :
    (qᵀ * J (Fin g) R * p) 0 0 = (fun i => q i 0) ⬝ᵥ J (Fin g) R *ᵥ fun i => p i 0 := by
  rw [Matrix.mul_assoc]; rfl
theorem automorphy_on_period_cone (H : WeightedAutomorphyFactor) {Γ : Subgroup (GermExpressionBound g)} {f : WittCoordinateLift g → (Fin g → ℂ) → ℂ} (h : jacobi_transformation_law Γ k m (transform_germ_unique m f))
    {γ : GermExpressionBound (g + (n + 1))} {γ₀ b κ} (d : padic_operator_condition γ γ₀ b κ) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (V : is_projective_tensor_power g (n + 1) ℝ)
    {s : WittCoordinateLift (n + 1)} (hs : s.IsSymm) : exists_common_period_mod_ideal m f (arithmeticAction_1 γ.1 (field_range_le_of_ratios_generate τ V s)) =
      transform_germ_unique m f (arithmeticAction_1 γ₀.1 τ) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ fun i => V i 0) * eval_product_coeff_relation (m * s 0 0) := by
  have a := scaled_corrections_mem_valuation_subring.matrix_action_mem_of_maps_le H.exists_square_decomposition_of_quartic γ₀ hτ
  have antilinear_part_eq : (fun i => exists_positive_trace_ratio (nat_matrix_cast b) i 0) = fun i => ((b i 0 : ℤ) : ℝ) := by funext i; simp [exists_positive_trace_ratio, nat_matrix_cast]
  have e1 : (fun i => (toR (exists_derivation_over_algebraic_extension γ₀.1) * V + exists_positive_trace_ratio (nat_matrix_cast b)) i 0) =
      (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ fun i => V i 0) + fun i => ((b i 0 : ℤ) : ℝ) := by rw [← antilinear_part_eq]; rfl
  obtain ⟨x, hx⟩ : ∃ x : ℤ, κ 0 0 = x := by
    have := d.corrected_block_apply 0 0
    have z : ∀ y : power_series_order_ideal g → ℚ, y ⬝ᵥ J (Fin g) ℚ *ᵥ y = 0 := fun y => by
      simp [J, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Matrix.neg_mulVec, mul_comm]
    rw [Matrix.sub_apply, Matrix.smul_apply, symplectic_entry_eq_dot_product, z, smul_zero, sub_zero] at this
    exact ⟨_, this⟩
  have e2 : valuation_of_directional_difference (exists_derivation_over_algebraic_extension γ₀.1) (nat_matrix_cast b) κ V 0 0 =
      x - exists_integral_adjoint_separator (fun i => ((b i 0 : ℤ) : ℝ)) (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ fun i => V i 0) := by
    rw [valuation_of_directional_difference, bilinear_operation_bound, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, symplectic_entry_eq_dot_product, symplectic_entry_eq_dot_product, antilinear_part_eq]
    change ((κ 0 0 : ℚ) : ℝ) + (2 : ℝ)⁻¹ * (exists_integral_adjoint_separator (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ fun i => V i 0) _ -
      exists_integral_adjoint_separator _ (toR (exists_derivation_over_algebraic_extension γ₀.1) *ᵥ fun i => V i 0)) = _
    rw [hx, separator_swap (fun i => ((b i 0 : ℤ) : ℝ)), Rat.cast_intCast]; ring
  rw [H.exists_lift_of_arithmetic_action hτ V hs d, transform_germ_factorization H f a _ (hs.add (symmetric_transform (H.directional_difference_is_symmetric _ _ d.auxiliary_polynomial_substitution_1 V))), e1, h.2.1 _ a _ fun i => b i 0,
    Matrix.add_apply, exists_nonzero_twisted_power_sum, Matrix.map_apply, e2, mul_comm (eval_product_coeff_relation _), mul_assoc, ← eval_add_eq_mul, ← mul_one (eval_product_coeff_relation (m * s 0 0)),
    ← show eval_product_coeff_relation ((m * x : ℤ) : ℂ) = 1 from scaled_corrections_mem_valuation_subring.quadratic_exp_invariant_int_shift _, ← eval_add_eq_mul, exists_integral_adjoint_separator]
  congr 2; push_cast; ring
theorem jacobi_conditions_of_period_lift (H : WeightedAutomorphyFactor) (general_position_polynomial_transform : polynomial_differential_condition_6) {Γ : Subgroup (GermExpressionBound g)} {f : WittCoordinateLift g → (Fin g → ℂ) → ℂ} (h : HolomorphicJacobiData Γ k m f) :
    HolomorphicJacobiConditions (hat H Γ (n + 1)) k ((m : ℚ) • single 0 0 1) (exists_common_period_mod_ideal m f) := by
  have j := (((general_position_polynomial_transform g).2 Γ k m f).1 h).2
  refine ⟨(h.holo.comp (f := fun T : Fin (g + (n + 1)) → Fin (g + (n + 1)) → ℂ =>
    (fun i j => T (Fin.castAdd _ i) (Fin.castAdd _ j), fun i => T (Fin.castAdd _ i) (Fin.natAdd g 0)))
    (by fun_prop) fun T t => t.2).mul (by simp only [eval_product_coeff_relation, Matrix.of_apply]; fun_prop), ?_, fun T t S s => ?_,
    fun γ p c c0 => ?_⟩
  · rintro γ ⟨p, γ₁, x, e⟩ T t
    obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant p
    obtain rfl : γ₁ = γ₀ := Subtype.ext (e.trans (H.projection_eq_of_decomposition d))
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [automorphy_on_period_cone H j d hτ V hs, j.1 _ x τ hτ, H.derivation_cross_mul_of_cyclic d, H.local_component_lifting_recover hτ V hs, transform_germ_factorization H f hτ V hs, mul_assoc]
  · obtain ⟨τ, hτ, V, s', hs, rfl⟩ := H.rep t
    change _ = exists_galois_equivariant_injection _ S * _
    rw [← H.add_block_eq_reconstruct hτ V hs, transform_germ_factorization H f hτ V hs, transform_germ_factorization H f hτ V (hs.add s), single_matrix_character_eq_exponential, Matrix.add_apply, mul_add, eval_add_eq_mul]
    ring
  · obtain ⟨γ₀, b, κ, d⟩ := H.exists_approx_of_decomposition_invariant p
    obtain ⟨C, hC⟩ := j.2.2 γ₀ c c0
    refine ⟨C, fun T t zero_free_polydisc_iff_ring_bifiltration => ?_⟩
    have p1 : ((local_component_lifting T).map im - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      convert zero_free_polydisc_iff_ring_bifiltration.submatrix (Fin.castAdd (n + 1)) using 1
      ext i j; simp [local_component_lifting, Matrix.one_apply]
    have p2 := ((H.ad_cube_apply_eq_ad_apply g _).1 T t).2.2.1.1 ⟨t.1, by simpa using (PosDef.one.smul c0).add_posSemidef zero_free_polydisc_iff_ring_bifiltration⟩
    obtain ⟨τ, hτ, V, s, hs, rfl⟩ := H.rep t
    rw [H.local_component_lifting_recover hτ V hs] at p1
    rw [H.recover_semisimple_parameter hτ V hs] at p2
    have projection_eq_of_bracket_eq_zero : 0 < (s 0 0).im := p2.diag_pos (i := 0)
    have transpose_mul_form_eq_form_mul : ‖eval_product_coeff_relation (m * s 0 0)‖ ≤ 1 := by
      have : (2 * Real.pi * I * (m * s 0 0)).re = -(2 * Real.pi * (m * (s 0 0).im)) := by simp
      rw [eval_product_coeff_relation, Complex.norm_exp, this, Real.exp_le_one_iff, neg_nonpos]
      positivity
    rw [automorphy_on_period_cone H j d hτ V hs, H.derivation_cross_mul_of_cyclic d, H.local_component_lifting_recover hτ V hs, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) transpose_mul_form_eq_form_mul).trans (hC τ hτ p1 _)

def lift_variable_index (j : Fin n) : analytic_index_space (n + 1) := some ⟨(j.succ, j.succ), le_rfl⟩
theorem lift_variable_eq_single {K : Type} [DivisionRing K] (j : Fin n) : (fun i => (exi_110 (lift_variable_index j) i : K)) = Pi.single j.succ 1 := by
  funext i
  simp only [exi_110, lift_variable_index, Option.elim, or_self, Pi.single_apply]
  split_ifs <;> simp
theorem character_lift_variable (j : Fin n) (S : WittCoordinateLift (n + 1)) : exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter (lift_variable_index j)) S = ex (S j.succ j.succ / 2) := by
  rw [theta_term_eq_quadratic_exponential, lift_variable_eq_single]; simp
theorem character_none (S : WittCoordinateLift r) : exists_galois_equivariant_injection (exists_bounded_conjugate_cocharacter none) S = 1 := by
  rw [show exists_bounded_conjugate_cocharacter none = (0 : IteratedIdealBounds r ℚ) by ext i j; simp [exists_bounded_conjugate_cocharacter, exi_110], theta_term_zero]
theorem is_symm_smul_single_zero_1 (t : ℂ) : (t • single 0 0 1 : WittCoordinateLift (n + 1)).IsSymm :=
  Matrix.IsSymm.smul (by rw [Matrix.IsSymm, transpose_single]) t
theorem translated_height_parameter (general_position_polynomial_transform : polynomial_differential_condition_6) {p : height_parameters_1 g n} (h : p ∈ exists_etale_algebra_of_polynomials g n) : ∃ v, p.2.1 = eve_101 p.1 v ∧
    exists_combined_theta_data p = field_range_le_of_ratios_generate p.1 (commuting_span_involution_bound n v) (eta_100 p.2.2 + mem_of_automorphic_norm_identity p.1 v • single 0 0 1) ∧ (eta_100 p.2.2 + mem_of_automorphic_norm_identity p.1 v • single 0 0 1).IsSymm := by
  obtain ⟨τ, z, y⟩ := p
  obtain ⟨v, rfl⟩ := ((general_position_polynomial_transform g).1 τ h.1).1 z
  exact ⟨v, rfl, combined_theta_data_apply τ v y, (isSymm_diagonal _).add (is_symm_smul_single_zero_1 _)⟩
theorem exists_power_transform_lift (H : WeightedAutomorphyFactor) (general_position_polynomial_transform : polynomial_differential_condition_6) {p : height_parameters_1 g n} (h : p ∈ exists_etale_algebra_of_polynomials g n) : exists_combined_theta_data p ∈ theta_coordinate_value_pow_four_transform g (n + 1) ∧ local_component_lifting (exists_combined_theta_data p) = p.1 := by
  obtain ⟨v, -, e, s⟩ := translated_height_parameter general_position_polynomial_transform h
  rw [e]; exact ⟨H.pow_mul_mem_of_span_mul_le h.1 _ s, H.local_component_lifting_recover h.1 _ s⟩
theorem period_coordinate_coefficient_bound (H : WeightedAutomorphyFactor) (evr_100 : vector_submodule_of_matrix) (general_position_polynomial_transform : polynomial_differential_condition_6) {p : height_parameters_1 g n} (h : p ∈ exists_etale_algebra_of_polynomials g n) (x : FiniteRelationWitnesses g M) (j : Fin n) :
    co M (exists_combined_theta_data p) (lift_variable_index j, x) = number_field_evaluation_estimate M p.1 x * p.2.2 j := by
  obtain ⟨v, -, e, s⟩ := translated_height_parameter general_position_polynomial_transform h
  have t0 := H.pow_mul_mem_of_span_mul_le h.1 (0 : is_projective_tensor_power g (n + 1) ℝ) isSymm_zero
  have pair_eq_code_of_equality := (coefficient_eq_mul_exp (M := M) evr_100 t0 (none, x)).symm.trans (coeff_none_eq_eval evr_100 t0 x)
  rw [character_none, mul_one, H.quotient_parameter_reconstruction h.1 _ isSymm_zero, H.local_component_lifting_recover h.1 _ isSymm_zero, Matrix.zero_mulVec] at pair_eq_code_of_equality
  have z : commuting_span_involution_bound n v *ᵥ Pi.single j.succ 1 = 0 := by funext i; simp [commuting_span_involution_bound]
  have w : (eta_100 p.2.2 + mem_of_automorphic_norm_identity p.1 v • single 0 0 1 : WittCoordinateLift (n + 1)) j.succ j.succ = log (p.2.2 j) / (Real.pi * I) := by
    simp [eta_100, (Fin.succ_ne_zero j).symm]
  rw [e, coefficient_eq_mul_exp evr_100 (H.pow_mul_mem_of_span_mul_le h.1 _ s), H.local_component_lifting_recover h.1 _ s, H.quotient_parameter_reconstruction h.1 _ s, H.recover_semisimple_parameter h.1 _ s, lift_variable_eq_single, z, character_lift_variable, w, pair_eq_code_of_equality]
  congr 1
  rw [ex]
  refine Eq.trans (congrArg exp ?_) (exp_log (h.2 j))
  have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  field_simp
theorem period_function_apply_combined_data (H : WeightedAutomorphyFactor) (general_position_polynomial_transform : polynomial_differential_condition_6) (f : WittCoordinateLift g → (Fin g → ℂ) → ℂ) {p : height_parameters_1 g n} (h : p ∈ exists_etale_algebra_of_polynomials g n) :
    exists_common_period_mod_ideal m f (exists_combined_theta_data p) = f p.1 p.2.1 := by
  obtain ⟨v, a, e, s⟩ := translated_height_parameter general_position_polynomial_transform h
  have w : (eta_100 p.2.2 + mem_of_automorphic_norm_identity p.1 v • single 0 0 1 : WittCoordinateLift (n + 1)) 0 0 = mem_of_automorphic_norm_identity p.1 v := by simp [eta_100]
  rw [e, transform_germ_factorization H f h.1 _ s, w, a]
  change transform_germ_unique m f p.1 v * _ = _
  rw [transform_germ_unique, mul_assoc, ← eval_add_eq_mul, neg_add_cancel]; simp [eval_product_coeff_relation]
theorem eq_smul_single_of_mem_successor_subspace {S : WittCoordinateLift (n + 1)} (h : S ∈ extend_matrix_subspace ℂ (successor_subspace n)) : ∃ t : ℂ, S = t • single 0 0 1 := by
  refine (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := Submodule.span ℂ {single 0 0 1})).2 ?_ h)).imp
    fun _ => Eq.symm
  rintro _ ⟨A, hA, rfl⟩
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.1 hA
  refine Submodule.mem_span_singleton.2 ⟨q, Matrix.ext fun i j => ?_⟩
  simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.single_apply]
  split_ifs <;> simp

theorem monodromy_successor_step (H : WeightedAutomorphyFactor) (st : polynomial_degree_condition_73) (core_condition_22 : analytic_continuity_condition_1) (evr_100 : vector_submodule_of_matrix) (symplectic_comparison_of_auxiliary_bounds : analytic_zero_locus_closedness) (period_lattice_transform : valuation_family_scalar_condition) (general_position_polynomial_transform : polynomial_differential_condition_6) (G : Num_100 g M c 𝒯)
    (combine_algebra_blocks : ThetaMonodromyCriterion g (n + 1) M 𝒯) (D : dist_le_of_observable_family_close g (n + 1) M (successor_subspace n)) {Γ : Subgroup (GermExpressionBound g)} {N : ℕ} (is_compatible_lie_extension : 0 < N)
    (hN : ∀ γ : GermExpressionBound g, congruent_at_prime N γ.1 1 → γ ∈ Γ) (exists_monic_division_degree_bound : N ∣ M) {Φ : height_parameters_1 g n → ℂ} (h : Φ ∈ bounded_germ_family Γ n) :
    F.Closed_1 (exists_etale_algebra_of_polynomials g n) (F.exists_valuation_comparison_family fun p => D.θ (exists_combined_theta_data p)) {p ∈ exists_etale_algebra_of_polynomials g n | Φ p = 0} := by
  obtain ⟨k, m, s, f, hf, rfl⟩ := h
  obtain ⟨A, hA⟩ : ∃ A, ∀ α ∈ s, ∀ j, α j ≤ A := ⟨∑ α ∈ s, ∑ j, α j, fun α a j =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun α : Fin n → ℕ => ∑ j, α j) (fun _ _ => Nat.zero_le _) a)⟩
  obtain ⟨e, e0, theta_valuation_criterion⟩ := wt H st G.field_tower_polynomial_criterion (θ := co (r := n + 1) M) fun T t x => coeff_none_eq_eval evr_100 t x
  refine closed_of_separating_functions (fun _ h => h.1) fun p hp valuation_eq_uniformizer_pow_2 => ?_
  obtain ⟨x, hx⟩ := Function.ne_iff.1 ((H.a2 g M 𝒯 G.field_tower_polynomial_criterion).2.2.2.1 p.1 hp.1)
  obtain ⟨Ψ, h_loc_9708, w⟩ : ∃ Ψ : WittCoordinateLift (g + (n + 1)) → ℂ, (∀ T, Ψ T = ∑ α ∈ s, exists_common_period_mod_ideal m (f α) T *
      ∏ j, co M T (lift_variable_index j, x) ^ α j * co M T (none, x) ^ (A - α j)) ∧ Ψ ∈ period_function_space_2 g M (2 * k + n * A) Set.univ := by
    refine ⟨∑ α ∈ s, exists_common_period_mod_ideal m (f α) * ∏ j, (fun T => co M T (lift_variable_index j, x)) ^ α j * (fun T => co M T (none, x)) ^ (A - α j),
      fun T => by simp, Submodule.sum_mem _ fun α a => ?_⟩
    have := (fourier_jacobi_of_holomorphic H G (hat_condition_of_level_subgroup H is_compatible_lie_extension hN) (jacobi_conditions_of_period_lift H general_position_polynomial_transform (hf α a))).mul (FourierJacobiConditions.witt_filtration_finset_prod Finset.univ fun j =>
      ((fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks (lift_variable_index j, x)).pow (α j)).mul ((fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks (none, x)).pow (A - α j)))
    rw [show ∑ j, (α j * 1 + (A - α j) * 1) = n * A by simp [hA α a]] at this
    exact this.analytic_sequence_of_auxiliary_hypotheses trivial
  have sc : ∀ (t : ℂ) (α : Fin n → ℕ), α ∈ s → ∀ (y : Fin n → ℂ) (u : ℂ),
      ∏ j, (t * y j) ^ α j * (t * u) ^ (A - α j) = t ^ (n * A) * ∏ j, y j ^ α j * u ^ (A - α j) := fun t α a y u => by
    rw [mul_comm n, pow_mul, ← Fin.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [mul_pow, mul_pow, mul_mul_mul_comm, ← pow_add, Nat.add_sub_cancel' (hA α a j)]
  have c1 := automorphy_of_proportional_coordinates evr_100 symplectic_comparison_of_auxiliary_bounds G combine_algebra_blocks (period_function_pow monodromy_univ (d := 0) w e) fun T t T' t' u hu => by
    obtain ⟨y, hy⟩ := (combine_algebra_blocks.off T' t').2 none
    obtain ⟨δ, a, rfl⟩ := combine_algebra_blocks.sep T t T' t' ⟨u, fun z => hy (by rw [hu, z, zero_smul]; rfl), hu⟩
    have shifted_commutator_sandwich_eq_zero : Ψ (arithmeticAction_1 δ.1 T) = (den δ.1 T).det ^ k * u ^ (n * A) * Ψ T := by
      rw [h_loc_9708, h_loc_9708, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α b => ?_
      simp only [hu, Pi.smul_apply, smul_eq_mul]
      rw [sc u α b, (jacobi_conditions_of_period_lift H general_position_polynomial_transform (hf α b)).inv δ (analytic_level_subgroup_le_hat H combine_algebra_blocks hN exists_monic_division_degree_bound a) T t]; ring
    rw [Pi.pow_apply, Pi.pow_apply, shifted_commutator_sandwich_eq_zero, mul_pow, mul_pow, ← pow_mul, mul_comm k, pow_mul,
      ← theta_valuation_criterion δ ((combine_algebra_blocks.mem δ).1 a).1 ((combine_algebra_blocks.mem δ).1 a).2 T t u hu]
    ring
  have q := ((period_lattice_transform g _ M c 𝒯 G _ D).2.1 ⊤).2.1 {T ∈ theta_coordinate_value_pow_four_transform g (n + 1) | (Ψ ^ e) T = 0}
  rw [Subfield.coe_top] at q
  have c2 := exists_prime_le_of_derivative_det_not_mem (σ := exists_combined_theta_data) (fun p h => (exists_power_transform_lift H general_position_polynomial_transform h).1) (q.2 ⟨c1, fun T t => by
    rw [(((core_condition_22 g _).2.2 T t.1).2.2.2.2.2 _ D.symm).2.2.2]
    rintro _ ⟨S, hS, rfl⟩
    obtain ⟨u, rfl⟩ := eq_smul_single_of_mem_successor_subspace hS
    have shifted_commutator_sandwich_eq_zero : Ψ (T + idempotent_glue_mul g (u • single 0 0 1)) =
        exists_galois_equivariant_injection (r := n + 1) ((m : ℚ) • single 0 0 1) (u • single 0 0 1) * Ψ T := by
      have a : ∀ j, co M (T + idempotent_glue_mul g (u • single 0 0 1)) (lift_variable_index j, x) = co M T (lift_variable_index j, x) := fun j => by
        rw [(fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks (lift_variable_index j, x)).idx T t.1 _ (is_symm_smul_single_zero_1 u), character_lift_variable]
        simp [ex, (Fin.succ_ne_zero j).symm]
      have b : co M (T + idempotent_glue_mul g (u • single 0 0 1)) (none, x) = co M T (none, x) := by
        rw [(fourier_jacobi_of_coordinates H evr_100 G combine_algebra_blocks (none, x)).idx T t.1 _ (is_symm_smul_single_zero_1 u), character_none, one_mul]
      rw [h_loc_9708, h_loc_9708, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α y => ?_
      simp only [a, b]
      rw [(jacobi_conditions_of_period_lift H general_position_polynomial_transform (hf α y)).index T t.1 _ (is_symm_smul_single_zero_1 u), mul_assoc]; rfl
    refine ⟨(H.homogeneous_triple_comparison t.1 (is_symm_smul_single_zero_1 u)).1, ?_⟩
    rw [Pi.pow_apply, shifted_commutator_sandwich_eq_zero, mul_pow]
    exact mul_eq_zero_of_right _ t.2⟩)
  have ev : ∀ p ∈ exists_etale_algebra_of_polynomials g n, Ψ (exists_combined_theta_data p) = number_field_evaluation_estimate M p.1 x ^ (n * A) * ∑ α ∈ s, f α p.1 p.2.1 * ∏ j, p.2.2 j ^ α j :=
    fun p h => by
      rw [h_loc_9708, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α a => ?_
      have := sc (number_field_evaluation_estimate M p.1 x) α a p.2.2 1
      simp only [mul_one, one_pow] at this
      simp only [period_coordinate_coefficient_bound H evr_100 general_position_polynomial_transform h, coeff_none_eq_eval evr_100 (exists_power_transform_lift H general_position_polynomial_transform h).1, (exists_power_transform_lift H general_position_polynomial_transform h).2]
      rw [this, period_function_apply_combined_data H general_position_polynomial_transform _ h]; ring
  obtain ⟨φ, a, b, d⟩ := exists_vanishing_ne_zero c2 hp fun z => valuation_eq_uniformizer_pow_2 ⟨hp, by
    have := z.2.2
    rw [Pi.pow_apply, ev p hp] at this
    exact (mul_eq_zero.1 (pow_eq_zero_iff e0.ne' |>.1 this)).resolve_left (pow_ne_zero _ hx)⟩
  refine ⟨φ, a, fun t ht => b t ⟨ht.1, (exists_power_transform_lift H general_position_polynomial_transform ht.1).1, ?_⟩, d⟩
  have z : ∑ α ∈ s, f α t.1 t.2.1 * ∏ j, t.2.2 j ^ α j = 0 := ht.2
  rw [Pi.pow_apply, ev t ht.1, z, mul_zero, zero_pow e0.ne']

end is_admissible_matrix.subfield_descent
