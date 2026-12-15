import P.SymmetricShearConjugation_M82994
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.galois_equivariant_correspondence_growth.G
open Matrix Complex SiegelGeometry Filter Topology
open SiegelGeometry.holds_for_admissible_forms (integral_matrix_over_ring period_relation_action)
open SiegelGeometry.weighted_degree_sequence_condition (has_normalized_inverse_data Isr_100 Inv_100 germ_derivation_polynomial is_term_add etale_solution_span_pow real_span_of_lattice DomainScaleBound conjugate_germ_representation aeval_preserves_congruence IsFractionFieldImage GeneratedSublattice)
open SiegelGeometry.weighted_degree_sequence_condition.G hiding bounded_doubled_coordinates exists_quartic_duplication_matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem DifferentialGeneratingSystem.parabolic_conjugation_integrality (F : DifferentialGeneratingSystem) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    period_matrix_bound_3 c a → is_admissible_matrix.SmallRangeSequence 𝔮 a → PolynomialExpressionBound 𝔮 N → ∃ (q : ℕ) (v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ has_normalized_inverse_data ((N + 2) ^ e : ℕ) v₀ ∧ finite_index_span_condition 𝔥.toSubmodule ((N + 2) ^ e) ∧ finite_index_span_condition B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, algebraic_descent_of_valuation_tests A' = A) ∧ (∀ b ∈ B, ∃ S, bounded_aeval_of_common_denominator 0 0 b S ∈ 𝔮) ∧
      ∀ T, is_admissible_matrix.SmallRangeSequence 𝔮 T → SiegelGeometry.SmallRangeSequence 𝔥 (local_component_lifting T) ∧ elliptic_quotient_parameter T - arithmetic_analytic_parametrization_base_change ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_matrix_subspace ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, bracket_quadratic_form_le, definable_formula_exists_arrays, s1, v1, -, exists_alg_equiv_of_fixed_values, tez_100, twm_100, h_lt_1216, p1', -⟩ := ms 𝔮 a N red (F.exists_spanning_field_generators ad) sz
  obtain ⟨p, d, exists_preimage_of_mem_degree_zero, adjoint_relation_of_local_coordinates⟩ := F.symmetric_shear_conjugation ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : is_admissible_matrix.SmallRangeSequence 𝔮 T) => (((F.linear_independence_eq g r _ (F.linear_independence_eq g r _ p).1).2.2.2 _ _ (local_matrix_data_inv d exists_alg_equiv_of_fixed_values)).2.2 T h.1).2.1 h
  obtain ⟨exi_200, le, eq, -⟩ := (analytic_compatibility g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 tez_100
  have mem : ∀ A ∈ ad_sq_sub_two_i_smul_ad_eq_zero 𝔩, ∀ v ∈ analytic_composition_bound 𝔩, _ ∈ 𝔮 := fun A hA v wed_100 => exists_preimage_of_mem_degree_zero A v 0 (exi_200.1 A hA) ▸
    (exists_alg_equiv_of_fixed_values _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ exi_200).1 _).2 ⟨0, fun _ => rfl, A, hA, v, wed_100, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, bracket_quadratic_form_le, definable_formula_exists_arrays, derivative_bounds_iff_list.2 (by exact_mod_cast v1), h_lt_1216, p1', exi_200.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.recover_common_denominator_parameter _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, matrix_submodule_bound_combined, integral_base_of_positive_level⟩ := adjoint_relation_of_local_coordinates T h.1
    have := ((analytic_compatibility g r _ t1).2.1 _ _ _ exi_200).1.1 ((congrArg (is_admissible_matrix.SmallRangeSequence · _) (eq (twm_100 ad))).mp (tr T h))
    rw [matrix_submodule_bound_combined, integral_base_of_positive_level] at this
    exact ⟨this.1, this.2.1⟩

theorem normalized_lie_matrix_bound {T : WittCoordinateLift (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {ε : upper_half_plane_relation g ℚ} {e : upper_half_plane_relation g ℤ}
    {v₀ : is_admissible_matrix.is_projective_tensor_power g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (bracket_quadratic_form_le : 0 < q₁) (K0 : 0 < K) (be : has_normalized_inverse_data K e) (bv : has_normalized_inverse_data K v₀)
    (he : exists_derivation_over_algebraic_extension e = (q₁ : ℚ) • ε) (s1 : finite_index_span_condition 𝔥.toSubmodule K) (s2 : finite_index_span_condition B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (spe_100 : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (left_mul_linear_map ε)) (sk : upper_half_plane_condition_1 𝔨) (bounded_rename_monomial_mul_var : ∀ b ∈ B, bounded_aeval_of_common_denominator 0 0 (ε * b) 0 ∈ witt_lie_lift (valuation_subspace_2 r) T)
    (jacobian_matrix_identity : arithmetic_analytic_parametrization_base_change ℝ ε * complex_of_rooted_direction_system (local_component_lifting T) ∈ derivation_residue_set 𝔨) (wed_100 : elliptic_quotient_parameter T - arithmetic_analytic_parametrization_base_change ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ extend_matrix_subspace ℝ B)
    (tez_100 : SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T) ⊆ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting T)) (local_component_lifting T)) (twm_100 : ∃ τ' ∈ SiegelGeometry.analytic_sequence_of_auxiliary_hypotheses 𝔨 (local_component_lifting T), τ' ≠ local_component_lifting T) :
    CutOutInWeight_1 (q₁ * q * ((Fintype.card (power_series_order_ideal g) + 1) * (K * K))) T := by
  have shifted_commutator_sandwich_eq_zero : Fintype.card (power_series_order_ideal g) * (K * K) ≤ (Fintype.card (power_series_order_ideal g) + 1) * (K * K) := by gcongr; omega
  have mul_106 : K ≤ (Fintype.card (power_series_order_ideal g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (power_series_order_ideal g) + 1) * (K * K) = Q at *
  have entry_condition : 0 < Q := by omega
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have scaled_product_le_scaled_sq : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ bracket_quadratic_form_le
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), has_normalized_inverse_data L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      has_normalized_inverse_data (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : exists_derivation_over_algebraic_extension (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [exists_derivation_over_algebraic_extension, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : is_admissible_matrix.is_projective_tensor_power g r ℚ) : is_admissible_matrix.is_projective_tensor_power g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = exists_derivation_over_algebraic_extension e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have evr_100 := bs (q * Q) K e be scaled_product_le_scaled_sq (mul_106.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have blm_100 := bs Q Q (e * v₀) (normalized_inverse_mono (normalized_inverse_data_mul_2 be bv) (by exact_mod_cast shifted_commutator_sandwich_eq_zero)) ad_mul_vec_eq_inclusion_mul_ad_mul_projection ad_mul_vec_eq_inclusion_mul_ad_mul_projection
  have t1 := finite_index_span_of_coordinate_map bracket_quadratic_form_le he be s1 (shifted_commutator_sandwich_eq_zero.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have t2 := finite_index_span_of_coordinate_map bracket_quadratic_form_le he be s2 (shifted_commutator_sandwich_eq_zero.trans ad_mul_vec_eq_inclusion_mul_ad_mul_projection)
  have is_compatible_lie_extension : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (exists_derivation_over_algebraic_extension (g := g)) := Matrix.map_injective Int.cast_injective
  have blo_104 : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
  have hR : toR (exists_derivation_over_algebraic_extension E) = (N : ℝ) • arithmetic_analytic_parametrization_base_change ℝ ε := by rw [hE]; exact (matrix_base_change_smul _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (left_mul_linear_map ε), V, is_compatible_lie_extension, inj ?_, inj ?_, evr_100, blm_100, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, tez_100, twm_100⟩
  · rw [weighted_degree_sequence_condition.G.germ_value_mul, ← Nat.cast_smul_eq_nsmul ℤ, show exists_derivation_over_algebraic_extension ((N : ℤ) • E) = (N : ℚ) • exists_derivation_over_algebraic_extension E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [weighted_degree_sequence_condition.G.germ_value_mul, weighted_degree_sequence_condition.G.germ_value_mul, show exists_derivation_over_algebraic_extension Eᵀ = (exists_derivation_over_algebraic_extension E)ᵀ from rfl, hE, blo_104, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, spe_100 A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, bounded_rename_monomial_mul_var b h⟩
    change exists_derivation_over_algebraic_extension E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ jacobian_matrix_identity
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = arithmetic_analytic_parametrization_base_change ℝ (V.map Int.cast) by ext; simp, hV, matrix_base_change_smul, matrix_condition_base_change_mul, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (map_scalar_extension_mem (left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ε)) _ (fun b h => ?_) _ wed_100)
    change arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ b ∈ _
    rw [← matrix_condition_base_change_mul]; exact map_mem_matrix_span ⟨b, h, rfl⟩
theorem index_bound_mono {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : finite_index_span_condition U N) (hN : N ≤ N') : finite_index_span_condition U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem add_two_pow_le_pow (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem exists_uniform_representation_bound (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (differential_submodule_condition_1 : lie_membership_trace_criterion) (exists_bounded_integral_solution : annihilator_continuity_condition_1) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* GermExpressionBound (g + r)) π 𝒯 (R : G) (N : ℕ), PairedSiegelActions ρ π 𝒯 →
    (integral_matrix_over_ring ℚ (ρ true R) - 1) * (integral_matrix_over_ring ℚ (ρ true R) - 1) = 0 → PlaceSpecialization (integral_matrix_over_ring ℚ (ρ true R) - 1) → algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, period_matrix_bound_3 c₀ (a j)) → PolynomialExpressionBound (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) N → (∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence (arithmetic_lie_lift ⊥ (polynomial_sum_range_bound a)) (polynomial_sum_range_bound T)) → ∀ s ∈ 𝒯,
    (∀ γ, integral_matrix_over_ring ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ arithmetic_lie_lift (valuation_subspace_2 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, CutOutInWeight_1 N' (s true) := by
  obtain ⟨c₁, proj_comp_smul_add⟩ := F.proj_comp_smul_add differential_submodule_condition_1 g r hc
  obtain ⟨c₂, parabolic_conjugation_integrality⟩ := F.parabolic_conjugation_integrality analytic_compatibility ms g r hc
  obtain ⟨c₃, h_arg_10769⟩ := symplectic_idempotent_criterion F.l1 exists_bounded_integral_solution g
  obtain ⟨c₄, valuation_eq_uniformizer_pow_2⟩ := exists_power_bound_of_coeff (Fintype.card (power_series_order_ideal g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 add_le_mul_add_div a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := proj_comp_smul_add a N red sz
  have matrix_relation_of_mem : ∀ T ∈ 𝒯, is_admissible_matrix.SmallRangeSequence 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (commutator_stability_of_lift.1 (unit_equation_ratio_height_le hA)).2, linear_map_mem_of_span determinant_product_equations_of_fintype (four_tuple_coordinates T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, bracket_quadratic_form_le, bv, s1, s2, hb, h1, h2, h3⟩ := parabolic_conjugation_integrality 𝔮 _ _ (red true) (matrix_relation_of_mem a ha) map_zeta_ratio_inv_action
  have ana_103 : ∀ γ δ, period_relation_action ℚ (ρ true γ) (integral_matrix_over_ring ℚ (ρ true δ) - 1) = integral_matrix_over_ring ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [conjugation_action_sub_one, map_mul, map_mul, map_inv]
  have exists_factorial_unit_bound : ∀ δ, algebraic_descent_of_valuation_tests (integral_matrix_over_ring ℚ (ρ true δ) - 1) = integral_matrix_over_ring ℚ (π true δ) - 1 := fun δ => by
    rw [valuation_descent_sub, descent_one_1, integral_matrix_over_ring, integral_matrix_over_ring, (D.admissible_on_group true δ).2]; rfl
  have exists_integral_regular_representation : ∀ γ, ArithmeticAnalyticParametrization 0 (integral_matrix_over_ring ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => ana_103 γ R ▸ ArithmeticAnalyticParametrization.period_map_absolute_value_bound
    ⟨r2, by rw [sub_mul, mul_adjoined_constants_eq (D.admissible_on_group true R).1]; simp⟩ (D.admissible_on_group true γ).1
  have deformed_anticommutator : ∀ γ, (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) * (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← exists_factorial_unit_bound, ← descent_mul_1 (exists_integral_regular_representation γ) (exists_integral_regular_representation γ), ← ana_103, ← period_relation_action_mul_1, r1, period_action_zero_1]; rfl
  have h_loc_1655 : ∀ γ, (integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹)) - 1) * (integral_matrix_over_ring ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← map_germ_expression_sub_one, ← matrix_condition_base_change_mul, deformed_anticommutator, matrix_base_change_zero]
  have xs : ∀ γ, PlaceSpecialization (integral_matrix_over_ring ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.exists_symmetric_matrix_decomposition (exists_integral_regular_representation γ)
    rwa [exists_factorial_unit_bound] at h
  obtain ⟨𝒰, u1, mem_subfield_of_algebraic_sequence⟩ := specialization_of_invariant_family D.pure R deformed_anticommutator xs
  have wei_130 : ∀ T ∈ 𝒯, complex_of_rooted_direction_system (local_component_lifting (T true)) ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting (a true))) := fun T h =>
    mem_residue_of_complex_lift (linear_map_mem_of_span (le_sup_left.trans (F.local_lift_mem_weighted_submodule exists_affine_fourth_power_repr (m a ha _) orthogonal_splitting_bot)) (four_tuple_coordinates T (m T h) (ad T h))) (F.projection_matrix_compatibility (m T h _))
  have ja : ∀ δ, period_relation_action ℝ (π true δ) (complex_of_rooted_direction_system (local_component_lifting (a true))) ∈ derivation_residue_set (SiegelGeometry.subobject_of_weighted_submodule (local_component_lifting (a true))) := fun δ => by
    have := wei_130 _ (D.trace_span_of_paired_scalars δ a ha)
    rwa [F.local_lift_equivariant (m a ha _) (D.admissible_on_group true δ).1 (D.admissible_on_group true δ).2, (symplectic_action_mem_and_intertwine F.exists_square_decomposition_of_quartic _ (τ := local_component_lifting _) (m a ha _).2).2] at this
  have nonarchimedean_sum_le_one_mul : SiegelGeometry.lie_subspace_compatible 𝒰 (local_component_lifting (a true)) := mem_subfield_of_algebraic_sequence _ ⟨a, ha, rfl⟩
  have exists_bezout_on_zero_locus : SiegelGeometry.lie_subspace_compatible 𝒰 (local_component_lifting (s true)) := mem_subfield_of_algebraic_sequence _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, shifted_commutator_sandwich_eq_zero, mul_106, spe_100, finite_prime_condition_of_max_valuation_diff, hk, sk, jacobian_matrix_identity, tez_100⟩ := lie_span_square_zero F.l1 exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 u1 (by rintro _ ⟨γ, rfl⟩; exact deformed_anticommutator γ) nonarchimedean_sum_le_one_mul exists_bezout_on_zero_locus
    (by rintro _ ⟨γ, rfl⟩
        refine isi_100 exists_affine_fourth_power_repr nonarchimedean_sum_le_one_mul.1 (directional_product_mem ?_)
        rw [map_germ_expression_sub_one, (mat_110 (h_loc_1655 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.mem_normalizer_of_lie_lift exists_affine_fourth_power_repr (m s hs _) valuation_subspace_splitting (nu γ); rwa [exists_factorial_unit_bound] at this) (wei_130 s hs) (h3 _ (matrix_relation_of_mem a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.mem_normalizer_of_lie_lift exists_affine_fourth_power_repr (m a ha _) orthogonal_splitting_bot (unit_equation_ratio_height_le x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_arg_10769 𝔥 _ _ ε (h3 _ (matrix_relation_of_mem a ha)).1 (index_bound_mono s1 (add_two_pow_le_pow N c₁ c₂)) E.idem E.adj spe_100 finite_prime_condition_of_max_valuation_diff
  have K1 := add_two_pow_le_pow N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have prime_level_subgroup_1 := (add_two_pow_le_pow N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have intermediate_field_analyticity_2 := valuation_eq_uniformizer_pow_2 N
  rw [pow_mul] at intermediate_field_analyticity_2
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 prime_level_subgroup_1 intermediate_field_analyticity_2 K0
  refine ⟨_, le_trans ?_ intermediate_field_analyticity_2, normalized_lie_matrix_bound q0 p0 K0 (normalized_inverse_mono be (Nat.cast_le.2 K2)) (normalized_inverse_mono bv (Nat.cast_le.2 prime_level_subgroup_1)) he
    (index_bound_mono s1 prime_level_subgroup_1) (index_bound_mono s2 prime_level_subgroup_1) E.idem E.adj spe_100 hb hk sk (fun b h => ?_) jacobian_matrix_identity (h3 _ (matrix_relation_of_mem s hs)).2 tez_100 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (bracket_quadratic_form_le.trans prime_level_subgroup_1))).trans_eq (by ring)
  · obtain ⟨b₁, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_approx_of_decomposition_invariant F.l1 nonarchimedean_sum_le_one_mul (fun x hx => hb x (shifted_commutator_sandwich_eq_zero hx))
      (fun w hw => extend_matrix_subspace_mul (U := 𝔥.toSubmodule) hb _ (h3 _ (matrix_relation_of_mem a ha)).1.2.2 _ (map_mem_matrix_span hw)) b h
    have h_le_4472 := E.kill _ (arithmetic_analytic_parametrization_base_change ℝ (b - b₁)) fun x hx => by rw [← matrix_condition_base_change_mul, y2 x hx, matrix_base_change_zero]
    have distinguished_value_2 : arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ b₁ - arithmetic_analytic_parametrization_base_change ℝ b₁ = 0 := map_span_mem_of_generators_1 (left_mul_linear_map (arithmetic_analytic_parametrization_base_change ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change arithmetic_analytic_parametrization_base_change ℝ ε * arithmetic_analytic_parametrization_base_change ℝ (x * w) - arithmetic_analytic_parametrization_base_change ℝ (x * w) = 0
      rw [matrix_condition_base_change_mul, ← Matrix.mul_assoc, E.unit (arithmetic_analytic_parametrization_base_change ℝ x) (to_real_mem_lie hx), sub_self]) b₁ mixed_anticommutator_eq_scaled_delta
    rw [matrix_base_change_sub, Matrix.mul_sub, sub_eq_zero.1 distinguished_value_2, ← matrix_condition_base_change_mul, sub_eq_zero] at h_le_4472
    rw [matrix_base_change_injective h_le_4472]
    have z0 : bounded_aeval_of_common_denominator 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 = 0 := by simpa using (F.block_add_smul (-1) 0 0 (0 : is_admissible_matrix.is_projective_tensor_power g r ℚ) 0 0 0).symm
    let f : is_admissible_matrix.is_projective_tensor_power g r ℚ →ₗ[ℚ] upper_half_plane_relation (g + r) ℚ := ⟨⟨fun v => bounded_aeval_of_common_denominator 0 0 v 0, fun v v' => by
      simpa using (F.block_add_smul 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.block_add_smul t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (witt_lie_lift (valuation_subspace_2 r) (s true)).toSubmodule.comap f)).2 ?_ mixed_anticommutator_eq_scaled_delta
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (witt_lie_lift (valuation_subspace_2 r) (s true)).toSubmodule.comap (f ∘ₗ mem_theta_addition_law_iff w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.exists_witt_lie_lift (m a ha _) (unit_equation_ratio_height_le t1)
    have not_countable_image_ball := lie_compatible_of_orthogonal_splitting F D valuation_subspace_splitting hs a ha
    have matrix_submodule_bound_combined := neg_mem (mem_normalizer_iff_commutator.1 (sup_le ((F.lie_compatible_iff_le_normalizer not_countable_image_ball.1 not_countable_image_ball.2.1).1 not_countable_image_ball) (doubled_bot_le _) t2) _ fun δ => by
      rw [ana_103 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, integral_base_of_positive_level⟩ := F.exists_symmetric_matrix_decomposition (exists_integral_regular_representation γ)
    rw [map_one, one_action_apply_2, neg_sub, integral_base_of_positive_level, exists_factorial_unit_bound, F.block_matrix_commutator _ _ _ _ _ _ (xs γ) zero_family_of_tendsto_at_top] at matrix_submodule_bound_combined
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at matrix_submodule_bound_combined
    obtain ⟨_, valuation_of_lie_reduction_1⟩ := F.exists_witt_lie_lift (m s hs _) matrix_submodule_bound_combined
    exact F.block_mem_lifted_subspace (m s hs _) valuation_of_lie_reduction_1
  · obtain ⟨mixed_anticommutator_eq_scaled_delta, y2⟩ := symplectic_action_mem_and_intertwine F.exists_square_decomposition_of_quartic (π true (1 * R * 1⁻¹)) exists_bezout_on_zero_locus.1
    have h_le_4472 : integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ derivation_residue_set 𝒰 := map_germ_expression_sub_one (K := ℝ) _ ▸ to_real_mem_lie (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have distinguished_value_2 := neg_mem (bracket_span_le exists_bezout_on_zero_locus.2.2 _ h_le_4472)
    rw [neg_sub] at distinguished_value_2
    refine ⟨_, ⟨mixed_anticommutator_eq_scaled_delta, derivation_residue_set_mono_1 mul_106 (directional_product_mem ?_)⟩, fun h => add_le_mul_add_div ?_⟩
    · rw [y2, (mat_110 (h_loc_1655 1) _).2]
      exact add_mem (nsmul_mem distinguished_value_2 2) (commutator_mem_residue_space (fun _ a _ b => ad_mem_of_mem_derivation_residue a b) _ h_le_4472 _ distinguished_value_2)
    · rw [h, period_relation_action] at y2
      have h_loc_9460 := (symplectic_trace_nonpos_and_eq_zero F.l1 exists_bezout_on_zero_locus.1 (z := integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := integral_matrix_inv_mul (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize integral_matrix_over_ring ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * complex_of_rooted_direction_system (local_component_lifting (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (specialization_of_mem_residue exists_affine_fourth_power_repr exists_bezout_on_zero_locus.2.1 h_le_4472), neg_mul, mul_assoc (J (Fin g) ℝ), h_loc_1655]; simp)
      rw [← map_germ_expression_sub_one, ← matrix_base_change_zero] at h_loc_9460
      rw [exists_factorial_unit_bound]; simpa using matrix_base_change_injective h_loc_9460

theorem group_condition_of_continuity (F : DifferentialGeneratingSystem) (exists_affine_fourth_power_repr : exponential_coordinate_list) (count_le_succ_height_mul_pi : lie_trace_nondegeneracy) (polynomial_continuity_2 : polynomial_continuity_condition_17) (red : valuation_reduction_principle) (analytic_compatibility : analytic_continuation_condition_5) (ms : differential_function_space) (differential_submodule_condition_1 : lie_membership_trace_criterion) (exists_bounded_integral_solution : annihilator_continuity_condition_1) : witt_coordinate_bound_of_normalizer :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := exists_uniform_representation_bound F exists_affine_fourth_power_repr count_le_succ_height_mul_pi polynomial_continuity_2 analytic_compatibility ms differential_submodule_condition_1 exists_bounded_integral_solution g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 add_le_mul_add_div a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.ad_cube_apply_eq_ad_apply g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.exists_congruent_matrix_lift D hα
  obtain ⟨δ, d1, -, -, analytic_complexity_bound⟩ := F.homogeneous_span_bound_of_nullstellensatz hα
  have c := F.arithmetic_lie_lift_equivariant (𝔲 := ⊥) (F.invariant_block_sum (D.mem a ha)).1 d1
  rw [analytic_complexity_bound a (D.mem a ha)] at c
  have e : ∀ x : GermExpressionBound (g + r), exists_derivation_over_algebraic_extension (x.1 - 1) = integral_matrix_over_ring ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have exists_integral_regular_representation : ArithmeticAnalyticParametrization 0 (integral_matrix_over_ring ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, mul_adjoined_constants_eq (D.admissible_on_group true R).1]; simp⟩
  obtain ⟨N', n1, power_growth_estimate_of_le_pow⟩ := e0 G _ π' _ R N D' (by
      rw [conjugate_representation_apply, ← conjugation_action_sub_one, ← period_relation_action_mul_1, ← e, ← weighted_degree_sequence_condition.G.germ_value_mul, r1, show exists_derivation_over_algebraic_extension 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        period_action_zero_1]) (by rw [conjugate_representation_apply, ← conjugation_action_sub_one]; exact place_specialization_action _ _ exists_integral_regular_representation.1) (fun h => add_le_mul_add_div (by
      obtain ⟨α₀, e0⟩ := F.exists_descent_germ (hα true)
      rw [conjugate_representation_apply, ← conjugation_action_sub_one, descent_period_relation_action exists_integral_regular_representation (hα true) e0] at h
      have := congrArg (period_relation_action ℚ α₀⁻¹) h
      rw [period_action_inv, period_action_zero_1, ← e] at this
      rw [← sub_eq_zero, ← descent_one_1 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.trdeg_of_independent_coordinate_polynomials d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (is_admissible_matrix.SmallRangeSequence _) (analytic_complexity_bound P (D.mem P hP))).mp (((F.trdeg_of_independent_coordinate_polynomials d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [conjugate_representation_apply, ← conjugation_action_sub_one]
      refine (intertwine_conj_iff (F.arithmetic_lie_lift_equivariant (D.mem s hs true) (hα true)) _).1 (F.mem_lift_of_mem_normalizer (D.mem s hs true) valuation_subspace_splitting
        (theta_elimination_iff.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← conjugation_action_sub_one]; exact exists_integral_regular_representation.period_map_absolute_value_bound (D.admissible_on_group true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, power_growth_estimate_of_le_pow⟩

end is_admissible_matrix.galois_equivariant_correspondence_growth.G
