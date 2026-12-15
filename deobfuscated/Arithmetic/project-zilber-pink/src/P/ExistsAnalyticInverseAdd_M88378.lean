import P.ExistsIntermediateFieldDescent_M45589
import P.PowerBasisDifferentBound_M94213
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.PointedDifferentialAlgebra
open Matrix Complex SiegelGeometry NumberField
open is_admissible_matrix.galois_equivariant_correspondence_growth (Equ_100 complex_vector_height NaturalScalarFamilyCondition definable_coordinate_bounds OrthogonalMatrixSplitting bounded_lift_relation bounded_period_condition witt_coordinate_bound_3 finite_family_number_field_valuation_condition number_field_valuation_condition_167 integral_differential_tensor_lattice valuation_subspace_2 ht DifferentialHeightData matrix_subspace_map_condition preserves_tagged_data TorusCoordinateRealization valuation_pair_condition_2 FiniteVariableFamily witt_lift_valuation_level_condition Gal_100 InvolutionPreservingRepresentation map_mod_principal)
open is_admissible_matrix.complex_span_of_rational_vectors (ArithmeticProjectorData norm_sq_mul_pow_le_sum_of_squares Ext intermediate_field_relation_hypothesis norm_bound_galois_field_condition exists_local_siegel_curve_relations eigenvalue_matrix_condition number_field_condition_1)
open is_admissible_matrix.galois_equivariant_correspondence_growth.G (arithmetic_analytic_parametrization_base_change map_mem_matrix_span map_scalar_extension_mem mem_complex_span_iff_forall_linear_map mem_of_matrix_base_change_mem commutator_mem_extension lie_of_predicate ad_mem_of_mem_derivation_residue mem_normalizer_iff_commutator exists_continuous_polynomial_divided_difference eventually_bounded_family_relation_of_mem_adjoin pp ArithmeticAnalyticParametrization)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {m n p : Type}
theorem polynomial_ideal_point_set_condition.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : polynomial_ideal_point_set_condition D α) (h' : polynomial_ideal_point_set_condition D' β) :
    polynomial_ideal_point_set_condition (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem polynomial_ideal_point_set_condition.int (A : Matrix m n ℤ) : polynomial_ideal_point_set_condition 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem polynomial_ideal_point_set_condition.up {D D' : ℕ} {α : Matrix m n ℚ} (h : polynomial_ideal_point_set_condition D α) (h' : 0 < D') : polynomial_ideal_point_set_condition (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem polynomial_ideal_point_set_condition.exi_104 {D : ℕ} {α : upper_half_plane_relation g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : polynomial_ideal_point_set_condition D α) : polynomial_ideal_point_set_condition D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : exists_derivation_over_algebraic_extension (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [exists_derivation_over_algebraic_extension, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change exists_derivation_over_algebraic_extension _ = _
  rw [scaled_corrections_mem_valuation_subring.germ_value_mul, scaled_corrections_mem_valuation_subring.germ_value_mul, scaled_corrections_mem_valuation_subring.derivation_matrix_neg, j, SymplecticGroup.inv_eq_symplectic_inv _ s, exists_derivation_over_algebraic_extension, transpose_map, e]
  simp
theorem polynomial_ideal_point_set_condition.matrix_relation_of_modular_compatibility {D : ℕ} {α β : upper_half_plane_relation g ℚ} {u u' u'' : ℕ → upper_half_plane_relation g ℤ} (h : polynomial_ideal_point_set_condition D α) (l : ScaledFiltrationCompatibility u u'' α β)
    (i : ∀ N, 0 < N → congruent_at_prime N (u' N * u N) 1) : polynomial_ideal_point_set_condition D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : congruent_at_prime D₀ (D • B) 0 := by
    have c1 := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 (c D₀ d)
    have ist_101 := scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul.1 (i D₀ d)
    have z : congruent_at_prime D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul] at z
    rw [map_mul, map_one, mul_eq_one_comm] at ist_101
    simp only [map_mul, map_nsmul, map_zero, scaled_corrections_mem_valuation_subring.congruent_iff_eq_add_smul] at c1 z ⊢
    rw [← mul_one (D • _), ← ist_101, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [exists_derivation_over_algebraic_extension, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem matrix_projector_formulas_mul {α β : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) (h' : map_matrix_projector_formulas β) : map_matrix_projector_formulas (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem projector_formulas_one : map_matrix_projector_formulas (1 : upper_half_plane_relation (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem inverse_action_action (E : Ext) {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : upper_half_plane_action α⁻¹ (upper_half_plane_action α T) = T := by
  rw [← ((E.scaled_det_eq_of_mem_span.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem submodule_condition_mono {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (is_admissible_matrix.is_projective_tensor_power g r ℚ)} {L : Sub r} (t : bounded_lie_submodule_condition Y 𝔨 B L) (h : Y ≤ Y') :
    bounded_lie_submodule_condition Y' 𝔨 B L := ⟨t.1, finite_index_span_condition_mono t.2.1 h, finite_index_span_condition_mono t.2.2.1 h, finite_index_span_condition_mono t.2.2.2 h⟩
theorem coeff_ne_zero_of_det_transform {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    co M T ≠ 0 := fun e => ((combine_algebra_blocks.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem exists_filtered_matrix_element (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : WittCoordinateLift (g + r)}
    (a : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (co M) σ T U) (b : F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) (co M) σ T V) :
    ∃ γ, map_matrix_projector_formulas γ ∧ polynomial_ideal_point_set_condition 1 γ ∧ V = upper_half_plane_action γ U := by
  obtain ⟨γ, h, e⟩ := combine_algebra_blocks.sep U a.2.1 V b.2.1 (homogeneous_of_coordinate_eq ((coordinate_estimate_eq b.2.2).trans (coordinate_estimate_eq a.2.2).symm))
  exact ⟨exists_derivation_over_algebraic_extension γ.1, ((E.scaled_det_eq_of_mem_span.2.1 g r).2.2.1 γ ((combine_algebra_blocks.mem γ).1 h).1).1, polynomial_ideal_point_set_condition.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem matrix_submodule_condition_29 : matrix_subspace_condition_4 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, combine_algebra_blocks, gc⟩ := E.b
  refine supported_mono_of_le (polynomial_backward_orbit_and (hH g) (backward_orbit_bounded_forall _ (g + 1) fun a _ => polynomial_backward_orbit_and (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! coordinate_field_const hP using fun a ha => (lv a ha).1 (g - a) r
  choose extension_set_of_finset hL using fun a => hL a r
  choose differential_coefficient_eval hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := norm_exp_partial_sum_le (fun a => coordinate_field_const a + extension_set_of_finset a + differential_coefficient_eval a + cH + Fintype.card (is_admissible_complex_matrix a r M) ^ 2) g
  have self_adjoint_lie_projection_reindex := (IntegralFieldRealization.analytic_at_matrix_of.add IntegralFieldRealization.exists_rescaled_parameter_bounds).pow cN
  have coordinate_condition_comp := (self_adjoint_lie_projection_reindex.add IntegralFieldRealization.exists_rescaled_parameter_bounds).pow c1
  obtain ⟨c, hc⟩ := (((IntegralFieldRealization.const c1).mul (coordinate_condition_comp.mul (coordinate_condition_comp.add IntegralFieldRealization.tendsto_of_flat_valuation_transfer))).add (coordinate_condition_comp.mul coordinate_condition_comp)).add
    ((((self_adjoint_lie_projection_reindex.mul coordinate_condition_comp).add ((coordinate_condition_comp.add self_adjoint_lie_projection_reindex).add (((IntegralFieldRealization.tendsto_of_flat_valuation_transfer.add IntegralFieldRealization.analytic_at_matrix_of).add IntegralFieldRealization.exists_rescaled_parameter_bounds).pow c1))).add IntegralFieldRealization.exists_rescaled_parameter_bounds).pow c1)
  refine ⟨c, fun X T k _ y log_product_ratio_le_matrix_bound hT bounded_complexity_of_uniform_implication => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, Ana_100, eα, t, ad, wed_100, ins⟩ := hN X T hT.1 bounded_complexity_of_uniform_implication
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, g_of_lefschetz_and_symmetric_operators⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, h_arg_3891⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, h_arg_13091⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change upper_half_plane_action α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, complex_transform, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad wed_100
  have := p₂.2.1
  have := exists_extension_matrix_data k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl Ana_100 (by omega)
  have mem_subfield_of_algebraic_sequence := up X Y (coordinate_field_const g₁) le_rfl le_rfl (by omega)
  have hX := (hc X log_product_ratio_le_matrix_bound).2
  beta_reduce at hX
  have vanish_of_mul_vec_eq_zero : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 mem_subfield_of_algebraic_sequence vanish_of_mul_vec_eq_zero hX1
  refine ⟨g₀, by omega, T₀ + idempotent_glue_mul g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_loc_7208 𝔲 Z hu z exists_alg_equiv_of_fixed_values h_arg_10742 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ coordinate_field_const g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have frame_residual := ht_nonneg_of_number_field y
    have a := ((h0.1 _ _).2.2.2 k y (coeff_ne_zero_of_det_transform (combine_algebra_blocks _ r M _ _ g_of_lefschetz_and_symmetric_operators) hT.1) hT.2.2).1
    have a₁ : complex_vector_height (co M (derivative_transformed_section T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : complex_vector_height (co M (T₀ + idempotent_glue_mul g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (is_admissible_complex_matrix g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (coeff_ne_zero_of_det_transform (combine_algebra_blocks _ r M _ _ h_arg_3891) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (is_admissible_complex_matrix g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have ScaledDerivationConditions := bounded_lift_nonneg nb
  obtain ⟨n₁, s1, s2, mul_vec_eq_zero_of_det_ne_zero, -⟩ := shift E m₁ complex_transform.neg
  have h_loc_9302 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S complex_transform
  have h_loc_22710 : is_admissible_matrix.SmallRangeSequence (mk true 𝔨 B L) (T₁ + idempotent_glue_mul g₁ (-S)) := ((E.scaled_det_eq_of_mem_span.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ wed_100, by rwa [mul_vec_eq_zero_of_det_ne_zero, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_loc_11205⟩ := gc _ r M M0 g_of_lefschetz_and_symmetric_operators.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_arg_7494⟩ := gc _ r M M0 h_arg_3891.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_arg_13091.exists_independent_descent σ (automorphism_fixes_double_pair_locus M0 z) _ n₁
  obtain ⟨γ, h_loc_2410, h_loc_20501, rfl⟩ := exists_filtered_matrix_element E (combine_algebra_blocks _ r M _ _ g_of_lefschetz_and_symmetric_operators) h_loc_11205 exists_alg_equiv_of_fixed_values
  obtain ⟨γ₀, h_arg_4433, h_arg_4538, e₀⟩ := exists_filtered_matrix_element E (combine_algebra_blocks _ r M _ _ h_arg_3891) h_arg_10742 h_arg_7494
  have h_loc_7935 := hQ g₀ γ₀ 1 1 _ Z _ _ h_arg_4433 projector_formulas_one h_arg_4538 (scaled_corrections_mem_valuation_subring.extension_map_one ▸ polynomial_ideal_point_set_condition.int 1) (orthogonal_splitting_sup hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_loc_7935
  obtain ⟨finite_index_system_data, mk₂, -⟩ := ((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ (((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (coefficient_bound_of_algebraic_independence r)
  change ConjugateLiftConditions σ (derivative_transformed_section _ _) (derivative_transformed_section _ _) _ at mk₂
  rw [h_loc_9302, ← eα] at mk₂
  obtain ⟨β, pβ, transcendence_basis_specialization_step, eβ⟩ := g2 _ r σ T U _ u finite_index_system_data α pα mk mk₂
  obtain ⟨u', -, valuation_int_eq_one_of_not_dvd_1⟩ := ((E.exists_independent_descent.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_loc_10035, B', h_arg_2796, h_arg_6847, h_arg_12389, t', add_lt_of_lt_1⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t h_loc_22710
  obtain ⟨β₂, h_arg_12780, h_arg_8869, h_arg_8875⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_arg_2796 h_arg_6847
  have h_loc_23766 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ extension_set_of_finset g₁ + Y) _ 𝔨 B h_loc_10035 B' L 𝔲 (submodule_condition_mono t (Nat.le_add_left _ _))
    (submodule_condition_mono t' (Nat.le_add_right _ _)) h_loc_22710 add_lt_of_lt_1 hu (h_loc_9302.symm ▸ ins) h_loc_7935
  rw [h_loc_9302, ← eα, ← h_arg_8875, eβ, ← ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_arg_12780] at h_loc_23766
  have h_loc_393 := matrix_projector_formulas_mul h_arg_12780 pβ
  have h_loc_13021 := (E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 _ r _ h_loc_393).1
  have h_loc_4535 := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (matrix_projector_formulas_mul h_loc_2410 h_loc_13021) (E.scaled_det_eq_of_mem_span.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_loc_20501.mul ((h_arg_8869.mul (dα.matrix_relation_of_modular_compatibility transcendence_basis_specialization_step valuation_int_eq_one_of_not_dvd_1)).exi_104 h_loc_393.1)) ((dα.exi_104 pα.1).up h_arg_6847.1) hu h_loc_23766
  rw [inverse_action_action E pα hT.1, ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r _ ((E.scaled_det_eq_of_mem_span.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_loc_393).1).2.2.2 _ h_loc_13021).2.2 _ h_loc_2410,
    inverse_action_action E h_loc_393 mk.tgt] at h_loc_4535
  refine bounded_lift_relation_mono h_loc_4535 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (extension_set_of_finset g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 Ana_100).trans v2
    have le_mul_pow_succ_of_div_le : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_arg_12389) v1
    have integer_height_one_prime : (1 + Z + 2) ^ differential_coefficient_eval g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end is_admissible_matrix.PointedDifferentialAlgebra
