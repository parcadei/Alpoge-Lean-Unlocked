import P.DifferentialContinuityCondition_M73631
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
noncomputable section
namespace finite_scale_index
open Matrix Complex MvPolynomial
open SiegelGeometry (HomogeneousEliminationData ThresholdIndexedPath complex_family_growth exists_uniform_residue_bound ex)
namespace local_approximation_bound
open finite_scale_index.L
variable {n : ℕ} {D : IsHypersurfacePresentation} {U U' : RootCorootAxioms D.n} {x y : complex_coordinate_condition D.n ℝ} {γ : matrix_transformation_group D.n}

theorem matrix_mul_action_eq_comp_apply (γ δ : matrix_transformation_group n) (v : complex_coordinate_condition n ℝ) : arithmeticAction_1 (γ * δ) v = arithmeticAction_1 γ (arithmeticAction_1 δ v) := by
  change exists_congruent_lift_of_small_coordinates ℝ (γ * δ) *ᵥ v = exists_congruent_lift_of_small_coordinates ℝ γ *ᵥ exists_congruent_lift_of_small_coordinates ℝ δ *ᵥ v
  rw [lift_mul_eq_lift_add, mulVec_mulVec]
theorem one_matrix_action (v : complex_coordinate_condition n ℝ) : arithmeticAction_1 1 v = v := by
  change exists_congruent_lift_of_small_coordinates ℝ 1 *ᵥ v = v
  rw [matrix_lift_one, one_mulVec]
theorem action_matrix_mul_vec (γ : matrix_transformation_group n) : (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVec = arithmeticAction_1 γ := by
  have : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ := by ext i j; simp [exists_positive_trace_ratio, inv_height_bound_iff_mul_mem]
  rw [this]; rfl
theorem subset_group_saturation (Γ : Subgroup (matrix_transformation_group n)) (S : Set (complex_coordinate_condition n ℝ)) : S ⊆ mem_of_iterate_smul_relation Γ S := fun v h => ⟨1, Γ.one_mem, v, h, (one_matrix_action v).symm⟩
theorem aeval_mem_valuation_subring_2 (h : real_matrix_condition D.L D.y₀ γ) (hx : x ∈ D.X) : arithmeticAction_1 γ x ∈ D.X := h.2.subset ⟨x, hx, rfl⟩
theorem mem_homogeneous_system (hx : x ∈ D.X) : x ∈ homogeneous_system_of_integral_extension D.L := connectedComponentIn_subset _ _ hx
theorem map_mul_vec_eq_mul_vec_map_1 {m : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (a : complex_coordinate_condition n ℚ) : cartier_operator_of_perfect_field (A *ᵥ a) = exists_positive_trace_ratio A *ᵥ cartier_operator_of_perfect_field a := by
  funext i; simp [cartier_operator_of_perfect_field, exists_positive_trace_ratio, mulVec, dotProduct]
theorem int_mul_vec_cast_rat {m : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (a : complex_coordinate_condition n ℤ) : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (A *ᵥ a) = A.map (Int.cast : ℤ → ℚ) *ᵥ prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a := by
  funext i; simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mulVec, dotProduct]
theorem ad_rat_cast_2 (a : complex_coordinate_condition D.n ℚ) : ad D.L ℝ (cartier_operator_of_perfect_field a) = exists_positive_trace_ratio (ad D.L ℚ a) := by
  ext p q; simp [ad, cartier_operator_of_perfect_field, exists_positive_trace_ratio, Matrix.sum_apply]
theorem real_cast_bilinear_form (a b : complex_coordinate_condition D.n ℚ) : cartier_operator_of_perfect_field a ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ cartier_operator_of_perfect_field b = ((a ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ b : ℚ) : ℝ) := by
  simp [cartier_operator_of_perfect_field, scaled_mul_mem_filtration, mulVec, dotProduct]
theorem mem_real_span_of_rational_duals {V : RootCorootAxioms n} {a : complex_coordinate_condition n ℚ} (h : a ∈ V) : cartier_operator_of_perfect_field a ∈ derivation_residue_set V := Submodule.subset_span ⟨a, h, rfl⟩
theorem derivation_residue_set_mono_1 {V V' : RootCorootAxioms n} (h : V ≤ V') : derivation_residue_set V ≤ derivation_residue_set V' := Submodule.span_mono (Set.image_mono h)
theorem map_mem_of_generators_mem {V : RootCorootAxioms n} {E : Type} [AddCommGroup E] [Module ℝ E] (f : complex_coordinate_condition n ℝ →ₗ[ℝ] E) (W : Submodule ℝ E)
    (h : ∀ a ∈ V, f (cartier_operator_of_perfect_field a) ∈ W) {v : complex_coordinate_condition n ℝ} (wed_100 : v ∈ derivation_residue_set V) : f v ∈ W :=
  (Submodule.span_le (p := W.comap f)).2 (by rintro _ ⟨a, ha, rfl⟩; exact h a ha) wed_100
theorem ad_mul_vec_mem_2 (h : D.lie_subspace_compatible U y) {v : complex_coordinate_condition D.n ℝ} (wed_100 : v ∈ derivation_residue_set U) : ad D.L ℝ y *ᵥ v ∈ derivation_residue_set U :=
  map_mem_of_generators_mem (ad D.L ℝ y).mulVecLin _ h.2.2 wed_100
theorem mul_vec_mem_residue_set (h : D.lie_subspace_compatible U y) {v : complex_coordinate_condition D.n ℝ} (wed_100 : v ∈ derivation_residue_set U) : affine_map_intertwines D.L y *ᵥ v ∈ derivation_residue_set U := by
  rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem wed_100 (Submodule.smul_mem _ _ (ad_mul_vec_mem_2 h (ad_mul_vec_mem_2 h wed_100)))
theorem lie_compatible_of_small_range (h : D.SmallRangeSequence U y) : D.lie_subspace_compatible U y := ⟨h.1, h.2.1, fun a ha => by
  rw [ad_mul_vec_eq_neg_swap]
  exact neg_mem (map_mem_of_generators_mem (ad D.L ℝ (cartier_operator_of_perfect_field a)).mulVecLin _ (fun b hb => by
    rw [mulVecLin_apply, ad_rat_cast_2, ← map_mul_vec_eq_mul_vec_map_1]; exact mem_real_span_of_rational_duals (h.2.1 a ha b hb)) h.2.2)⟩
theorem bot_lie_subspace_properties (h : y ∈ D.X) : D.lie_subspace_compatible ⊥ y :=
  ⟨h, fun _ _ b hb => by rw [(Submodule.mem_bot ℚ).1 hb, mulVec_zero]; exact zero_mem _, fun a ha => by
    rw [(Submodule.mem_bot ℚ).1 ha, show cartier_operator_of_perfect_field (0 : complex_coordinate_condition D.n ℚ) = 0 by funext i; simp [cartier_operator_of_perfect_field], mulVec_zero]; exact zero_mem _⟩
theorem mem_analytic_sequence_of_transform (h : y ∈ D.X) : y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y := ⟨h, by rw [sub_self]; exact zero_mem _⟩
theorem chart_fiber_eq (h : x - y ∈ derivation_residue_set U) : D.analytic_sequence_of_auxiliary_hypotheses U x = D.analytic_sequence_of_auxiliary_hypotheses U y := Set.ext fun v => and_congr_right fun _ =>
  ⟨fun a => by simpa using add_mem a h, fun a => by simpa using sub_mem a h⟩
theorem is_closed_auxiliary_locus (h : IsClosed D.X) : IsClosed (D.analytic_sequence_of_auxiliary_hypotheses U y) :=
  h.inter ((derivation_residue_set U).closed_of_finiteDimensional.preimage (continuous_id.sub continuous_const))
theorem bilinear_form_eq_trace (u v : complex_coordinate_condition D.n ℝ) : u ⬝ᵥ D.exists_exponential_summability y *ᵥ v = -(u ⬝ᵥ scaled_mul_mem_filtration D.L ℝ *ᵥ affine_map_intertwines D.L y *ᵥ v) := by
  rw [IsHypersurfacePresentation.exists_exponential_summability, neg_mulVec, dotProduct_neg, mulVec_mulVec]; rfl
theorem matrix_pos_def_of_mem (h : y ∈ D.X) : (D.exists_exponential_summability y).PosDef := (mem_homogeneous_system h).2
theorem eq_zero_of_residue_pairings (h : D.lie_subspace_compatible U y) {w : complex_coordinate_condition D.n ℚ} (hw : w ∈ U) (o : ∀ a ∈ U, w ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ a = 0) : w = 0 := by
  by_contra ne
  have p := (matrix_pos_def_of_mem h.1).dotProduct_mulVec_pos (x := cartier_operator_of_perfect_field w) fun e => ne (funext fun i => by simpa [cartier_operator_of_perfect_field] using congrFun e i)
  have z := map_mem_of_generators_mem (Matrix.toLinearMap₂' ℝ (scaled_mul_mem_filtration D.L ℝ) (cartier_operator_of_perfect_field w)) ⊥ (fun a ha => by
    rw [Matrix.toLinearMap₂'_apply', real_cast_bilinear_form, o a ha]; simp) (mul_vec_mem_residue_set h (mem_real_span_of_rational_duals hw))
  rw [Matrix.toLinearMap₂'_apply', Submodule.mem_bot] at z
  rw [star_trivial, bilinear_form_eq_trace, z, neg_zero] at p
  exact p.false
theorem matrix_condition_map (h : real_matrix_condition D.L D.y₀ γ) {N : ℕ} (d : D.subalgebra_compatibility U N) : D.subalgebra_compatibility (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) N := by
  refine ⟨d.1, fun a => ?_⟩
  obtain ⟨b, hb, o⟩ := d.2 (γ⁻¹.1 *ᵥ a)
  refine ⟨γ.1 *ᵥ b, ⟨_, hb, (int_mul_vec_cast_rat _ _).symm⟩, ?_⟩
  rintro _ ⟨v, wed_100, rfl⟩
  have e : (N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ.1 *ᵥ b) = exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ ((N : ℚ) • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (γ⁻¹.1 *ᵥ a) - prime_dvd_of_deriv_eq_zero_of_residue_eq_zero b) := by
    rw [mulVec_sub, mulVec_smul, int_mul_vec_cast_rat, int_mul_vec_cast_rat, mulVec_mulVec, (lift_mul_inv_and_inv_mul γ).1, one_mulVec]
  rw [e, ← o v wed_100, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ exists_congruent_lift_of_small_coordinates ℚ γ *ᵥ v = _
  rw [mulVec_mulVec, mulVec_mulVec, transpose_mul_form_mul_eq_1 h]
theorem trdeg_of_independent_coordinate_polynomials (lv : F.CanonicalHeights_1) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (h : real_matrix_condition D.L D.y₀ γ) (o : D.lie_subspace_compatible U y) :
    D.lie_subspace_compatible (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) ∧ arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) ∧
      D.dyadic_quadratic_valuation_bound (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) (arithmeticAction_1 γ y) = D.dyadic_quadratic_valuation_bound U y := by
  obtain ⟨a, b, c, -⟩ := lie_compatible_arithmetic_action D D _ U y ((lv D 1).2 γ h) o
  rw [action_matrix_mul_vec] at a b c
  exact ⟨a, b, c⟩
theorem mem_residue_set_map {v : complex_coordinate_condition D.n ℝ} (wed_100 : v ∈ derivation_residue_set U) : arithmeticAction_1 γ v ∈ derivation_residue_set (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) := by
  rw [← action_matrix_mul_vec]
  exact map_mem_of_generators_mem (exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ)).mulVecLin _ (fun a ha => by rw [mulVecLin_apply, ← map_mul_vec_eq_mul_vec_map_1]; exact mem_real_span_of_rational_duals ⟨a, ha, rfl⟩) wed_100

theorem polynomial_atlas_of_valuation (lv : F.CanonicalHeights_1) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (polynomial_continuity_2 : F.polynomial_continuity_condition_17) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (alg : alg_of_size_of_invariant_siegel_quot) : F.extension_polynomial_atlas_condition := by
  rintro D _ κ _ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b rfl
  have iterated_directional_deriv : ∀ U y, D.SmallRangeSequence U y → exists_uniform_specialization_bounds D.L D.y₀ U = D.analytic_sequence_of_auxiliary_hypotheses U y := fun U y a => Set.ext fun v => and_congr_right fun _ =>
    ⟨fun h => sub_mem h a.2.2, fun h => by have := add_mem h a.2.2; rwa [sub_add_cancel] at this⟩
  have sp : ∀ S, D.is_subalgebra_orbit_image S ↔ ∃ U y, D.SmallRangeSequence U y ∧ S = mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) := fun S =>
    ⟨fun ⟨U, s, ⟨y, hy⟩, e⟩ => ⟨U, y, ⟨hy.1, s, hy.2⟩, by rw [← iterated_directional_deriv U y ⟨hy.1, s, hy.2⟩]; exact e⟩,
      fun ⟨U, y, a, e⟩ => ⟨U, a.2.1, ⟨y, a.1, a.2.2⟩, by rw [iterated_directional_deriv U y a]; exact e⟩⟩
  refine ⟨sp, fun p hp => ?_⟩
  have am := (count_le_succ_height_mul_pi D ⊥ p (bot_lie_subspace_properties hp)).2.2.2.2.1
  have le : ∀ U, D.SmallRangeSequence U p → D.analytic_sequence_of_auxiliary_hypotheses (D.subobject_of_weighted_submodule p) p ⊆ D.analytic_sequence_of_auxiliary_hypotheses U p := fun U a v h => ⟨h.1, derivation_residue_set_mono_1 (V := D.subobject_of_weighted_submodule p) (sInf_le a.2) h.2⟩
  have mv : ∀ U y, D.SmallRangeSequence U y → p ∈ mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3) (D.analytic_sequence_of_auxiliary_hypotheses U y) → ∃ γ ∈ D.norm_kronecker_eq_mul 3, D.SmallRangeSequence (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p ∧
      arithmeticAction_1 γ '' D.analytic_sequence_of_auxiliary_hypotheses U y = D.analytic_sequence_of_auxiliary_hypotheses (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p ∧ D.dyadic_quadratic_valuation_bound (U.map (inv_height_bound_iff_mul_mem γ).mulVecLin) p = D.dyadic_quadratic_valuation_bound U y := by
    rintro U y a ⟨γ, hγ, v, wed_100, rfl⟩
    obtain ⟨o, e⟩ := (polynomial_continuity_2 D U y (lie_compatible_of_small_range a)).1 v wed_100
    obtain ⟨c, d, f⟩ := trdeg_of_independent_coordinate_polynomials lv lie_compatible_arithmetic_action (((lv D 3).1 γ).1 hγ).1 o
    exact ⟨γ, hγ, ⟨hp, c.2.1, mem_residue_set_map (by simpa using add_mem wed_100.2 a.2.2)⟩, by rw [← d, chart_fiber_eq wed_100.2], f.trans e⟩
  have mollify_support_and_fderiv := fun U y (a : D.SmallRangeSequence U y) => (alg D 3 κ θ 𝒯 m0 ad_cube_apply_eq_ad_apply b U y (lie_compatible_of_small_range a)).2
  have mul_idempotent_both : p ∈ D.witt_lift_neighborhood p := subset_group_saturation _ _ (mem_analytic_sequence_of_transform hp)
  refine ⟨⟨⟨(sp _).2 ⟨_, _, am, rfl⟩, mul_idempotent_both⟩, fun S h => ?_⟩, mollify_support_and_fderiv _ _ am, fun N => ⟨?_, ?_⟩⟩
  · obtain ⟨U, y, a, rfl⟩ := (sp S).1 h.1
    obtain ⟨γ, hγ, c, d, -⟩ := mv U y a h.2
    rintro _ ⟨δ, hδ, v, wed_100, rfl⟩
    obtain ⟨w, hw, rfl⟩ := d.symm.subset (le _ c wed_100)
    exact ⟨δ * γ, mul_mem hδ hγ, w, hw, (matrix_mul_action_eq_comp_apply _ _ _).symm⟩
  · rintro ⟨U, y, a, d, e⟩
    obtain ⟨γ, hγ, c, -, f⟩ := mv U y a (e ▸ mul_idempotent_both)
    exact ⟨_, c, f.trans ((mollify_support_and_fderiv U y a).symm.trans ((congrArg _ e.symm).trans (mollify_support_and_fderiv _ _ am))),
      matrix_condition_map (((lv D 3).1 γ).1 hγ).1 d⟩
  · rintro ⟨U, a, e, d⟩
    exact ⟨U, p, a, d, congrArg (mem_of_iterate_smul_relation (D.norm_kronecker_eq_mul 3)) (((polynomial_continuity_2 D _ p (lie_compatible_of_small_range am)).2.1 U (lie_compatible_of_small_range a) (le U a)).2 e.le)⟩
end local_approximation_bound

end finite_scale_index
