import P.SymOfSymmetric_M91479
set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def integral_function_subring {G : ℕ} (a n : Fin G) : WittCoordinateLift G := single a n 1 + single n a 1
theorem integral_matrix_symmetric {G : ℕ} (a n : Fin G) : (integral_function_subring a n).IsSymm := by
  rw [integral_function_subring, IsSymm, transpose_add, transpose_single, transpose_single, add_comm]

theorem norm_kronecker_eq_mul {M L : ℕ} (hL : 0 < L) (h : M ∣ L) : ∃ ι : FiniteRelationWitnesses g M → FiniteRelationWitnesses g L, ∀ (T : WittCoordinateLift (g + r)) o c,
    co M T (o, c) = co L T (o, ι c) := by
  obtain ⟨q, rfl⟩ := h
  have hq : 0 < q := Nat.pos_of_mul_pos_left hL
  have e : ∀ a : ℕ, ((a * q : ℕ) : ℚ) / (M * q : ℕ) = (a : ℚ) / M := fun a => by
    push_cast
    exact mul_div_mul_right _ _ (by exact_mod_cast hq.ne')
  exact ⟨fun c i => ⟨c i * q, Nat.mul_lt_mul_of_pos_right (c i).2 hq⟩, fun T o c => by simp only [co, e]⟩

theorem arithmetic_action_compatibility (exists_square_decomposition_of_quartic : nondegenerate_matrix_conditions) (dot_product_singleton_words : matrix_translation_half_bound) (ad_cube_apply_eq_ad_apply : exists_action_period_matrix_bound) {γ : GermExpressionBound (g + r)} (hγ : laurent_series_compatible γ) : ∃ γ₀ : GermExpressionBound g, γ₀.1 = algebraic_descent_of_valuation_tests γ.1 ∧
    ∀ T ∈ theta_coordinate_value_pow_four_transform g r, local_component_lifting (arithmeticAction_1 γ.1 T) = arithmeticAction_1 γ₀.1 (local_component_lifting T) ∧ arithmeticAction_1 γ₀.1 (local_component_lifting T) ∈ exi_130 g ∧ (den γ.1 T).det ≠ 0 ∧
      (den γ₀.1 (local_component_lifting T)).det ≠ 0 ∧ (∀ i a, den γ.1 T (Fin.natAdd g i) a = (1 : WittCoordinateLift (g + r)) (Fin.natAdd g i) a) ∧
      ∀ a b, den γ.1 T (Fin.castAdd r a) (Fin.castAdd r b) = den γ₀.1 (local_component_lifting T) a b := by
  obtain ⟨bracket_quadratic_form_le, γ₀, -, -, definable_formula_exists_arrays, -⟩ := (dot_product_singleton_words g r).2.2.1 γ hγ
  obtain ⟨shifted_commutator_sandwich_eq_zero, -, mul_106⟩ := (dot_product_singleton_words g r).1 ℚ
  obtain ⟨γ', h1, b, c, h2, h3⟩ := (shifted_commutator_sandwich_eq_zero _).1 bracket_quadratic_form_le
  have h5 : γ' = exists_derivation_over_algebraic_extension γ₀.1 := by rw [← (mul_106 γ' h1 b c).1, ← h3, definable_formula_exists_arrays]; rfl
  subst h5
  have row : ∀ i x, γ.1 (.inr (Fin.natAdd g i)) x = (1 : upper_half_plane_relation (g + r) ℤ) (.inr (Fin.natAdd g i)) x := fun i x => by
    obtain ⟨x, rfl⟩ := (spe_100 g r).surjective x
    have h4 := congrFun (congrFun h3 (spe_100 g r (.inr (.inr i)))) (spe_100 g r x)
    change γ.1 (spe_100 g r (.inr (.inr i))) _ = (1 : upper_half_plane_relation (g + r) ℤ) (spe_100 g r (.inr (.inr i))) _
    apply Int.cast_injective (α := ℚ)
    refine h4.trans ?_
    simp only [rel_index_bound_and_finite_cover, eval_sum_elim_eq_algebra_map_mul, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Matrix.one_apply,
      EmbeddingLike.apply_eq_iff_eq]
    rcases x with x | x | x <;> simp [Matrix.one_apply]
  have col : ∀ a j, γ.1 (.inr a) (.inl (Fin.natAdd g j)) = 0 := fun a j => by
    simpa [low] using congrFun (hγ j) (.inr a)
  refine ⟨γ₀, definable_formula_exists_arrays, fun T hm => ?_⟩
  have hτ : local_component_lifting T ∈ exi_130 g := hm.2
  have d := (((exists_square_decomposition_of_quartic g).2.1 γ₀).2 _ hτ).1
  refine ⟨?_, ?_, by rwa [(ad_cube_apply_eq_ad_apply g r).2.2.1 γ hγ, ← definable_formula_exists_arrays], d, fun i a => ?_, fun a b => ?_⟩
  · obtain ⟨a1, a2, -⟩ := (ad_cube_apply_eq_ad_apply g r).1 T hm
    rw [(exists_square_decomposition_of_quartic g).1]
    conv_lhs => rw [(exists_square_decomposition_of_quartic _).1, h3, ← a1, ((ad_cube_apply_eq_ad_apply g r).2.1 _ hτ _ _ a2).2.2.2.2 _ h1 b c h2]
    ext i j
    simp [local_component_lifting, field_range_le_of_ratios_generate]
  · rw [(exists_square_decomposition_of_quartic g).1]
    exact (((exists_square_decomposition_of_quartic g).2.2.2 _ h1).2 _ hτ).1
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, row, Matrix.one_apply]
  · simp [den, toBlocks₂₁, toBlocks₂₂, Matrix.mul_apply, Fin.sum_univ_add, col, definable_formula_exists_arrays, algebraic_descent_of_valuation_tests, local_component_lifting]

theorem differentiability_of_analytic_data : analytic_coordinate_condition_11 := by
  intro exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply deriv_eq_sub_base_value linear_independence_eq evr_100 combine_algebra_blocks homogeneous_relation_matrix h_arg_742 g r M L c 𝒯 good hM h2 hL c₀ y k
  have B := combine_algebra_blocks g r L c 𝒯 good
  obtain ⟨op, -, 𝓗, hH, -, -, co_mul_vec_eq_map_of_real_mul_vec, -⟩ := homogeneous_relation_matrix g r
  obtain ⟨ι, hι⟩ := norm_kronecker_eq_mul (g := g) (r := r) good.field_tower_polynomial_criterion.1 ((dvd_pow_self M two_ne_zero).trans hL)
  have nu : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, co M T (none, c₀) = number_field_evaluation_estimate M (local_component_lifting T) c₀ :=
    fun T hT => (((evr_100 g r).1 T hT).2.2.2 M (none, c₀)).2
  have transfer_definable_iff_from_distinguished_model : ∀ v ∈ commutator_eq_pairing_smul g r, number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀ ≠ 0 → ∀ κ,
      DifferentiableAt ℂ (fun x => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym x) κ) v := fun v wed_100 h0 κ =>
    (AnalyticAt.div (g := fun v => co M (sym v) (none, c₀)) (((hH _).1 (co_mul_vec_eq_map_of_real_mul_vec M κ)).1 v wed_100)
      (((hH _).1 (co_mul_vec_eq_map_of_real_mul_vec M (none, c₀))).1 v wed_100) ((nu _ wed_100).trans_ne h0)).differentiableAt
  have st : ∀ γ ∈ iterated_ratio_analytic_criterion g r L, ∀ v ∈ commutator_eq_pairing_smul g r, sym (act_on_analytic_coordinates γ v) = arithmeticAction_1 γ.1 (sym v) ∧ act_on_analytic_coordinates γ v ∈ commutator_eq_pairing_smul g r ∧
      ∃ s : ℂ, s ≠ 0 ∧ co L (arithmeticAction_1 γ.1 (sym v)) = s • co L (sym v) ∧
        ∀ κ, co M (sym (act_on_analytic_coordinates γ v)) κ = s * co M (sym v) κ := fun γ hγ v wed_100 => by
    obtain ⟨p1, p2⟩ := (B.mem γ).1 hγ
    obtain ⟨γ₀, -, h⟩ := arithmetic_action_compatibility exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply p1
    obtain ⟨a1, a2, a3, -⟩ := h _ wed_100
    have e := ((deriv_eq_sub_base_value _ v).2 γ a3).2.1
    obtain ⟨s, s0, s1⟩ := p2 _ wed_100
    refine ⟨e, ⟨sym_apply_comm _, ?_⟩, s, s0, s1, fun κ => ?_⟩
    · change local_component_lifting _ ∈ _
      rwa [e, a1]
    · rw [e, ← Prod.mk.eta (p := κ), hι, hι, s1]; rfl
  refine ⟨fun γ hγ => ?_, fun v wed_100 h0 hk hw => ?_, ?_⟩
  · obtain ⟨γ₀, q, h⟩ := arithmetic_action_compatibility exists_square_decomposition_of_quartic dot_product_singleton_words ad_cube_apply_eq_ad_apply ((B.mem γ).1 hγ).1
    obtain ⟨ε, e1, e2, spe_100⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ congruent_at_prime (2 * M ^ 2) γ₀.1 (ε • 1) ∧ (0 < r → ε = 1) := by
      have d : ((2 * M ^ 2 : ℕ) : ℤ) ∣ (2 * L : ℕ) := Int.natCast_dvd_natCast.2 (mul_dvd_mul_left 2 hL)
      rcases (B.symplectic_phase_eq γ hγ).1 with h1 | ⟨h0, h1⟩
      · exact ⟨1, .inl rfl, fun i j => d.trans (by rw [q, one_smul]; exact h1 i j), fun _ => rfl⟩
      · exact ⟨-1, .inr rfl, fun i j => d.trans (by rw [q, neg_one_smul]; exact h1 i j), fun h => absurd h0 h.ne'⟩
    refine ⟨ε, by rcases e1 with rfl | rfl <;> simp, fun v wed_100 h0 => ?_⟩
    obtain ⟨a1, -, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h _ wed_100
    obtain ⟨s1, s2, s, s0, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st γ hγ v wed_100
    have n0 : number_field_evaluation_estimate M (local_component_lifting (sym (act_on_analytic_coordinates γ v))) c₀ ≠ 0 := by
      rw [← nu _ s2, mul_vec_eq_zero_of_det_ne_zero, nu _ wed_100]; exact mul_ne_zero s0 h0
    ext a b
    rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
    induction b using Fin.addCases with
    | left b =>
      induction a using Fin.addCases with
      | left a =>
        have t1 : sym (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) = local_component_lifting (sym v) := sym_of_symmetric wed_100.2.1
        have t2 := congrFun ((h_arg_742 g M hM h2).2 γ₀ ε e1 e2 (scalar_tower_polynomial_comparison (local_component_lifting (sym v))) (by
          change sym _ ∈ exi_130 g
          rw [t1]; exact wed_100.2) c₀ (y b)) a
        rw [((deriv_eq_sub_base_value _ _).2 γ₀ (by rwa [t1])).2.1, t1, ← a1, ← s1] at t2
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at t2
        simp only [AffineLieDomainMap, of_apply, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, mul_zero,
          Finset.sum_const_zero, add_zero, iterate_ack_le_higher_ack, ← mul_div_assoc, ← Finset.sum_div]
        rw [div_eq_div_iff n0 h0]
        linear_combination t2
      | right a =>
        simp only [iterate_two_pow_le_ack]
        rw [← Matrix.mul_apply, Matrix.one_mul]
        simp only [AffineLieDomainMap, of_apply, Fin.addCases_left, Fin.addCases_right, mul_zero]
    | right i =>
      simp only [AffineLieDomainMap, of_apply, Fin.addCases_right, spe_100 i.pos, Int.cast_one, one_mul]
      generalize ((some ⟨(i, i), le_rfl⟩, k i) : is_admissible_complex_matrix g r M) = κ
      have t1 : (fun x => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym x) κ) =ᶠ[𝓝 v]
          (fun x => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym x) κ) ∘ act_on_analytic_coordinates γ :=
        (op.eventually_mem wed_100).mono fun x hx => by
          obtain ⟨-, -, s, s0, -, mul_vec_eq_zero_of_det_ne_zero⟩ := st γ hγ x hx
          simp only [Function.comp_apply, F.exists_intermediate_field_with_indep_generators, mul_vec_eq_zero_of_det_ne_zero, mul_div_mul_left _ _ s0]
      have t2 : ∑ x, den γ.1 (sym v) a x • scalar_tower_polynomial_comparison (integral_function_subring x (Fin.natAdd g i)) =
          scalar_tower_polynomial_comparison ((den γ.1 (sym v))ᵀ * integral_function_subring a (Fin.natAdd g i) * den γ.1 (sym v)) := by
        generalize den γ.1 (sym v) = j at iterate_two_pow_le_ack
        funext p
        simp only [Finset.sum_apply, Pi.smul_apply, scalar_tower_polynomial_comparison, integral_function_subring, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply,
          smul_eq_mul, mul_add, Finset.sum_add_distrib, single_eq_single_vecMulVec_single, mul_vecMulVec, vecMulVec_mul,
          vecMulVec_apply]
        simp [iterate_two_pow_le_ack, Pi.single_apply, Matrix.one_apply, eq_comm]
      have matrix_submodule_bound_combined := linear_independence_eq _ γ v (scalar_tower_polynomial_comparison ((den γ.1 (sym v))ᵀ * integral_function_subring a (Fin.natAdd g i) * den γ.1 (sym v))) a3
      have u := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 a3)
      have u' : IsUnit (den γ.1 (sym v))ᵀ := by rwa [Matrix.isUnit_transpose]
      rw [sym_of_symmetric (by rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, (integral_matrix_symmetric _ _).eq,
        Matrix.mul_assoc]), u.mul_left_inj, u'.mul_right_inj] at matrix_submodule_bound_combined
      have integral_base_of_positive_level := congrArg (fderiv ℂ (fun x => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym x) κ) v) t2
      simp only [map_sum, map_smul, smul_eq_mul] at integral_base_of_positive_level
      refine Eq.trans ?_ integral_base_of_positive_level.symm
      rw [t1.fderiv_eq, fderiv_comp v (transfer_definable_iff_from_distinguished_model _ s2 n0 κ) ((deriv_eq_sub_base_value _ v).2 γ a3).1.differentiableAt,
        ContinuousLinearMap.comp_apply, ← comparison_sym (fderiv ℂ (act_on_analytic_coordinates γ) v _), matrix_submodule_bound_combined]
      rfl
  · have t1 : ∀ i' i : Fin r, AffineLieDomainMap M c₀ y k v (Fin.natAdd g i') (Fin.natAdd g i) =
        F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I * (integral_function_subring i' i i i / 2)) := by
      intro i' i
      have e : ∀ t : ℂ, F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym (v + t • scalar_tower_polynomial_comparison (integral_function_subring (Fin.natAdd g i') (Fin.natAdd g i))))
          (some ⟨(i, i), le_rfl⟩, k i) = F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) *
            exp (2 * Real.pi * I * (integral_function_subring i' i i i / 2) * t) := fun t => by
        obtain ⟨-, a2, -, le_one_sub_inv_mul⟩ := (ad_cube_apply_eq_ad_apply g r).1 _ wed_100
        have iterate_two_pow_le_ack : t • integral_function_subring (Fin.natAdd g i') (Fin.natAdd g i) = idempotent_glue_mul g (t • integral_function_subring i' i) := by
          have ne : ∀ (j : Fin r) (p : Fin g), Fin.natAdd g j ≠ Fin.castAdd r p := fun j p e =>
            Sum.inr_ne_inl (finSumFinEquiv.injective (a₁ := .inr j) (a₂ := .inl p) e)
          ext p q
          induction p using Fin.addCases <;> induction q using Fin.addCases <;>
            simp [idempotent_glue_mul, integral_function_subring, Matrix.single_apply, ne, mul_add]
        obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, -⟩ := (ad_cube_apply_eq_ad_apply g r).2.1 (local_component_lifting (sym v)) wed_100.2 (elliptic_quotient_parameter (sym v)) _ (a2.add ((integral_matrix_symmetric i' i).smul t))
        have definable_eq : (fun j => (exi_110 (some ⟨(i, i), le_rfl⟩) j : ℂ)) = Pi.single i 1 := funext fun j => by
          simp [exi_110, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
        rw [sym_add_smul_1, sym_of_symmetric (integral_matrix_symmetric _ _), iterate_two_pow_le_ack, le_one_sub_inv_mul, F.exists_intermediate_field_with_indep_generators, F.exists_intermediate_field_with_indep_generators, nu _ c1, nu _ wed_100, (((evr_100 g r).1 _ c1).2.2.2 M _).1,
          (((evr_100 g r).1 _ wed_100).2.2.2 M _).1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, definable_eq, ex, ex, div_mul_eq_mul_div _ (number_field_evaluation_estimate M _ _), mul_assoc (exi_113 _ _ _ _),
          ← exp_add]
        congr 3
        simp
        ring
      have d1 := (transfer_definable_iff_from_distinguished_model v wed_100 h0 (some ⟨(i, i), le_rfl⟩, k i)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
        (((hasDerivAt_id (0 : ℂ)).smul_const (scalar_tower_polynomial_comparison (integral_function_subring (Fin.natAdd g i') (Fin.natAdd g i)))).const_add v) (by simp)
      have d2 := ((((hasDerivAt_id (0 : ℂ)).const_mul (2 * Real.pi * I * (integral_function_subring i' i i i / 2))).cexp).const_mul
        (F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i))).congr_of_eventuallyEq (.of_forall e)
      have d3 := d1.unique d2
      simp only [one_smul, id, mul_zero, exp_zero, mul_one, one_mul] at d3
      simp only [AffineLieDomainMap, of_apply, Fin.addCases_right]
      exact d3
    have t2 : (AffineLieDomainMap M c₀ y k v).submatrix finSumFinEquiv finSumFinEquiv = fromBlocks
        ((number_field_evaluation_estimate M (local_component_lifting (sym v)) c₀)⁻¹ • of fun j a => lifted_complex_coordinate (local_component_lifting (sym v)) (fun i => ((y a i : ℕ) : ℂ) / M) j)
        ((AffineLieDomainMap M c₀ y k v).submatrix (Fin.castAdd r) (Fin.natAdd g)) 0
        (diagonal fun i => F.exists_intermediate_field_with_indep_generators (co M) (none, c₀) (sym v) (some ⟨(i, i), le_rfl⟩, k i) * (2 * Real.pi * I)) := by
      ext (a | a) (b | b)
      · simp [AffineLieDomainMap, div_eq_inv_mul]
      · rfl
      · simp [AffineLieDomainMap]
      · refine (t1 a b).trans ?_
        by_cases e : a = b
        · simp [e, integral_function_subring]
        · simp [e, integral_function_subring]
    rw [← det_submatrix_equiv_self finSumFinEquiv, t2, det_fromBlocks_zero₂₁, det_smul, det_diagonal]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (inv_ne_zero h0)) hw) (Finset.prod_ne_zero_iff.2 fun i _ =>
      mul_ne_zero (div_ne_zero (hk i) (by rwa [nu _ wed_100])) two_pi_I_ne_zero)
  · obtain ⟨e, e0, he⟩ := B.mono
    have n0 : 0 < e * Fintype.card (Equiv.Perm (FiniteRelationWitnesses g L)) := Nat.mul_pos e0 Fintype.card_pos
    refine ⟨_, n0, fun γ hγ v wed_100 => ?_⟩
    obtain ⟨π, ζ, map_zeta_ratio_inv_action, -, determinant_product_equations_of_fintype⟩ := he γ ((B.mem γ).1 hγ).1
    obtain ⟨s₀, unit_equation_ratio_height_le, four_tuple_coordinates⟩ := determinant_product_equations_of_fintype _ wed_100
    obtain ⟨-, s2, s, -, s1, mul_vec_eq_zero_of_det_ne_zero⟩ := st γ hγ v wed_100
    have it : ∀ (j : ℕ) c, (s ^ e) ^ j * co L (sym v) (none, ((show Equiv.Perm (FiniteRelationWitnesses g L) from π none) ^ j) c) ^ e =
        (s₀ ^ e) ^ j * co L (sym v) (none, c) ^ e := fun j => by
      induction j with
      | zero => exact fun _ => rfl
      | succ j ih =>
        intro c
        have h1 := congrArg (· ^ e) (four_tuple_coordinates (none, c))
        simp only [s1, Pi.smul_apply, smul_eq_mul, mul_pow, map_zeta_ratio_inv_action, mul_one] at h1
        rw [pow_succ' (s ^ e), pow_succ (show Equiv.Perm (FiniteRelationWitnesses g L) from π none), Equiv.Perm.mul_apply, mul_assoc, ih,
          mul_left_comm, h1, pow_succ, mul_assoc]
    have h1 := it (Fintype.card (Equiv.Perm (FiniteRelationWitnesses g L))) (ι c₀)
    rw [pow_card_eq_one, Equiv.Perm.one_apply, ← hι] at h1
    rw [← nu _ s2, ← nu _ wed_100, mul_vec_eq_zero_of_det_ne_zero, mul_pow]
    by_cases h0 : co M (sym v) (none, c₀) = 0
    · rw [h0, zero_pow (by omega), mul_zero, mul_zero]
    rw [pow_mul' s, pow_mul s, mul_right_cancel₀ (pow_ne_zero e h0) h1, pow_mul (det _), ← unit_equation_ratio_height_le, pow_mul' s₀,
      pow_right_comm]

end is_admissible_matrix.holds_for_admissible_forms.intermediate_field_property_2
