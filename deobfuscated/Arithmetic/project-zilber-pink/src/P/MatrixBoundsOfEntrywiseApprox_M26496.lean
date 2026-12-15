import P.BlockMatrixCommutatorEq_M17472
import P.LocalCongruenceOfIntertwining_M77392
import P.TrdegOfIndependentCoordinatePolynomial_M93026
import P.NormalizedWeightCoordinates_M39948

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.MatrixPolynomialBounds
open finite_scale_index finite_scale_index.L Matrix Filter Topology
open LinearMap (ker range)
theorem derivation_frame_base_change {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (a : E →ₗ[ℝ] E →ₗ[ℝ] E)
    (cm : ∀ v w u, a v w = 0 → a v (a w u) = a w (a v u)) {N : Set E} (o : IsOpen N) (ne : N.Nonempty)
    (sk : ∀ v ∈ N, ∀ u, a v (a v u) = 0 → a v u = 0) : ∃ v₀ ∈ N, ∀ᶠ v in 𝓝 v₀, ∀ w w', a v w = 0 → a v w' = 0 → a w w' = 0 := by
  have weighted_polynomial_degree : ∀ v ∈ N, ∀ᶠ v' in 𝓝 v, v' ∈ N ∧ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v m => by
    let φ : E →ₗ[ℝ] (range (a v) →L[ℝ] E) := LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ a.domRestrict₂ (range (a v))
    have e : ∀ v', Function.Injective (φ v') ↔ ∀ u, a v' (a v u) = 0 → a v u = 0 := fun v' => (injective_iff_map_eq_zero _).trans
      ⟨fun h u e => congrArg Subtype.val (h ⟨_, u, rfl⟩ e), by rintro h ⟨_, u, rfl⟩ e; exact Subtype.ext (h u e)⟩
    exact (o.eventually_mem m).and ((φ.continuous_of_finiteDimensional.continuousAt.eventually
      (ContinuousLinearMap.isOpen_injective.eventually_mem ((e v).2 (sk v m)))).mono fun v' => (e v').1)
  obtain ⟨v₀, m, exi_136⟩ := (InvImage.wf (fun v => Module.finrank ℝ (ker (a v))) wellFounded_lt).has_min N ne
  refine ⟨v₀, m, (weighted_polynomial_degree v₀ m).mono fun v ⟨m, h⟩ w w' e e' => ?_⟩
  have d := Submodule.finrank_add_finrank_le_of_disjoint (s := range (a v₀)) (t := ker (a v))
    (Submodule.disjoint_def.2 (by rintro _ ⟨u, rfl⟩; exact h u))
  rw [← (a v₀).finrank_range_add_finrank_ker, add_le_add_iff_left] at d
  obtain ⟨ε, ⟨m', h'⟩, e0⟩ := ((((Continuous.tendsto' (f := fun ε : ℝ => v + ε • w) (by fun_prop) 0 v (by simp)).eventually
    (weighted_polynomial_degree v m)).filter_mono (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have x : ∀ u, a (v + ε • w) u = a v u + ε • a w u := fun u => by rw [map_add, map_smul]; rfl
  have : a (v + ε • w) w' = 0 := (Submodule.eq_of_le_of_finrank_le (S₁ := ker (a (v + ε • w))) (S₂ := ker (a v)) (fun u k => h' u (by
    rw [x, ← cm v w u e, ← map_smul, ← map_add, ← x, show a (v + ε • w) u = 0 from k, map_zero])) (d.trans (not_lt.1 (exi_136 _ m')))).ge e'
  rw [x, e', zero_add] at this
  exact (smul_eq_zero.1 this).resolve_left e0
theorem low {n : ℕ} {M : transform_compatible n ℝ} (h : M.PosDef) : ∃ a > 0, ∀ u, ‖u‖ * ‖u‖ * a ≤ u ⬝ᵥ M *ᵥ u := by
  obtain ⟨a, p, k⟩ := (isCompact_sphere (0 : complex_coordinate_condition n ℝ) 1).exists_forall_le' (f := fun u => u ⬝ᵥ M *ᵥ u) (a := 0) (by fun_prop)
    fun u m => h.dotProduct_mulVec_pos (Metric.ne_of_mem_sphere m one_ne_zero)
  refine ⟨a, p, fun u => (norm_nonneg u).eq_or_lt.elim (fun e => by simp [norm_eq_zero.1 e.symm]) fun l => ?_⟩
  have := k (‖u‖⁻¹ • u) (by simp [norm_smul, l.ne'])
  rwa [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, le_inv_mul_iff₀ (mul_pos l l)] at this
theorem mab_100 {D : IsHypersurfacePresentation} {O : Set (complex_coordinate_condition D.n ℝ)} (o : IsOpen O) (ne : (O ∩ D.X).Nonempty) : (interior {v | (∃ x, x ∈ O ∧ x ∈ D.X ∧ ad D.L ℝ v *ᵥ x = 0) ∧
    ∀ w w', ad D.L ℝ v *ᵥ w = 0 → ad D.L ℝ v *ᵥ w' = 0 → ad D.L ℝ w *ᵥ w' = 0}).Nonempty := by
  obtain ⟨y, yo, hy⟩ := ne
  obtain ⟨c, -, Z⟩ := SeparatingCoordinateFamily.homogeneous_pullback_vanishing D.n
  obtain ⟨a, p, l⟩ := low (connectedComponentIn_subset _ _ hy).2
  obtain ⟨r, tendsto_inv_pow_at_top_zero, b⟩ := Metric.isOpen_iff.1 o y yo
  have h_lt_639 : IsOpen {v | c * polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors D y v < min 1 (r * r * a)} := isOpen_lt (by unfold polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings; fun_prop) continuous_const
  obtain ⟨v, m, k⟩ := derivation_frame_base_change (toLin'.toLinearMap ∘ₗ matrix_to_derivation_polynomial D.L ℝ) (fun v w u (e : ad D.L ℝ v *ᵥ w = 0) => (exists_section_derivative_matrix v w u).trans (by
    rw [e, ad_zero_2, zero_mulVec, zero_add]; rfl)) h_lt_639 ⟨y, by simp [polynomial_differentiation_condition_1.deriv_div_sub_of_eigenvectors, polynomial_differentiation_condition_1.quadratic_forms_eq_sum_embeddings, tendsto_inv_pow_at_top_zero, p]⟩ fun v m u (e : ad D.L ℝ v *ᵥ ad D.L ℝ v *ᵥ u = 0) => by
      obtain ⟨x, hx, -, -, k⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
      refine by_contra fun (c : ad D.L ℝ v *ᵥ u ≠ 0) => ?_
      have := (connectedComponentIn_subset _ _ hx).2.dotProduct_mulVec_pos c
      rw [star_trivial, neg_mulVec, ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, k _ e, mulVec_zero,
        smul_zero, add_zero, dotProduct_neg, ad_skew_adjoint, e, mulVec_zero, dotProduct_zero, neg_neg] at this
      exact this.false
  refine ⟨v, mem_interior_iff_mem_nhds.2 (((h_lt_639.eventually_mem m).mono fun v m => ?_).and k)⟩
  obtain ⟨x, hx, d, e, -⟩ := Z D le_rfl y hy v (lt_min_iff.1 m).1.le
  exact ⟨x, b (mem_ball_iff_norm.2 (lt_of_mul_self_lt_mul_self₀ tendsto_inv_pow_at_top_zero.le (lt_of_mul_lt_mul_right
    (((l _).trans d).trans_lt (lt_min_iff.1 m).2) p.le))), hx, (e x hx).2 rfl⟩
variable {F G : Sc}
theorem prime_quotient_substitution_relations (h : domain_vector_condition F G) : local_conjugate_weight_compatibility G := fun D R s =>
  have : K.DomainScaleBound (K.det_102 s.1) D 0 := ⟨s⟩
  K.P.expression_bound_condition_mono (K.bounded_relation_estimate s.1 (h := K.bounded_complex_series_relations)) ((graded_fraction_bound_1 h.1 R).trans (h.valuation_le_aeval_pow R 1))
theorem tor (h : domain_vector_condition F G) (is_semisimple_ad_of_commuting : rel_101 F) : rational_box_arithmetic_condition G := by
  intro D R O s o d ne
  have : K.DomainScaleBound (K.det_102 s.1) D 0 := ⟨s⟩
  have : ∀ (α : Type) [WeightedAutomorphyFactor ℝ α] (f : α → complex_coordinate_condition D.n ℝ) (i : ℕ) [K.section_coordinate_condition complex_series_value (K.det_102 s.1) f i], K.HasBoundedRelationComplexity complex_series_value (K.det_102 s.1) (fun _ a => f a ∈ O) (max 5 i + 2) :=
    K.HasBoundedRelationComplexity.eval_two_relation_of_algebraic_coefficients (S := fun _ y => y ∈ O) ⟨K.o097893 _ _ 5, K.P.expression_bound_condition_mono d (K.o097893 _ R 5)⟩
  obtain ⟨q, a, k⟩ := K.box_parametrization_principle.exists_finite_valuation_neighborhood (Fin D.n) (A 1 R) _ (s.1.trans (AckermannBounds_1.le_expanded_bound_of_level_le 1 R)) (K.bound_of_contains_special_linear s.1 _)
    (K.P.expression_bound_condition_mono (K.unary_relation_complexity_bound (K.det_102 s.1) 99) (K.special_linear_bound_aux s.1 99)) (mab_100 o ne)
  obtain ⟨⟨x, joint_or_coordinate_function, hx, e⟩, k⟩ := k (cartier_operator_of_perfect_field q) ((dist_self _).trans_le (by positivity))
  have m : ∀ {z}, z ∈ D.exists_common_valuation_denominator (ℚ ∙ q) ↔ ad D.L ℚ q *ᵥ z = 0 := mem_matrix_centralizer_iff.trans ⟨fun h => h q (Submodule.mem_span_singleton_self q), fun h x hx => by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [ad_smul_of_comm_ring, smul_mulVec, h, smul_zero]⟩
  have c0 : ∀ z ∈ D.exists_common_valuation_denominator (ℚ ∙ q), ad D.L ℝ (cartier_operator_of_perfect_field q) *ᵥ cartier_operator_of_perfect_field z = 0 := fun z h =>
    (real_ad_rat _ _).trans ((congrArg cartier_operator_of_perfect_field (m.1 h)).trans (funext fun _ => Rat.cast_zero))
  have norm_bound_operator_action : ∀ x ∈ D.exists_common_valuation_denominator (ℚ ∙ q), ∀ z ∈ D.exists_common_valuation_denominator (ℚ ∙ q), ad D.L ℚ x *ᵥ z = 0 := fun x a z b =>
    funext fun i => Rat.cast_eq_zero.1 (congrFun ((real_ad_rat x z).symm.trans (k _ _ (c0 x a) (c0 z b))) i)
  have adm : D.SmallRangeSequence (D.exists_common_valuation_denominator (ℚ ∙ q)) x := ⟨hx, fun x a z b => (norm_bound_operator_action x a z b).symm ▸ zero_mem _, mem_real_span_of_rational_duals.2 fun φ => m.2 (by
    rw [← linear_map_comp_rat_mul_vec, ← ad_rat_cast_2, e]; exact funext fun _ => φ.map_zero)⟩
  have ce : D.exists_common_valuation_denominator (D.exists_common_valuation_denominator (ℚ ∙ q)) = D.exists_common_valuation_denominator (ℚ ∙ q) :=
    le_antisymm (fun z k => m.2 (mem_matrix_centralizer_iff.1 k q (m.2 (ad_mul_vec_self_1 q)))) fun z k => mem_matrix_centralizer_iff.2 fun x a => norm_bound_operator_action x a z k
  have sl := (height_growth_bounds_iff.1 s).1.mono (diagonal_exponent_le_add_one h.1 R)
  have s1 := ((is_semisimple_ad_of_commuting D _ (ℚ ∙ q) ⊥ sl).2.2.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨Submodule.mem_span_singleton_self q,
    fun i => AckermannBounds_1.is_dependent_over_set_mono_1 (a i) ((Function.iterate_add_apply _ 5 1 R).ge.trans (graded_fraction_bound_1 h.1 R (k := 6)))⟩))).2.1
  exact ⟨x, joint_or_coordinate_function, _, adm, ce, s1.mono (h.valuation_le_aeval_pow R 2), (((is_semisimple_ad_of_commuting D _ _ ⊥ (sl.mono (diagonal_exponent_le_add_one h.1 _))).2.2.2 s1).2.2.2.2.1 x adm ce.ge).mono (h.valuation_le_aeval_pow R 3)⟩
end PolynomialMethods.prime_finset_condition_6.MatrixPolynomialBounds
