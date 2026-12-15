import P.ExistsDualCoordinateExpansion_M56106

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix.C
open Matrix Complex SiegelGeometry Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem witt_lie_lift_bot (T : WittCoordinateLift (g + r)) : witt_lie_lift ⊥ T = subobject_of_weighted_submodule T :=
  sup_eq_left.2 (LieSubalgebra.lieSpan_le.2 (by rintro _ ⟨S, h, rfl⟩; simp [(Submodule.mem_bot ℚ).1 h]))
theorem add_block_eq_reconstruct (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s S : WittCoordinateLift r) : field_range_le_of_ratios_generate τ v (S + s) = field_range_le_of_ratios_generate τ v s + idempotent_glue_mul g S := by
  ext i j
  simp only [field_range_le_of_ratios_generate, idempotent_glue_mul, reindex_apply, submatrix_apply, Matrix.add_apply]
  rcases finSumFinEquiv.symm i with a | a <;> rcases finSumFinEquiv.symm j with b | b <;> simp
  ring
theorem local_component_lifting_recover (τ : WittCoordinateLift g) (v : is_projective_tensor_power g r ℝ) (s : WittCoordinateLift r) : local_component_lifting (field_range_le_of_ratios_generate τ v s) = τ := by ext i j; simp [local_component_lifting, field_range_le_of_ratios_generate]
theorem symmetric_of_mem_extended_subspace {U : Sub r} (h : ∀ S ∈ U, S.IsSymm) {S : WittCoordinateLift r} (m : S ∈ extend_matrix_subspace ℂ U) : S.IsSymm := by
  induction m using Submodule.span_induction with
  | mem x hx => obtain ⟨A, a, rfl⟩ := hx; exact (h A a).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem span_products_eq_prod_span : PlaceSpecialization (0 : upper_half_plane_relation g ℚ) := by simp [PlaceSpecialization]
def exi_103 (S : WittCoordinateLift r) (o : analytic_index_space r) : ℂ := (fun j => (exi_110 o j : ℂ)) ⬝ᵥ S *ᵥ (fun j => (exi_110 o j : ℂ)) / 2
theorem coeff_ne_zero_of_det_transform {M : ℕ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (combine_algebra_blocks : ThetaMonodromyCriterion g r M 𝒯) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) :
    co M T ≠ 0 := fun e => let ⟨c, hc⟩ := (combine_algebra_blocks.off T h).2 none; hc (congrFun e _)
theorem analytic_at_matrix_transform (evr_100 : vector_submodule_of_matrix) {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φ : E → WittCoordinateLift (g + r)} {w : E}
    (h : ∀ i j, AnalyticAt ℂ (fun w => Φ w i j) w) (m : Φ w ∈ theta_coordinate_value_pow_four_transform g r) (M : ℕ) (k : is_admissible_complex_matrix g r M) :
    AnalyticAt ℂ (fun w => co M (Φ w) k) w :=
  AnalyticAt.comp (g := fun T' : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of T') k) (f := fun w i j => Φ w i j)
    (((evr_100 g r).1 _ m).2.2.1 _) (analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 fun j => h i j)
theorem coeff_none_eq_eval (evr_100 : vector_submodule_of_matrix) {M : ℕ} {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) (c : FiniteRelationWitnesses g M) :
    co M T (none, c) = number_field_evaluation_estimate M (local_component_lifting T) c := (((evr_100 g r).1 T h).2.2.2 M (none, c)).2

variable (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities)
include l
theorem idempotent_glue_coefficient (evr_100 : vector_submodule_of_matrix) {T : WittCoordinateLift (g + r)} (h : T ∈ theta_coordinate_value_pow_four_transform g r) {S : WittCoordinateLift r} (hS : S.IsSymm) :
    T + idempotent_glue_mul g S ∈ theta_coordinate_value_pow_four_transform g r ∧ ∀ M k, co M (T + idempotent_glue_mul g S) k = ex (exi_103 S k.1) * co M T k := by
  obtain ⟨-, a, -, e⟩ := (l.continuous_group_condition g r).1 T h
  obtain ⟨m, e1, e2, spe_100, -⟩ := (l.continuous_group_condition g r).2.1 (local_component_lifting T) h.2 (elliptic_quotient_parameter T) _ (a.add hS)
  rw [e]
  refine ⟨m, fun M k => ?_⟩
  rw [(((evr_100 g r).1 T h).2.2.2 M k).1, (((evr_100 g r).1 _ m).2.2.2 M k).1, e1, e2, spe_100,
    add_mulVec, dotProduct_add, add_div, determinant_product_equations_add, exi_103]
  ring
theorem theta_elimination_iff {A : upper_half_plane_relation (g + r) ℚ} : rational_block_condition A ↔ ∃ c a v S, PlaceSpecialization a ∧ S.IsSymm ∧ A = bounded_aeval_of_common_denominator c a v S :=
  ⟨fun ⟨a, c, h⟩ => ⟨-c, ((l.scalar_field_condition g r).2.1 ℚ A (-c)).1 ⟨a, by rwa [neg_neg]⟩⟩,
    fun ⟨c, h⟩ => let ⟨a, b⟩ := ((l.scalar_field_condition g r).2.1 ℚ A c).2 h; ⟨a, _, b⟩⟩
theorem group_condition_of_symmetric (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (h : c.IsSymm) : map_matrix_projector_formulas (rel_index_bound_and_finite_cover 1 b c) :=
  (((l.group_field_condition g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem small_range_action {α : upper_half_plane_relation (g + r) ℚ} (h : map_matrix_projector_formulas α) {T : WittCoordinateLift (g + r)} (hT : T ∈ theta_coordinate_value_pow_four_transform g r) :
    dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule (upper_half_plane_action α T)) (upper_half_plane_action α T) = dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule T) T ∧ ∀ T', SmallRangeSequence (subobject_of_weighted_submodule T) T' → SmallRangeSequence (subobject_of_weighted_submodule (upper_half_plane_action α T)) (upper_half_plane_action α T') := by
  have := ((l.analytic_matrix_condition_3 g r α h).2.2.2 _ _ ((l.analytic_matrix_condition_3 g r α h).2.2.1 ⊥ T hT)).2.2
  rw [witt_lie_lift_bot, witt_lie_lift_bot] at this
  exact ⟨(this T hT).2.2.2, fun T' a => (this T' a.1).2.1 a⟩
include G
theorem symmetric_period_translation (b : is_projective_tensor_power g r ℚ) {c : IteratedIdealBounds r ℚ} (h : c.IsSymm) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) (v : is_projective_tensor_power g r ℝ) {s : WittCoordinateLift r}
    (hs : s.IsSymm) : upper_half_plane_action (rel_index_bound_and_finite_cover 1 b c) (field_range_le_of_ratios_generate τ v s) = field_range_le_of_ratios_generate τ (v + exists_positive_trace_ratio b) (s + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio c + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio b) v)) := by
  rw [((l.continuous_group_condition g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h, ((G.f.matrix_nondegenerate g).2.2.1 τ).1,
    show toR (1 : upper_half_plane_relation g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul]
theorem inv_product_pos_and_le_inv_mul_pow : ∃ 𝔯 : Lie (g + r), ∀ T ∈ theta_coordinate_value_pow_four_transform g r, lie_subspace_compatible 𝔯 T ∧ (∀ T' ∈ theta_coordinate_value_pow_four_transform g r, local_component_lifting T' = local_component_lifting T → T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔯 T) ∧
    dyadic_quadratic_valuation_bound (𝔯 ⊓ subobject_of_weighted_submodule T) T + sd (local_component_lifting T) ≤ dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule T) T := by
  obtain ⟨𝔭, hp, h_prime_4⟩ := (l.module_condition_1 g r).2.1
  refine ⟨mk true ⊥ (analytic_composition_bound 𝔭) (ana_101 𝔭), fun T hT => ?_⟩
  have am := ((l.module_condition_1 g r).2.2 T hT).1
  have h7 := (l.analytic_continuity_19 g r T hT).2.2.1
  obtain ⟨exi_200, -, -, a7⟩ := h7 𝔭 (fun A h => (hp A).1 h)
    (𝔭.le_normalizer ((hp _).2 ((theta_elimination_iff l).2 ⟨1, 0, 0, 0, span_products_eq_prod_span, isSymm_zero, rfl⟩)))
  obtain ⟨mem, e0, e1, e2⟩ := (l.scalar_field_condition g r).2.2.2 true ⊥ (analytic_composition_bound 𝔭) (ana_101 𝔭)
    ⟨fun A h => (LieSubalgebra.mem_bot A).1 h ▸ span_products_eq_prod_span, exi_200.2.1,
      fun a h v _ => by rw [(LieSubalgebra.mem_bot a).1 h, Matrix.zero_mul]; exact zero_mem _, exi_200.2.2.2⟩
  generalize mk true ⊥ (analytic_composition_bound 𝔭) (ana_101 𝔭) = 𝔯 at *
  have par : ∀ A ∈ 𝔯, rational_block_condition A := fun A h =>
    let ⟨c, _, a, ha, v, _, S, hS, e⟩ := (mem A).1 h
    (theta_elimination_iff l).2 ⟨c, a, v, S, (LieSubalgebra.mem_bot a).1 ha ▸ span_products_eq_prod_span, exi_200.2.1 S hS, e⟩
  have exists_spanning_field_generators : subobject_of_weighted_submodule T ≤ 𝔯.normalizer := fun A h => (LieSubalgebra.mem_normalizer_iff _ _).2 fun B hB => by
    obtain ⟨c, a, v, S, ha, hS, rfl⟩ := (theta_elimination_iff l).1 (am.2.1 A h)
    obtain ⟨c', -, a', ha', v', -, S', hS', rfl⟩ := (mem B).1 hB
    obtain rfl := (LieSubalgebra.mem_bot a').1 ha'
    obtain ⟨-, -, -, auxiliary_polynomial_substitution_1, exists_integral_commutator_expansion⟩ := (l.scalar_field_condition g r).1 ℚ c c' 0 a 0 v v' S S'
    exact (mem _).2 ⟨0, fun _ => rfl, _, by simp, _,
      Submodule.subset_span ((hp _).2 ((theta_elimination_iff l).2 ⟨0, 0, _, 0, span_products_eq_prod_span, isSymm_zero, rfl⟩)), _,
      Submodule.subset_span ((hp _).2 ((theta_elimination_iff l).2 ⟨0, 0, 0, _, span_products_eq_prod_span,
        (auxiliary_polynomial_substitution_1.add (hS.smul _)).sub ((exi_200.2.1 S' hS').smul _), rfl⟩)), exists_integral_commutator_expansion ha span_products_eq_prod_span⟩
  have N := (((l.module_condition_1 g r).2.2 T hT).2.2.2.1 𝔯 par).2 exists_spanning_field_generators
  have w : quotient_curve_label g r ∈ 𝔯 := (mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩
  obtain ⟨-, evr_100, blm_100⟩ := (h7 𝔯 par (𝔯.le_normalizer w)).2.2.2 N
  obtain ⟨N', add⟩ := ((l.analytic_continuity_2 g r 𝔯 T N).2.2.2.1 _ (am.exists_spanning_field_generators l)).2.2.2.2 exists_spanning_field_generators
  have w' : quotient_curve_label g r ∈ 𝔯 ⊔ subobject_of_weighted_submodule T := (le_sup_left : 𝔯 ≤ _) w
  obtain ⟨affine_row_derivative, -, period_pairing_sequence, analytic_comparison_of_trace⟩ := h7 _ N'.2.1 (LieSubalgebra.le_normalizer _ w')
  refine ⟨N, fun T' h e => ?_, ?_⟩
  · have := (h_prime_4 T hT).2.1.ge h
    rw [(a7 ((h_prime_4 T hT).1.exists_spanning_field_generators l)).2.1] at this
    rw [evr_100, e1, e2]
    exact ⟨h, ⟨h.2, by rw [e, sub_self]; exact zero_mem _⟩, this.2.2⟩
  · have s := ((G.f.siegel_matrix_data g _).2.1 _ (((l.analytic_continuity_19 g r T hT).2.1 _ _ _ affine_row_derivative).1.1
      (period_pairing_sequence w' ▸ am.up le_sup_right N'.2.1)).1).2.2.2.2.1
    have m1 : analytic_composition_bound 𝔯 ≤ analytic_composition_bound (𝔯 ⊔ subobject_of_weighted_submodule T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have dot_product_singleton_words : ana_101 𝔯 ≤ ana_101 (𝔯 ⊔ subobject_of_weighted_submodule T) := Submodule.span_mono fun _ h => (le_sup_left : 𝔯 ≤ _) h
    have z : SiegelGeometry.dyadic_quadratic_valuation_bound (⊥ : Lie g) (local_component_lifting T) = 0 := by
      rw [SiegelGeometry.dyadic_quadratic_valuation_bound, show derivation_residue_set (⊥ : Lie g) = ⊥ by simp [real_span_of_rational_matrices], bot_inf_eq, finrank_bot]
    have := Submodule.finrank_mono m1
    have := Submodule.finrank_mono dot_product_singleton_words
    have := (analytic_comparison_of_trace N').2.2
    rw [e0, z] at blm_100
    omega

theorem analytic_growth_of_polynomial_condition (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight) (exists_alg_equiv_of_fixed_values : invariant_valuation_matrix_submodule_condition) (gc : conjugate_lift_and_filtered_expansion) : complex_function_growth_condition := by
  intro g r M c 𝒯 hg T hT
  obtain ⟨𝔯, h_arg_778⟩ := inv_product_pos_and_le_inv_mul_pow G l (g := g) (r := r)
  have x0 := coeff_ne_zero_of_det_transform (combine_algebra_blocks g r M c 𝒯 hg) hT
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 x0
  have submodule_size_bound := countable_conjugate_fields_1 F.Alg_100 (number_field_evaluation_estimate M (local_component_lifting T))
  obtain ⟨j, hj⟩ := ((k.hRK _ _ (exists_bounded_conjugate_fields F.Alg_100 (number_field_evaluation_estimate M (local_component_lifting T))) _ _ x0 x0).1 c₀ hc _).1 le_rfl
  have le := (h_arg_778 T hT).2.2
  let Y : Lie (g + r) × GermExpressionBound g → Set (WittCoordinateLift (g + r)) := fun p =>
    {x | SmallRangeSequence p.1 x ∧ local_component_lifting x = arithmeticAction_1 p.2.1 (local_component_lifting T) ∧ co M x c₀ ≠ 0}
  refine (Nat.le_sub_iff_add_le (by omega)).1 (k.admissible_analytic_algebra _ _ _ ((fun p => (fun x i => co M x (j i) / co M x c₀) '' Y p) ''
    {p | ∃ x ∈ Y p, dyadic_quadratic_valuation_bound (𝔯 ⊓ p.1) x ≤ dyadic_quadratic_valuation_bound (subobject_of_weighted_submodule T) T - sd (local_component_lifting T)}) submodule_size_bound ((Set.to_countable _).image _) ?_ fun t ht => ?_)
  · rintro _ ⟨p, ⟨x, hx, d⟩, rfl⟩
    obtain ⟨n, s, -⟩ := h_arg_778 x hx.1.1
    obtain ⟨n', e, -⟩ := (l.analytic_continuity_2 g r 𝔯 x n).2.2.2.1 _ (hx.1.exists_spanning_field_generators l)
    obtain ⟨D, Φ, Ξ, h⟩ := l.admissible_continuity g r _ x n'
    refine ⟨_, d, {w ∈ D | Φ w ∈ Y p}, fun w i => co M (Φ w) (j i) / co M (Φ w) c₀, fun w hw =>
      analyticAt_pi_iff.2 fun i => (analytic_at_matrix_transform evr_100 (fun a b => h.ana_103 a b w hw.1) hw.2.1.1 M _).div
        (analytic_at_matrix_transform evr_100 (fun a b => h.ana_103 a b w hw.1) hw.2.1.1 M _) hw.2.2.2, Set.Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨w, hw, rfl⟩ := h.op.2.2.2.2.ge (e.ge ⟨s y hy.1.1 (hy.2.1.trans hx.2.1.symm), hx.1.mem_auxiliary_sequence_of_small_range.2 hy.1⟩)
      exact ⟨w, ⟨hw, hy⟩, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨_, hw.2, rfl⟩
  · obtain ⟨σ, fx, hσ⟩ := (G.f.siegel_algebra_condition_1 _ submodule_size_bound).1 _ _ t hj ht
    obtain ⟨x, u, mk, -, hx, par⟩ := gc g r M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent σ (fx _ ((le_sup_left : F.Alg_100 ≤ _) (exp_inv_twice_square_mem_algebraic_numbers hg.field_tower_polynomial_criterion.1))) T hT
    obtain ⟨γ, -, hγ⟩ := hg.base.sep (local_component_lifting T) hT.2 (local_component_lifting x) hx.2 (div_eq_of_homogeneous_elimination_1
      (homogeneous_elimination_of_fixed_field ((G.f.binary_map_property_1 g M 𝒯 hg.field_tower_polynomial_criterion).2.2.2.1 _ hT.2) fx) (par.imp fun s h => ⟨h.1, funext fun i => by
        rw [← coeff_none_eq_eval evr_100 hx, h.2, Pi.smul_apply, Pi.smul_apply, coeff_none_eq_eval evr_100 hT]; rfl⟩))
    have m : x ∈ Y (subobject_of_weighted_submodule x, γ) := ⟨((l.module_condition_1 g r).2.2 x hx).1, hγ, by
      obtain ⟨s, s0, e⟩ := par
      rw [e]; exact mul_ne_zero s0 ((map_ne_zero σ).2 hc)⟩
    have e1 := (exists_alg_equiv_of_fixed_values g r σ T x u ⊥ mk fun S h => (Submodule.mem_bot ℚ).1 h ▸ isSymm_zero).1
    have e2 := (G.conj g σ _ _ _ mk.pure).1
    have spe_100 := (h_arg_778 x hx).2.2
    rw [witt_lie_lift_bot, witt_lie_lift_bot] at e1
    exact ⟨_, ⟨_, ⟨x, m, by dsimp only; omega⟩, rfl⟩, x, m, funext fun i => by
      rw [← hσ, map_div₀]; exact homogeneous_coordinate_ratios par _ _⟩

theorem polynomial_bound_of_approximation_1 (k : AdmissibleMatrixHypotheses) (evr_100 : vector_submodule_of_matrix) (combine_algebra_blocks : admissible_weight) (total_degree_aeval_le_sq : complex_function_growth_condition) : algebraic_ratio_approximation := by
  intro g r M c 𝒯 hg 𝔥 T a
  obtain ⟨v₀, s₀, auxiliary_polynomial_substitution_1, hw⟩ := (l.analytic_continuity_19 g r T a.1).1
  obtain ⟨m₁, -, mul⟩ := (l.analytic_matrix_condition_20 g r T a.1).2.2.2 _ (group_condition_of_symmetric l v₀ auxiliary_polynomial_substitution_1)
  have pβ := group_condition_of_symmetric l (-v₀) auxiliary_polynomial_substitution_1.neg
  have e := mul _ pβ
  rw [(((l.group_field_condition g r).1 ℚ).2.2 1 (one_mem _) _ _).2.1, show rel_index_bound_and_finite_cover (1 * 1) _ _ = rel_index_bound_and_finite_cover 1 (0 : is_projective_tensor_power g r ℚ) 0 by simp [bilinear_operation_bound],
    ((l.group_field_condition g r).1 ℚ).2.1, ((G.f.matrix_nondegenerate _).2.2.1 T).1] at e
  generalize upper_half_plane_action (rel_index_bound_and_finite_cover 1 v₀ s₀) T = T₁ at m₁ hw e
  have am := ((l.module_condition_1 g r).2.2 T₁ m₁).1
  obtain ⟨exi_200, -, eq, -⟩ := (l.analytic_continuity_19 g r T₁ m₁).2.2.1 _ am.2.1 (LieSubalgebra.le_normalizer _ hw)
  obtain ⟨a0, a1, a2⟩ := ((l.analytic_continuity_19 g r T₁ m₁).2.1 _ _ _ exi_200).1.1 (eq hw ▸ am)
  have up := (small_range_action l pβ m₁).2
  rw [← e] at up
  obtain ⟨e1, orthogonal_splitting_id, -⟩ := (l.continuous_group_condition g r).1 T₁ m₁
  rw [← e1, symmetric_period_translation G l _ auxiliary_polynomial_substitution_1.neg (τ := local_component_lifting T₁) m₁.2 _ orthogonal_splitting_id] at e
  have := map_mem_closure (f := fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r =>
      field_range_le_of_ratios_generate p.1 (p.2.1 + exists_positive_trace_ratio (-v₀)) (p.2.2 + exists_nonzero_twisted_power_sum (exists_positive_trace_ratio (-s₀) + (2 : ℝ)⁻¹ • bilinear_operation_bound (exists_positive_trace_ratio (-v₀)) p.2.1)))
    (t := {T' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔥 T | ∀ c₀ k, co M T' k / co M T' c₀ ∈ F.Alg_100}) (x := (local_component_lifting T₁, elliptic_quotient_parameter T₁, is_semisimple_ad_of_commuting T₁))
    (s := {x ∈ exists_uniform_specialization_bounds (ad_sq_sub_two_i_smul_ad_eq_zero (subobject_of_weighted_submodule T₁)) | complex_matrix_function_condition x} ×ˢ (exists_positive_trace_ratio '' analytic_composition_bound (subobject_of_weighted_submodule T₁)) ×ˢ {s ∈ extend_matrix_subspace ℂ (ana_101 (subobject_of_weighted_submodule T₁)) | ∀ i j, s i j ∈ matrix_bound_le_polynomial_bound})
    ((l.continuous_group_condition g r).2.2.2.2.2.1.comp (f := fun p : WittCoordinateLift g × is_projective_tensor_power g r ℝ × WittCoordinateLift r => (_, _, _))
      (continuous_fst.prodMk (Continuous.prodMk (by fun_prop)
        (continuous_snd.snd.add (Continuous.matrix_map (by unfold bilinear_operation_bound; fun_prop) continuous_ofReal))))) ?_ ?_
  · rwa [← e] at this
  · rw [closure_prod_eq, closure_prod_eq]
    refine ⟨G.f.continuous_polynomial_condition_5 g _ _ a0, closure_of_dense_scalar_action (Z := exists_positive_trace_ratio '' analytic_composition_bound (subobject_of_weighted_submodule T₁)) Rat.denseRange_cast ⟨0, zero_mem _, by ext; simp [exists_positive_trace_ratio]⟩ ?_ ?_ a1,
      closure_of_dense_scalar_action (Z := {s ∈ extend_matrix_subspace ℂ (ana_101 (subobject_of_weighted_submodule T₁)) | ∀ i j, s i j ∈ matrix_bound_le_polynomial_bound}) dense_matrix_bound ⟨zero_mem _, fun i j => by simpa using rat_cast_mem_polynomial_bound 0⟩
        (fun x h y h' => ⟨add_mem h.1 h'.1, fun i j => matrix_bound_add_mem (h.2 i j) (h'.2 i j)⟩) ?_ a2⟩
    · rintro _ ⟨x, h, rfl⟩ _ ⟨y, h', rfl⟩
      exact ⟨x + y, add_mem h h', by ext; simp [exists_positive_trace_ratio]⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨y, h, rfl⟩
      exact ⟨q • y, Submodule.smul_mem _ q h, by ext; simp [exists_positive_trace_ratio]⟩
    · rintro z hz _ ⟨y, h, rfl⟩
      exact ⟨Submodule.smul_mem _ z (Submodule.subset_span ⟨y, h, rfl⟩), fun i j =>
        show z * (y i j : ℂ) ∈ matrix_bound_le_polynomial_bound from mul_comm (y i j : ℂ) z ▸ rational_mul_mem_matrix_bound _ hz⟩
  rintro ⟨τ, _, s⟩ ⟨⟨hτ, cm⟩, ⟨v, wed_100, rfl⟩, hs, complex_linear_part_basis⟩
  dsimp only at hτ cm hs complex_linear_part_basis ⊢
  have ideal_bounds_of_representation := symmetric_of_mem_extended_subspace exi_200.2.1 hs
  obtain ⟨m₂, -, e2, spe_100, -⟩ := (l.continuous_group_condition g r).2.1 τ cm.1 (exists_positive_trace_ratio v) s ideal_bounds_of_representation
  constructor
  · rw [← symmetric_period_translation G l _ auxiliary_polynomial_substitution_1.neg cm.1 _ ideal_bounds_of_representation]
    refine a.mem_auxiliary_sequence_of_small_range.2 ((up _ (eq hw ▸ ((l.analytic_continuity_19 g r _ m₂).2.1 _ _ _ exi_200).1.2 ?_)).up (a.transform_subobject_le_lie l) a.2.1)
    rw [local_component_lifting_recover, e2, spe_100]
    exact ⟨(((G.f.siegel_matrix_data g _).2.1 _ a0).2.2.2.1 τ).1 hτ, Submodule.subset_span ⟨v, wed_100, rfl⟩, hs⟩
  obtain ⟨m₃, -, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, -⟩ := (l.continuous_group_condition g r).2.1 τ cm.1 0 0 isSymm_zero
  have finite_coefficients_of_rat_bounds := ((G.f.exponential_coordinates_2 g).2.2.2.2 τ cm.1).1
  have t0 : IndicatorDecomposition (SiegelGeometry.subobject_of_weighted_submodule τ) (⊥ : Submodule ℚ (is_projective_tensor_power g r ℚ)) ⊥ := ⟨finite_coefficients_of_rat_bounds.2.1, by simp, by simp, by simp [bilinear_operation_bound]⟩
  obtain ⟨mem, pair_eq_code_of_equality, f1, f2⟩ := (l.scalar_field_condition g r).2.2.2 true _ _ _ t0
  have a3 := ((l.analytic_continuity_19 g r _ m₃).2.1 _ _ _ t0).1.2 (by rw [local_component_lifting_recover, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions]; exact ⟨finite_coefficients_of_rat_bounds, zero_mem _, zero_mem _⟩)
  have d := (((l.analytic_continuity_19 g r _ m₃).2.2.1 _ a3.2.1 (LieSubalgebra.le_normalizer _
    ((mem _).2 ⟨1, by simp, 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2 (a3.exists_spanning_field_generators l)).2.2
  rw [pair_eq_code_of_equality, f1, f2, local_component_lifting_recover, finrank_bot, finrank_bot, show SiegelGeometry.dyadic_quadratic_valuation_bound (SiegelGeometry.subobject_of_weighted_submodule τ) τ = 0 from (G.f.polynomial_continuity_4 g).2 τ cm] at d
  have d1 := dyadic_bound_mono (a3.transform_subobject_le_lie l) (field_range_le_of_ratios_generate τ 0 0)
  have d2 := (small_range_action l (group_condition_of_symmetric l v isSymm_zero) m₃).1
  rw [symmetric_period_translation G l _ isSymm_zero cm.1 _ isSymm_zero, zero_add, show 0 + exists_nonzero_twisted_power_sum _ = 0 by simp [bilinear_operation_bound, exists_nonzero_twisted_power_sum, exists_positive_trace_ratio]] at d2
  have m₄ := ((l.continuous_group_condition g r).2.1 τ cm.1 (exists_positive_trace_ratio v) 0 isSymm_zero).1
  have d3 := (small_range_action l pβ m₄).1
  have h_loc_20820 := ((l.analytic_matrix_condition_20 g r _ m₄).2.2.2 _ pβ).1
  rw [symmetric_period_translation G l _ auxiliary_polynomial_substitution_1.neg cm.1 _ isSymm_zero, zero_add] at d3 h_loc_20820
  have analytic_complexity_bound := total_degree_aeval_le_sq g r M c 𝒯 hg _ h_loc_20820
  rw [local_component_lifting_recover, show exists_bounded_conjugate_fields F.Alg_100 (number_field_evaluation_estimate M τ) = F.Alg_100 from sup_eq_left.2 (Subfield.closure_le.2 (by
    rintro _ ⟨c₀, c, rfl⟩; exact (G.f.local_adjoint_relation g M hg.field_tower_polynomial_criterion.1 hg.exists_independent_descent).2 τ cm c₀ c))] at analytic_complexity_bound
  have hc : ∀ o, ex (exi_103 s o) ∈ F.Alg_100 := fun o => by
    have := rational_mul_mem_matrix_bound 2⁻¹ (sum_mem_polynomial_bound .univ fun i => rational_mul_mem_matrix_bound (exi_110 o i) (sum_mem_polynomial_bound .univ fun j => rational_mul_mem_matrix_bound (exi_110 o j) (complex_linear_part_basis i j)))
    convert this using 1
    simp only [matrix_bound_le_polynomial_bound, Set.mem_setOf_eq, exi_103, dotProduct, mulVec, div_eq_inv_mul, mul_comm (s _ _)]
    simp
  intro c₀ i
  rw [add_block_eq_reconstruct, (idempotent_glue_coefficient l evr_100 h_loc_20820 ideal_bounds_of_representation).2, (idempotent_glue_coefficient l evr_100 h_loc_20820 ideal_bounds_of_representation).2, mul_div_mul_comm]
  exact mul_mem (div_mem (hc _) (hc _)) ((minor_zero_iff_ratios_mem k.hRK (coeff_ne_zero_of_det_transform (combine_algebra_blocks g r M c 𝒯 hg) h_loc_20820)).1 (by omega) _ _)

end is_admissible_matrix.C
