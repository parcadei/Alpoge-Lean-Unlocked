import P.NaturalScalarFamilyCondition_M31695

set_option autoImplicit false
noncomputable section
namespace is_admissible_matrix
open Matrix Complex SiegelGeometry Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

def submodule_growth_condition (cls : PolynomialListBounds) (g r M n : ℕ) : Prop := ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲) 𝔮 T₀, SmallRangeSequence 𝔮 T₀ → bounded_doubled_coordinates g 𝔲 ≤ 𝔮 →
  cls g r M 𝔲 (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀)) → dyadic_quadratic_valuation_bound 𝔮 T₀ < n + Module.finrank ℚ 𝔲 →
  ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)) q, (∀ m, p m ∈ theta_coordinate_value_pow_four_transform g r) →
    (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀)) → D.TwoPointTestFunction F.Alg_100 𝒰 p q →
    ∀ᶠ m in (𝒰 : Filter ℕ), D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 q) ≤ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 (p m))

theorem is_symm_of_rational_block (l : ComplexMatrixIdentities) {𝔲 : Sub r} {𝔥 : Lie (g + r)} (h : bounded_doubled_coordinates g 𝔲 ≤ 𝔥) (hp : ∀ A ∈ 𝔥, rational_block_condition A) :
    ∀ S ∈ 𝔲, S.IsSymm := fun S hS => by
  obtain ⟨h1, c, hc⟩ := hp _ (h (((l.scalar_field_condition g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩))
  obtain ⟨a, v, S', -, hs, e⟩ := ((l.scalar_field_condition g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  rw [(((l.scalar_field_condition g r).1 ℚ 0 (-c) 0 0 a 0 v S S').2.1.1 e).2.2.2]; exact hs

theorem dimension_difference_eq_rank_sub_finrank (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {M : ℕ} {𝔲 : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} (ha : D.NaturalScalarFamilyCondition) {T : WittCoordinateLift (g + r)}
    (hT : T ∈ theta_coordinate_value_pow_four_transform g r) : D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 T) = (dyadic_quadratic_valuation_bound (witt_lie_lift 𝔲 T) T : ℤ) - Module.finrank ℚ 𝔲 - D.total_degree_aeval_le_sq T := by
  have e : D.total_degree_aeval_le_sq T = D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 T) := rfl
  rw [dist_le_of_observable_family_close.chart_difference_formula G ha.1 F.Alg_100 hT, ← dist_le_of_observable_family_close.finrank_eq_lift_bound l ha hT, e]; push_cast; ring

theorem con_101 (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) {cls : PolynomialListBounds} (st : UniformTestBounds cls) {M n : ℕ} (alg : ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), D.NaturalScalarFamilyCondition)
    (ih : submodule_growth_condition cls g r M n) {𝔲 admissible_subobject : Sub r} {D : dist_le_of_observable_family_close g r M 𝔲} {D₁ : dist_le_of_observable_family_close g r M admissible_subobject} {𝔮 h_arg_10996 𝔟 h_arg_4013 : Lie (g + r)}
    {T₀ q q' : WittCoordinateLift (g + r)} (h₀ : SmallRangeSequence 𝔮 T₀) (hn : dyadic_quadratic_valuation_bound 𝔮 T₀ < n + 1 + Module.finrank ℚ 𝔲) (le : h_arg_10996 ≤ 𝔮)
    (s : LieSubalgebraReduction h_arg_10996 𝔟 h_arg_4013 admissible_subobject) (hu : bounded_doubled_coordinates g 𝔲 ≤ 𝔟) (hc : cls g r M admissible_subobject (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀))) (hq : SmallRangeSequence h_arg_10996 q)
    (hb : Module.finrank ℚ 𝔲 < dyadic_quadratic_valuation_bound 𝔟 q) (w : q' ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 q) (matrix_relation_of_mem : SmallRangeSequence h_arg_4013 q') {𝒰 : Ultrafilter ℕ} {a a' : ℕ → WittCoordinateLift (g + r)}
    (lim : D₁.TwoPointTestFunction F.Alg_100 𝒰 a' q') (ev : ∀ᶠ m in (𝒰 : Filter ℕ), a' m ∈ analytic_sequence_of_auxiliary_hypotheses 𝔟 (a m) ∧ a m ∈ theta_coordinate_value_pow_four_transform g r ∧ SmallRangeSequence h_arg_4013 (a' m) ∧
      D₁.total_degree_aeval_le_sq (a' m) = 0 ∧ dyadic_quadratic_valuation_bound 𝔟 q + D₁.total_degree_aeval_le_sq q' + D.total_degree_aeval_le_sq (a m) ≤ dyadic_quadratic_valuation_bound (𝔟 ⊓ witt_lie_lift 𝔲 (a m)) (a m) + D.total_degree_aeval_le_sq q) :
    ∀ᶠ m in (𝒰 : Filter ℕ), D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 q) ≤ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 (a m)) := by
  obtain ⟨a'', h1, h2⟩ := exists_eventually_choice (P := fun x => SmallRangeSequence h_arg_4013 x) (Q := fun m x => x = a' m)
    (ev.mono fun m h => ⟨_, h.2.2.1, rfl⟩)
  have lim' : D₁.TwoPointTestFunction F.Alg_100 𝒰 a'' q' := lim.congr (h2.mono fun m h => by
    rw [← h]; exact ⟨mem_own_fiber _ _ (h1 m).1, mem_own_fiber _ _ (h1 m).1⟩)
  obtain ⟨m1, dot_product_singleton_words, -⟩ := l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject q q' s hu hq w matrix_relation_of_mem
  have e1 := h₀.twice_valuation_bound_eq_lift_add_finrank l (hq.up le h₀.2.1)
  have e2 := dyadic_bound_mono le q
  have spe_100 := dyadic_bound_mono (inf_le_left : 𝔟 ⊓ witt_lie_lift 𝔲 q ≤ 𝔟) q
  have := ih admissible_subobject D₁ h_arg_4013 q' matrix_relation_of_mem (s.le.2.2.2.trans inf_le_left)
    ((st _ _ _ _ _ hc D₁.symm).1 _ (orbit_locus_mono _ fun T h => h₀.mem_auxiliary_sequence_of_small_range.2
      ((matrix_relation_of_mem.mem_auxiliary_sequence_of_small_range.1 h).up (s.le.2.2.1.trans le) h₀.2.1))) (by omega) 𝒰 a'' q' (fun m => (h1 m).1)
    (Eventually.of_forall fun m => mem_orbit_closure_of_mem _ (matrix_relation_of_mem.mem_auxiliary_sequence_of_small_range.2 (h1 m))) lim'
  filter_upwards [this, h2, ev] with m hm e h
  obtain ⟨x1, deformed_anticommutator, cubic_parameter_bound, delta_le_initial_mul_pow_two, differential_criterion_of_chordal_bounds⟩ := h
  have am : SmallRangeSequence h_arg_10996 (a m) := ⟨deformed_anticommutator, hq.2.1, by
    simpa using (exists_uniform_bound_of_small_sq_integral h_arg_10996).sub_mem (mem_complexification_mono s.le.2.2.1 cubic_parameter_bound.2.2) (mem_complexification_mono s.le.1 x1.2)⟩
  obtain ⟨ad_cube_apply_eq_ad_apply, -⟩ := l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject _ _ s hu am x1 cubic_parameter_bound
  rw [e, dimension_difference_eq_rank_sub_finrank G l (alg _ _) matrix_relation_of_mem.1, dimension_difference_eq_rank_sub_finrank G l (alg _ _) cubic_parameter_bound.1] at hm
  rw [dimension_difference_eq_rank_sub_finrank G l (alg _ _) hq.1, dimension_difference_eq_rank_sub_finrank G l (alg _ _) deformed_anticommutator]
  omega

theorem algebraic_independence_of_dense_image (G : ValuationGrowthHypotheses) (l : ComplexMatrixIdentities) (k : AdmissibleMatrixHypotheses) (b : ComplexMatrixHypotheses) (tendsto_inv_prime_pow_zero : analytic_coordinate_differentiability_condition) (wz : tripotent_analytic_subfield_condition) (permuted_coordinate_valuation_gap : theta_locus_cardinality_criterion) : analytic_differentiability_condition_3 := by
  intro cls st ar g
  refine ThresholdIndexedPath.mono (ThresholdIndexedPath.eve_100 (b.analytic_number_field_condition g) (ThresholdIndexedPath.eve_100 (b.admissible_submodule_condition_1 g) (ThresholdIndexedPath.eve_100 (b.module_compatibility g) (ThresholdIndexedPath.eve_100 (wz g) (ThresholdIndexedPath.eve_100 (permuted_coordinate_valuation_gap g)
    (ThresholdIndexedPath.eve_100 (b.admissible_polynomial g) (ar g))))))) ?_
  rintro M hM ⟨⟨c, 𝒯, hg⟩, mu, al, wz, permuted_coordinate_valuation_gap, pr, ar⟩ r
  have alg : ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), D.NaturalScalarFamilyCondition := al r
  have combine_algebra_blocks := b.adm_100 g r M c 𝒯 hg
  have pl := fun (𝒰 : Ultrafilter ℕ) (p : ℕ → WittCoordinateLift (g + r)) => tendsto_inv_prime_pow_zero g r M c 𝒯 hg F.Alg_100 𝒰 p inferInstance le_rfl
  have h_loc_19635 : ∀ 𝔲 (D : dist_le_of_observable_family_close g r M 𝔲), ∀ T ∈ theta_coordinate_value_pow_four_transform g r, D.total_degree_aeval_le_sq T = exi_111 F.Alg_100 (D.θ T) := fun 𝔲 D T hT =>
    (((b.group_admissibility g r M c 𝒯 hg 𝔲 D).2.1 F.Alg_100).2.2 T hT).2.2.1 inferInstance
  have main : ∀ n, submodule_growth_condition cls g r M n := by
    intro n
    induction n with
    | zero =>
      intro 𝔲 D 𝔮 T₀ h₀ hu _ hn
      have := (((l.module_condition_1 g r).2.2 T₀ h₀.1).2.2.2.2.2 𝔲 D.symm).2.2.1
      have := dyadic_bound_mono hu T₀
      omega
    | succ n ih =>
      intro 𝔲 D 𝔮 T₀ h₀ hu hc hn 𝒰
      have hs := (alg 𝔲 D).1
      have sl : ∀ 𝔟 T, SmallRangeSequence (𝔮 ⊓ 𝔟.normalizer) T → 𝔟 ≤ 𝔮 → bounded_doubled_coordinates g 𝔲 ≤ 𝔟 → ∃ h_arg_4013 admissible_subobject, LieSubalgebraReduction (𝔮 ⊓ 𝔟.normalizer) 𝔟 h_arg_4013 admissible_subobject ∧
          cls g r M admissible_subobject (mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀)) ∧ Nonempty (dist_le_of_observable_family_close g r M admissible_subobject) := fun 𝔟 T hT h1 h2 => by
        have image_mem_target := hT.up inf_le_left h₀.2.1
        obtain ⟨h_arg_4013, admissible_subobject, s, c'⟩ := (st _ _ _ _ _ hc D.symm).2.2.1 𝔮 _ 𝔟 T hT inf_le_left image_mem_target (by rw [h₀.chart_fiber_eq image_mem_target])
          (le_inf h1 𝔟.le_normalizer) inf_le_right h2
        exact ⟨h_arg_4013, admissible_subobject, s, c', mu r admissible_subobject (is_symm_of_rational_block l ((s.le.2.2.2.trans inf_le_right).trans h1) h₀.2.1)⟩
      have pos : ∀ (p : ℕ → WittCoordinateLift (g + r)) q, (∀ m, p m ∈ theta_coordinate_value_pow_four_transform g r) →
          (∀ᶠ m in (𝒰 : Filter ℕ), p m ∈ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀) ∧ 0 < D.total_degree_aeval_le_sq (p m)) → D.TwoPointTestFunction F.Alg_100 𝒰 p q →
          ∀ᶠ m in (𝒰 : Filter ℕ), D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 q) ≤ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 (p m)) := by
        intro p q hp ev lim
        have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
        obtain ⟨z, -, hz⟩ := (Ultrafilter.eventually_exists_mem_iff (P := fun z m => D.total_degree_aeval_le_sq (p m) = z)
          (Set.finite_Iic (D.total_degree_aeval_le_sq q))).1 (hl.mono fun m h => ⟨_, D.support_bound_mono G (point_closure_subset_closed (coordinate_constraint_closed _ _ _ _) h), rfl⟩)
        obtain ⟨a₀, h1, h2⟩ := exists_eventually_choice (P := fun x => SmallRangeSequence 𝔮 x ∧ D.total_degree_aeval_le_sq x = z)
          (Q := fun m x => D.exists_column_choice_for_det_product F.Alg_100 x = D.exists_column_choice_for_det_product F.Alg_100 (p m)) ((ev.and hz).mono fun m h => by
            obtain ⟨⟨⟨γ, hγ, T, hT, e⟩, -⟩, specialize_integer_variables⟩ := h
            have : D.exists_column_choice_for_det_product F.Alg_100 (p m) = D.exists_column_choice_for_det_product F.Alg_100 T := by rw [e]; exact projective_choice_eq _ (D.arithmetic_action_compatibility G l hγ hT.1)
            exact ⟨T, ⟨h₀.mem_auxiliary_sequence_of_small_range.1 hT, by rw [← specialize_integer_variables]; unfold dist_le_of_observable_family_close.total_degree_aeval_le_sq; rw [this]⟩, this.symm⟩)
        have z0 : 0 < z := by
          obtain ⟨m, ⟨-, h⟩, e⟩ := (ev.and hz).exists
          omega
        obtain ⟨𝔟, q₁, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := wz r 𝔲 D 𝔮 𝒰 a₀ z hu z0 h1
        obtain ⟨h_arg_4013, admissible_subobject, s, c', ⟨D₁⟩⟩ := sl 𝔟 q₁ def_100 blm_100 evr_100
        obtain ⟨a, a', q', w, matrix_relation_of_mem, lim', eval_sum_eq_zero_map⟩ := polynomial_matrix_data_1 h_arg_4013 admissible_subobject D₁ s
        have tendsto_eval_of_padic_congruence : D.TwoPointTestFunction F.Alg_100 𝒰 a₀ q := lim.congr (h2.mono fun m h =>
          ⟨by rw [← h]; exact mem_own_fiber _ _ (h1 m).1.1, by rw [h]; exact mem_own_fiber _ _ (hp m)⟩)
        have := con_101 G l st alg ih (D := D) h₀ hn inf_le_left s evr_100 c' def_100 auxiliary_height_bound w matrix_relation_of_mem lim' (a := a) (eval_sum_eq_zero_map.mono fun m h =>
          ⟨h.2.1, h.2.2.1.1, h.2.2.2.1, h.2.2.2.2.1, by
            have : D.total_degree_aeval_le_sq (a m) = z := by rw [← (h1 m).2]; unfold dist_le_of_observable_family_close.total_degree_aeval_le_sq; rw [h.1]
            rw [this]; exact h.2.2.2.2.2⟩)
        rw [par_102.sign_product_identity tendsto_eval_of_padic_congruence]
        filter_upwards [this, eval_sum_eq_zero_map, h2] with m x y e
        rwa [y.1, e] at x
      intro p q hp ev lim
      rcases 𝒰.em fun m => 0 < D.total_degree_aeval_le_sq (p m) with h | h
      · exact pos p q hp (ev.and h) lim
      have hl := (((pl 𝒰 p hp).2 𝔲 D).2 q lim).1
      have cS := dist_le_of_observable_family_close.orbit_image_closed G hs (⟨𝔮, T₀, h₀, hu, rfl⟩ : D.is_subalgebra_orbit_image _)
      have witt_lift_binary_variable_weight : D.exists_column_choice_for_det_product F.Alg_100 q ⊆ mem_of_iterate_smul_relation (iterated_ratio_analytic_criterion g r M) (analytic_sequence_of_auxiliary_hypotheses 𝔮 T₀) := point_closure_subset_closed cS (lim.pow_mul_mem_of_span_mul_le cS ev)
      have BinaryPolynomial_1 := G.f.binary_polynomial_1 _ _ _ D.θ D.𝒯 D.model
      rcases 𝒰.em fun m => D.theta_locus_at (D.exists_column_choice_for_det_product F.Alg_100 q) (p m) with hj | hj
      · obtain ⟨a, h1, h2⟩ := exists_eventually_choice (P := fun x => x ∈ D.exists_column_choice_for_det_product F.Alg_100 q ∧ 0 < D.total_degree_aeval_le_sq x)
          (Q := fun m x => p m ∈ D.exists_column_choice_for_det_product F.Alg_100 x ∧ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 x) ≤ D.laurent_linear_map (D.exists_column_choice_for_det_product F.Alg_100 (p m)))
          ((hj.and h).mono fun m hm => by
            obtain ⟨⟨W, tez_100, twm_100, analytic_tensor_entry, invariant_period_coefficient, h_le_6298⟩, h0⟩ := hm
            obtain ⟨x, x1, deformed_anticommutator⟩ := BinaryPolynomial_1.1 W F.Alg_100 tez_100 countable_set_of_algebraic_numbers
            have e : D.mollify_support_and_fderiv W ≤ D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 x) := D.support_bound_mono G deformed_anticommutator
            have integral_polynomial_hypothesis_of_aux_conditions : D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le x) ≤ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (p m)) + D.mollify_support_and_fderiv W := h_le_6298 x x1
            have e0 : D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
            refine ⟨x, ⟨analytic_tensor_entry x1, lt_of_lt_of_le invariant_period_coefficient e⟩, deformed_anticommutator twm_100, ?_⟩
            rw [dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 (analytic_tensor_entry x1).1, dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 (hp m)]
            omega)
        have := pos a q (fun m => (h1 m).1.1) (Eventually.of_forall fun m => ⟨witt_lift_binary_variable_weight (h1 m).1, (h1 m).2⟩)
          (lim.up (h2.mono fun m y => ⟨(h1 m).1, y.1⟩))
        filter_upwards [this, h2] with m x y using x.trans y.2
      obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := exists_finite_closed_parameters (D.algebra_tower_comparison G) (coordinate_constraint_closed (theta_coordinate_value_pow_four_transform g r) D.θ F.Alg_100 q) F.Alg_100.zero_mem
      obtain ⟨E, decode_assignment, E2, indexed_polynomial_row⟩ := exists_number_field_containing (t1.insert _) (Set.insert_subset (exp_inv_twice_square_mem_algebraic_numbers hM) t2)
      have is_adic_complete_span_singleton : F.Closed_1 (theta_coordinate_value_pow_four_transform g r) (F.complex_point_set D.θ E) (D.exists_column_choice_for_det_product F.Alg_100 q) :=
        closed_mono_coefficients ((Set.subset_insert _ _).trans E2) matrix_submodule_bound_combined
      have h_le_963 := E2 (Set.mem_insert _ _)
      obtain ⟨c₁, k₁, hA⟩ := ar r 𝔲 D E _ decode_assignment h_le_963 is_adic_complete_span_singleton ((st _ _ _ _ _ hc D.symm).1 _ witt_lift_binary_variable_weight)
      have is_algebraic_map_of_int : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ c₀ i, D.θ (p m) i / D.θ (p m) c₀ ∈ F.Alg_100 := h.mono fun m h0 =>
        (minor_zero_iff_ratios_mem k.hRK (D.eval_ne_zero_iff_eventually (hp m))).1 (by rw [← h_loc_19635 _ _ _ (hp m)]; omega)
      have finite_place_chordal_distance_properties := G.f.finite_place_chordal_laws _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs
      rcases 𝒰.em fun m => ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ E, σ y = y) → ∀ p', F.FilteredMatrixExpansion (theta_coordinate_value_pow_four_transform g r) D.θ σ (p m) p' →
        ∀ d, F.complex_polynomial_ideal_degree_condition E d (D.θ p') → D.BoundedCoefficientFamily (D.map_aeval_eq_zero_of_ker_le p') (c₁ * d ^ k₁) with hx | hx
      · have fin := k.admissible_finite_algebra_1 _ _ _ D.θ D.𝒯 _ _ _ _ D.model hs (permuted_coordinate_valuation_gap r 𝔲 D) E (countable_set_of_algebraic_numbers.mono indexed_polynomial_row).to_subtype h_le_963 _ is_adic_complete_span_singleton c₁ k₁
        obtain ⟨S, -, hS⟩ := (Ultrafilter.eventually_exists_mem_iff (f := 𝒰) (P := fun S m => S = D.map_aeval_eq_zero_of_ker_le (p m)) fin).1 (by
          filter_upwards [hl, is_algebraic_map_of_int, hj, hx] with m x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two
          exact ⟨_, ⟨p m, x1, fun c₀ i => is_algebraic_over_subfield E (deformed_anticommutator c₀ i), cubic_parameter_bound, rfl, delta_le_initial_mul_pow_two⟩, rfl⟩)
        obtain ⟨m₀, e₀⟩ := hS.exists
        have complex_transform : D.is_subalgebra_orbit_image S := by rw [e₀]; exact (hs.least _ (hp m₀)).1.1
        have rescaled_profile : q ∈ S := lim.pow_mul_mem_of_span_mul_le (dist_le_of_observable_family_close.orbit_image_closed G hs complex_transform) (hS.mono fun m e => by rw [e]; exact (hs.least _ (hp m)).1.2)
        have e1 : D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le q) ≤ D.mollify_support_and_fderiv S := D.support_bound_mono G ((hs.least q lim.1).2 ⟨complex_transform, rescaled_profile⟩)
        filter_upwards [hS, h] with m e h0
        have e0 : D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
        rw [dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 lim.1, dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 (hp m), ← e]
        omega
      obtain ⟨𝒩, h_arg_534, h_arg_9084⟩ := exists_finite_field_extension G l hg combine_algebra_blocks h₀ c₁
      have exists_partial_specialization_lift : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ h_arg_8307 ∈ 𝒩, ∃ x, (SmallRangeSequence 𝔮 x ∧ lie_subspace_compatible h_arg_8307 x ∧ bounded_doubled_coordinates g 𝔲 ≤ h_arg_8307 ∧
          analytic_sequence_of_auxiliary_hypotheses h_arg_8307 x ⊆ analytic_sequence_of_auxiliary_hypotheses (witt_lie_lift 𝔲 x) x ∧ Module.finrank ℚ 𝔲 < dyadic_quadratic_valuation_bound h_arg_8307 x ∧ D.total_degree_aeval_le_sq x = 0 ∧ x ∈ D.exists_column_choice_for_det_product F.Alg_100 q) ∧
          D.exists_column_choice_for_det_product E x = D.exists_column_choice_for_det_product E (p m) ∧ D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le x) = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (p m)) := by
        filter_upwards [hl, is_algebraic_map_of_int, hj, hx] with m x1 deformed_anticommutator cubic_parameter_bound delta_le_initial_mul_pow_two
        simp only [not_forall] at delta_le_initial_mul_pow_two
        obtain ⟨σ, hσ, p', c1, d, hd, not_countable_image_ball⟩ := delta_le_initial_mul_pow_two
        obtain ⟨d1, d2⟩ := (finite_place_chordal_distance_properties.2.2 σ (hσ _ h_le_963)).2 _ _ c1
        obtain ⟨d3, analytic_complexity_bound⟩ := d2 E hσ
        obtain ⟨valuation_bound_of_zero_free_polydisc, derivation_six_eq_zero⟩ := analytic_complexity_bound _ is_adic_complete_span_singleton
        obtain ⟨σ', p'', 𝔫, hσ', c2, n1, power_growth_estimate_of_le_pow, polynomial_bound_by_sixth_power, eight_mul_sq_le_add_three_cube, mixed_sum_le_cube⟩ := (hA d p' (valuation_bound_of_zero_free_polydisc.1 x1) hd fun j => cubic_parameter_bound (derivation_six_eq_zero j)).resolve_left not_countable_image_ball
        obtain ⟨e1, e2⟩ := (finite_place_chordal_distance_properties.2.2 σ' (hσ' _ h_le_963)).2 _ _ c2
        obtain ⟨spe_100, finite_prime_condition_of_max_valuation_diff⟩ := e2 E hσ'
        have v'' := (finite_prime_condition_of_max_valuation_diff _ is_adic_complete_span_singleton).1.1 (valuation_bound_of_zero_free_polydisc.1 x1)
        obtain ⟨h_arg_8307, m', γ, hγ, g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial⟩ := h_arg_9084 p'' (witt_lift_binary_variable_weight v'') 𝔫 n1 mixed_sum_le_cube
        have h_loc_13076 := germ_computable_of_mem l hγ
        have par := D.arithmetic_action_compatibility G l hγ n1.1
        obtain ⟨h_arg_12827, h_arg_9948⟩ := exists_rational_local_matrix_data G γ 𝔫
        obtain ⟨t1, -, t2, matrix_submodule_bound_combined⟩ := (transfer_lie_bounds G l h_loc_13076 h_arg_9948).2.2 _ n1.1
        obtain ⟨-, -, integral_base_of_positive_level, valuation_of_lie_reduction_1⟩ := (transfer_lie_bounds G l h_loc_13076 (witt_lift_action_compatible G l h_loc_13076 𝔲 n1.1)).2.2 _ n1.1
        have lq : D.exists_column_choice_for_det_product F.Alg_100 (arithmeticAction_1 γ.1 p'') = D.exists_column_choice_for_det_product F.Alg_100 p'' := projective_choice_eq _ par
        refine ⟨h_arg_8307, m', _, ⟨g1, g2, level_subgroup_of_matrix_and_polynomial 𝔲 power_growth_estimate_of_le_pow, by rw [lift_compatibility_of_intertwining, ← integral_base_of_positive_level]; exact Set.image_mono polynomial_bound_by_sixth_power, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have := (compatible_lie_subspaces l (t1 n1) g2 (by rw [lift_compatibility_of_intertwining, t2])).trans (dyadic_bound_mono inf_le_right _)
          omega
        · have : D.total_degree_aeval_le_sq p'' = 0 := by
            rw [h_loc_19635 _ _ _ n1.1]; exact (minor_zero_iff_ratios_mem k.hRK (D.eval_ne_zero_iff_eventually n1.1)).2 (theta_ratio_mem_field c2 (theta_ratio_mem_field c1 deformed_anticommutator))
          rw [← this]; unfold dist_le_of_observable_family_close.total_degree_aeval_le_sq; rw [lq]
        · have y : arithmeticAction_1 γ.1 p'' ∈ D.exists_column_choice_for_det_product F.Alg_100 p'' := by rw [← lq]; exact mem_own_fiber _ _ g1.1
          exact point_closure_subset_closed (coordinate_constraint_closed _ _ _ _) v'' y
        · exact (projective_choice_eq _ par).trans (spe_100.trans d3)
        · have a1 := dist_le_of_observable_family_close.finrank_eq_lift_bound l (alg 𝔲 D) g1.1
          have a2 := dist_le_of_observable_family_close.finrank_eq_lift_bound l (alg 𝔲 D) n1.1
          have a3 : D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le p'') = D.mollify_support_and_fderiv (D.map_aeval_eq_zero_of_ker_le (p m)) := e1.trans d1
          omega
      obtain ⟨h_arg_8307, -, power_series_evaluation⟩ := (Ultrafilter.eventually_exists_mem_iff h_arg_534).1 exists_partial_specialization_lift
      obtain ⟨a, h1, h2⟩ := exists_eventually_choice power_series_evaluation
      have nb : ∀ m, lie_subspace_compatible (h_arg_8307 ⊓ 𝔮) (a m) := fun m => ((l.analytic_continuity_2 g r h_arg_8307 _ (h1 m).2.1).2.2.2.1 𝔮 ((h1 m).1.exists_spanning_field_generators l)).1
      have a1 : ∀ m, SmallRangeSequence (𝔮 ⊓ (h_arg_8307 ⊓ 𝔮).normalizer) (a m) := fun m => (h1 m).1.small_range_inf_normalizer l (nb m)
      have ub : bounded_doubled_coordinates g 𝔲 ≤ h_arg_8307 ⊓ 𝔮 := le_inf (h1 0).2.2.1 hu
      obtain ⟨h_arg_4013, admissible_subobject, s, c', ⟨D₁⟩⟩ := sl _ (a 0) (a1 0) inf_le_right ub
      choose a' w' h_arg_13866 _ using fun m => s.ex (a m) (a1 m)
      obtain ⟨q₁, hq₁, q₁', h_mem_1130, c₀, h_loc_21981, n0, h_loc_22588, h_arg_13944⟩ := (pl 𝒰 a fun m => (a1 m).1).1 a' fun m => (h_arg_13866 m).1
      obtain ⟨-, 𝒬, has_maximal_galois_displacement, weighted_value_condition⟩ := pr r _ _ h_arg_4013 admissible_subobject _ _ s (a1 0) (w' 0) (h_arg_13866 0)
      obtain ⟨γ, hγ, γ', hγ', r1, r2, add_le_mul_add_div⟩ := (weighted_value_condition q₁ hq₁ q₁' h_mem_1130).1 fun P hP => by
        obtain ⟨o, e, he⟩ := has_maximal_galois_displacement P hP
        have := (ultrafilter_limit_mul h_arg_13944 P o).2 (Eventually.of_forall fun m => by
          have z := (weighted_value_condition _ (a1 m).1 _ (h_arg_13866 m).1).2 ⟨1, one_mem _, 1, one_mem _, by rw [one_matrix_action]; exact a1 m,
            by rw [one_matrix_action]; exact h_arg_13866 m, by rw [one_matrix_action, one_matrix_action]; exact w' m⟩ P hP
          exact (eval_homogeneous_div_product he _ _ _ _).trans (by rw [z, mul_zero]))
        exact (mul_eq_zero.1 ((eval_homogeneous_div_product he _ _ _ _).symm.trans this)).resolve_left
          (pow_ne_zero _ (inv_ne_zero (mul_ne_zero n0 h_loc_22588)))
      have L1 : D.TwoPointTestFunction F.Alg_100 𝒰 a (arithmeticAction_1 γ.1 q₁) :=
        (((pl 𝒰 a fun m => (a1 m).1).2 𝔲 D).1 q₁ hq₁ c₀ n0 (h_arg_13944.comp Sum.inl)).exists_bounded_integral_realization r1.1 (D.arithmetic_action_compatibility G l hγ hq₁)
      have L2 : D₁.TwoPointTestFunction F.Alg_100 𝒰 a' (arithmeticAction_1 γ'.1 q₁') :=
        (((pl 𝒰 a' fun m => (h_arg_13866 m).1).2 admissible_subobject D₁).1 q₁' h_mem_1130 h_loc_21981 h_loc_22588 (h_arg_13944.comp Sum.inr)).exists_bounded_integral_realization r2.1 (D₁.arithmetic_action_compatibility G l hγ' h_mem_1130)
      have root_of_unity_specialization : ∀ x x', SmallRangeSequence (𝔮 ⊓ (h_arg_8307 ⊓ 𝔮).normalizer) x → x' ∈ analytic_sequence_of_auxiliary_hypotheses (h_arg_8307 ⊓ 𝔮) x → SmallRangeSequence h_arg_4013 x' → D₁.total_degree_aeval_le_sq x' ≤ D.total_degree_aeval_le_sq x :=
        fun x x' mixed_anticommutator_eq_scaled_delta y2 h_le_4472 => by
          rw [h_loc_19635 _ _ _ mixed_anticommutator_eq_scaled_delta.1, h_loc_19635 _ _ _ h_le_4472.1]
          exact rank_le_of_algebraic_relation k.hRK (D.eval_ne_zero_iff_eventually mixed_anticommutator_eq_scaled_delta.1) (D₁.eval_ne_zero_iff_eventually h_le_4472.1) ((pr r _ _ h_arg_4013 admissible_subobject _ _ s mixed_anticommutator_eq_scaled_delta y2 h_le_4472).1 𝔲 D D₁ ub)
      have canonical_height_box_estimate : ∀ m, dyadic_quadratic_valuation_bound (h_arg_8307 ⊓ 𝔮) (arithmeticAction_1 γ.1 q₁) = dyadic_quadratic_valuation_bound (h_arg_8307 ⊓ 𝔮) (a m) := fun m => by
        have mixed_anticommutator_eq_scaled_delta := (l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject _ _ s ub r1 add_le_mul_add_div r2).2.1
        have y2 := (l.modular_compatibility_1 g r _ _ _ 𝔲 admissible_subobject _ _ s ub (a1 m) (w' m) (h_arg_13866 m)).2.1
        have h_le_4472 := r1.twice_valuation_bound_eq_lift_add_finrank l (a1 m)
        have distinguished_value_2 := r2.twice_valuation_bound_eq_lift_add_finrank l (h_arg_13866 m)
        omega
      have h_le_2186 : ∀ m, dyadic_quadratic_valuation_bound h_arg_8307 (a m) ≤ dyadic_quadratic_valuation_bound (h_arg_8307 ⊓ 𝔮 ⊓ witt_lie_lift 𝔲 (a m)) (a m) := fun m =>
        (compatible_lie_subspaces l (h1 m).2.1 ((((l.module_condition_1 g r).2.2 _ (h1 m).1.1).2.2.2.2.2 𝔲 D.symm).1.exists_spanning_field_generators l) (h1 m).2.2.2.1).trans
          (dyadic_bound_mono (le_inf (le_inf inf_le_left (inf_le_right.trans (sup_le ((h1 m).1.transform_subobject_le_lie l) hu))) inf_le_right) _)
      have key := con_101 G l st alg ih (D := D) h₀ hn inf_le_left s ub c' r1 (by
          have mixed_anticommutator_eq_scaled_delta := h_le_2186 0
          have y2 := dyadic_bound_mono (inf_le_left : h_arg_8307 ⊓ 𝔮 ⊓ witt_lie_lift 𝔲 (a 0) ≤ _) (a 0)
          have h_le_4472 := (h1 0).2.2.2.2.1
          have distinguished_value_2 := canonical_height_box_estimate 0
          omega) add_le_mul_add_div r2 L2 (a := a) (Eventually.of_forall fun m => ⟨w' m, (a1 m).1, h_arg_13866 m, by
          have mixed_anticommutator_eq_scaled_delta := root_of_unity_specialization _ _ (a1 m) (w' m) (h_arg_13866 m)
          have y2 := (h1 m).2.2.2.2.2.1
          omega, by
          have mixed_anticommutator_eq_scaled_delta := root_of_unity_specialization _ _ r1 add_le_mul_add_div r2
          have y2 := canonical_height_box_estimate m
          have h_le_4472 := h_le_2186 m
          have distinguished_value_2 := dyadic_bound_mono (inf_le_left : h_arg_8307 ⊓ 𝔮 ≤ h_arg_8307) (a m)
          have h_loc_9460 := (h1 m).2.2.2.2.2.1
          omega⟩)
      have sub : D.exists_column_choice_for_det_product F.Alg_100 (arithmeticAction_1 γ.1 q₁) ⊆ D.exists_column_choice_for_det_product F.Alg_100 q := point_closure_subset_closed (coordinate_constraint_closed _ _ _ _)
        (L1.pow_mul_mem_of_span_mul_le (coordinate_constraint_closed _ _ _ _) (Eventually.of_forall fun m => (h1 m).2.2.2.2.2.2))
      have valuation_aggregate_1 : D.TwoPointTestFunction E 𝒰 a q := (lim.exists_prime_le_of_derivative_det_not_mem indexed_polynomial_row).congr (h2.mono fun m y =>
        ⟨by rw [← y.1]; exact mem_own_fiber _ _ (a1 m).1, by rw [y.1]; exact mem_own_fiber _ _ (hp m)⟩)
      have h_loc_19501 : q ∈ D.exists_column_choice_for_det_product E (arithmeticAction_1 γ.1 q₁) := by rw [valuation_aggregate_1.sign_product_identity (L1.exists_prime_le_of_derivative_det_not_mem indexed_polynomial_row)]; exact mem_own_fiber _ _ lim.1
      have polynomial_comparison := coordinate_minor_mono k.hRK (D.eval_ne_zero_iff_eventually lim.1) h_loc_19501
      have coordinate_matrix_linear_map_2 : ∀ T ∈ theta_coordinate_value_pow_four_transform g r, D.total_degree_aeval_le_sq T = exi_111 E (D.θ T) := fun T hT => by
        rw [h_loc_19635 _ _ _ hT]
        exact ((k.hRK _ _ E _ _ (D.eval_ne_zero_iff_eventually hT) (D.eval_ne_zero_iff_eventually hT)).2.2.2 F.Alg_100 indexed_polynomial_row).2 fun t ht => is_algebraic_over_subfield E ht
      have eq : D.exists_column_choice_for_det_product F.Alg_100 (arithmeticAction_1 γ.1 q₁) = D.exists_column_choice_for_det_product F.Alg_100 q := by
        by_contra eva_108
        have dq := (b.group_admissibility g r M c 𝒯 hg 𝔲 D).1
        have : D.total_degree_aeval_le_sq (arithmeticAction_1 γ.1 q₁) < D.total_degree_aeval_le_sq q := ((G.f.symplectic_shift _ _ _ (D.algebra_tower_comparison G)).2.2.2.2 _
          (BinaryPolynomial_1.2 dq F.Alg_100 inferInstance _ r1.1).1).2 _ (BinaryPolynomial_1.2 dq F.Alg_100 inferInstance _ lim.1).1 (sub.ssubset_of_ne eva_108)
        rw [coordinate_matrix_linear_map_2 _ r1.1, coordinate_matrix_linear_map_2 _ lim.1] at this
        omega
      rw [← eq]
      filter_upwards [key, h2, h] with m x y h0
      have e0 : D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 (p m)) = 0 := Nat.eq_zero_of_not_pos h0
      have e1 : D.mollify_support_and_fderiv (D.exists_column_choice_for_det_product F.Alg_100 (a m)) = 0 := (h1 m).2.2.2.2.2.1
      have e2 := y.2
      rw [dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 (a1 m).1] at x
      rw [dist_le_of_observable_family_close.chart_difference_formula G hs F.Alg_100 (hp m)]
      omega
  intro 𝔲 D 𝒰 p q hp lim hc
  obtain ⟨𝔮, T, h1, h2, h3, h4⟩ := (st _ _ _ _ _ hc D.symm).2.1
  exact main (dyadic_quadratic_valuation_bound 𝔮 T + 1) 𝔲 D 𝔮 T h1 h2 h4 (by omega) 𝒰 p q hp
    ((((pl 𝒰 p hp).2 𝔲 D).2 q lim).1.mono fun m h => h3 ⟨h, hp m⟩) lim
end is_admissible_matrix
