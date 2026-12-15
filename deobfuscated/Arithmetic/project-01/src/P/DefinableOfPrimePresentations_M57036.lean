import P.ContainsSpecialLinear_M76984
import P.IsForm_M63441
import P.MatrixSplittingConditions_M91512
import P.ExistsLimitPolynomialSystem_M85051
import P.ExistsPrimeLeOfDerivativeDetNotMem_M58439
import P.AdditionFormulaDerivatives_M81029
import P.ExistsExponentialCountingParameters_M15713
import P.ExistsComputableGrowthExponent_M11618

noncomputable section

open MvPolynomial NumberField Module SmoothHypersurfaces_1 SmoothHypersurfaces_1.EffectiveForm_1 ProjectiveVarieties_1.E ProjectiveVarieties_1.E.binary_polynomial_absolute_value_condition
open Filter hiding map

namespace ProjectiveVarieties_1.K.ParameterIdentities

def modular_divisibility (D : ModularDivisibilityData) (k E : ℕ) : Prop := 0 < D.a ∧ True → D.TranslatedThresholdFamily k → coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G) →
  ∃ p ≤ k, ∃ τ : Fin p → ℂ, bounded_parameter_condition E k D.y τ ∧ TranslatedFrame k (analytic_germ_comparison_1 D.G) D.y τ

def number_field_extension_condition_26 : Prop := uniform_matrix_condition fun _ c _ N n d _ _ K _ _ F => True → ∀ M : ℕ, 0 < M →
  (uniform_polynomial_criterion M fun O => iterated_derivative_bound (N - (n + 1)) d O F) → matrix_polynomial_height_bound (c * finrank ℚ K) (norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)|)) F

theorem log_height_ratio_le (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (integral_and_residue_independent : field_valuation_estimate) : cone_transform_iff_weighted_fiber_estimates → E.dedekind_domain_condition → matrix_polynomial_height_from_uniform_data → primitive_recursive_relation_height_bound → has_primitive_code modular_divisibility → number_field_extension_condition_26 := by
  rintro gi ⟨c1, h1, H1⟩ ⟨cm, hm, SurjectiveParabolicLieEndomorphism⟩ ⟨E, pE, curve_point_vanishing_of_fiber_hypotheses, h3, binary_cubic_covariant⟩ fd
  obtain ⟨c2, h2, H2⟩ := fd (fun _ k => E k) (pE.to_comp.comp Computable.snd).to₂
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.primitive_recursive _ _).2 a b).1
  have mu : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ * g σ := fun a b => ((e.primitive_recursive _ _).2 a b).2.1
  have i0 : Computable fun σ : ℕ => σ := Computable.id
  have cs : ∀ n : ℕ, Computable fun _ : ℕ => n := fun n => Computable.const n
  have eventually_one_le_weighted_norm_sq : Computable fun σ => σ + c2 (σ + c1 σ + c1 σ) := ad i0 (h2.comp (ad (ad i0 h1) h1))
  have bounded_projection_weight : Computable fun u => cm u * (1 + 1) + ((curve_point_vanishing_of_fiber_hypotheses u + 1) * (1 + 1) + (u.factorial + 0 + 1) + 1) + 1 :=
    ad (ad (mu hm (cs _)) (ad (ad (mu (ad h3 (cs 1)) (cs _)) (ad (ad ((e.primitive_recursive _ _).2 i0 i0).2.2.2 (cs 0)) (cs 1))) (cs 1))) (cs 1)
  refine ⟨_, bounded_projection_weight.comp eventually_one_le_weighted_norm_sq, fun σ s N n d a b K _ _ F sz a0 g exi_122 M M0 g_of_lefschetz_and_symmetric_operators => ?_⟩
  obtain ⟨H, H0, hH⟩ := binary_polynomial_absolute_value_condition.exi_138 o.logarithmic_height_condition_8 F
  obtain ⟨e', le, y, gc, hy⟩ := H1 σ s N n d a b K F sz a0 g M H M0 H0 hH g_of_lefschetz_and_symmetric_operators
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  obtain ⟨G, h_loc_16674, bounded_relation_complexity_comp, ap, gc'⟩ := exists_limit_polynomial_system o integral_and_residue_independent gi g φ y gc
  obtain ⟨k, finite_intersection_property, P⟩ := H2 (σ + c1 σ + c1 σ) ⟨s, N, n, d, a, b, e', c1 σ, G, φ ∘ y, 0⟩ ⟨by dsimp only; omega, fun j => (bounded_relation_complexity_comp j).trans (by omega)⟩
  obtain ⟨p, exists_integral_regular_representation, τ', trace_mul_nilpotent_eq_zero, mv⟩ := P ⟨a0, exi_122⟩ (fun k _ => ap k) gc'
  obtain ⟨τ, rfl, h_arg_14074⟩ := ((e.transfer _ K ℂ φ (E k) k p y).2 τ').1 trace_mul_nilpotent_eq_zero
  obtain ⟨u, hu⟩ : ∃ u, u = σ + c2 (σ + c1 σ + c1 σ) := ⟨_, rfl⟩
  have ht := binary_cubic_covariant u k p _ _ K y τ (by omega) exists_integral_regular_representation (Nat.mul_pos M0 d.factorial_pos) h_arg_14074 fun O h i => (hy i).2 O h
  have r1 : 1 ≤ finrank ℚ K := finrank_pos
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have exists_minor_with_bounded_coordinates_1 : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 M0) D1
  simp only [← hu]
  exact growth_subalgebra_mono (Nat.mul_le_mul_right _ (by omega)) ((e.log_exp_condition (cm u) _ _ _ 1 _ 1 r1 exists_minor_with_bounded_coordinates_1).2.2.2.2.2.2.1 (one_mul _).ge).1
    (SurjectiveParabolicLieEndomorphism u s N n d a b K F (by omega) a0 g k _ p φ y τ _ (by omega) (by omega) (exists_minor_with_bounded_coordinates_1.trans (e.log_exp_condition _ 0 _ 0 0 _ 1 r1 exists_minor_with_bounded_coordinates_1).1) (h_loc_16674 ▸ mv) fun i =>
      local_growth_of_touching_minorant ((Real.exp_le_exp.2 (ht i)).trans (binary_polynomial_absolute_value_condition.up e.log_exp_condition (curve_point_vanishing_of_fiber_hypotheses u) r1 M0 D1 (u := u) (by omega))) (o.logarithmic_height_condition_8 K _).1)


theorem bounded_representation_of_valuation_tests : ReductionAndAtlasHypotheses → EffectiveHeightTransferHypotheses → arithmetic_extension_condition_7 → number_field_extension_condition_26 → dedekind_field_condition_107 → E.uniform_parameter_condition fun _ _ _ => True := by
  rintro - e ⟨c₁, k₁, h₁⟩ ⟨c₂, k₂, h₂⟩ ⟨c₃, k₃, h₃⟩
  have ad : ∀ {f g : ℕ → ℕ}, Computable f → Computable g → Computable fun σ => f σ + g σ := fun a b => ((e.primitive_recursive _ _).2 a b).1
  have mu : ∀ {f : ℕ → ℕ}, Computable f → Computable fun σ => f σ * (1 + 1) := fun a => ((e.primitive_recursive _ _).2 a (.const _)).2.1
  have ke := ad (ad (mu k₂) (ad (ad k₁ k₁) (.const 1))) (.const 1)
  refine ⟨_, ad (ad (mu (k₃.comp (ad .id k₂))) (ad (ad ke ke) (.const 1))) (.const 1), fun σ s N n d a b K _ _ F l a0 g exi_122 M M0 o => ?_⟩
  obtain ⟨p, f⟩ := h₁ σ s N n d a b K F l a0 g
  have r : 1 ≤ finrank ℚ K := finrank_pos
  have D : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have X : (1 : ℝ) ≤ M * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast M0) D
  have X' : (1 : ℝ) ≤ (M * c₁ σ : ℕ) * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.mul_pos M0 p) D
  have st : ∀ (c c' : ℕ) (H : ℝ), 1 ≤ H → H ≤ norm_sq_mul_pow_le_sum_of_squares c' (finrank ℚ K) (M * |(discr K : ℝ)|) →
      norm_sq_mul_pow_le_sum_of_squares c (finrank ℚ K) (M * |(discr K : ℝ)| * H) ≤ norm_sq_mul_pow_le_sum_of_squares (c * (1 + 1) + (c' + c' + 1) + 1) (finrank ℚ K) (M * |(discr K : ℝ)|) := fun c c' H H1 h => by
    have t := (e.log_exp_condition c' c' _ 0 0 _ 0 r X).1
    exact ((e.log_exp_condition c c _ _ 0 _ _ r (one_le_mul_of_one_le_of_one_le X H1)).2.2.1 le_rfl le_rfl ((mul_le_mul t h (by linarith) (by linarith)).trans
      (e.log_exp_condition c' c' _ 0 0 _ 0 r X).2.2.2.1)).trans ((e.log_exp_condition c _ _ _ 1 _ 0 r X).2.2.2.2.2.2.1 (one_mul _).ge).1
  obtain ⟨L, i₁, i₂, i₃, u, hL, hu⟩ := h₂ σ s N n d a b K F l a0 g exi_122 (M * c₁ σ) (Nat.mul_pos M0 p) fun O v => by
    rw [Nat.cast_mul, map_mul] at v
    have m := (O.valuation_le_one_iff _).2 (natCast_mem O M)
    have m' := (O.valuation_le_one_iff _).2 (natCast_mem O (c₁ σ))
    exact f O (m'.antisymm (v.ge.trans (mul_le_of_le_one_left' m))) (o O (m.antisymm (v.ge.trans (mul_le_of_le_one_right' m'))))
  have H1 := X'.trans (e.log_exp_condition (c₂ σ) 0 _ 0 0 _ 0 r X').1
  obtain ⟨w, hw⟩ := h₃ (σ + c₂ σ) s N n d a b K F (l.trans (Nat.le_add_right _ _)) a0 g M _ M0 H1 o
    ⟨L, i₁, i₂, i₃, u, hL.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), hu⟩
  refine ⟨w, fun α => ⟨(hw α).1, fun ι => ((hw α).2 ι).trans (st _ _ _ H1 ?_)⟩⟩
  rw [Nat.cast_mul, mul_right_comm]
  exact st _ _ _ (by exact_mod_cast p) (e.log_exp_condition 0 0 _ 0 _ _ 0 r X).2.1

open estimate_le_of_index_le.MultivariatePolynomialConstructions SmoothHypersurfaces_1.EffectiveForm_1.PolynomialSubstitution_20 in
theorem definable_of_prime_presentations (f : EffectiveLevelHypotheses) (ge : translated_threshold_family_definable) (go : definable_coordinate_polynomial_bound) (local_congruence_of_intertwining : definable_translated_frame) : modular_divisibility_predicate_condition modular_divisibility :=
  h_arg_4841.addition_formula_derivatives f.toNormalLevelSubgroup ge go local_congruence_of_intertwining (fun _ => True) (fun _ _ h => symplectic_similitude_restriction (padic_inv_norm_le_of_dvd f.toNormalLevelSubgroup h h) fun _ => by simp)
    (fun _ _ E k y τ => bounded_parameter_condition E k y τ) fun Γ _ E b p y τ hT => f.nat_identity Γ _ (analytic_relation_fraction f.toNormalLevelSubgroup hT) E b p y τ

theorem all (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (gi : cone_transform_iff_weighted_fiber_estimates) (integral_and_residue_independent : field_valuation_estimate) (fg : polynomial_coefficient_condition_2) (fib : local_expansion_over_valuation_subrings) (aeval_mem_span_of_quotient_span : special_linear_absolute_valuation_condition) :
    E.MonotoneChainCompleteness modular_divisibility := by
  intro D
  rcases D.b.eq_zero_or_pos with exi_122 | exi_122
  · exact (chain_completeness_of_polynomial_bounds o e gi integral_and_residue_independent fg D).imp fun _ h E a => h E ⟨a.1, exi_122⟩
  by_cases h : ∀ e, WeightedFiberEstimate D.n D.d D.a D.b e D.G
  swap
  · obtain ⟨k, hk⟩ := not_forall.1 h
    exact ⟨k, fun _ _ g => (hk (g k le_rfl)).elim⟩
  by_cases c : (0 < D.a ∧ True) ∧ coordinate_polynomial_bound (exists_uniform_residue_bound D.y) (D.N - (D.n + 1)) D.e (analytic_germ_comparison_1 D.G)
  swap
  · exact ⟨0, fun _ a _ b => (c ⟨a, b⟩).elim⟩
  obtain ⟨K, _, _, _, z, F, specialize_coefficients, top, upper_half_plane_twist, exists_iterate_stable_prime_subset, mod⟩ := dominates_ackermann.exists_prime_le_of_derivative_det_not_mem o gi integral_and_residue_independent D h c.2
  obtain ⟨p, m', τ, π, g, definable_formula_forall_of_reindex, h_loc_21154, ga, exists_common_period_mod_ideal⟩ := fib _ _ _ _ _ _ K F {Set.range z} c.1.1 exi_122 exists_iterate_stable_prime_subset (Set.finite_singleton _)
    fun T q O _ l => mod O (Set.mem_singleton_iff.1 q ▸ l)
  obtain ⟨m, f, pair_eq_code_of_equality, fr⟩ := aeval_mem_span_of_quotient_span K p m' _ τ π (IntermediateField.fg_def.2 ⟨_, Set.finite_range z, top⟩)
    (Set.finite_singleton _) (fun T q => by rw [q]; exact ⟨Set.finite_range z, top⟩) definable_formula_forall_of_reindex h_loc_21154 exists_common_period_mod_ideal
  obtain ⟨k, l, u, v⟩ := ((eventually_ge_atTop p).and ((fg.2.2.2 _ K p m z τ f top definable_formula_forall_of_reindex pair_eq_code_of_equality fun O q => by
    simpa only [Set.mem_singleton_iff, exists_eq_left, Set.range_subset_iff, SetLike.mem_coe] using fr O q).and
      (dominates_ackermann.mat_109 o e.sized top ga))).exists
  refine ⟨k, fun E _ _ _ => ⟨p, l, algebraMap K ℂ ∘ τ, ?_⟩⟩
  rw [specialize_coefficients, upper_half_plane_twist]
  exact ⟨((e.transfer _ K ℂ _ E k p z).2 _).2 ⟨τ, rfl, u E⟩, v⟩

theorem independence_bounds_of_model_lifting_jump (k : primrec_computable_arithmetic_closure) (cm : number_field_ideal_hypothesis_1) (cn : E.dedekind_arithmetic_condition_31) (up : W.valuation_subfield_condition) (la : W.EquivariantRadialContraction) (nonarchimedean_sum_le_one_mul : F.ring_relation_condition)
    (sz : E.uniform_ternary_predicate_condition fun _ _ _ => True) : ExtensionData.polynomial_jet_compatibility := by
  obtain ⟨c, hc, h⟩ := DedekindFactorization.exists_computable_growth_exponent cn sz
  obtain ⟨U, hU, h'⟩ := W.h_loc_11657.exists_computable_growth_exponent up
  obtain ⟨g, x, m, l⟩ := cm (fun σ => c σ + (2 * σ * σ + 4)) ((k _ _).2 hc ((k _ _).2 ((k _ _).2
    ((k _ _).2 (Computable.const 2) Computable.id).2.1 Computable.id).2.1 (Computable.const 4)).1).1
  exact ⟨fun σ => g (σ + U σ) + U σ, ((k _ _).2 (x.comp ((k _ _).2 Computable.id hU).1) hU).1, fun a b a0 =>
    F.field_case_of_bounded_filtration la nonarchimedean_sum_le_one_mul (h' a b _ _ (h a b (fun N d _ => N + d + a + b) _ a0 fun N d r => ⟨le_rfl, trivial, le_rfl⟩)
      fun N d r r1 => ⟨N + d + a + b, by omega, le_add_self.trans (Nat.lt_pow_self (by omega)).le,
        Nat.pow_le_pow_right (by omega) (((l _).trans (m (by omega))).trans le_self_add)⟩)⟩

theorem polynomial_jet_compatibility_add (o : ReductionAndAtlasHypotheses) (e : EffectiveHeightTransferHypotheses) (f : EffectiveLevelHypotheses) (q : E.ConductorLevelReduction) (h_loc_22589 : Irred_1) (h_arg_475 : ProjectiveVarieties_1.matrix_annihilator_diagonal_nilpotent_split) (h_arg_8633 : mem_span_iff_map_mem_and_homogeneous)
    (fg : polynomial_coefficient_condition_2) (fib : local_expansion_over_valuation_subrings) (aeval_mem_span_of_quotient_span : special_linear_absolute_valuation_condition) (ch : primitive_recursive_relation_height_bound) (up : W.valuation_subfield_condition) (la : W.EquivariantRadialContraction) (nonarchimedean_sum_le_one_mul : F.ring_relation_condition) :
    ExtensionData.polynomial_jet_compatibility :=
  have h_loc_5408 := q.ideal_field_condition_2 o e
  have h_loc_22073 := q.core_result o e
  have h_loc_15950 := q.conductor o e h_loc_5408 h_loc_22073
  have h_loc_21587 := q.level o e h_loc_15950
  have h_loc_19183 := q.is_smooth_iff o e
  have h_loc_20030 := q.ring_algebra_condition o e
  have h_loc_23781 := q.intermediate_valuation_condition_42 o e
  have h_loc_21477 := q.polynomial_relation_11 o e h_loc_22589 h_loc_21587 h_loc_19183 h_loc_20030 h_loc_23781
  have h_loc_3115 := q.finite_field_condition_11 o e h_loc_5408
  have h_loc_6253 := q.finset_condition_3 o e
  have h_loc_211 := q.algebra_extension_condition_2 o e
  have h_loc_12251 := q.ideal_index_condition_3 o e
  have h_loc_1545 := q.auxiliary_polynomial_condition_5 f
  have h_loc_20062 := q.polynomial_family_condition_6 f
  have h_loc_20366 := q.polynomial_evaluation_2 f h_loc_20062
  have h_loc_16554 := q.polynomial_expansion f h_loc_1545 h_loc_20062
  have h_loc_6060 := q.multivariate_polynomial_condition_23 f h_loc_1545 h_loc_20062
  have h_loc_7817 := q.polynomial_degree_bound_28 f h_loc_1545 h_loc_20062 h_loc_20366 h_loc_16554 h_loc_6060
  have h_loc_5637 := q.polynomial_coefficient_bound_7 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_9077 := q.polynomial_substitution_1 f h_loc_1545 h_loc_20062
  have h_loc_20556 := q.polynomial_factorization_1 f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_20934 := q.search f
  have h_loc_25193 := q.polynomial_divisibility f h_loc_1545 h_loc_20062 h_loc_20366
  have h_loc_7864 := q.polynomial_vanishing_2 f h_loc_1545 h_loc_20062 h_loc_7817 h_loc_9077
  have h_loc_9797 := q.determinant_identity o e
  have h_loc_12529 := q.polynomial_integrality_1 o e h_loc_21477 h_loc_12251
  have h_loc_14882 := h_loc_20934 _ h_loc_25193 h_loc_9797
  have h_loc_21262 := h_loc_20934 _ h_loc_7864 h_loc_12529
  have h_loc_7027 := q.number_field_ideal_condition_5 o e
  have h_loc_1794 := q.number_field_matrix_condition_14 o e h_loc_7027
  have h_loc_9531 := q.eq_zero_of_grid_vanishing o e
  have h_loc_15652 := q.number_field_valuation_1 o e h_loc_3115 h_loc_1794 h_loc_9531
  have h_loc_6973 := q.computability o e
  have h_loc_19403 := q.nat_computability o e h_arg_475
  have h_loc_11454 := q.finset_bound o e h_arg_8633 h_loc_19403
  have h_loc_4209 := q.computable_construction_1 o e h_loc_14882
  have h_loc_16919 := q.computable_reduction o e h_loc_21477 h_loc_21262
  have h_loc_17710 := q.number_field_polynomial_condition_29 o e h_loc_211 h_loc_16919
  have h_loc_9365 := q.computable_bound o e
  have h_loc_5170 := q.number_field_polynomial_bound_81 o e h_loc_4209 h_loc_17710 h_loc_9365
  have h_loc_17440 := q.dedekind_condition_1 o e
  have h_loc_8755 := q.computable_mono o e h_loc_17440
  have h_loc_15703 := q.ideal_finset_condition o e
  independence_bounds_of_model_lifting_jump e.primitive_recursive (q.computability_condition_14 o e) h_loc_15703 up la nonarchimedean_sum_le_one_mul (h_loc_8755 _ (fun _ _ => monotone_const) (bounded_representation_of_valuation_tests o e h_loc_11454
    (log_height_ratio_le o e h_loc_6253 h_loc_21477 h_loc_15652 h_loc_6973 ch (h_loc_20934 _ (definable_of_prime_presentations f h_loc_7817 h_loc_5637 h_loc_20556)
      (all o e h_loc_21477 h_loc_6253 fg fib aeval_mem_span_of_quotient_span))) h_loc_5170))

end ProjectiveVarieties_1.K.ParameterIdentities
