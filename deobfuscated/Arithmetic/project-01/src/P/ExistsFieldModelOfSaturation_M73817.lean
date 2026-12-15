import P.ParametersEqOfEvaluationEq_M07979

namespace ind_102.ListEncoding

set_option linter.unusedSimpArgs false in
theorem exists_field_model_of_saturation {affine_relation_system_and : ℕ → FormalPointLift} {φ : FormalPointLift} {τ : U → Prop}
    (h : ∀ k, SubspaceDivisorData (fun n => (affine_relation_system_and n).exists_bounded_projection_code) φ.exists_bounded_projection_code k → IsSaturated_1 τ k) :
    ∃ (Ω : Type) (_ : Field Ω) (P O : Set Ω), (∀ n v, (affine_relation_system_and n).PolynomialTraceRealization P O v) ∧
      ¬ φ.PolynomialTraceRealization P O fun _ => 0 := by
  have : Nonempty RingExpr := ⟨.nat 0⟩
  have : Nonempty FormalPointLift := ⟨φ⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := saturation_of_divisor_data.1 h
  simp only [word_pairs, matrix_word_pairs, matrix_word_pairs_aux, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true,
      saturated_cons_iff, saturated_empty_iff_false, saturated_singleton_iff, saturated_pair_iff, com_109, shifted_commutator_sandwich_eq_zero, mul_106, ad_mul_vec_eq_inclusion_mul_ad_mul_projection, scaled_product_le_scaled_sq, connected_invariant_open_comparison, pair_eq_code_of_equality, coordinate_reduction_hom, coordinate_reduction_map, map_ring_bifiltration_exp_mul_exp, lie_bracket_matrix_intertwine, bracket_eq_zero_of_fixed, bracket_map_of_fixed_vector, forall_and, forall_const] at h1 h2 h3
  obtain ⟨e1, e2, spe_100, c1, c2, curve_point_vanishing_of_fiber_hypotheses, integer_ring_criterion_of_saturation, curve_point_bound_of_auxiliary_bounds, valuation_extension_of_approximation, r1, r2, add_le_mul_add_div, mul_pow_add_sq_le, polynomial_comparison, diff_integral_of_matrix_bounds, differential_comparison, valuation_data_of_base, h_loc_21239, h_loc_11671⟩ := h1
  obtain ⟨t1, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, valuation_of_lie_reduction_1, polynomial_criterion_of_valuation_reduction, prime_condition_of_torsion_uniformization, evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1⟩ := h2
  obtain ⟨g1, g2, lift_compatibility_of_intertwining, level_subgroup_of_matrix_and_polynomial, polynomial_bound_of_joint_filtration, determinant_bounds_of_local_subgroups, continuous_polynomial_of_lie_reduction, matrix_bound_of_auxiliary_estimates, local_valuation_bound_holds_2⟩ := h3
  let S : Setoid ℕ := ⟨fun x y => τ (Q x y), e1, e2 _ _, spe_100 _ _ _⟩
  let Ω := Quotient S
  let ι : ℕ → Ω := Quotient.mk S
  have q : ∀ x y, ι x = ι y ↔ τ (Q x y) := fun x y => Quotient.eq
  let _ : Add Ω := ⟨Quotient.map₂ A fun _ _ h _ _ h' => c1 _ _ _ _ h h'⟩
  let _ : Mul Ω := ⟨Quotient.map₂ M fun _ _ h _ _ h' => c2 _ _ _ _ h h'⟩
  let _ : Neg Ω := ⟨Quotient.map N fun _ _ h => curve_point_vanishing_of_fiber_hypotheses _ _ h⟩
  let _ : Inv Ω := ⟨Quotient.map I fun _ _ h => integer_ring_criterion_of_saturation _ _ h⟩
  let _ : Zero Ω := ⟨ι Z⟩
  let _ : One Ω := ⟨ι E⟩
  let _ : Field Ω := Field.ofMinimalAxioms Ω
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (r1 a b c))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (r2 a))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (add_le_mul_add_div a))
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (mul_pow_add_sq_le a b c))
    (fun a b => Quotient.inductionOn₂ a b fun a b => (q _ _).2 (polynomial_comparison a b))
    (fun a => Quotient.inductionOn a fun a => (q _ _).2 (diff_integral_of_matrix_bounds a))
    (fun a => Quotient.inductionOn a fun a h => (q _ _).2 (differential_comparison a fun h' => h ((q _ _).2 h')))
    ((q _ _).2 valuation_data_of_base)
    (fun a b c => Quotient.inductionOn₃ a b c fun a b c => (q _ _).2 (h_loc_21239 a b c))
    ⟨ι Z, ι E, fun h => h_loc_11671 ((q _ _).1 h)⟩
  have hn : ∀ n e, ι (bounded_aeval_of_common_denominator 0 (RingExpr.nat n).exists_bounded_projection_code e) = (n : Ω) := by
    intro n e
    induction n with
    | zero => exact ((q _ _).2 (t2 e)).trans Nat.cast_zero.symm
    | succ n ih =>
      rw [Nat.cast_succ, ← ih]
      exact (q _ _).2 (matrix_submodule_bound_combined n e)
  have ht : ∀ (s : RingExpr) e, ι (bounded_aeval_of_common_denominator 0 s.exists_bounded_projection_code e) = s.eval (quadratic_growth_remainder_bounds ι e) := by
    intro s e
    induction s with
    | var i => exact (q _ _).2 (t1 i e)
    | nat n => exact hn n e
    | add a b ha hb =>
      rw [RingExpr.eval, ← ha, ← hb]
      exact (q _ _).2 (integral_base_of_positive_level a b e)
    | mul a b ha hb =>
      rw [RingExpr.eval, ← ha, ← hb]
      exact (q _ _).2 (valuation_of_lie_reduction_1 a b e)
    | neg a ha =>
      rw [RingExpr.eval, ← ha]
      exact (q _ _).2 (polynomial_criterion_of_valuation_reduction a e)
    | inv a ha =>
      rw [RingExpr.eval, ← ha]
      exact (q _ _).2 (prime_condition_of_torsion_uniformization a e)
  let P : Set Ω := ι '' {x | τ (laurent_series_compatible x)}
  let O : Set Ω := ι '' {x | τ (nat_code x)}
  have p : ∀ x, ι x ∈ P ↔ τ (laurent_series_compatible x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => curve_point_bound_of_auxiliary_bounds y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have o : ∀ x, ι x ∈ O ↔ τ (nat_code x) := fun x =>
    ⟨fun ⟨y, h, h'⟩ => valuation_extension_of_approximation y x ((q _ _).1 h') h, fun h => ⟨x, h, rfl⟩⟩
  have hf : ∀ (ψ : FormalPointLift) e, τ (ψ.exists_bounded_projection_code, e) ↔ ψ.PolynomialTraceRealization P O (quadratic_growth_remainder_bounds ι e) := by
    intro ψ
    induction ψ with
    | eq a b =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← ht, ← ht, q]
      exact ⟨evr_100 a b e, blm_100 a b e⟩
    | base a =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← ht, p]
      exact ⟨def_100 a e, par_102 a e⟩
    | int a =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← ht, o]
      exact ⟨auxiliary_height_bound a e, polynomial_matrix_data_1 a e⟩
    | not a ha =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← ha]
      exact ⟨g1 a e, g2 a e⟩
    | and a b ha hb =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← ha, ← hb]
      exact ⟨fun h => ⟨lift_compatibility_of_intertwining a b e h, level_subgroup_of_matrix_and_polynomial a b e h⟩, fun h => polynomial_bound_of_joint_filtration a b e h.1 h.2⟩
    | ex a ha =>
      intro e
      refine ⟨fun h => ⟨_, environment_cons_eq_cases ι _ e ▸ (ha _).1 (continuous_polynomial_of_lie_reduction a e h)⟩, fun ⟨x, hx⟩ => ?_⟩
      obtain ⟨x, rfl⟩ := Quotient.exists_rep x
      exact determinant_bounds_of_local_subgroups a x e ((ha (x :: e.1, e.2)).2 (environment_cons_eq_cases ι x e ▸ hx))
    | exists_polynomial_lift_with_support l a ha =>
      intro e
      rw [FormalPointLift.PolynomialTraceRealization, ← remainder_bounds_map_getD, ← ha]
      exact ⟨matrix_bound_of_auxiliary_estimates a l e, local_valuation_bound_holds_2 a l e⟩
  refine ⟨Ω, inferInstance, P, O, fun n v => ?_, fun h => h5 ((hf φ _).2 h)⟩
  choose u hu using fun i => Quotient.exists_rep (v i)
  refine (trace_realization_congr _ fun i hi => ?_).1
    ((hf _ _).1 (h4 n ((List.range ((affine_relation_system_and n).exists_bounded_projection_code + 1)).map u, 0)))
  rw [quadratic_growth_remainder_bounds, List.getD_eq_getElem _ _ (by simpa using Nat.lt_succ_of_le hi)]
  simpa using hu i

theorem valid {affine_relation_system_and : ℕ × ℕ → FormalPointLift} (h : Computable fun x => (affine_relation_system_and x).exists_bounded_projection_code) :
    REPred fun x : ℕ × ℕ => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (affine_relation_system_and (x.1, n)).PolynomialTraceRealization P O v) → φ.PolynomialTraceRealization P O fun _ => 0 := by
  refine (FieldCoordinates.re_pred_and (val_166.comp_pow_eq_pow_comp computable_pred_formal_point_code Computable.snd).to_re (re_pred_unsatisfiable
    (C := fun x : ℕ × ℕ => SubspaceDivisorData (fun n => (affine_relation_system_and (x.1, n)).exists_bounded_projection_code) x.2) (subspace_divisor_data_condition h))).of_eq fun x => ?_
  constructor
  · rintro ⟨⟨φ, e⟩, h1⟩
    refine ⟨φ, e, fun Ω _ P O h2 => by_contra fun h3 => h1 ?_⟩
    rw [← e]
    exact sound P O h2 h3
  · rintro ⟨φ, e, h1⟩
    refine ⟨⟨φ, e⟩, ?_⟩
    rw [← e]
    rintro ⟨τ, h2⟩
    obtain ⟨Ω, _, P, O, h3, h4⟩ := exists_field_model_of_saturation h2
    exact h4 (h1 Ω P O h3)

end ind_102.ListEncoding

namespace ind_102

theorem computable_projection_code_predicate : ComputablePred fun c : ℕ => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = c := by
  exact ListEncoding.computable_pred_formal_point_code

theorem projection_code_injective : Function.Injective FormalPointLift.exists_bounded_projection_code := by
  exact fun _ _ => FormalPointLift.binary_encoding_inj_on

theorem re_polynomial_trace_realization {affine_relation_system_and : ℕ × ℕ → FormalPointLift} (h : Computable fun x => (affine_relation_system_and x).exists_bounded_projection_code) :
    REPred fun x : ℕ × ℕ => ∃ φ : FormalPointLift, φ.exists_bounded_projection_code = x.2 ∧ ∀ (Ω : Type) [Field Ω] (P O : Set Ω),
      (∀ n v, (affine_relation_system_and (x.1, n)).PolynomialTraceRealization P O v) → φ.PolynomialTraceRealization P O fun _ => 0 := by
  exact ListEncoding.valid h

end ind_102
