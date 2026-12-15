import P.DistLeOfRareResidueError_M42736
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AlgebraicCoordinates_1.W
open MvPolynomial IntermediateField E291425 AlgebraicCoordinates_1.admissible_local_sections
open ValuedFieldExtensions_6 (exists_intermediate_field_with_indep_generators trdeg_of_independent_coordinate_polynomials eval_eq_zero_of_mapped_theta_vanishing)
noncomputable section
variable {κ Ω : Type} [Field κ] [Field Ω] [Algebra κ Ω]
variable {x : Fin 3 → Ω} {f : DifferentialLieComparison κ 2} {q : GeneratedDegreeBound Ω 2} {u : Ω} {φ : Ω →ₐ[κ] Ω}

theorem homogeneous_component_map {M : Type} [Field M] (j : M →+* Ω) (n : ℕ) (P : GeneratedDegreeBound M 2) :
    homogeneousComponent n (MvPolynomial.map j P) = MvPolynomial.map j (homogeneousComponent n P) :=
  MvPolynomial.ext _ _ fun α => by simp [coeff_homogeneousComponent, coeff_map, apply_ite j]
theorem eval_homogeneous_component_eq_zero_3 {s : Set Ω} {t : Ω} (ht : t ∉ is_algebraic_of_mem_adjoin_1 κ s) {y : Fin 3 → Ω} (hy : ∀ i, y i ∈ s) (P : GeneratedDegreeBound (adjoin κ s) 2)
    (h : aeval (t • y) P = 0) (n : ℕ) : eval y (homogeneousComponent n (MvPolynomial.map (algebraMap _ Ω) P)) = 0 := by
  rw [homogeneous_component_map]
  exact (map_eval (algebraMap (adjoin κ s) Ω) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) _).symm.trans
    ((congrArg _ (commuting_nilpotent_derivation_reduction (mt mem_closure_iff_is_algebraic.2 ht) (fun i => ⟨y i, subset_adjoin _ _ (hy i)⟩) P h n)).trans (map_zero _))
theorem SignedConeAction.algebraic_independent_of_adjoin_eq_top (h : SignedConeAction κ x) {t : Ω} (ht : t ∉ is_algebraic_of_mem_adjoin_1 κ (Set.range x)) : AlgebraicIndependent κ (t • x) :=
  algebraicIndependent_iff.2 fun P e => P.sum_homogeneousComponent.symm.trans (Finset.sum_eq_zero fun n _ => by_contra fun c =>
    h _ (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (homogeneousComponent_isHomogeneous n P) c).1 (by
      have := eval_homogeneous_component_eq_zero_3 ht (fun i => ⟨i, rfl⟩) (MvPolynomial.map (algebraMap κ _) P) ((aeval_map_algebraMap _ _ _).trans e) n
      rwa [MvPolynomial.map_map, ← IsScalarTower.algebraMap_eq, homogeneous_component_map, eval_map] at this))
variable [IsAlgClosed κ] [CharZero κ] [IsAlgClosed Ω]
theorem exists_orbit_chart_of_box_approximation (h : RationalBoxApproximation f x φ u) : ∃ q, OrbitChartFamily f x φ q u := by
  have function_subring_on := SignedConeAction.independent_restrictions_of_family h.lift.ind
  obtain ⟨A, a1, a2⟩ : ∃ A : GeneratedDegreeBound κ⟮u⟯ 2, CommonFormallyEtaleHypersurfaceChart A ∧ aeval x A = 0 := by
    by_contra! c
    have n := function_subring_on.eval_ne_zero_iff_eventually 0
    have up : ∀ a b : Ω, a ∈ is_algebraic_of_mem_adjoin_1 κ {b, u} → a ∈ is_algebraic_of_mem_adjoin_1 κ⟮u⟯ {b} := fun a b e => by
      rw [mem_closure_iff_is_algebraic, Set.pair_comm, ← adjoin_simple_adjoin_simple] at e
      exact mem_closure_iff_is_algebraic.2 e
    have m := quadratic_form_sub_le (frame_subset_closure_ratios n) (mem_closure_iff_is_algebraic.2 h.alg)
    by_cases k : x 1 / x 0 ∈ is_algebraic_of_mem_adjoin_1 κ {u}
    · exact SignedConeAction.not_subset_singleton_lift c (x 2 / x 0) ((frame_subset_closure_ratios n).trans (quadratic_form_sub_le (Set.pair_subset
        (up _ _ (quadratic_form_sub_le (Set.singleton_subset_iff.2 (mem_period_sub_iff _ (.inr rfl))) k)) (mem_period_sub_iff _ rfl))))
    · exact SignedConeAction.not_subset_singleton_lift c (x 1 / x 0) ((frame_subset_closure_ratios n).trans (quadratic_form_sub_le (Set.pair_subset (mem_period_sub_iff _ rfl) (up _ _ (exists_rescaled_parameter_bounds (mt mem_closure_empty_iff_algebraic.1 h.transcendental_div_of_algebraic_independent) k
        (Set.insert_subset (mem_period_sub_iff _ (.inr rfl)) (Set.pair_subset (mem_period_sub_iff _ (.inl rfl)) m)))))))
  have transformed_component := (base_change_of_compatible_maps (algebraMap _ Ω) a1).1
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104⟩ := trdeg_quotient_succ_le_of_lt x _ transformed_component.1 ((aeval_map_algebraMap Ω x A).trans a2)
  have projective_realization_bound := transformed_component.integral_condition_of_dvd definable_formula_exists_arrays
  have one : eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ {u} := (factorial_mem_prime_of_log_norm_bound transformed_component.1 fun σ _ k => (_root_.map_dvd (exists_map_of_cone_preserving σ) definable_formula_exists_arrays).trans (dvd_of_eq (by
    rw [MvPolynomial.map_map]
    exact congrArg (MvPolynomial.map · A) (RingHom.ext fun a => k _ (is_closed_adjoint_algebra a.2))))).trans (quadratic_form_sub_le subset_rfl)
  have sum_range_mul_projector := (base_change_of_compatible_maps (φ : Ω →+* Ω) projective_realization_bound).1
  have ap : φ ∘ x = f.cont_diff_at_complex_linear_apply x := funext h.lift.app
  exact ⟨q, h.lift.ind, ap, marked_frame_lift_bijective h.lift, bracket_quadratic_form_le, projective_realization_bound, eva_104, one, fun c _ => mem_closure_iff_is_algebraic.2 (h.lift.alg c),
    dvd_of_common_eval_zero bracket_quadratic_form_le projective_realization_bound ((eval_eq_zero_of_aeval_eq_zero_of_indep Ω f).singular_etale_pull_degree sum_range_mul_projector).1 (bounded_complexity_of_subset projective_realization_bound.1 one) ((bounded_complexity_of_subset sum_range_mul_projector.1 (by
      rintro _ ⟨α, β, rfl⟩
      exact coeff_ratio_map φ q α β ▸ quadratic_form_sub_le (Set.singleton_subset_iff.2 (mem_closure_iff_is_algebraic.2 h.keep)) (int_matrix_cast_lift φ (one ⟨α, β, rfl⟩)))).up f) eva_104
      ((aeval_map_subtype_rename f x _).trans (by rw [← ap, eval_map_generated, show eval x q = 0 from eva_104, map_zero])) fun k => function_subring_on.not_subset_singleton_lift u (k.trans (quadratic_form_sub_le subset_rfl))⟩

omit [IsAlgClosed κ] in
theorem base_iff_eval_zero (w : OrbitChartFamily f x φ q u) (hu : u ∈ is_algebraic_of_mem_adjoin_1 κ (exists_intermediate_field_with_indep_generators x)) (local_condition_of_not_dvd : Transcendental κ u) (y : Fin 3 → κ) :
    Base x u y ↔ eval (algebraMap κ Ω ∘ y) q = 0 := by
  have function_subring_on := SignedConeAction.independent_restrictions_of_family w.ind
  refine ⟨fun h => by_contra fun n => ?_, fun h P e => ?_⟩
  · obtain ⟨O, def_101, ist_100, matrix_criterion_of_valuation_reduction⟩ := ValuedFieldExtensions_6.D.exists_maximal_ideal_of_valuation (k := κ) (fun o : Option (Fin 3) => o.elim u x)
      (P := eval_eq_zero_of_mapped_theta_vanishing κ fun o : Option (Fin 3) => o.elim u fun i => algebraMap κ Ω (y i)) (RingHom.ker_isPrime _) h
    have ev : ∀ (z : Option (Fin 3) → Ω) (p : Polynomial κ), aeval z (Polynomial.aeval (X none) p) = Polynomial.aeval (z none) p :=
      fun z p => by rw [← Polynomial.aeval_algHom_apply, aeval_X]
    have m1 : ∀ a ∈ κ⟮u⟯, a ∈ O := fun a ha => by
      obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff κ a).1 ha
      have i : Polynomial.aeval u r ∈ O := by
        rw [Polynomial.aeval_eq_sum_range]
        exact sum_mem fun i _ => Algebra.smul_def (r.coeff i) (u ^ i) ▸ mul_mem (def_101 _) (pow_mem (ist_100 none) i)
      by_cases z : Polynomial.aeval u s = 0
      · rw [z, div_zero]; exact zero_mem _
      have := not_lt.1 (mt (matrix_criterion_of_valuation_reduction (Polynomial.aeval (X none) s)).2 fun c => z ((ev _ s).symm.trans c))
      rw [ev] at this
      exact div_eq_mul_inv (Polynomial.aeval u r) _ ▸ mul_mem i ((O.valuation_le_one_iff _).1 (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ this))
    have dot_product_singleton_words : ∀ a, IsAlgebraic κ⟮u⟯ a → a ∈ O := fun a ha =>
      (ValuedFieldExtensions_6.D.is_integral_iff_polynomial_expansion κ⟮u⟯.toSubalgebra a).1 ha.isIntegral O m1
    obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 w.form.1
    have e : ∀ z, eval z q / q.coeff β = ∑ α ∈ q.support, q.coeff α / q.coeff β * ∏ i, z i ^ α i := fun z => by
      rw [eval_eq', Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => mul_div_right_comm _ _ _
    have a1 : IsAlgebraic κ⟮u⟯ (eval (algebraMap κ Ω ∘ y) q / q.coeff β) := by
      rw [e]
      exact (algebraicClosure κ⟮u⟯ Ω).sum_mem (fun α _ => mul_mem (mem_closure_iff_is_algebraic.1 (w.one ⟨α, β, rfl⟩)).isIntegral (prod_mem fun i _ =>
        pow_mem (isIntegral_algebraMap (x := algebraMap κ κ⟮u⟯ (y i))) _)) |>.isAlgebraic
    have a2 : O.valuation (eval (algebraMap κ Ω ∘ y) q / q.coeff β - eval x q / q.coeff β) < 1 := by
      rw [e, e, ← Finset.sum_sub_distrib]
      refine O.valuation.map_sum_lt one_ne_zero fun α _ => ?_
      rw [← mul_sub, map_mul]
      refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (dot_product_singleton_words _ (mem_closure_iff_is_algebraic.1 (w.one ⟨α, β, rfl⟩))))).trans_lt ?_
      have k := (matrix_criterion_of_valuation_reduction (C (∏ i, y i ^ α i) - ∏ i, X (some i) ^ α i)).1 (by simp [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker])
      simp only [map_sub, map_prod, map_pow, aeval_C, aeval_X] at k
      exact k
    rw [w.on, zero_div, sub_zero] at a2
    have a3 := (O.valuation_le_one_iff _).2 (dot_product_singleton_words _ a1.inv)
    rw [map_inv₀] at a3
    exact a2.not_ge ((inv_le_one₀ (zero_lt_iff.2 ((_root_.map_ne_zero _).2 (div_ne_zero n hβ)))).1 a3)
  obtain ⟨S, hS⟩ : ∃ S : ∀ (M : Type) [Field M] [Algebra κ M], M → GeneratedDegreeBound M 2, ∀ (M : Type) [Field M] [Algebra κ M] (a : M),
    S M a = aeval (fun o : Option (Fin 3) => o.elim (C a) X) P := ⟨_, fun _ _ _ _ => rfl⟩
  have s1 : ∀ (M : Type) [Field M] [Algebra κ M] (j : M →ₐ[κ] Ω) a, MvPolynomial.map (j : M →+* Ω) (S M a) = S Ω (j a) :=
    fun M _ _ j a => by
      rw [hS, hS]
      exact (comp_aeval_apply _ (mapAlgHom j) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have s2 : ∀ z, eval z (S Ω u) = aeval (fun o : Option (Fin 3) => o.elim u z) P := fun z => by
    rw [hS]
    exact (comp_aeval_apply _ ((aeval z).restrictScalars κ) P).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp))
  have mul_vec_eq_zero_of_det_ne_zero := s1 _ (adjoin κ (insert u (exists_intermediate_field_with_indep_generators x))).val ⟨u, subset_adjoin _ _ (.inl rfl)⟩
  have n := function_subring_on.eval_ne_zero_iff_eventually 0
  have determinant_product_equations_of_pos := eval_homogeneous_component_eq_zero_3 (s := insert u (exists_intermediate_field_with_indep_generators x)) (fun k => head_not_mem_of_algebraic_independent w.ind (quadratic_form_sub_le (Set.insert_subset hu (mem_period_sub_iff _)) k)) (y := (x 0)⁻¹ • x)
    (fun i => .inr ⟨i, 0, (div_eq_inv_mul _ _).symm⟩) (S _ ⟨u, subset_adjoin _ _ (.inl rfl)⟩) (by
      rw [smul_inv_smul₀ n, aeval_def, ← eval_map]; exact (congrArg _ mul_vec_eq_zero_of_det_ne_zero).trans ((s2 x).trans e))
  refine (s2 _).symm.trans ?_
  rw [← (S Ω u).sum_homogeneousComponent, map_sum]
  refine Finset.sum_eq_zero fun m _ => by_contra fun c => c (eq_zero_of_pairing_vanishes (dvd_of_common_eval_zero (s := is_algebraic_of_mem_adjoin_1 κ {u}) w.prime w.form (CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous
    (homogeneousComponent_isHomogeneous m _) fun z => c (by rw [z, map_zero])).1 (bounded_complexity_of_subset w.form.1 w.one)
    (fun σ k => ⟨1, one_ne_zero, by rw [← homogeneous_component_map, s1, k u (mem_period_sub_iff _ rfl), map_one, one_mul]⟩)
    ((aeval_smul_of_homogeneous_3 w.form.2 _ _).trans (mul_eq_zero_of_right _ w.on)) ((congrArg (fun G => eval _ (homogeneousComponent m G)) mul_vec_eq_zero_of_det_ne_zero).symm.trans (determinant_product_equations_of_pos m))
    fun k => (function_subring_on.smul (inv_ne_zero n)).not_subset_singleton_lift u (k.trans (quadratic_form_sub_le subset_rfl))) h)

theorem intermediate_polynomial_condition_14 : frame_iteration_condition := fun arithmetic_analytic_parametrization_base_change _ _ _ _ _ _ _ _ _ _ _ _ _ _ h y e => (exists_orbit_chart_of_box_approximation h).elim fun _ w =>
  (base_iff_eval_zero w (mem_closure_iff_is_algebraic.2 h.alg) h.transcendental_div_of_algebraic_independent y).2 (w.adjoin_generator_comparison arithmetic_analytic_parametrization_base_change y ((base_iff_eval_zero w (mem_closure_iff_is_algebraic.2 h.alg) h.transcendental_div_of_algebraic_independent _).1 e))
theorem integral_polynomial_extension_bound : intermediate_polynomial_hypothesis_1 := fun arithmetic_analytic_parametrization_base_change den _ _ _ _ _ _ _ _ _ _ d _ _ _ _ l h => (exists_orbit_chart_of_box_approximation h).elim fun _ w => w.homogeneous_mem_span_of_degree_gt arithmetic_analytic_parametrization_base_change den d l

theorem residue_condition_of_locus_subset (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (den : MarkedFrame.intermediate_field_polynomial_condition_5) (d2 : 2 ≤ f.d) {b : ℕ} (exi_138 : ∀ s : Set Ω, s.Finite → ∃ t, t ∉ is_algebraic_of_mem_adjoin_1 κ s) (m : point_lies_in_open f b q)
    (c : ¬ eval_two_relation_of_algebraic_coefficients q ⊆ is_algebraic_of_mem_adjoin_1 κ ∅) : residue_polynomial_condition f := by
  obtain ⟨t, ht⟩ := exi_138 _ (finite_special_locus q)
  obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := exists_branched_fibers_and_pullback m.1 m.2.1 ht
  obtain ⟨s, hs⟩ := exi_138 _ (Set.finite_range y)
  have ind := (signed_cone_action_of_subset m.1 m.2.1 c mixed_anticommutator_eq_scaled_delta y2).algebraic_independent_of_adjoin_eq_top hs
  have e : eval (s • y) q = 0 := (aeval_smul_of_homogeneous_3 m.2.1.2 _ _).trans (mul_eq_zero_of_right _ mixed_anticommutator_eq_scaled_delta)
  generalize s • y = x at ind e
  obtain ⟨σ, hσ⟩ := ValuedFieldExtensions_6.D.algebraic_adjoin_of_dimension_gap (k := κ) (y := x) (y' := f.cont_diff_at_complex_linear_apply x) (Ideal.ext fun P => by
    simp only [eval_eq_zero_of_mapped_theta_vanishing, RingHom.mem_ker, ← f.aeval_pull, map_eq_zero_iff _ ind, map_eq_zero_iff _ f.pull_injective])
  obtain ⟨l, analytic_at_of_local_condition, hl⟩ := exists_iterate_divisible_on_open arithmetic_analytic_parametrization_base_change d2 b ind (φ := σ.toAlgHom) hσ σ.bijective
  obtain ⟨u, -, -, hu⟩ := special_locus_singleton_extension d2 ind m e
  refine OrbitChartFamily.homogeneous_mem_span_of_degree_gt arithmetic_analytic_parametrization_base_change den d2 analytic_at_of_local_condition ⟨ind, ?_, bijective_pow_of_bijective σ.bijective l, m.1, m.2.1, e, hu, (signed_cone_intertwining d2 (.independent_restrictions_of_family ind) m e).trans (quadratic_form_sub_le ?_), hl q m e⟩
  · rw [DifferentialLieComparison.pow_apply_eq_iterate_1]
    clear hl analytic_at_of_local_condition
    induction l with
    | zero => rfl
    | succ l ih => rw [Function.iterate_succ_apply', ← ih, ← map_polynomial_action, ← hσ, pow_succ]; rfl
  · rintro _ ⟨i, j, rfl⟩
    exact is_closed_adjoint_algebra (div_mem (subset_adjoin _ _ ⟨i, rfl⟩) (subset_adjoin _ _ ⟨j, rfl⟩))

omit [IsAlgClosed κ] [CharZero κ] in
theorem exists_outside_finite_lift : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra κ Ω) (j : (ℕ → κ) →ₐ[κ] Ω),
    (∀ a, j a = 0 → ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), a k = 0) ∧ ∀ s : Set Ω, s.Finite → ∃ t, t ∉ is_algebraic_of_mem_adjoin_1 κ s := by
  let F := Filter.Germ (Filter.hyperfilter ℕ : Filter ℕ) κ
  let Ω := AlgebraicClosure (FractionRing (MvPolynomial ℕ F))
  let j := (algebraMap F Ω).comp (Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ))
  letI : Algebra κ Ω := (j.comp (algebraMap κ (ℕ → κ))).toAlgebra
  refine ⟨Ω, _, inferInstance, _, ⟨j, fun _ => rfl⟩, fun a h => Filter.Germ.coe_eq.1 ((map_eq_zero (algebraMap F Ω)).1 h),
    fun s hs => by_contra fun c => ?_⟩
  have inj : Function.Injective (algebraMap (MvPolynomial ℕ F) Ω) := by
    rw [IsScalarTower.algebraMap_eq (MvPolynomial ℕ F) (FractionRing (MvPolynomial ℕ F)) Ω]
    exact (algebraMap (FractionRing (MvPolynomial ℕ F)) Ω).injective.comp (IsFractionRing.injective (MvPolynomial ℕ F) _)
  have ind : AlgebraicIndependent κ fun n : ℕ => algebraMap (MvPolynomial ℕ F) Ω (X n) := algebraicIndependent_iff.2 fun P e =>
    MvPolynomial.map_injective ((Filter.Germ.coeRingHom (Filter.hyperfilter ℕ : Filter ℕ)).comp (algebraMap κ (ℕ → κ))) (RingHom.injective _)
      (inj (by
        rw [map_zero, map_zero, ← e]
        clear e
        induction P using MvPolynomial.induction_on with
        | C a => rw [map_C, aeval_C]; exact (IsScalarTower.algebraMap_apply F (MvPolynomial ℕ F) Ω _).symm
        | add p q hp hq => simp only [map_add, hp, hq]
        | mul_X p i hp => simp only [map_mul, hp, map_X, aeval_X]))
  exact Set.infinite_range_of_injective ind.injective (hs.finite_of_encard_le ((Matroid.Indep.encard_le_eRk_of_subset
    (M := AlgebraicIndependent.matroid κ Ω) ind.to_subtype_range fun t _ => not_not.1 (not_exists.1 c t)).trans
    ((Matroid.eRk_closure_eq _ _).trans_le (Matroid.eRk_le_encard _ _))))
omit [IsAlgClosed κ] [CharZero κ] in
theorem exists_polynomial_testing_sequence {m : ℕ} (p : ℕ → GeneratedDegreeBound κ 2) (h : ∀ k, (p k).IsHomogeneous m) :
    ∃ P : GeneratedDegreeBound (ℕ → κ) 2, P.IsHomogeneous m ∧ ∀ α k, P.coeff α k = (p k).coeff α := by
  classical
  have d : ∀ α : Fin 3 →₀ ℕ, α ∈ Finset.finsuppAntidiag Finset.univ m ↔ α.degree = m := fun α => by simp [Finsupp.degree_eq_sum]
  refine ⟨∑ α ∈ Finset.finsuppAntidiag Finset.univ m, monomial α fun k => (p k).coeff α,
    .sum _ _ _ fun α a => isHomogeneous_monomial _ ((d α).1 a), fun α k => ?_⟩
  simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', d]
  split_ifs with e
  exacts [rfl, ((h k).coeff_eq_zero e).symm]

theorem pow_mul_mem_of_span_mul_le (arithmetic_analytic_parametrization_base_change : polynomial_field_relation_condition_1) (den : MarkedFrame.intermediate_field_polynomial_condition_5) : field_generation_condition_9 := by
  intro κ _ _ _ f d2 b E m
  obtain ⟨Ω, _, _, _, j, eventually_eq_of_equal_invariants, exi_138⟩ := exists_outside_finite_lift (κ := κ)
  have us : ∀ (g : DifferentialLieComparison κ 2) r, up κ g r = g.pull r := fun g r => congrArg (bind₁ · r) (funext fun i => MvPolynomial.map_id _)
  choose P p1 p2 projection_eq_of_bracket_eq_zero using fun n => (arithmetic_analytic_parametrization_base_change.1 κ 2 (f.pow n)).1 E m.1
  have dg : ∀ n, (P n).totalDegree ≤ b := fun n => (m.2.2 n).elim fun r h =>
    (totalDegree_le_of_dvd_of_isDomain ((projection_eq_of_bracket_eq_zero n r).1 (us _ r ▸ h.2.2)) h.1.1).trans h.2.1
  obtain ⟨e, he⟩ := Finite.exists_infinite_fiber fun n => (⟨_, Nat.lt_succ_of_le (dg n)⟩ : Fin (b + 1))
  obtain ⟨i, ist_101, ite_101⟩ : ∃ i : ℕ → ℕ, i.Injective ∧ ∀ k, (P (i k)).totalDegree = e := ⟨fun k => (@Infinite.natEmbedding _ he k).1,
    Subtype.val_injective.comp (@Infinite.natEmbedding _ he).injective, fun k => congrArg Fin.val (@Infinite.natEmbedding _ he k).2⟩
  have nz : ∀ {n : ℕ} {p : ℕ → GeneratedDegreeBound κ 2} {Q : GeneratedDegreeBound (ℕ → κ) 2}, (∀ k, p k ≠ 0) → Q.IsHomogeneous n → (∀ α k, Q.coeff α k = (p k).coeff α) →
      CommonFormallyEtaleHypersurfaceChart (MvPolynomial.map (j : _ →+* Ω) Q) ∧ (MvPolynomial.map (j : _ →+* Ω) Q).totalDegree = n := fun {n p Q} a c d =>
    CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (c.map _) fun z => by
      obtain ⟨k, hk⟩ := ((Filter.eventually_all_finset Q.support).2 fun α _ =>
        eventually_eq_of_equal_invariants (Q.coeff α) ((coeff_map _ _ _).symm.trans (congrArg (·.coeff α) z))).exists
      exact a k (MvPolynomial.ext _ _ fun α => (d α k).symm.trans ((em _).elim (hk α) fun c => congrFun (notMem_support_iff.1 c) k))
  obtain ⟨Q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := exists_polynomial_testing_sequence (fun k => P (i k)) fun k => ite_101 k ▸ (p2 _ m.2.1).2
  have jet_eval := (nz (fun k => (p1 _).ne_zero) bracket_quadratic_form_le definable_formula_exists_arrays).1
  have exists_monic_division_degree_bound : ∀ s, ∃ r, CommonFormallyEtaleHypersurfaceChart r ∧ r.totalDegree ≤ b ∧ MvPolynomial.map (j : _ →+* Ω) Q ∣ up Ω (f.pow s) r := fun s => by
    have h1 : ∀ k, (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)).IsHomogeneous b := fun k => by
      simpa only [Nat.add_sub_cancel' (dg _)] using (p2 (i k + s) m.2.1).2.mul (isHomogeneous_X_pow 0 (b - (P (i k + s)).totalDegree))
    have h2 := fun k => mul_ne_zero (p1 (i k + s)).ne_zero (pow_ne_zero (b - (P (i k + s)).totalDegree) (X_ne_zero 0))
    choose c hc using fun k => (projection_eq_of_bracket_eq_zero (i k) ((f.pow s).pull (P (i k + s) * X 0 ^ (b - (P (i k + s)).totalDegree)))).1 (by
      rw [← DifferentialLieComparison.pull_comp, ← DifferentialLieComparison.iterate_add_1]; exact (projection_eq_of_bracket_eq_zero _ _).2 (dvd_mul_right _ _))
    obtain ⟨R, r1, r2⟩ := exists_polynomial_testing_sequence _ h1
    obtain ⟨D, -, d1⟩ := exists_polynomial_testing_sequence (m := (f.pow s).d * b - e) c fun k => by
      obtain ⟨a, a'⟩ := CommonFormallyEtaleHypersurfaceChart.chart_and_degree_of_homogeneous (h1 k) (h2 k)
      obtain ⟨g, g'⟩ := (f.pow s).singular_etale_pull_degree a
      have g1 := g.integral_condition_of_dvd (Dvd.intro_left _ (hc k).symm)
      rw [hc, a', totalDegree_mul_of_isDomain (p1 _).ne_zero g1.1, ite_101] at g'
      exact (Nat.eq_sub_of_add_eq' g') ▸ g1.2
    refine ⟨_, (nz h2 r1 r2).1, (nz h2 r1 r2).2.le, MvPolynomial.map (j : _ →+* Ω) D, ?_⟩
    have k : ∀ {p : ℕ → GeneratedDegreeBound κ 2} {Q : GeneratedDegreeBound (ℕ → κ) 2}, (∀ α k, Q.coeff α k = (p k).coeff α) → ∀ k,
        MvPolynomial.map (Pi.evalRingHom (fun _ => κ) k) Q = p k := fun h k => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (h α k)
    rw [← map_mul, show Q * D = bind₁ (fun l => MvPolynomial.map (algebraMap κ _) ((f.pow s).F l)) R from
      MvPolynomial.ext _ _ fun α => funext fun n => (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α).symm.trans (.trans (by
        rw [map_mul, k definable_formula_exists_arrays, k d1, ← hc, map_bind₁, k r2, ← us]
        simp only [MvPolynomial.map_map]; rfl) (coeff_map (Pi.evalRingHom (fun _ => κ) n) _ α)), map_bind₁]
    simp only [up, MvPolynomial.map_map, AlgHom.comp_algebraMap]
  refine or_iff_not_imp_right.2 fun nm => ?_
  have ind : ∀ G : GeneratedDegreeBound Ω 2, G ∣ MvPolynomial.map (j : _ →+* Ω) Q → ∃ A : GeneratedDegreeBound κ 2,
      Associated (MvPolynomial.map (algebraMap κ Ω) A) G := fun G => by
    induction G using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun _ => ⟨0, by rw [map_zero]⟩
    | h₂ G h => exact fun _ => ⟨1, map_one (MvPolynomial.map (algebraMap κ Ω)) ▸ (associated_one_iff_isUnit.2 h).symm⟩
    | h₃ G p _ hp ih =>
      intro d
      have d' := (dvd_mul_right p G).trans d
      obtain ⟨A, -, a⟩ := const (κ := κ) (jet_eval.integral_condition_of_dvd d') (not_not.1 (mt (residue_condition_of_locus_subset arithmetic_analytic_parametrization_base_change den d2 exi_138 ⟨hp, jet_eval.integral_condition_of_dvd d', fun s =>
        (exists_monic_division_degree_bound s).imp fun _ h => ⟨h.1, h.2.1, d'.trans h.2.2⟩⟩) nm))
      obtain ⟨A', a'⟩ := ih ((dvd_mul_left G p).trans d)
      exact ⟨A * A', map_mul (MvPolynomial.map (algebraMap κ Ω)) A A' ▸ a.mul_mul a'⟩
  obtain ⟨A, v, wed_100⟩ := ind _ dvd_rfl
  obtain ⟨c, -, hc⟩ := isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have exists_preimage_of_mem_degree_zero : A ≠ 0 := fun z => jet_eval.1 (by rw [← wed_100, z, map_zero, zero_mul])
  obtain ⟨β, hβ⟩ := MvPolynomial.ne_zero_iff.1 exists_preimage_of_mem_degree_zero
  have co : ∀ α, j (Q.coeff α) = c * algebraMap κ Ω (A.coeff α) := fun α => by
    rw [← coeff_map, ← coeff_C_mul, ← hc, mul_comm, wed_100, coeff_map]; rfl
  have ev : ∀ᶠ k in (Filter.hyperfilter ℕ : Filter ℕ), ∀ α, A.coeff β * Q.coeff α k = Q.coeff β k * A.coeff α := by
    classical
    refine ((Filter.eventually_all_finset (Q.support ∪ A.support)).2 fun α _ => eventually_eq_of_equal_invariants (A.coeff β • Q.coeff α - A.coeff α • Q.coeff β)
      (by rw [map_sub, map_smul, map_smul, co, co, Algebra.smul_def, Algebra.smul_def]; ring)).mono fun k h α => ?_
    by_cases e : α ∈ Q.support ∪ A.support
    · exact (sub_eq_zero.1 (h α e)).trans (mul_comm _ _)
    · simp only [Finset.mem_union, not_or, notMem_support_iff] at e
      simp [e.1, e.2]
  refine adjoin_embedding_of_generators arithmetic_analytic_parametrization_base_change m.1 m.2.1 exists_preimage_of_mem_degree_zero (Set.Infinite.image ist_101.injOn fun c => Filter.notMem_hyperfilter_of_finite c ev) ?_
  rintro _ ⟨k, hk, rfl⟩
  have e1 : P (i k) * C (A.coeff β) = C ((P (i k)).coeff β) * A := MvPolynomial.ext _ _ fun α => by
    rw [mul_comm, coeff_C_mul, coeff_C_mul, ← definable_formula_exists_arrays, ← definable_formula_exists_arrays]; exact hk α
  exact (projection_eq_of_bracket_eq_zero _ _).2 (((p1 _).dvd_or_dvd (Dvd.intro _ e1)).resolve_left fun d => (p1 _).not_unit (isUnit_of_dvd_unit d (IsUnit.map C
    (Ne.isUnit fun z => mul_ne_zero (p1 _).ne_zero (C_ne_zero.2 hβ) (by rw [e1, z, map_zero, zero_mul])))))

end
end AlgebraicCoordinates_1.W
