import P.ExistsIntermediateFieldWithIndepGenera_M32777
import P.HomogeneousRelationsChangeBasis_M30748

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
open Matrix MvPowerSeries finite_scale_index.valuation_polynomial_data_1 finite_scale_index.IntegralValuations
open finite_scale_index.valuation_polynomial_data_1.CompatibleLevelOperators hiding X ext
open integral_matrix_polynomial_bound (PadicComplexValuation WeightedPullbackData Eqv root_coroot_compatibility ContainsSpecialLinear_1 pairing_condition_of_abs_det_le intermediate_field_of_polynomial_hypotheses trdeg_of_independent_coordinate_polynomials filtered_action_condition admissible_real_coordinates ScaledLaurentMonomialData has_normalized_inverse_data PeriodIsogenyData point_set_condition bounded_root_coordinate_condition)
open Filter Topology
variable {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {T T' : CompatibleLevelOperators} {o : ProjectiveRealization T D} {m : T.PadicComplexRealization} {m' : T'.PadicComplexRealization} {M r p : ℕ} {Δ : Subgroup T.G} {x : T.X} {y : T'.X} {t : ℂˣ}
  {V : ValuationSubring ℂ}

theorem projection_smul_2 (t : ℂˣ) (x : T.X) : o.pr (t • x) = o.pr x := ((o.im.2 _ _).2 ⟨t, rfl⟩).symm
theorem tower_1 (differential_system_pairing : simultaneous_projective_realization) (C : D.LevelIndexedCoordinateFamily) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) : ∃ (T : CompatibleLevelOperators) (o : ProjectiveRealization T D) (m : T.PadicComplexRealization), Is o 1 C M m :=
  have h : D.Hom D 1 := ⟨by simp, fun y hy => by simpa using hy⟩
  let ⟨T, o, h⟩ := differential_system_pairing D 1 (fun _ => D) (fun _ => C) (fun _ => 1) (fun _ => M) one_pos fun _ =>
    ⟨⟨1, one_pos, h, 1, h, one_mul _, one_mul _, fun i j => by simp only [one_apply]; split_ifs <;> simp⟩, M0, lie_word_functional_list⟩
  ⟨T, o, h 0⟩
theorem weight_le_of_valuation_le (lv : F.CanonicalHeights_1) (is : Is o 1 C M m) (g : GradedFractionGenerators o (bounded_hypersurface_transform D r M) Δ) : m.Γ ≤ Δ := fun a h => (g a).2 (by
  have e : ∀ a ∈ m.Γ, ∃ γ ∈ D.norm_kronecker_eq_mul M, o.mat a = pairing_condition_of_abs_det_le γ.1 := fun a h => by simpa using (is.norm_kronecker_eq_mul a).1 h
  obtain ⟨γ, k, e1⟩ := e a h
  obtain ⟨γ', -, e2⟩ := e _ (inv_mem h)
  obtain ⟨d, -, h1, β, h2, h3, h4, -⟩ := (o.inj.2 _).1 ⟨a, rfl⟩
  obtain rfl : β = o.mat a⁻¹ := left_inv_eq_right_inv h3 (by rw [← map_mul, mul_inv_cancel, map_one])
  choose A hA using (((lv D M).1 γ).1 k).2
  refine ⟨⟨0, one_pos, h1, _, h2, h3, h4, fun i j => by simp [e1, e2]⟩, 0, of A, Matrix.ext fun i j => ?_⟩
  simpa [e1, one_apply] using congrArg (Int.cast : ℤ → ℚ) (hA i j))
theorem preserves_product_of_weighted_pullback (valuation_bound_of_integrality : mv_polynomial_valuation_criterion) {S} (al : integral_matrix_polynomial_bound.even_theta_integrality S) (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (is : Is o 1 (S.C D) M m) (hr : r.Prime) :
    holds_after_finite_extension fun _ v => ∀ Δ, (∀ η ∈ Δ, ∃ j, WeightedPullbackData D D (r ^ j) (o.mat η)) → preserves_product_and_polynomial m v.V Δ := by
  obtain ⟨N, is_compatible_lie_extension, h⟩ := al D D
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_bound_of_integrality _ _ _ _ o m M0 lie_word_functional_list is)) (eventually_powers_mem_filtration D.n hr.pos)) (analytic_parametrization_not_dvd is_compatible_lie_extension)) fun p v hp ⟨⟨a, b⟩, c⟩ Δ k η u => ?_
  obtain ⟨j, k⟩ := k η u
  exact a (h p hp c v).2.1 _ ((Nat.Prime.coprime_iff_not_dvd hp).2 fun t => (b j).2 p hp t (Dvd.intro _ rfl)).symm (.inl (b j)) η k η
    (Subgroup.mem_zpowers η)
theorem differentiable_germ_section_coordinate (M0 : 0 < M) (is : Is o 1 C M m) (i) : D.DifferentiablePointGerm fun y => T.ev (o.sec y) (m.z i) := ((o.exists_valuation_comparison_family M 1 _ M0).2
  ⟨1, 1, fun _ => m.z i, fun _ => ⟨m.map_zeta_ratio_inv_action i, fun a γ h e => m.mem_subgroup_space_of_mem_top i a ((is.norm_kronecker_eq_mul a).2 ⟨γ, h, by simpa using e⟩)⟩, by simp⟩).1.1
variable (L : SeparatingLevelCoordinates T T')
theorem exists_valuation_adapted_coordinates (ry : m'.cartier_image_condition Alg_100 y) (reindex_sum_matrix : m.cartier_image_condition Alg_100 x) (h : ∀ t : ℂˣ, ∃ u : ℂˣ, x = u • L.l (t • y)) :
    ∃ (s t : ℂˣ) (a : _), m'.cartier_image_condition Alg_100 (s • y) ∧ t.1 = L.s a (s • y) ∧ x = t • L.l (s • y) := by
  obtain ⟨a, a0⟩ := L.local_orbit_comparison y
  obtain ⟨i, i0⟩ := ne_zero_of_order_eq_one m x
  have w := L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)
  have g : T'.ev y (L.lam a (m.z i)) ≠ 0 := by
    obtain ⟨u, rfl⟩ := h 1
    rw [eval_chart_coordinate, one_smul] at i0
    exact w.2 y ▸ mul_ne_zero (pow_ne_zero _ a0) (right_ne_zero_of_mul i0)
  have exi_122 := Nat.mul_pos L.ev.1 one_pos
  obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (T.ev x (m.z i) / T'.ev y (L.lam a (m.z i))) exi_122
  have s1 : s ∈ Alg_100 := mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 (e ▸ div_mem (reindex_sum_matrix i) (exists_intermediate_field_with_indep_generators ry _))).of_pow exi_122)
  lift s to ℂˣ using (ne_zero_pow exi_122.ne' (e ▸ div_ne_zero i0 g)).isUnit
  obtain ⟨u, rfl⟩ := h s
  refine ⟨s, u, a, fun k => eval_chart_coordinate s y k ▸ mul_mem s1 (ry k), mul_right_cancel₀ (right_ne_zero_of_mul (eval_chart_coordinate u _ i ▸ i0)) ?_, rfl⟩
  rw [← eval_chart_coordinate, ← pow_one (L.s a _), ← w.2, show T'.ev (s • y) _ = _ from w.1 s y, e, div_mul_cancel₀ _ g]
theorem det_scaled_evaluations_eq_smul (u0 : threshold_subspace_1) (G : PairedRepresentationBounds m' V p) {I₁ τ} (c : valuation_relation_condition m' V y I₁ τ) {a} (e : t.1 = L.s a y) (I : FiniteRelationWitnesses m) {κ : ℂˣ} (hx : t • L.l y = κ • x)
    {W : Submodule ℂ (Fin (T.n + 1) → ℂ)} (hW : ∀ k, (fun b => coeff (.single k 1) (τ (L.lam a (m.z (I b))))) ∈ W) :
    (fun b => T.ev x (m.z (I b))) ∈ W ∧ ∀ (γ : ℂ → T'.X) (β : ℂ → T.X), γ 0 = y → β 0 = x →
      (∀ j f, T'.ideal_tuple_condition j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) → (∀ i, DifferentiableAt ℂ (fun s => T.ev (β s) (m.z i)) 0) →
      (∀ᶠ s in 𝓝 0, ∃ u : ℂˣ, L.l (γ s) = u • β s) → (fun b => deriv (fun s => T.ev (β s) (m.z (I b))) 0) ∈ W := by
  have k : ∀ γ : ℂ → T'.X, γ 0 = y → (∀ j f, T'.ideal_tuple_condition j f → DifferentiableAt ℂ (fun s => T'.ev (γ s) f) 0) →
      (fun b => deriv (fun s => T'.ev (γ s) (L.lam a (m.z (I b)))) 0) ∈ W := fun γ g d => by
    convert W.sum_mem fun k (_ : k ∈ Finset.univ) => W.smul_mem (deriv (fun s => T'.ev (γ s) (m'.z (I₁ k))) 0) (hW k) using 2 with b
    simp only [deriv_eval_eq_sum_linear_coeff_mul_deriv u0 G c g d (L.lam a _), Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have w := fun i => L.ev.2 a 1 _ (m.map_zeta_ratio_inv_action i)
  have v : ∀ i, T'.ev y (L.lam a (m.z i)) = κ * T.ev x (m.z i) := fun i => by rw [eval_lift_eq_eval_smul L e, hx, eval_chart_coordinate]
  have d : ∀ j f, T'.ideal_tuple_condition j f → HasDerivAt (fun s => T'.ev (Units.mk0 _ (Complex.exp_ne_zero s) • y) f) (j * T'.ev y f) 0 := fun j f h => by
    simpa [show ∀ s, T'.ev (s • y) f = _ from (h · y)] using ((Complex.hasDerivAt_exp 0).fun_pow j).mul_const (T'.ev y f)
  have r : (fun b => T.ev x (m.z (I b))) ∈ W := (W.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_pos L.ev.1 one_pos).ne') κ.ne_zero)).1 (by
    convert k _ (by simp) fun j f h => (d j f h).differentiableAt using 2 with b
    rw [(d _ _ (w _).1).deriv, v, ← mul_assoc]; rfl)
  refine ⟨r, fun γ β g g' d d' ev => ?_⟩
  obtain ⟨i, i0⟩ := ne_zero_of_order_eq_one m x
  refine (W.smul_mem_iff (mul_ne_zero κ.ne_zero i0)).1 ?_
  convert W.add_mem (W.smul_mem (T.ev x (m.z i)) (k γ g d)) (W.smul_mem (κ * deriv (fun s => T.ev (β s) (m.z i)) 0 -
    deriv (fun s => T'.ev (γ s) (L.lam a (m.z i))) 0) r) using 1
  funext b
  have := EventuallyEq.deriv_eq (f := fun s => T'.ev (γ s) (L.lam a (m.z i)) * T.ev (β s) (m.z (I b)))
    (f₁ := fun s => T'.ev (γ s) (L.lam a (m.z (I b))) * T.ev (β s) (m.z i)) (ev.mono fun s ⟨u, h⟩ => by simp only [(w _).2, h, eval_chart_coordinate]; ring)
  rw [deriv_fun_mul (d _ _ (w _).1) (d' _), deriv_fun_mul (d _ _ (w _).1) (d' _), g, g', v, v] at this
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination -this

theorem valuation_extension_of_ideal_condition (ch : N.analytic_matrix_condition_17) (weighted_projectors_mul_inverse : N.zilber_pink_height_bound_13) (permuted_coordinate_valuation_gap : N.theta_locus_cardinality_criterion) (lv : F.CanonicalHeights_1) (tm : admissible_weight.valuative_polynomial_condition) (ideal_condition_of_analytic_extension : differential_height_valuation_condition) : valuation_subfield_comparison := by
  intro differential_system_pairing admissible_weight_of_valuation eventually_mem_span_over_subring _ u0 sub inj polynomial_relation_of_integral cp valuation_intermediate_field_1 structure_map_mem_centralizer parabolic_continuation weighted_monomial_mem exists_dual_derivations_of_transcendence_basis dynamical_setting_of_local_bounds valuation_criterion_of_auxiliary_hypotheses partial_derivative_relations polynomial_valuation_of_period closed_of_homogeneous_reparametrization ext chart_criterion_of_matrix_extension valuation_bound_of_integrality S al D c 𝔱 M T o m definable_vector_combination M0 lie_word_functional_list is
  have := (partial_derivative_relations D c 𝔱 definable_vector_combination).2.1.to_subtype
  refine holds_after_finite_extension_mono (finite_extension_of_finite_family (R := fun (U : {U | root_coroot_compatibility c 𝔱 U}) r _ => root_coroot_valuation_condition (S.C D) c o m M r U.1) fun ⟨U, rk⟩ => ?_) fun r _ _ a U k => a ⟨U, k⟩
  obtain ⟨D₁, h_arg_2064, φ, z, l⟩ := closed_of_homogeneous_reparametrization D c 𝔱 U definable_vector_combination rk
  obtain ⟨T₁, o₁, m₁, h_loc_17521⟩ := tower_1 differential_system_pairing (S.C D₁) three_pos dvd_rfl
  obtain ⟨ρ⟩ := polynomial_relation_of_integral _ _ l.one.1
  obtain ⟨T', m', e, L, can, lp, integral_of_derivation_valuation_bounds⟩ := chart_criterion_of_matrix_extension _ _ _ _ o m M0 lie_word_functional_list is _ _ _ _ o₁ m₁ three_pos dvd_rfl h_loc_17521 _ z l.affine_lie_morphism_of_torsion_fixed.1
  refine holds_after_finite_extension_mono (analytic_parametrization_and (dynamical_setting_of_local_bounds _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_loc_17521) (analytic_parametrization_not_dvd three_pos)) fun r _ hr ⟨den, add_le_mul_add_div⟩ x base_bound_of_witness reindex_sum_matrix I => ?_
  have c1 : c = exists_positive_trace_ratio (φ.map Int.cast) *ᵥ D₁.y₀ + z := trace_transform_int_cast (φ := φ) ▸ l.pt.1
  obtain ⟨y, a, t₀, ry, filtered_coefficient_height_estimate, e1, e2⟩ : ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.cartier_image_condition Alg_100 y ∧ o₁.pr (e.x y) = D₁.y₀ ∧ t.1 = L.s a y ∧ x = t • L.l y := by
    obtain ⟨x₁, p1, r1⟩ := (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o₁ m₁ three_pos dvd_rfl h_loc_17521).1 _ (partial_derivative_relations _ _ _ l.one.1.1).1
    obtain ⟨y, rfl⟩ := e.x.surjective x₁
    obtain ⟨s, t, a, h1, h2, h3⟩ := exists_valuation_adapted_coordinates L (m' := m') (y := y) (fun i => by rw [e.dyadic_quadratic_valuation_bound.1, (e.act y).2.2]; exact r1 _) reindex_sum_matrix fun t =>
      (o.im.2 _ _).1 (by rw [lp, (e.act y).1, projection_smul_2, p1, base_bound_of_witness, c1])
    exact ⟨_, a, t, h1, by rw [(e.act y).1, projection_smul_2, p1], h2, h3⟩
  obtain ⟨p₀, V₀, G₀, P₀⟩ := exists_common_valuation (admissible_weight_of_valuation T' m' can) ((eventually_mem_span_over_subring T' m' m').2 y ry)
  obtain ⟨I₁, τ₁, c₀⟩ := (inj _ _ _ _ G₀ y).1 P₀
  refine ⟨Set.range fun k b => coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), Set.finite_range _,
    by rintro _ ⟨k, rfl⟩ b; exact (valuation_intermediate_field_1 _ _ _ _ G₀ y I₁ τ₁ c₀).1 ry _ _, ?_, ?_⟩
  · obtain ⟨κ, h⟩ := (o.im.2 _ _).1 ((o.sc c definable_vector_combination.1.1).1.trans base_bound_of_witness.symm)
    obtain ⟨tez_100, twm_100⟩ := det_scaled_evaluations_eq_smul L u0 G₀ c₀ e1 I (e2.symm.trans h) fun k => Submodule.subset_span (Set.mem_range_self k)
    rintro _ (rfl | ⟨w, a, wei_121, k, rfl⟩)
    · exact tez_100
    obtain ⟨w₁, exi_122, evr_100, blm_100⟩ := exists_curve_through_base_point ch weighted_projectors_mul_inverse permuted_coordinate_valuation_gap l a wei_121 k
    obtain ⟨κ', h'⟩ := (o₁.im.2 _ _).1 ((o₁.sc _ l.one.1.1.1.1).1.trans filtered_coefficient_height_estimate.symm)
    refine twm_100 (fun s => κ' • e.x.symm (o₁.sec (w₁ s))) (fun s => o.sec (w s)) (e.x.injective (by rw [(e.act _).1, e.x.apply_symm_apply, exi_122, h']))
      (congrArg _ wei_121) (fun j f d => ?_) (fun i => differentiable_at_of_chart (differentiable_germ_section_coordinate M0 is i) a.2.1 (orbit_mem_and_coordinates a)) ?_
    · simp only [show ∀ y, T'.ev (κ' • y) f = _ from d κ']
      exact (blm_100 _ (integral_of_derivation_valuation_bounds j f d)).const_mul _
    · filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with s u
      exact (o.im.2 _ _).1 (by rw [lp, (e.act _).1, projection_smul_2, e.x.apply_symm_apply, (o₁.sc _ (evr_100 s u).1).1, (o.sc _ (a.2.1 s u)).1, trace_transform_int_cast, (evr_100 s u).2])
  obtain ⟨A, legendre_parameter, transformed_component⟩ := m'.valuation_polynomial_estimate_of_field_hypotheses fun q : Fin L.N × m.κ => L.lam q.1 (m.z q.2)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := c₀.2.1
  obtain ⟨Δ₁, -, g₁, -⟩ := (polynomial_valuation_of_period _ _ _ _ o₁ m₁ three_pos dvd_rfl h_loc_17521).1 r 3 ⊤
  obtain ⟨𝒮, fin, ex⟩ := ext _ _ _ _ _ _ _ _ r M l hr (fun t => add_le_mul_add_div t.dvd) M0
  refine holds_after_finite_extension_mono (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_and (analytic_parametrization_of_fin_condition (valuation_criterion_of_auxiliary_hypotheses _ _ _ _ o m M0 lie_word_functional_list is).2) (analytic_parametrization_and (eventually_after_finite_extension (admissible_weight_of_valuation T₁ m₁ o₁.can.1)) (eventually_after_finite_extension (admissible_weight_of_valuation T' m' can))))
    (analytic_parametrization_and (eventually_after_finite_extension (weighted_monomial_mem T T' m m' L).1) (analytic_parametrization_and (eventually_after_finite_extension (cp _ _ ρ _ _ _ o₁ m₁ l.one.1 three_pos dvd_rfl h_loc_17521)) (eventually_after_finite_extension ((eventually_mem_span_over_subring T m m).2 x reindex_sum_matrix)))))
    (analytic_parametrization_and (analytic_parametrization_and (eventually_after_finite_extension ((eventually_mem_span_over_subring T' m' m').2 y ry)) (analytic_parametrization_and (eventually_valuation_eq_one_1 (exists_intermediate_field_with_indep_generators ry (transfer_derivation_bounds m' u I₁)) fun t => by simp [t] at mem_subfield_of_algebraic_sequence)
      (analytic_parametrization_not_dvd (Nat.pos_of_ne_zero (m'.op.2 A legendre_parameter.op))))) (analytic_parametrization_and (preserves_product_of_weighted_pullback valuation_bound_of_integrality al M0 lie_word_functional_list is hr) (analytic_parametrization_and (preserves_product_of_weighted_pullback valuation_bound_of_integrality al three_pos dvd_rfl h_loc_17521 hr) den))))
    fun p v hp ⟨⟨⟨⟨G, exists_integral_commutator_expansion, _⟩, G₁, G'⟩, ⟨b, q⟩, cp, LocalScaleSystem⟩, ⟨complex_coordinate_families_condition, triple_sub_one_mul_eq_zero, n⟩, K, K₁, den⟩ => ?_
  have compatible_lift_of_unit_eval : ∀ a i y I τ, valuation_relation_condition m' v.V y I τ → CompatibleRingLift v.V (τ (L.lam a (m.z i))) := fun a i y I τ c =>
    (ideal_condition_of_analytic_extension T' m' _ p G' A legendre_parameter.op legendre_parameter.le (tm T' m' _ p G' A ⟨legendre_parameter.op, legendre_parameter.le, legendre_parameter.isi_100⟩ n)).1 y I τ c _
      (m'.sum_smul_div_pow_mem.2 ⟨transformed_component (a, i), (m'.sum_smul_div_pow_mem.1 (b a _ (m.top_bound_le_subgroup_bound bot_le (m.coordinate_mem_of_irreducible_chart _ i)))).2⟩)
  obtain ⟨f1, f2, map_ring_bifiltration_exp_mul_exp⟩ := exists_dual_derivations_of_transcendence_basis _ _ m₁ m' e _ p G₁ G'
  have affine_lie_morphism_of_torsion_fixed : ∀ y' ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ∃ (y : T'.X) (a : _) (t : ℂˣ), m'.WittCoordinateLift v.V y ∧ t.1 = L.s a y ∧ m.WittCoordinateLift v.V (t • L.l y) ∧ o.pr (t • L.l y) = y' := fun y' k => by
    obtain ⟨y', k', rfl⟩ := l.pt.2.le k
    obtain ⟨s, h⟩ := exists_finite_valuation_cover_2 (f2 cp) (e.x.symm (o₁.sec y'))
    obtain ⟨a, t, h1, h2⟩ := q _ h
    exact ⟨_, a, t, h, h1, h2, by rw [projection_smul_2, lp, (e.act _).1, projection_smul_2, e.x.apply_symm_apply, (o₁.sc _ k').1, trace_transform_int_cast]⟩
  refine ⟨fun y' k => ?_, fun Δ j j' g f evr_100 f' blm_100 d d' h exists_computable_phase_bound => ?_⟩
  · obtain ⟨y, a, t, -, -, h, rfl⟩ := affine_lie_morphism_of_torsion_fixed y' k
    exact (exists_integral_commutator_expansion _).2 ⟨1, by rwa [one_smul]⟩
  have c₁ : valuation_relation_condition m' v.V y I₁ τ₁ := ⟨complex_coordinate_families_condition, ⟨u, u1, triple_sub_one_mul_eq_zero⟩, c₀.2.2⟩
  have fn : ∀ j, ∀ f ∈ m.B v.V ⊥, T.ideal_tuple_condition j f → (∀ y I τ, valuation_relation_condition m v.V y I τ → CompatibleRingLift v.V (τ f)) → (∀ a, lie_index_condition m' v.V (L.lam a f)) →
      (∀ y, m.WittCoordinateLift v.V y → o.pr y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c → v.V.valuation (T.ev y f) < 1) ∧ ∀ τ, valuation_relation_condition m v.V x I τ → ∀ ξ ∈ Set.range fun k b =>
        coeff (.single k 1) (τ₁ (L.lam a (m.z (I b)))), v.V.valuation (∑ b, coeff (.single b 1) (τ f) * ξ b) < 1 := fun j f evr_100 d h padic_value_prime_zpow =>
    ⟨fun y' P k => by
      obtain ⟨y, a, t, h1, h2, h3, h4⟩ := affine_lie_morphism_of_torsion_fixed _ k
      obtain ⟨s, rfl⟩ := (o.im.2 _ _).1 h4
      rw [valuation_eval_smul_unit d (exists_normalized_scalar h3 P), ← eval_lift_eq_eval_smul L h2]
      exact (parabolic_continuation T' m' _ p G').1 _ (b a f evr_100) (padic_value_prime_zpow a) y h1, by
      rintro τ c _ ⟨k, rfl⟩
      obtain ⟨w, W⟩ := structure_map_mem_centralizer T' m' _ p G' y I₁ τ₁ c₁
      rw [← (weighted_monomial_mem T T' m m' L).2 _ p x I τ a y t₀ τ₁ G c e1 e2 c₀.2.2.1 f k]
      exact (W.2 _ (compatible_lift_of_valuation_relation L sub inj G q compatible_lift_of_unit_eval d h a c₁)).2.1 (padic_value_prime_zpow a w W.1) _⟩
  let μ := o₁.mat.comp e.g.toMonoidHom
  refine (aeval_zero_of_universal_vanishing L sub inj G b q compatible_lift_of_unit_eval parabolic_continuation G' (Δ' := FilteredCoefficientConditions o.mat μ (φ.map Int.cast) Δ) (K Δ fun η k => ((g η).1 k).1.1) LocalScaleSystem
    ((map_ring_bifiltration_exp_mul_exp Δ₁).1 (K₁ Δ₁ fun η k => ((g₁ η).1 k).1)) (fun a k => weight_le_of_valuation_le lv h_loc_17521 g₁ ((e.dyadic_quadratic_valuation_bound.2.1 a).1 k)) complex_coordinate_families_condition ((map_ring_bifiltration_exp_mul_exp Δ₁).2 y (den Δ₁ _ g₁ filtered_coefficient_height_estimate ((f1 y).1 complex_coordinate_families_condition)))
    (f2 cp) ry (exists_common_coordinate_indexing (fin.preimage (f := μ) (o₁.inj.1.comp e.g.injective).injOn) fun η k => ?_) (fun η' ⟨η, k, w⟩ => ⟨η, k, fun t => (o.im.2 _ _).1 ?_⟩)
    evr_100 blm_100 d d' h exists_computable_phase_bound).elim (fun n => ⟨f, .inl rfl, fn j f evr_100 d (fun y I τ c => (h y I τ c).1) n⟩)
    fun n => ⟨f', .inr rfl, fn j' f' blm_100 d' (fun y I τ c => (h y I τ c).2) n⟩
  · obtain ⟨t, t1, t2, α, a1, a2⟩ := ex _ ((g₁ _).1 k)
    obtain ⟨t, rfl⟩ := (o₁.inj.2 t).2 ⟨_, t2.1.choose_spec⟩
    obtain ⟨t, rfl⟩ := e.g.surjective t
    obtain ⟨α, rfl⟩ := (o.inj.2 α).2 ⟨_, a1.1.1.choose_spec⟩
    refine ⟨t, t1, (g₁ _).2 t2, α, (g _).2 a1, ?_⟩
    replace a2 : o.mat α * φ.map (Int.cast : ℤ → ℚ) * μ t = φ.map (Int.cast : ℤ → ℚ) * μ η := a2
    rw [map_mul, ← Matrix.mul_assoc, ← a2, Matrix.mul_assoc _ (μ t), ← map_mul, mul_inv_cancel, map_one, Matrix.mul_one]
  · rw [lp, (e.act _).1, projection_smul_2, (e.act _).2.1, o.eqv, o₁.eqv, base_bound_of_witness, filtered_coefficient_height_estimate, c1]
    show exists_positive_trace_ratio _ *ᵥ _ = _ *ᵥ exists_positive_trace_ratio (μ η') *ᵥ _ + _
    rw [mulVec_add, double_pair_locus_fixed l ((g η).1 k).2.2, mulVec_mulVec, mulVec_mulVec, ← finite_scale_index.L.matrix_transform_mul_1, ← finite_scale_index.L.matrix_transform_mul_1, w]

end finite_scale_index.ValuationLinearAlgebra.MatrixPolynomial_1
