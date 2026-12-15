import P.HomogeneousEliminationData_M21129
import P.AevalPderivPolynomialAeval_M61288
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace box_residue
variable {n N d : ℕ} {J M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {G ξ coordinate_values : J → GeneratedDegreeBound N} {ε : M → transform_compatible N} {c c' : AnalyticLocalSection n M} {p p' Y Y' : E n → E N} {x : M}
theorem tendsto_coeff_sum_smul (p Y Y' : E n → E N) (a : ℂ) : eval_and_directional_vanish_of_mem_span p (a • Y + Y') = a • eval_and_directional_vanish_of_mem_span p Y + eval_and_directional_vanish_of_mem_span p Y' := funext fun y => by
  have : (fun l => analytic_pairing_at (p y) ((a • Y + Y') y) (exists_polynomial_eval_sum_det p y l)) = a • (fun l => analytic_pairing_at (p y) (Y y) (exists_polynomial_eval_sum_det p y l)) + fun l => analytic_pairing_at (p y) (Y' y) (exists_polynomial_eval_sum_det p y l) := funext fun l => by
    show analytic_pairing_at (p y) (a • Y y + Y' y) (exists_polynomial_eval_sum_det p y l) = a * analytic_pairing_at (p y) (Y y) (exists_polynomial_eval_sum_det p y l) + analytic_pairing_at (p y) (Y' y) (exists_polynomial_eval_sum_det p y l)
    simp only [analytic_pairing_at, matrix_family_bilinear_form, dotProduct_add, dotProduct_smul, smul_eq_mul]
    ring
  show eval_and_directional_vanish_of_mem_span p (a • Y + Y') y = a • eval_and_directional_vanish_of_mem_span p Y y + eval_and_directional_vanish_of_mem_span p Y' y
  rw [eval_and_directional_vanish_of_mem_span, this, Matrix.add_vecMul, Matrix.smul_vecMul]
  rfl
theorem exists_bounded_projective_scaling (a : ℂ) (X X' : E n →L[ℝ] E n) : dist_le_of_approximates_linear (a • X + X') = a • dist_le_of_approximates_linear X + dist_le_of_approximates_linear X' := by
  ext u i
  simp [dist_le_of_approximates_linear, coordinate_relation_set]
  ring
theorem exists_polynomial_circuit_coefficients (X : E n →L[ℂ] E n) : dist_le_of_approximates_linear (X.restrictScalars ℝ) = 0 := by
  ext u i
  simp [dist_le_of_approximates_linear, coordinate_relation_set, ← mul_assoc]
theorem opposite_eigenvalues_mul_eq_one (a : ℂ) (h : Loc G ξ ε c p Y x) (h' : Loc G coordinate_values ε c p Y' x) : Loc G (a • ξ + coordinate_values) ε c p (a • Y + Y') x := by
  refine ⟨h.1, h.2.1, (h.2.2.1.const_smul (c := a)).add h'.2.2.1, ?_⟩
  filter_upwards [h.2.2.2, h'.2.2.2] with y u v j
  have e : bounded_relation_complexity_comp G (p y) ((a • Y + Y') y) j = a * bounded_relation_complexity_comp G (p y) (Y y) j + bounded_relation_complexity_comp G (p y) (Y' y) j := by
    simp only [bounded_relation_complexity_comp, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, Pi.add_apply, Pi.smul_apply, map_add, smul_eval]
  linear_combination a * u j + v j
theorem affine_lie_morphism_of_torsion_fixed {μ μ' : M → E n →L[ℝ] E n} {W W' : E n → E n} (a : ℂ) (h : ResidueBasisLifts μ c W x) (h' : ResidueBasisLifts μ' c W' x) : ResidueBasisLifts (a • μ + μ') c (a • W + W') x := by
  refine ⟨h.1, h.2.1, ?_⟩
  filter_upwards [h.2.2, h'.2.2, c.open_target.mem_nhds (c.map_source h.2.1)] with y u v m
  have d1 := u.1.differentiableAt (by simp)
  have d2 := v.1.differentiableAt (by simp)
  have e : local_linear_field (a • μ + μ') c y = a • local_linear_field μ c y + local_linear_field μ' c y := by
    have o : section_linearization c y = _ := (h.1 (c.symm y) (c.symm y) ⟨c.map_target m, mem_chart_source _ _⟩).2.fderiv_restrictScalars ℝ
    refine ContinuousLinearMap.ext fun w => ?_
    show section_linearization c y (a • μ (c.symm y) (toP c y w) + μ' (c.symm y) (toP c y w)) = a • section_linearization c y (μ (c.symm y) (toP c y w)) + section_linearization c y (μ' (c.symm y) (toP c y w))
    rw [o, ContinuousLinearMap.coe_restrictScalars', map_add, map_smul]
  refine ⟨(u.1.const_smul a).add v.1, ?_⟩
  rw [e, exists_bounded_projective_scaling, u.2, v.2, ← exists_bounded_projective_scaling]
  exact congrArg dist_le_of_approximates_linear ((d1.hasFDerivAt.const_smul a).add d2.hasFDerivAt).fderiv.symm
theorem analytic_at_of_local_condition (f : elimination_analytic_regularity) (h : Loc G 0 ε c p Y x) : AnalyticAt ℂ (eval_and_directional_vanish_of_mem_span p Y) (c x) := by
  refine ((f n N p Y (c x) h.2.1.2.self_of_nhds.1).2.2.2.2.2.2.1 h.2.2.1).2 ?_
  filter_upwards [h.2.1.2, h.2.2.2] with y u v
  exact (u.2.2.2 _).1 (funext fun j => by simpa using v j)
theorem mab_100 (f : elimination_analytic_regularity) (t : analytic_regularity_condition_7) (h : Loc G ξ ε c p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (-eval_and_directional_vanish_of_mem_span p Y) y ∧ Loc G ξ ε c p Y (c.symm y) := by
  filter_upwards [h.2.1.2, ((t n N 0 J M G ε c c p p x).1 h.2.1).2, h.2.2.1.eventually_analyticAt, h.2.2.2.eventually_nhds, c.eventually_right_inverse' h.2.1.1] with y u v a z e
  exact ⟨((f n N p Y y u.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, h.1, v, e.symm ▸ a, e.symm ▸ z⟩
theorem move (f : elimination_analytic_regularity) (t : analytic_regularity_condition_7) (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d) (hc : differentiable_chart_transitions c) (hp : HomogeneousEliminationData G ε c p x) (h : Loc G ξ ε c' p' Y' x) :
    AnalyticAt ℂ (c' ∘ c.symm) (c x) ∧ ∃ Y, Loc G ξ ε c p Y x ∧ ∀ᶠ y in 𝓝 (c x), eval_and_directional_vanish_of_mem_span p' Y' (c' (c.symm y)) = trdeg_of_independent_coordinate_polynomials c c' y (eval_and_directional_vanish_of_mem_span p Y y) := by
  obtain ⟨-, hτ, s, hs, e⟩ := (t n N d J M G ε c c' p p' x).2 ((t n N d J M G ε c c p p x).1 hp).1 ((t n N d J M G ε c' c' p' p' x).1 h.2.1).1
  have e0 : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv hp.1)
  have T : Tendsto (c' ∘ c.symm) (𝓝 (c x)) (𝓝 (c' x)) := e0 ▸ hτ.continuousAt.tendsto
  refine ⟨hτ, fun y => (s y)⁻¹ • Y' (c' (c.symm y)), ⟨hc, hp, (hs.inv e.self_of_nhds.1).smul (h.2.2.1.comp_of_eq hτ e0), ?_⟩, ?_⟩
  · filter_upwards [e, T.eventually h.2.2.2] with y u v j
    have w : bounded_relation_complexity_comp G (p' (c' (c.symm y))) (Y' (c' (c.symm y))) j + eval (p' (c' (c.symm y))) (ξ j) = 0 := v j
    rw [u.2, ← smul_inv_smul₀ u.1 (Y' (c' (c.symm y))), bounded_relation_complexity_comp, homogeneous_directional_derivative_smul (hG j), eval_eq_sum_of_degree_cover (hξ j), ← mul_add] at w
    exact (mul_eq_zero.1 w).resolve_left (pow_ne_zero _ u.1)
  · filter_upwards [e.eventually_nhds, hp.2, T.eventually h.2.1.2, hτ.eventually_analyticAt, hs.eventually_analyticAt] with y u v w a b
    exact ((f n N p (fun y => (s y)⁻¹ • Y' (c' (c.symm y))) y v.1).2.2.2.2.2.2.2 p' Y' (c' ∘ c.symm) s 0 w.1 a b (u.mono fun z q => q.2)).2
      (by rw [zero_smul, add_zero]; exact (smul_inv_smul₀ u.self_of_nhds.1 _).symm)
theorem ex (f : elimination_analytic_regularity) (t : analytic_regularity_condition_7) (co : elimination_derivative_condition) {Z : CompactChartedSpace n} {ε : Z.M → transform_compatible N} (hG : ∀ j, (G j).IsHomogeneous d) (hξ : ∀ j, (ξ j).IsHomogeneous d)
    (h : ∀ x, ∃ (c : AnalyticLocalSection n Z.M), ∃ p Y, Loc G ξ ε c p Y x) : ∃ μ, bounded_algebraic_relation (n := n) d G ξ ε μ := by
  obtain ⟨μ, hμ⟩ := (co n Z (fun c W x => ∃ p Y, Loc G ξ ε c p Y x ∧ W = -eval_and_directional_vanish_of_mem_span p Y) (by
    rintro c _ x ⟨p, Y, l, rfl⟩
    exact ⟨l.1, l.2.1.1, (mab_100 f t l).mono fun y u => ⟨u.1, p, Y, u.2, rfl⟩⟩)).1 (by
    rintro c _ c' _ x ⟨p, Y, l, rfl⟩ ⟨p', Y', l', rfl⟩
    obtain ⟨hτ, Y₁, l₁, e⟩ := move f t hG hξ l.1 l.2.1 l'
    have l₂ := opposite_eigenvalues_mul_eq_one (-1) l₁ l
    rw [neg_one_smul ℂ ξ, neg_add_cancel] at l₂
    have q : (fun y => (-eval_and_directional_vanish_of_mem_span p' Y') (c' (c.symm y)) - trdeg_of_independent_coordinate_polynomials c c' y ((-eval_and_directional_vanish_of_mem_span p Y) y)) =ᶠ[𝓝 (c x)] fun y => fderiv ℂ (c' ∘ c.symm) y (eval_and_directional_vanish_of_mem_span p ((-1 : ℂ) • Y₁ + Y) y) := by
      filter_upwards [e, hτ.eventually_analyticAt] with y u a
      rw [tendsto_coeff_sum_smul, neg_one_smul, Pi.add_apply, Pi.neg_apply, Pi.neg_apply, Pi.neg_apply, u, trdeg_of_independent_coordinate_polynomials, a.differentiableAt.fderiv_restrictScalars ℝ,
        ContinuousLinearMap.coe_restrictScalars', map_add, map_neg, map_neg, sub_neg_eq_add]
    filter_upwards [q.eventually_nhds, hτ.fderiv.eventually_analyticAt, (analytic_at_of_local_condition f l₂).eventually_analyticAt] with y u a b
    exact (a.differentiableAt.clm_apply b.differentiableAt).congr_of_eventuallyEq u)
  refine ⟨μ, hξ, fun c p x hc hp => ?_, fun c p Y x l => hμ c _ x ⟨p, Y, l, rfl⟩⟩
  obtain ⟨c', p', Y', l⟩ := h x
  exact (move f t hG hξ hc hp l).2.imp fun _ u => u.1
end box_residue
open box_residue in
theorem analytic_of_regularity : elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → elimination_derivative_condition → weighted_evaluation_condition := by
  intro f t ge gc co
  refine ⟨fun n N d J G ξ Z ε h => ⟨ex f t co h.form, ⟨fun j => isHomogeneous_zero _ _ _, fun c p x hc hp => ⟨0, hc, hp, analyticAt_const, .of_forall fun y j => by simp [bounded_relation_complexity_comp]⟩,
    fun c p Y x l => ⟨l.1, l.2.1.1, ?_⟩⟩, fun μ hμ => ?_⟩, fun n N k d a b J _ U G Z ε hF hP s hs v => ?_⟩
  · filter_upwards [mab_100 f t l, (analytic_at_of_local_condition f l).neg.eventually_analyticAt] with y u a
    refine ⟨u.1, ?_⟩
    rw [a.differentiableAt.fderiv_restrictScalars ℝ, exists_polynomial_circuit_coefficients]
    simp [local_linear_field, dist_le_of_approximates_linear]
  · have loc : ∀ x, ∃ p Y, Loc G ξ ε (chartAt (E n) x) p Y x := fun x =>
      ((h.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)).imp fun p hp => hμ.2.1 _ p x (Z.integral_of_derivation_valuation_bounds x) hp
    refine ⟨fun x => ?_, fun μ' h' => ⟨0, fun x => ?_⟩, fun a coordinate_values μ' h' => ⟨fun j => ((homogeneousSubmodule _ ℂ d).smul_mem a (hμ.1 j) : (a • ξ j).IsHomogeneous d).add (h'.1 j),
      fun c p x hc hp => ?_, fun c p Y x l => ?_⟩⟩
    · obtain ⟨p, Y, l⟩ := loc x
      exact ⟨_, _, hμ.2.2 _ p Y x l⟩
    · obtain ⟨p, Y, l⟩ := loc x
      have := affine_lie_morphism_of_torsion_fixed (-1) (h'.2.2 _ p Y x l) (hμ.2.2 _ p Y x l)
      rw [neg_one_smul, neg_one_smul, neg_add_cancel, neg_add_eq_sub] at this
      have e : local_section_map (0 : Z.M → E n) (chartAt (E n) x) = 0 := funext fun y => map_zero (section_linearization (chartAt (E n) x) y)
      exact ⟨chartAt (E n) x, e.symm ▸ this⟩
    · obtain ⟨Y, l⟩ := hμ.2.1 c p x hc hp
      obtain ⟨Y', l'⟩ := h'.2.1 c p x hc hp
      exact ⟨_, opposite_eigenvalues_mul_eq_one a l l'⟩
    · obtain ⟨Y₁, l₁⟩ := hμ.2.1 c p x l.1 l.2.1
      have l₂ := opposite_eigenvalues_mul_eq_one (-a) l₁ l
      rw [neg_smul a ξ, neg_add_cancel_left] at l₂
      have := affine_lie_morphism_of_torsion_fixed a (hμ.2.2 c p _ x l₁) (h'.2.2 c p _ x l₂)
      rwa [tendsto_coeff_sum_smul, neg_smul, smul_neg, neg_add, add_neg_cancel_left] at this
  have two : ∀ (c : AnalyticLocalSection n (Z s).M) (P : E n × E k → E N) x, differentiable_chart_transitions c → HomogeneousEliminationData (G s) (ε s) c (fun y => P (y, s)) x → AnalyticAt ℂ P (c x, s) →
      (∀ᶠ q in 𝓝 (c x, s), P q ∈ con_100 (G q.2)) → Loc (G s) (has_deriv_at_matrix_subst d G s v) (ε s) c (fun y => P (y, s)) (fun y => fderiv ℂ P (y, s) (0, v)) x := fun c P x hc hp a z => by
    have i : AnalyticAt ℂ (fun y : E n => (y, s)) (c x) := analyticAt_id.prod analyticAt_const
    refine ⟨hc, hp, ((ContinuousLinearMap.apply ℂ (E N) ((0, v) : E n × E k)).analyticAt _).comp (a.fderiv.comp_of_eq i rfl), ?_⟩
    filter_upwards [i.continuousAt.tendsto.eventually a.eventually_analyticAt, i.continuousAt.tendsto.eventually z.eventually_nhds] with y u w j
    exact pro_100 (G := fun s' => G s' j) (mem_of_superset (hF.isOpen.mem_nhds hs) fun s' m => hF.form s' m j) (fun α => (hF.holo j α s hs).differentiableAt)
      u.differentiableAt (w.mono fun q m => m.2 j) v
  refine ⟨ex f t co (hF.form s hs) (fun j => hom d _) fun x => ?_, two⟩
  obtain ⟨z, hz, e⟩ := (hP s hs).lines.2.le ⟨x, rfl⟩
  obtain ⟨Ω, D, O, l, L, P, transfer_invariant_valuation_predicate, m1, dot_product_singleton_words, -, ad_cube_apply_eq_ad_apply⟩ := ge n N k d a b J U G hF s hs z hz
  obtain ⟨number_field_polynomial_data_2, core_condition_22⟩ := transfer_invariant_valuation_predicate.exists_theta_mem_mul_with_smul_identity s dot_product_singleton_words z ⟨hz, m1⟩ ad_cube_apply_eq_ad_apply
  obtain ⟨A, -, g, -, q⟩ := gc n N k d J G Ω D O l L P transfer_invariant_valuation_predicate ⟨_, number_field_polynomial_data_2⟩
  obtain ⟨c, c1, -, c2⟩ := q s dot_product_singleton_words (hF.form s hs) _ (ε s) (hP s hs).lines
  have linear_independence_eq : L z ∈ c.target := c1.ge number_field_polynomial_data_2
  have xs : x ∈ c.source := by
    have := (c2 _ (c.map_target linear_independence_eq)).2.1
    rw [c.right_inv linear_independence_eq, core_condition_22, e] at this
    exact (hP s hs).lines.1.injective this ▸ c.map_target linear_independence_eq
  have analytic_compatibility : (c x, s) ∈ D ×ˢ O := ⟨c1.le (c.map_source xs), dot_product_singleton_words⟩
  exact ⟨c, _, _, two c P x (((hP s hs).integral_of_derivation_valuation_bounds c).2 fun x' m => ⟨_, (c2 x' m).2.2⟩) (c2 x xs).2.2 (transfer_invariant_valuation_predicate.ana_103 _ analytic_compatibility)
    (mem_of_superset ((transfer_invariant_valuation_predicate.domains_open.2.1.prod transfer_invariant_valuation_predicate.domains_open.2.2).mem_nhds analytic_compatibility) fun q m => (transfer_invariant_valuation_predicate.mem q.1 m.1 q.2 m.2).1.1)⟩
end ProjectiveVarieties_1.centralizes_rational_vector
