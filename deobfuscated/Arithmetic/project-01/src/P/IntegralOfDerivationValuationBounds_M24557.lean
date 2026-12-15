import P.HomogeneousEliminationData_M21129

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace dedekind_integrality_condition_5
variable {n : ℕ} {A X Y : E n →L[ℝ] E n}
theorem antilinear_part_apply (X : E n →L[ℝ] E n) (v : E n) : dist_le_of_approximates_linear X v = (1 / 2 : ℝ) • (X v + I • X (I • v)) := rfl
theorem linear_approximation_sub (X Y : E n →L[ℝ] E n) : dist_le_of_approximates_linear (X - Y) = dist_le_of_approximates_linear X - dist_le_of_approximates_linear Y := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.sub_apply, smul_sub, smul_add]
  abel
theorem linear_approximation_add_bound (X Y : E n →L[ℝ] E n) : dist_le_of_approximates_linear (X + Y) = dist_le_of_approximates_linear X + dist_le_of_approximates_linear Y := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.add_apply, smul_add]
  abel
theorem antilinear_part_smul_add (h : is_admissible_operator A) : dist_le_of_approximates_linear A = 0 := ContinuousLinearMap.ext fun v => by
  rw [antilinear_part_apply, h v, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel, smul_zero, ContinuousLinearMap.zero_apply]
theorem linear_approximation_comp_left (h : is_admissible_operator A) (X : E n →L[ℝ] E n) : dist_le_of_approximates_linear (A ∘L X) = A ∘L dist_le_of_approximates_linear X := ContinuousLinearMap.ext fun v => by
  simp only [antilinear_part_apply, ContinuousLinearMap.comp_apply, map_smul, map_add, h _]
theorem exists_linear_map_of_smul_add {f : E n → E n} {y : E n} (h : DifferentiableAt ℂ f y) : is_admissible_operator (fderiv ℝ f y) := fun v => by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  exact (fderiv ℂ f y).map_smul I v
theorem exists_quartic_duplication_matrix {τ W W' : E n → E n} {y : E n} (a : AnalyticAt ℂ τ y) (w : DifferentiableAt ℝ W y) (w' : DifferentiableAt ℝ W' (τ y))
    (h : DifferentiableAt ℂ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y) : dist_le_of_approximates_linear (fderiv ℝ W' (τ y) ∘L fderiv ℝ τ y) = fderiv ℝ τ y ∘L dist_le_of_approximates_linear (fderiv ℝ W y) := by
  have e : fderiv ℝ τ =ᶠ[𝓝 y] ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ ∘ fderiv ℂ τ :=
    a.eventually_analyticAt.mono fun z b => (b.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  have d := ((ContinuousLinearMap.restrictScalarsL ℂ (E n) (E n) ℝ ℝ).hasFDerivAt.comp y (a.fderiv.differentiableAt.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq e
  have g := (w'.hasFDerivAt.comp y (a.differentiableAt.restrictScalars ℝ).hasFDerivAt).fun_sub (d.clm_apply w.hasFDerivAt)
  have z := antilinear_part_smul_add (exists_linear_map_of_smul_add h)
  rw [show fderiv ℝ (fun y => W' (τ y) - fderiv ℝ τ y (W y)) y = _ from g.fderiv, linear_approximation_sub, linear_approximation_add_bound, linear_approximation_comp_left (exists_linear_map_of_smul_add a.differentiableAt), sub_eq_zero] at z
  rw [z, antilinear_part_smul_add (A := ContinuousLinearMap.flip _ _), add_zero]
  intro v
  show fderiv ℂ (fderiv ℂ τ) y (I • v) (W y) = I • fderiv ℂ (fderiv ℂ τ) y v (W y)
  rw [map_smul, ContinuousLinearMap.smul_apply]
variable {M : Type} [TopologicalSpace M] {c c' c'' : AnalyticLocalSection n M} {x : M}
theorem ev (m : x ∈ c.source) (m' : x ∈ c'.source) : ∀ᶠ y in 𝓝 (c x), y ∈ c.target ∧ c.symm y ∈ c'.source :=
  Eventually.and (c.open_target.mem_nhds (c.map_source m)) ((c.tendsto_symm m).eventually (c'.open_source.mem_nhds m'))
theorem eval_inclusion_eq_comp_map (m : x ∈ c.source) (m' : x ∈ c'.source) (c'' : AnalyticLocalSection n M) : c'' ∘ c.symm =ᶠ[𝓝 (c x)] (c'' ∘ c'.symm) ∘ c' ∘ c.symm :=
  (ev m m').mono fun _ h => congrArg c'' (c'.left_inv h.2).symm
theorem reweight_variable_family (m : x ∈ c.source) (c' : AnalyticLocalSection n M) : (c' ∘ c.symm) (c x) = c' x := congrArg c' (c.left_inv m)
theorem chart_transition_self_eq_id (m : x ∈ c.source) : trdeg_of_independent_coordinate_polynomials c c (c x) = .id ℝ _ :=
  (EventuallyEq.fderiv_eq (f := id) (c.eventually_right_inverse' m)).trans fderiv_id
variable [ChartedSpace (E n) M]
theorem abs_val_form_le (h : differentiable_chart_transitions c) (h' : differentiable_chart_transitions c') (m : x ∈ c.source) (m' : x ∈ c'.source) : DifferentiableAt ℂ (c' ∘ c.symm) (c x) :=
  (DifferentiableAt.comp (c x) ((reweight_variable_family m _).symm ▸ (h' x x ⟨m', mem_chart_source _ x⟩).2) (h x x ⟨m, mem_chart_source _ x⟩).1).congr_of_eventuallyEq
    (eval_inclusion_eq_comp_map m (mem_chart_source _ x) c')
theorem integral_of_derivation_valuation_bounds (h : differentiable_chart_transitions c) (h' : differentiable_chart_transitions c') (m : x ∈ c.source) (m' : x ∈ c'.source) : analytic_at_point (c' ∘ c.symm) (c x) := (ev m m').mono fun y p => by
  have := abs_val_form_le h h' (c.map_target p.1) p.2
  rwa [c.right_inv p.1] at this
theorem value_direct_sum_ge_log_card (h : differentiable_chart_transitions c) (h' : differentiable_chart_transitions c') (h'' : differentiable_chart_transitions c'') (m : x ∈ c.source) (m' : x ∈ c'.source) (m'' : x ∈ c''.source) :
    trdeg_of_independent_coordinate_polynomials c' c'' (c' x) ∘L trdeg_of_independent_coordinate_polynomials c c' (c x) = trdeg_of_independent_coordinate_polynomials c c'' (c x) := by
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, (eval_inclusion_eq_comp_map m m' c'').fderiv_eq, fderiv_comp (c x) ((reweight_variable_family m c').symm ▸ (abs_val_form_le h' h'' m' m'').restrictScalars ℝ) ((abs_val_form_le h h' m m').restrictScalars ℝ), reweight_variable_family m]
theorem chart_linear_comp_eq_transition (p : differentiable_chart_transitions (chartAt (E n) x)) (h : differentiable_chart_transitions c) (h' : differentiable_chart_transitions c') (m : x ∈ c.source) (m' : x ∈ c'.source) : section_linearization c (c x) ∘L toP c' (c' x) = trdeg_of_independent_coordinate_polynomials c' c (c' x) := by
  rw [section_linearization, toP, c.left_inv m, c'.left_inv m', value_direct_sum_ge_log_card h' p h m' (mem_chart_source _ x) m]

theorem _root_.ProjectiveVarieties_1.centralizes_rational_vector.derivative_condition_of_analytic_norm : analytic_differential_condition → elimination_derivative_condition := by
  intro ana_103 n Z 𝓦 H
  refine ⟨fun h => ?_, fun h μ μ' ex => ?_⟩
  · have : ∀ x, ∃ (c' : AnalyticLocalSection n Z.M) (W' : E n → E n), ∀ c W, 𝓦 c W x → 𝓦 c' W' x := fun x => by
      by_cases q : ∃ c W, 𝓦 c W x
      · obtain ⟨c, W, q⟩ := q
        exact ⟨c, W, fun _ _ _ => q⟩
      · exact ⟨chartAt _ x, 0, fun c W r => absurd ⟨c, W, r⟩ q⟩
    choose k V hk using this
    refine ⟨fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L section_linearization (k x) (k x x), fun c W x q => ?_⟩
    obtain ⟨p, m, e⟩ := H c W x q
    refine ⟨p, m, (e.and (ev m m)).mono fun y ⟨⟨s, q⟩, t, m₀⟩ => ⟨s, ?_⟩⟩
    obtain ⟨z, m, rfl⟩ : ∃ z ∈ c.source, c z = y := ⟨_, m₀, c.right_inv t⟩
    rw [c.left_inv m] at q
    obtain ⟨p', m', e'⟩ := H _ _ z (hk z c W q)
    have r := exists_quartic_duplication_matrix (ana_103 n _ _ _ (integral_of_derivation_valuation_bounds p p' m m')) (s.differentiableAt (by simp)) ((reweight_variable_family m (k z)).symm ▸ e'.self_of_nhds.1.differentiableAt (by simp))
      (h c W _ _ z q (hk z c W q)).self_of_nhds
    rw [reweight_variable_family m] at r
    have u : local_linear_field (fun x => toP (k x) (k x x) ∘L fderiv ℝ (V x) (k x x) ∘L section_linearization (k x) (k x x)) c (c z) = trdeg_of_independent_coordinate_polynomials (k z) c (k z z) ∘L fderiv ℝ (V z) (k z z) ∘L trdeg_of_independent_coordinate_polynomials c (k z) (c z) := by
      rw [local_linear_field, c.left_inv m, ← chart_linear_comp_eq_transition (Z.integral_of_derivation_valuation_bounds z) p p' m m', ← chart_linear_comp_eq_transition (Z.integral_of_derivation_valuation_bounds z) p' p m' m]
      rfl
    rw [u, linear_approximation_comp_left (A := trdeg_of_independent_coordinate_polynomials _ _ _) (exists_linear_map_of_smul_add (abs_val_form_le p' p m' m)), show dist_le_of_approximates_linear (_ ∘L trdeg_of_independent_coordinate_polynomials c (k z) (c z)) = trdeg_of_independent_coordinate_polynomials c (k z) (c z) ∘L _ from r, ← ContinuousLinearMap.comp_assoc,
      value_direct_sum_ge_log_card p p' p m m' m, chart_transition_self_eq_id m, ContinuousLinearMap.id_comp]
  · choose k V V' l l' q using ex
    refine ⟨fun x => toP (k x) (k x x) ((V x - V' x) (k x x)), fun x => ⟨k x, (l x).1, (l x).2.1, ?_⟩⟩
    have e : local_section_map (fun x => toP (k x) (k x x) ((V x - V' x) (k x x))) (k x) =ᶠ[𝓝 (k x x)] V x - V' x :=
      ((H _ _ x (q x)).2.2.and (ev (l x).2.1 (l x).2.1)).mono fun y ⟨⟨_, r⟩, t, m₀⟩ => by
        obtain ⟨z, m, rfl⟩ : ∃ z ∈ (k x).source, k x z = y := ⟨_, m₀, (k x).right_inv t⟩
        rw [(k x).left_inv m] at r
        rw [local_section_map, (k x).left_inv m, h _ _ _ _ z (q z) r, ← chart_linear_comp_eq_transition (Z.integral_of_derivation_valuation_bounds z) (l x).1 (l z).1 m (l z).2.1]
        rfl
    filter_upwards [e.eventuallyEq_nhds, (l x).2.2, (l' x).2.2] with y e a b
    refine ⟨(a.1.sub b.1).congr_of_eventuallyEq e, ?_⟩
    rw [e.fderiv_eq, fderiv_sub (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), linear_approximation_sub, ← a.2, ← b.2, ← linear_approximation_sub, local_linear_field, local_linear_field, local_linear_field, Pi.sub_apply,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]

end dedekind_integrality_condition_5
end ProjectiveVarieties_1.centralizes_rational_vector
