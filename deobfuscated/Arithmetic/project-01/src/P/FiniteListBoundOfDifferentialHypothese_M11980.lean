import P.ExistsColumnChoiceForDetProduct_M91874
import P.FderivBlockComponent_M01430
import P.ContDiffAtSmulFderivApply_M67289

set_option autoImplicit false
noncomputable section
open Filter Topology UniformSpace Matrix
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem finite_list_bound_of_differential_hypotheses : ExtendedDifferentialHypotheses → exterior_operator_transformation_law → continuous_measure_hypothesis_1 → continuous_measure_property := by
  intro C op option_equiv_left_rename_some n V _ _ _ G Z K X ψ F io r b fr l
  obtain ⟨it, li, -, option_equiv_left_rename_some⟩ := option_equiv_left_rename_some n V G Z X ψ F io
  obtain ⟨-, op⟩ := op n V G
  obtain ⟨-, -, -, -, -, -, -, -, permuted_coordinate_valuation_gap⟩ := C.ContinuousDifferentiation n V G Z K
  obtain ⟨-, t2, matrix_submodule_bound_combined, -⟩ := C.number_field_extension_property n V G Z
  obtain ⟨-, deformed_anticommutator, cubic_parameter_bound, -⟩ := C.number_field_extension_property n V G X
  obtain ⟨r1, r2, -⟩ := C.D2 n V G Z
  obtain ⟨-, -, lift_compatibility_of_intertwining, -, -, determinant_bounds_of_local_subgroups⟩ := C.G2 n V G
  obtain ⟨m1, -, dot_product_singleton_words⟩ := (C.number_field_dedekind_domain_condition_1 K.S K.P ((C.finite_witnesses_for_derivation_defect_drop n V G Z).2 K).1 r b fr).2.2.2.2.2.2.2.2.2.1 K.P.disjoint_average_norm_dist_bounds (by simp)
  have cont_diff_at_smul_fderiv_apply : ∀ {Y : CompactChartedSpace n} {c : AnalyticLocalSection n Y.M}, differentiable_chart_transitions c → is_regular_section c := fun {Y _} h => ((C.D1 n Y).1 _ h).1
  have ext : ∀ s s' : K.S, (∀ x, ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ x ∈ c.source ∧ G.rep (K.ι s) c (c x) = G.rep (K.ι s') c (c x)) → s = s' := fun s s' h => K.inj (funext fun x => by
    obtain ⟨c, hc, hx, e⟩ := h x
    exact ((r1 _ x).2 c (cont_diff_at_smul_fderiv_apply hc) hx).1.trans ((congrArg _ e).trans ((r1 _ x).2 c (cont_diff_at_smul_fderiv_apply hc) hx).1.symm))
  have h_loc_1047 : ∀ (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B] (f : E n → B) y, analytic_at_point f y → ContDiffAt ℂ ∞ f y := fun B _ _ _ f y h => by
    obtain ⟨O, p, o, m⟩ := eventually_nhds_iff.1 h
    exact (C.exists_preimage_of_mem_degree_zero _ B f O o fun z u => (p z u).differentiableWithinAt).contDiffAt (o.mem_nhds m)
  have mem_span_bounded_kernel_vectors : ∀ {c c' z}, Pair ψ c c' z → exists_column_choice_for_det_product ψ c c' (c z) = c' (ψ z) := fun {c c' _} h => congrArg (fun x => c' (ψ x)) (c.left_inv h.2.2.1)
  have ev : ∀ {c c' z}, Pair ψ c c' z → ∀ᶠ y in 𝓝 (c z), exists_column_choice_for_det_product ψ c c' y ∈ c'.target ∧ ∀ (a : Z.M → V →L[ℂ] V) (A : X.M → V →L[ℂ] V), a (c.symm y) = A (ψ (c.symm y)) →
      G.rep (G.over ψ F a) c y = ((exists_section_derivative_matrix (toP c' (exists_column_choice_for_det_product ψ c c' y))).det * F (c.symm y)) • G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') y) (G.section_operator_1 A c' (exists_column_choice_for_det_product ψ c c' y) G.top) := fun {c c' z} h => by
    filter_upwards [c.open_target.mem_nhds (c.map_source h.2.2.1), ((io.1.tendsto z).comp (c.tendsto_symm h.2.2.1)).eventually (c'.open_source.mem_nhds h.2.2.2)] with y p q
    have q : ψ (c.symm y) ∈ c'.source := q
    refine ⟨c'.map_source q, fun a A e => ?_⟩
    have := (option_equiv_left_rename_some c c' (c.symm y) ⟨h.1, h.2.1, c.map_target p, q⟩).2.2.1 a
    rw [c.right_inv p, e.trans (congrArg A (c'.left_inv q).symm)] at this
    exact this
  have pt : ∀ {c c' z}, Pair ψ c c' z → ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, continuous_linear_family_condition_1 ν) → ContDiffAt ℝ ∞ (fun y => G.section_operator_1 (G.exterior_operator_local_estimate k) c' y G.top) (exists_column_choice_for_det_product ψ c c' (c z)) ∧
      G.extend_finsupp_equiv (fun y => G.section_operator_1 (G.exterior_operator_local_estimate k) c' y G.top) (exists_column_choice_for_det_product ψ c c' (c z)) = 0 := fun {c c' z} h k p => by
    rw [mem_span_bounded_kernel_vectors h]
    exact ((option_equiv_left_rename_some c c' z h).2.2.2 k p).self_of_nhds
  have uniform_bound_self_adjoint_integral_matrix : ∀ k : List (X.M → E n →L[ℝ] E n), (∀ ν ∈ k, continuous_linear_family_condition_1 ν) → ∃ s : K.S, K.ι s = G.over ψ F (fun z => G.exterior_operator_local_estimate k (ψ z)) ∧ K.P.disjoint_average_norm_dist_bounds s = 0 := fun k p => by
    obtain ⟨s, e⟩ := (K.range _).2 (r2 (G.over ψ F fun z => G.exterior_operator_local_estimate k (ψ z)) fun z => by
      obtain ⟨c, c', h, h1, h2⟩ := io.2 z
      exact ⟨c, cont_diff_at_smul_fderiv_apply h.1, h.2.2.1, (period_coordinate_list.cont_diff_at_smul_fderiv_apply lift_compatibility_of_intertwining ((h_loc_1047 _ _ _ h1).restrict_scalars ℝ) ((h_loc_1047 _ _ _ h2).restrict_scalars ℝ) (pt h k p).1).congr_of_eventuallyEq
        ((ev h).mono fun y q => q.2 _ (G.exterior_operator_local_estimate k) rfl)⟩)
    refine ⟨s, e, ext _ _ fun z => ?_⟩
    obtain ⟨c, c', h, h1, h2⟩ := io.2 z
    refine ⟨c, h.1, h.2.2.1, ?_⟩
    rw [(permuted_coordinate_valuation_gap c s h.1 _ (c.map_source h.2.2.1)).1, e, map_zero]
    exact ((coordinate_field.local_submodule_congr_eventually_eq G ((ev h).mono fun y q => q.2 _ (G.exterior_operator_local_estimate k) rfl)).trans (op _ 0 0 0 _ _ _ h1 h2 (pt h k p).1 (pt h k p).2).1).trans (map_zero _).symm
  induction l with
  | nil =>
    refine fun _ => ⟨_, (C.DifferentiableMaps_2 n V G Z K _ it).1.trans (funext fun z => ?_), (C.DifferentiableMaps_2 n V G Z K _ it).2.2.1, (one_mulVec _).symm⟩
    show _ = F z • G.Γ (map_prod_det ψ z) G.top
    rw [(determinant_bounds_of_local_subgroups _ (li z)).1, smul_smul]
  | cons q l ih =>
    intro h
    obtain ⟨μ, ν⟩ := q
    obtain ⟨s, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := ih fun q m => h q (List.mem_cons_of_mem _ m)
    obtain ⟨s', determinant_product_equations_of_pos, det_102⟩ := uniform_bound_self_adjoint_integral_matrix (((μ, ν) :: l).map Prod.snd) (List.forall_mem_map.2 fun q m => (h q m).1)
    have p : ∀ ν ∈ l.map Prod.snd, continuous_linear_family_condition_1 ν := List.forall_mem_map.2 fun q m => (h q (List.mem_cons_of_mem _ m)).1
    obtain ⟨-, w, hw⟩ : ideal_pair_compatibility ψ μ ν := h (μ, ν) List.mem_cons_self
    obtain ⟨a1, -, a2, -⟩ := C.K1 n V G Z K μ fun z => by
      obtain ⟨c, -, W, -, u, -⟩ := hw z
      exact ⟨c, W, u⟩
    have key : ∀ z, ∃ c : AnalyticLocalSection n Z.M, differentiable_chart_transitions c ∧ z ∈ c.source ∧ ContDiffAt ℝ ∞ (G.rep (G.over ψ F fun x => G.exists_uniform_adjoint_residual_bound (w x) * G.exterior_operator_local_estimate (l.map Prod.snd) (ψ x)) c) (c z) ∧
        G.extend_finsupp_equiv (G.rep (G.over ψ F fun x => G.exists_uniform_adjoint_residual_bound (w x) * G.exterior_operator_local_estimate (l.map Prod.snd) (ψ x)) c) (c z) = G.rep (K.ι (K.translated_coordinate_estimate μ s)) c (c z) - G.rep (K.ι s') c (c z) := fun z => by
      obtain ⟨c, c', W, W', u, u', v⟩ := hw z
      have o : Pair ψ c c' z := ⟨u.1, u'.1, u.2.1, u'.2.1⟩
      have d := u'.2.2.self_of_nhds
      rw [← mem_span_bounded_kernel_vectors o] at d
      obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := (op _ W (fun y => section_linearization c' (exists_column_choice_for_det_product ψ c c' y) (w (c.symm y))) W' _ _ _ (option_equiv_left_rename_some c c' z o).1 (option_equiv_left_rename_some c c' z o).2.1 (pt o _ p).1 (pt o _ p).2).2 u.2.2.self_of_nhds.1 d.1 v
      have e : G.rep (G.over ψ F fun x => G.exists_uniform_adjoint_residual_bound (w x) * G.exterior_operator_local_estimate (l.map Prod.snd) (ψ x)) c =ᶠ[𝓝 (c z)] fun y => ((exists_section_derivative_matrix (toP c' (exists_column_choice_for_det_product ψ c c' y))).det * F (c.symm y)) •
          G.Γ (fderiv ℝ (exists_column_choice_for_det_product ψ c c') y) (G.exists_uniform_adjoint_residual_bound (section_linearization c' (exists_column_choice_for_det_product ψ c c' y) (w (c.symm y))) (G.section_operator_1 (G.exterior_operator_local_estimate (l.map Prod.snd)) c' (exists_column_choice_for_det_product ψ c c' y) G.top)) := (ev o).mono fun y q => by
        rw [q.2 _ ((fun _ => G.exists_uniform_adjoint_residual_bound (w (c.symm y))) * G.exterior_operator_local_estimate (l.map Prod.snd)) rfl, ((deformed_anticommutator c' (cont_diff_at_smul_fderiv_apply u'.1) _ q.1).1 _).2.2, (cubic_parameter_bound c' u'.1 _ q.1).2.2.2.2.2.2.2.1 fun _ => w (c.symm y)]
        rfl
      obtain ⟨bracket_quadratic_form_le, definable_formula_exists_arrays⟩ := (ev o).self_of_nhds
      have m := c.map_source u.2.1
      refine ⟨c, u.1, u.2.1, shifted_commutator_sandwich_eq_zero.congr_of_eventuallyEq e, (coordinate_field.local_submodule_congr_eventually_eq G e).trans (mul_106.trans ?_)⟩
      rw [show K.ι (K.translated_coordinate_estimate μ s) = fun x => G.translated_coordinate_estimate (μ x) (K.ι s x) from funext (a1 s), ((t2 c (cont_diff_at_smul_fderiv_apply u.1) _ m).1 fun x => G.translated_coordinate_estimate (μ x)).2.1, ((matrix_submodule_bound_combined c u.1 _ m).2.2.2.2.2.2.1 μ).1,
        (coordinate_field.exists_translate_same_section_operator G u.2.2.self_of_nhds.2).1, s1, determinant_product_equations_of_pos, definable_formula_exists_arrays _ (G.exterior_operator_local_estimate (l.map Prod.snd)) rfl, definable_formula_exists_arrays _ ((fun x => G.translated_coordinate_estimate (ν x)) * G.exterior_operator_local_estimate (l.map Prod.snd)) rfl,
        ((deformed_anticommutator c' (cont_diff_at_smul_fderiv_apply u'.1) _ bracket_quadratic_form_le).1 _).2.2, ((cubic_parameter_bound c' u'.1 _ bracket_quadratic_form_le).2.2.2.2.2.2.1 ν).1, (coordinate_field.exists_translate_same_section_operator G d.2).1]
      rfl
    obtain ⟨t, t1⟩ := (K.range _).2 (r2 _ fun z => (key z).imp fun c u => ⟨cont_diff_at_smul_fderiv_apply u.1, u.2.1, u.2.2.1⟩)
    have e : K.P.disjoint_average_norm_dist_bounds t = K.translated_coordinate_estimate μ s - s' := ext _ _ fun z => (key z).imp fun c u => ⟨u.1, u.2.1, by
      rw [(permuted_coordinate_valuation_gap c t u.1 _ (c.map_source u.2.1)).1, t1, u.2.2.2, map_sub]
      exact (map_sub _ _ _).symm⟩
    refine ⟨s', determinant_product_equations_of_pos, det_102, ?_⟩
    rw [List.map_cons, List.prod_cons, ← mulVec_mulVec, ← mul_vec_eq_zero_of_det_ne_zero, ← dot_product_singleton_words _ s a2 s2]
    refine funext fun i => ?_
    have := congrFun (m1 t) i
    rw [e, Completion.coe_sub, co, inner_sub_right] at this
    exact (sub_eq_zero.1 this).symm

end ProjectiveVarieties_1.centralizes_rational_vector
