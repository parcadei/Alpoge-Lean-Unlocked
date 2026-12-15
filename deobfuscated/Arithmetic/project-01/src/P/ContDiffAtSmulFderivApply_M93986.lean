import P.HomogeneousEliminationData_M21129

set_option autoImplicit false
noncomputable section
open MvPolynomial Filter Topology
open Matrix hiding vec
open scoped ContDiff
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
namespace AnalyticDerivative_2
variable {n N k d : ℕ} {J : Type}
theorem exists_bounded_annihilating_polynomials {γ : ℂ → E N} {γ' : E N} (h : HasDerivAt γ γ' 0) (P : GeneratedDegreeBound N) : HasDerivAt (fun τ => eval (γ τ) P) (∑ i, eval (γ 0) (pderiv i P) * γ' i) 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa using hasDerivAt_const (0 : ℂ) c
  | add p q a b => simpa only [map_add, add_mul, Finset.sum_add_distrib] using a.fun_add b
  | mul_X p j a =>
    simp only [map_mul, eval_X]
    refine (a.fun_mul (hasDerivAt_pi.1 h j)).congr_deriv ?_
    simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul, pderiv_X, Pi.single_apply, apply_ite (eval (γ 0)), map_zero, mul_ite, ite_mul,
      mul_one, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _)
theorem cont_diff_at_smul_fderiv_apply {P : GeneratedDegreeBound N} (h : P.IsHomogeneous d) : P = ∑ α ∈ bounded_family_indices N d, C (P.coeff α) * monomial α 1 := by
  simp only [C_mul_monomial, mul_one]
  refine P.as_sum.trans (Finset.sum_subset (fun α m => ?_) fun α _ m => by rw [notMem_support_iff.1 m, map_zero])
  have : Finsupp.weight (fun _ => 1) α = d := h (mem_support_iff.1 m)
  rw [← Finsupp.degree_eq_weight_one, Finsupp.degree_eq_sum] at this
  simpa [bounded_family_indices] using this
theorem exists_branched_fibers_and_pullback (t v : E k) : HasDerivAt (fun τ : ℂ => t + τ • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add t
theorem det_linear_evaluations_eq_det_mul_det {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E k → F} {t : E k} (h : DifferentiableAt ℂ f t) (v : E k) : HasDerivAt (fun τ : ℂ => f (t + τ • v)) (fderiv ℂ f t v) 0 :=
  h.hasFDerivAt.comp_hasDerivAt_of_eq 0 (exists_branched_fibers_and_pullback t v) (by simp)
theorem mab_100 {O : Set (E k)} (o : IsOpen O) {t : E k} (m : t ∈ O) (v : E k) : ∀ᶠ τ : ℂ in 𝓝 0, t + τ • v ∈ O := (exists_branched_fibers_and_pullback t v).continuousAt.eventually_mem (o.mem_nhds (by simpa using m))
theorem derivative_along_curve [Fintype J] {a b : ℕ} {U : Set (E k)} {G : E k → J → GeneratedDegreeBound N} (f : ProjectiveVarieties_1.SmoothHomogeneousFamily n d a b U G) {t : E k} (m : t ∈ U) {v : E k} {γ : E k → E N} {γ' : E N}
    (h : HasDerivAt (fun τ : ℂ => γ (t + τ • v)) γ' 0) (c : ∀ᶠ τ : ℂ in 𝓝 0, γ (t + τ • v) ∈ con_100 (G (t + τ • v))) (j : J) : bounded_relation_complexity_comp (G t) (γ t) γ' j + eval (γ t) (has_deriv_at_matrix_subst d G t v j) = 0 := by
  have e := (HasDerivAt.fun_sum fun α (_ : α ∈ bounded_family_indices N d) => (det_linear_evaluations_eq_det_mul_det (f.holo j α t m).differentiableAt v).fun_mul (exists_bounded_annihilating_polynomials h (monomial α 1))).unique
    ((hasDerivAt_const (0 : ℂ) (0 : ℂ)).congr_of_eventuallyEq ((c.and (mab_100 f.isOpen m v)).mono fun τ w => by
      have := w.1.2 j
      rw [cont_diff_at_smul_fderiv_apply (f.form _ w.2 j)] at this
      simpa only [map_sum, map_mul, eval_C] using this))
  simp only [zero_smul, add_zero, Finset.sum_add_distrib] at e
  rw [add_comm, ← e, bounded_relation_complexity_comp, has_deriv_at_matrix_subst, map_sum]
  congr 1
  · exact Finset.sum_congr rfl fun α _ => by rw [eval_monomial, eval_monomial, one_mul]
  conv_lhs => rw [cont_diff_at_smul_fderiv_apply (f.form t m j)]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm
theorem scaled_from_cols_weight_le {P : GeneratedDegreeBound N} (h : P.IsHomogeneous d) (s : ℂ) (x : E N) : eval (s • x) P = s ^ d * eval x P := by
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m w => ?_
  simp only [eval_monomial, Pi.smul_apply, mul_pow, Finsupp.prod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 w), Finsupp.weight_apply, Finsupp.sum,
    Pi.one_apply, smul_eq_mul, mul_one]
  ring
theorem sum_eval_partial_derivatives {G ξ : J → GeneratedDegreeBound N} (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (ξ j).IsHomogeneous d) {s : ℂ} (s0 : s ≠ 0) {x Y Y' : E N} (e : ∀ j, bounded_relation_complexity_comp G x Y j + eval x (ξ j) = 0)
    (e' : ∀ j, bounded_relation_complexity_comp G (s • x) Y' j + eval (s • x) (ξ j) = 0) : bounded_relation_complexity_comp G x (s⁻¹ • Y' - Y) = 0 := _root_.funext fun j => by
  rcases d with _ | d
  · rw [bounded_relation_complexity_comp, totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous _).2 (h j))]
    simp
  replace e := e j
  replace e' := e' j
  simp only [bounded_relation_complexity_comp, scaled_from_cols_weight_le (h j).pderiv, scaled_from_cols_weight_le (h' j), Nat.add_sub_cancel, mul_assoc, ← Finset.mul_sum, pow_succ, ← mul_add, mul_eq_zero, pow_ne_zero d s0, false_or] at e e'
  simp only [bounded_relation_complexity_comp, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, mul_left_comm _ s⁻¹, ← Finset.mul_sum, Pi.zero_apply]
  rw [eq_neg_of_add_eq_zero_left e, eq_neg_of_add_eq_zero_left e', mul_neg, inv_mul_cancel_left₀ s0, sub_self]
theorem fderiv_block_component (L : E N →L[ℂ] E N) {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) (w : E n) : fderiv ℂ (fun y => L (p y)) y w = L (fderiv ℂ p y w) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp y h.1.differentiableAt.hasFDerivAt).fderiv w
theorem scalar_eq_zero_of_tangent_relation {L : E N →L[ℂ] E N} (i : Function.Injective L) {p : E n → E N} {y : E n} (h : parametrized_analytic_family_condition p y) : parametrized_analytic_family_condition (fun y => L (p y)) y :=
  ⟨(L.analyticAt _).comp h.1, fun a w e => h.2 a w (i (by rw [map_add, map_smul, ← fderiv_block_component L h, map_zero]; exact e))⟩
theorem trdeg_of_surjective_eval_with_relation (fs : elimination_analytic_regularity) {p p' Y Y' : E n → E N} {y u : E n} {τ : E n → E n} {s : E n → ℂ} {a : ℂ} (h : parametrized_analytic_family_condition p y) (h' : parametrized_analytic_family_condition p' (τ y)) (h_loc_17664 : AnalyticAt ℂ τ y) (as : AnalyticAt ℂ s y)
    (e : ∀ᶠ z in 𝓝 y, p' (τ z) = s z • p z) (e' : Y' (τ y) = s y • (Y y + fderiv ℂ p y u) + a • p y) : eval_and_directional_vanish_of_mem_span p' Y' (τ y) = fderiv ℝ τ y (eval_and_directional_vanish_of_mem_span p Y y + u) := by
  obtain ⟨-, -, -, -, b, -, -, c⟩ := fs n N p (fun _ => Y y + fderiv ℂ p y u) y h
  rw [(c p' Y' τ s a h' h_loc_17664 as e).2 e', (b _).2 fun w => ?_]
  rw [map_add, add_sub_add_right_eq_sub]
  exact ((fs n N p Y y h).2.2.2.2.1 _).1 rfl w
section
variable {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] {c : AnalyticLocalSection n M} {x : M}
theorem residue_basis_lifts_add {μ ν : M → E n →L[ℝ] E n} {V W : E n → E n} (a : ResidueBasisLifts ν c V x) (b : ResidueBasisLifts μ c W x) : ResidueBasisLifts (ν + μ) c (V + W) x := ⟨a.1, a.2.1, (a.2.2.and b.2.2).mono fun y h => by
  have e : ∀ A B : E n →L[ℝ] E n, dist_le_of_approximates_linear (A + B) = dist_le_of_approximates_linear A + dist_le_of_approximates_linear B := fun A B => by
    simp only [dist_le_of_approximates_linear, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, smul_add]
    abel
  refine ⟨h.1.1.add h.2.1, ?_⟩
  rw [fderiv_add (h.1.1.differentiableAt (by simp)) (h.2.1.differentiableAt (by simp)), e, ← h.1.2, ← h.2.2, ← e]
  simp only [local_linear_field, Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]⟩
theorem exists_finite_valuation_neighborhood {G ξ : J → GeneratedDegreeBound N} {ε : M → transform_compatible N} {p Y : E n → E N} (h : Loc G ξ ε c p Y x) : ∀ᶠ x' in 𝓝 x, Loc G ξ ε c p Y x' := by
  filter_upwards [c.open_source.mem_nhds h.2.1.1, (c.continuousAt h.2.1.1).eventually (h.2.1.2.eventually_nhds.and (h.2.2.1.eventually_analyticAt.and h.2.2.2.eventually_nhds))] with x' m w
  exact ⟨h.1, ⟨m, w.1⟩, w.2⟩
end
theorem matrix_specialization_of_nonzero_coord (fs : elimination_analytic_regularity) (pt : analytic_regularity_condition_7) (co : elimination_derivative_condition) {G ξ : J → GeneratedDegreeBound N} (hG : ∀ j, (G j).IsHomogeneous d) {Z : CompactChartedSpace n} {ε : Z.M → transform_compatible N} {μ} (v : bounded_algebraic_relation (n := n) d G ξ ε μ)
    (ex : ∀ x, ∃ (c : AnalyticLocalSection n Z.M) (p Y : E n → E N), Loc G ξ ε c p Y x) {L : E N →L[ℂ] E N} (i : Function.Injective L) (L' : E N →L[ℂ] E N) : ∃ μ₀, continuous_linear_family_condition (μ₀ - μ) ∧
      ∀ (c : AnalyticLocalSection n Z.M) p Y x, Loc G ξ ε c p Y x → ResidueBasisLifts μ₀ c (-eval_and_directional_vanish_of_mem_span (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := by
  have integral_projection_criterion : ∀ (c c' : AnalyticLocalSection n Z.M) p Y p' Y' x, Loc G ξ ε c p Y x → Loc G ξ ε c' p' Y' x → (-eval_and_directional_vanish_of_mem_span (fun y => L (p' y)) (fun y => L' (p' y) + L (Y' y)) - -eval_and_directional_vanish_of_mem_span p' Y') (c' x) =
      trdeg_of_independent_coordinate_polynomials c c' (c x) ((-eval_and_directional_vanish_of_mem_span (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -eval_and_directional_vanish_of_mem_span p Y) (c x)) := fun c c' p Y p' Y' x h h' => by
    obtain ⟨-, h_loc_17664, s, as, e⟩ := (pt n N d J _ G ε c c' p p' x).2 ((pt n N d J _ G ε c c p p x).1 h.2.1).1 ((pt n N d J _ G ε c' c p' p x).1 h'.2.1).1
    have q : c' x = (c' ∘ c.symm) (c x) := congrArg c' (c.left_inv h.2.1.1).symm
    have m := h.2.1.2.self_of_nhds
    have m' := h'.2.1.2.self_of_nhds.1
    have z := h'.2.2.2.self_of_nhds
    have e0 : s (c x) ≠ 0 ∧ p' ((c' ∘ c.symm) (c x)) = s (c x) • p (c x) := e.self_of_nhds
    rw [q] at m' z ⊢
    rw [e0.2] at z
    obtain ⟨a, u, w⟩ := (m.2.2.2 _).1 (sum_eval_partial_derivatives hG v.1 e0.1 h.2.2.2.self_of_nhds z)
    rw [sub_eq_iff_eq_add, inv_smul_eq_iff₀ e0.1] at w
    simp only [Pi.sub_apply, Pi.neg_apply]
    rw [trdeg_of_surjective_eval_with_relation fs (Y := Y) (u := u) (a := s (c x) * a) m.1 m' h_loc_17664 as (e.mono fun _ h => h.2) (by rw [w]; module),
      trdeg_of_surjective_eval_with_relation fs (Y := fun y => L' (p y) + L (Y y)) (u := u) (a := s (c x) * a) (scalar_eq_zero_of_tangent_relation i m.1) (scalar_eq_zero_of_tangent_relation i m') h_loc_17664 as (e.mono fun _ h => (congrArg L h.2).trans (map_smul _ _ _)) (by
        simp only [w, e0.2, fderiv_block_component L m.1, map_smul, map_add]
        module)]
    simp only [trdeg_of_independent_coordinate_polynomials, map_add, map_sub, map_neg]
    abel
  obtain ⟨a, b⟩ := co n Z (fun c V x => ∃ p Y, Loc G ξ ε c p Y x ∧ V = -eval_and_directional_vanish_of_mem_span (fun y => L (p y)) (fun y => L' (p y) + L (Y y)) - -eval_and_directional_vanish_of_mem_span p Y) (by
    rintro c _ x ⟨p, Y, h, rfl⟩
    refine ⟨h.1, h.2.1.1, ?_⟩
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually (exists_finite_valuation_neighborhood h), h.2.1.2, h.2.2.1.eventually_analyticAt] with y w m a
    exact ⟨((fs n N _ _ y (scalar_eq_zero_of_tangent_relation i m.1)).2.2.2.2.2.1 ((((L'.analyticAt _).comp m.1.1).add ((L.analyticAt _).comp a)).contDiffAt.restrict_scalars ℝ)).neg.sub
      ((fs n N p Y y m.1).2.2.2.2.2.1 (a.contDiffAt.restrict_scalars ℝ)).neg, p, Y, w, rfl⟩)
  obtain ⟨ν, hν⟩ := a (by
    rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    refine (Eventually.eventually_nhds ?_).mono fun y w => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq w
    filter_upwards [(c.tendsto_symm h.2.1.1).eventually ((exists_finite_valuation_neighborhood h).and (exists_finite_valuation_neighborhood h')), c.eventually_right_inverse' h.2.1.1] with y w e
    rw [integral_projection_criterion c c' p Y p' Y' _ w.1 w.2, e, sub_self])
  have l : ∀ (c : AnalyticLocalSection n Z.M) p Y x, Loc G ξ ε c p Y x → ResidueBasisLifts (ν + μ) c (-eval_and_directional_vanish_of_mem_span (fun y => L (p y)) fun y => L' (p y) + L (Y y)) x := fun c p Y x h => by
    simpa only [sub_add_cancel] using residue_basis_lifts_add (hν c _ x ⟨p, Y, h, rfl⟩) (v.2.2 c p Y x h)
  refine ⟨ν + μ, b ?_ _ _ fun x => ?_, l⟩
  · rintro c _ c' _ x ⟨p, Y, h, rfl⟩ ⟨p', Y', h', rfl⟩
    exact integral_projection_criterion c c' p Y p' Y' x h h'
  obtain ⟨c, p, Y, h⟩ := ex x
  exact ⟨c, _, _, l c p Y x h, v.2.2 c p Y x h, p, Y, h, rfl⟩
end AnalyticDerivative_2
open AnalyticDerivative_2 in
theorem analytic_of_differential : elimination_analytic_regularity → analytic_regularity_condition_7 → homogeneous_elimination_differential_condition → elimination_differentiation_condition → elimination_derivative_condition → weighted_evaluation_condition → homogeneous_elimination_change_of_coordinates → derivative_bound_condition_1 := by
  intro fs pt ge gc co _ li n N k d a b J _ U G Z ε pro_100 pr G' g t v Z' ε' μ μ' normalized_inverse_invariant_family integral_projection_criterion hg h_mem_1071 integral_realization wed_100 hv'
  obtain ⟨Φ, valuation_div_two_le, sc, hΦ⟩ := li n N d J _ _ Z' (Z t) ε' (ε t) (g t) integral_realization (pr t h_mem_1071) (hg t h_mem_1071).1 (hg t h_mem_1071).2
  let L : transform_compatible N → E N →L[ℂ] E N := fun A => LinearMap.toContinuousLinearMap A.mulVecLin
  let g' : transform_compatible N := Matrix.of fun i j => fderiv ℂ (fun y => g y i j) t v
  have ex : ∀ x, ∃ (c : AnalyticLocalSection n (Z t).M) (p Y : E n → E N), Loc (G' t) (has_deriv_at_matrix_subst d G' t v) ε' (adjoin_generator_comparison Φ c) p Y x ∧
      Loc (G t) (has_deriv_at_matrix_subst d G t v) (ε t) c (fun y => L (g t) (p y)) (fun y => L g' (p y) + L (g t) (Y y)) (Φ x) := fun x => by
    obtain ⟨z, m, e⟩ := integral_realization.lines.2.le ⟨x, rfl⟩
    obtain ⟨Ω, D, O, l, Λ, P, transfer_invariant_valuation_predicate, h_loc_23573, h_mem_716, h_mem_485, l1⟩ := ge n N k d a b J U G' normalized_inverse_invariant_family t h_mem_1071 z m
    obtain ⟨sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, compatible_residue_maps⟩ := transfer_invariant_valuation_predicate.exists_theta_mem_mul_with_smul_identity t h_mem_716 z ⟨m, h_loc_23573⟩ l1
    obtain ⟨A, -, f, -, h⟩ := gc n N k d J G' Ω D O l Λ P transfer_invariant_valuation_predicate ⟨_, sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport⟩
    obtain ⟨c, rfl, -, h⟩ := h t h_mem_716 integral_realization.form _ ε' integral_realization.lines
    have xs : x ∈ c.source := by
      have := (h _ (c.map_target sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport)).2.1
      rw [c.right_inv sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport, compatible_residue_maps, e] at this
      exact integral_realization.lines.1.injective this ▸ c.map_target sum_norm_dbar_sq_eq_zero_of_not_mem_tsupport
    obtain ⟨c, rfl⟩ : ∃ c', adjoin_generator_comparison Φ c' = c := ⟨adjoin_generator_comparison Φ.symm c, OpenPartialHomeomorph.ext _ _ (fun x => by simp [adjoin_generator_comparison]) (fun x => by simp [adjoin_generator_comparison]) (by ext; simp [adjoin_generator_comparison])⟩
    have hc := (integral_realization.integral_of_derivation_valuation_bounds _).2 fun x m => ⟨_, (h x m).2.2⟩
    have nb := transfer_invariant_valuation_predicate.domains_open.2.1.mem_nhds ((adjoin_generator_comparison Φ c).map_source xs)
    have relation_witness_weight := transfer_invariant_valuation_predicate.ana_103 (_, t) ⟨(adjoin_generator_comparison Φ c).map_source xs, h_mem_716⟩
    have coordinate_local_weight : AnalyticAt ℂ (fun y => fderiv ℂ P (y, t) (0, v)) (adjoin_generator_comparison Φ c x) :=
      ((ContinuousLinearMap.apply ℂ (E N) ((0 : E n), v)).analyticAt _).comp (relation_witness_weight.fderiv.comp₂ analyticAt_id analyticAt_const)
    have bounded_bilinear_relation_complexity : ∀ y ∈ (adjoin_generator_comparison Φ c).target, HasDerivAt (fun τ : ℂ => P (y, t + τ • v)) (fderiv ℂ P (y, t) (0, v)) 0 := fun y w =>
      (transfer_invariant_valuation_predicate.ana_103 (y, t) ⟨w, h_mem_716⟩).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ((hasDerivAt_const _ y).prodMk (exists_branched_fibers_and_pullback t v)) (by simp)
    refine ⟨c, fun y => P (y, t), _, ⟨hc, (h x xs).2.2, coordinate_local_weight, mem_of_superset nb fun y w => derivative_along_curve normalized_inverse_invariant_family h_mem_1071 (γ := fun t => P (y, t)) (bounded_bilinear_relation_complexity y w)
      ((mab_100 transfer_invariant_valuation_predicate.domains_open.2.2 h_mem_716 v).mono fun τ o => (transfer_invariant_valuation_predicate.mem y w _ o).1.1)⟩, (hΦ c).1.2 hc, ((hΦ c).2 _ x).1 (h x xs).2.2,
      (((L g').analyticAt _).comp (relation_witness_weight.comp₂ analyticAt_id analyticAt_const)).add (((L (g t)).analyticAt _).comp coordinate_local_weight), mem_of_superset nb fun y w =>
        derivative_along_curve pro_100 h_mem_1071 (γ := fun t => g t *ᵥ P (y, t)) (hasDerivAt_pi.2 fun i => ?_) ((mab_100 transfer_invariant_valuation_predicate.domains_open.2.2 h_mem_716 v).mono fun τ o => ((hg _ (h_mem_485 o)).2 _).1 (transfer_invariant_valuation_predicate.mem y w _ o).1.1)⟩
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (det_linear_evaluations_eq_det_mul_det (integral_projection_criterion i j t h_mem_1071).differentiableAt v).fun_mul (hasDerivAt_pi.1 (bounded_bilinear_relation_complexity y w) j)).congr_deriv ?_
    simp only [zero_smul, add_zero, Finset.sum_add_distrib]
    rfl
  obtain ⟨μ₀, valuation_det_le_of_span, l⟩ := matrix_specialization_of_nonzero_coord fs pt co integral_realization.form hv' (fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨_, p, Y, h.1⟩) (L := L (g t))
    (Matrix.mulVec_injective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit (hg t h_mem_1071).1))) (L g')
  exact ⟨Φ, μ₀, valuation_div_two_le, sc, fun x => (ex x).elim fun c ⟨p, Y, h⟩ => ⟨c, _, wed_100.2.2 c _ _ _ h.2, l _ p Y x h.1⟩, valuation_det_le_of_span⟩
end ProjectiveVarieties_1.centralizes_rational_vector
