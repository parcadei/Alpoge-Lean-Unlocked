import P.HomogeneousEliminationData_M21129
import P.PolynomialExpressionBoundMapOfMonomial_M35196
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector.AnalyticCoordinates_3
variable {n N d k : ℕ} {J : Type}
section
variable {Z : CompactChartedSpace n} {G ξ : J → GeneratedDegreeBound N} {ε : Z.M → transform_compatible N} {κ : Z.M → ℝ → transform_compatible N} {c c' : AnalyticLocalSection n Z.M} {W W' : E n → E n} {p Y p' Y' : E n → E N} {x : Z.M}

def IsHypersurfacePresentation (G ξ : J → GeneratedDegreeBound N) (ε : Z.M → transform_compatible N) (κ : Z.M → ℝ → transform_compatible N) (c : AnalyticLocalSection n Z.M) (W : E n → E n) (p Y : E n → E N) (x : Z.M) : Prop := Loc G ξ ε c p Y x ∧
  ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ W y ∧ ∃ γ : ℝ → E N, γ 0 = p y ∧ HasDerivAt γ (Y y + fderiv ℂ p y (W y)) 0 ∧ ∀ᶠ τ in 𝓝 (0 : ℝ), proj_comp_smul_add (γ τ) = κ (c.symm y) τ

theorem exists_finite_valuation_neighborhood (pt : analytic_regularity_condition_7) (h : IsHypersurfacePresentation G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), IsHypersurfacePresentation G ξ ε κ c W p Y (c.symm y) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  filter_upwards [((pt n N 0 J Z.M G ε c c p p x).1 h2).2, h3.eventually_analyticAt, h4.eventually_nhds, h5.eventually_nhds, c.eventually_right_inverse' h2.1] with y a1 a2 a3 le_one_sub_inv_mul e
  refine ⟨⟨h1, a1, ?_, ?_⟩, ?_⟩ <;> rw [e]
  exacts [a2, a3, le_one_sub_inv_mul]

theorem eventually_hypersurface_presentation (pt : analytic_regularity_condition_7) (h : IsHypersurfacePresentation G ξ ε κ c W p Y x) : ∀ᶠ x' in 𝓝 x, IsHypersurfacePresentation G ξ ε κ c W p Y x' := by
  filter_upwards [(c.continuousAt h.1.2.1.1).eventually (exists_finite_valuation_neighborhood pt h), c.eventually_left_inverse h.1.2.1.1] with z a e
  rwa [e] at a

theorem cont_diff_at_smul_fderiv_apply (fl : elimination_analytic_regularity) (h : IsHypersurfacePresentation G ξ ε κ c W p Y x) : ∀ᶠ y in 𝓝 (c x), ContDiffAt ℝ ∞ (eval_and_directional_vanish_of_mem_span p Y) y := by
  filter_upwards [h.1.2.1.2, h.1.2.2.1.eventually_analyticAt] with y a b
  exact (fl n N p Y y a.1).2.2.2.2.2.1 (b.contDiffAt.restrict_scalars ℝ)

theorem valuation_bound_weighted_family (fl : elimination_analytic_regularity) {y : E n} (i : parametrized_analytic_family_condition p y) (w : E n) : eval_and_directional_vanish_of_mem_span p (fun _ => Y y + fderiv ℂ p y w) y = w + eval_and_directional_vanish_of_mem_span p Y y := by
  refine ((fl n N p _ y i).2.2.2.2.1 _).2 fun u => ?_
  have e : Y y + fderiv ℂ p y w - fderiv ℂ p y (w + eval_and_directional_vanish_of_mem_span p Y y) = Y y - fderiv ℂ p y (eval_and_directional_vanish_of_mem_span p Y y) := by
    rw [map_add]
    abel
  exact (congrArg (analytic_pairing_at (p y) · (fderiv ℂ p y u)) e).trans (((fl n N p Y y i).2.2.2.2.1 _).1 rfl u)

theorem comparison_of_fixed_algebraics (fl : elimination_analytic_regularity) (pt : analytic_regularity_condition_7) (h : IsHypersurfacePresentation G ξ ε κ c W p Y x) (h' : IsHypersurfacePresentation G ξ ε κ c' W' p' Y' x) :
    (W' + eval_and_directional_vanish_of_mem_span p' Y') (c' x) = trdeg_of_independent_coordinate_polynomials c c' (c x) ((W + eval_and_directional_vanish_of_mem_span p Y) (c x)) := by
  obtain ⟨-, a, s, uniform_bound_self_adjoint_integral_matrix, hs⟩ := (pt n N 0 J Z.M G ε c c' p p' x).2 ((pt n N 0 J Z.M G ε c c p p x).1 h.1.2.1).1 ((pt n N 0 J Z.M G ε c' c' p' p' x).1 h'.1.2.1).1
  have l := c.left_inv h.1.2.1.1
  have l' := c'.left_inv h'.1.2.1.1
  have i := h.1.2.1.2.self_of_nhds
  have i' := h'.1.2.1.2.self_of_nhds
  obtain ⟨-, γ, symmetric_shear_conjugation, g1, g2⟩ := h.2.self_of_nhds
  obtain ⟨-, γ', h_loc_15360, backward_orbit_level_compatibility, h_loc_24544⟩ := h'.2.self_of_nhds
  rw [l] at g2
  rw [l'] at h_loc_24544
  have z := hs.self_of_nhds.2
  rw [l] at z
  obtain ⟨b, hb⟩ := proportional_of_torsion (s := s (c x)) g1 backward_orbit_level_compatibility (h_loc_15360.trans_ne i'.2.1.1) (by rw [symmetric_shear_conjugation, h_loc_15360, z])
    ((g2.and h_loc_24544).mono fun τ u i j => congrFun (congrFun (u.1.trans u.2.symm) i) j)
  have e : (c' ∘ c.symm) (c x) = c' x := congrArg c' l
  have := ((fl n N p (fun _ => Y (c x) + fderiv ℂ p (c x) (W (c x))) (c x) i.1).2.2.2.2.2.2.2 p' (fun _ => Y' (c' x) + fderiv ℂ p' (c' x) (W' (c' x))) (c' ∘ c.symm) s b
    (by rw [e]; exact i'.1) a uniform_bound_self_adjoint_integral_matrix (hs.mono fun _ u => u.2)).2 (hb.trans (by rw [symmetric_shear_conjugation]))
  rw [e, valuation_bound_weighted_family fl i.1, valuation_bound_weighted_family fl i'.1] at this
  exact this

theorem residue_basis_lifts_add_1 {μ ν : Z.M → E n →L[ℝ] E n} (h : ResidueBasisLifts μ c W x) (h' : ResidueBasisLifts ν c W' x) : ResidueBasisLifts (μ + ν) c (W + W') x := by
  refine ⟨h.1, h.2.1, (h.2.2.and h'.2.2).mono fun y ⟨a, b⟩ => ⟨a.1.add b.1, ?_⟩⟩
  have e : local_linear_field (μ + ν) c y = local_linear_field μ c y + local_linear_field ν c y := by
    simp only [local_linear_field, Pi.add_apply, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have u : ∀ X Y : E n →L[ℝ] E n, dist_le_of_approximates_linear (X + Y) = dist_le_of_approximates_linear X + dist_le_of_approximates_linear Y := fun X Y => conjugate_projection_add _ X Y
  rw [e, fderiv_add (a.1.differentiableAt (by simp)) (b.1.differentiableAt (by simp)), u, u, a.2, b.2]

theorem flat_bound_of_surjective_tests (fl : elimination_analytic_regularity) (pt : analytic_regularity_condition_7) (co : elimination_derivative_condition) (κ : Z.M → ℝ → transform_compatible N) {μ₀ : Z.M → E n →L[ℝ] E n} (h₀ : bounded_algebraic_relation (n := n) d G ξ ε μ₀) :
    ∃ μ' : Z.M → E n →L[ℝ] E n, (∀ c W p Y x, IsHypersurfacePresentation G ξ ε κ c W p Y x → ResidueBasisLifts μ' c W x) ∧
      ((∀ x, ∃ c W p Y, IsHypersurfacePresentation G ξ ε κ c W p Y x) → ∀ μ, bounded_algebraic_relation (n := n) d G ξ ε μ → continuous_linear_family_condition (μ' - μ)) := by
  obtain ⟨c1, c2⟩ := co n Z (fun c U x => ∃ W p Y, IsHypersurfacePresentation G ξ ε κ c W p Y x ∧ U = W + eval_and_directional_vanish_of_mem_span p Y) (by
    rintro c _ x ⟨W, p, Y, h, rfl⟩
    refine ⟨h.1.1, h.1.2.1.1, ?_⟩
    filter_upwards [h.2, cont_diff_at_smul_fderiv_apply fl h, exists_finite_valuation_neighborhood pt h] with y a b e
    exact ⟨a.1.add b, W, p, Y, e, rfl⟩)
  obtain ⟨ν, hν⟩ := c1 (by
    rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    have z : ∀ᶠ y in 𝓝 (c x), (W' + eval_and_directional_vanish_of_mem_span p' Y') (c' (c.symm y)) - trdeg_of_independent_coordinate_polynomials c c' y ((W + eval_and_directional_vanish_of_mem_span p Y) y) = 0 := by
      filter_upwards [exists_finite_valuation_neighborhood pt h, (c.tendsto_symm h.1.2.1.1).eventually (eventually_hypersurface_presentation pt h'), c.eventually_right_inverse' h.1.2.1.1] with y a b e
      have := comparison_of_fixed_algebraics fl pt a b
      rw [e] at this
      exact sub_eq_zero.2 this
    exact z.eventually_nhds.mono fun y a => (differentiableAt_const (0 : E n)).congr_of_eventuallyEq a)
  have l : ∀ c W p Y x, IsHypersurfacePresentation G ξ ε κ c W p Y x → ResidueBasisLifts (μ₀ + ν) c W x := fun c W p Y x h => by
    have := residue_basis_lifts_add_1 (h₀.2.2 c p Y x h.1) (hν c _ x ⟨W, p, Y, h, rfl⟩)
    rwa [show -eval_and_directional_vanish_of_mem_span p Y + (W + eval_and_directional_vanish_of_mem_span p Y) = W by abel] at this
  refine ⟨μ₀ + ν, l, fun a μ h => c2 ?_ _ _ fun x => ?_⟩
  · rintro c _ c' _ x ⟨W, p, Y, h, rfl⟩ ⟨W', p', Y', h', rfl⟩
    exact comparison_of_fixed_algebraics fl pt h h'
  · obtain ⟨c, W, p, Y, b⟩ := a x
    exact ⟨c, W, _, l c W p Y x b, h.2.2 c p Y x b.1, W, p, Y, b, sub_neg_eq_add _ _⟩
end

variable {G : E k → J → GeneratedDegreeBound N} {O : Set (E k)} {Z : E k → CompactChartedSpace n} {ε : ∀ t, (Z t).M → transform_compatible N} {s : E k} {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {D : Set (E n × E k)}
  {c₀ : AnalyticLocalSection n (Z s).M} {c : ∀ t : O, AnalyticLocalSection n (Z t).M} {φ : E n × E k → E n} {P : E n × E k → E N}

def commuting_span_involution_bound (ε : ∀ t, (Z t).M → transform_compatible N) (Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M) (t : O) (v : E k) (x : (Z t).M) (τ : ℝ) : transform_compatible N :=
  if h : t.1 + τ • v ∈ O then ε (t.1 + τ • v) (Φ ⟨_, h⟩ ((Φ t).symm x)) else 0

theorem exists_limit_polynomial_system (m : LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P) (t : O) (v : E k) {ξ : J → GeneratedDegreeBound N} {y : E n} (hy : (y, t.1) ∈ D)
    (l : Loc (G t) ξ (ε t) (c t) (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y))) : ∃ W,
      IsHypersurfacePresentation (G t) ξ (ε t) (commuting_span_involution_bound ε Φ t v) (c t) W (fun y => P (y, t)) (fun y => fderiv ℂ P (y, t) (0, v)) (Φ t (c₀.symm y)) ∧
        fderiv ℝ W (φ (y, t)) ∘L fderiv ℝ (fun y' => φ (y', t)) y = fderiv ℝ (fun y' => fderiv ℝ φ (y', t) (0, v)) y := by
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph (E n) (E n), ∀ y, (y, t.1) ∈ D → y ∈ e.source ∧ e y = φ (y, t) ∧ 0 < (fderiv ℝ (fun y => φ (y, t)) y).det :=
    ⟨c₀.symm.trans ((Φ t).toOpenPartialHomeomorph.trans (c t)), fun y a => ⟨⟨(m.sub a).1, trivial, (m.eq t y a).2.1.1⟩, (m.eq t y a).1, m.det _ a⟩⟩
  obtain ⟨ist_101, ite_101⟩ := exi_104 m.isOpen m.smooth hy e he v
  refine ⟨_, ⟨l, ?_⟩, ite_101⟩
  rw [(m.eq t y hy).1]
  refine ist_101.mono ?_
  rintro _ ⟨z, a, rfl⟩
  have u : e.symm (φ (z, t)) = z := by rw [← (he z a).2.1, e.left_inv (he z a).1]
  refine ⟨exists_bounded_integral_denominator m.isOpen m.smooth a e he v, fun τ => P (φ (z, t.1 + τ • v), t.1 + τ • v), by simp, ?_, (eval_eval_rename m.isOpen a v).mono fun τ b => ?_⟩
  · simp only [u]
    exact has_deriv_at_analytic_curve m.isOpen m.smooth a (m.eq t z a).2.2.2.1 v
  · have o : t.1 + τ • v ∈ O := (m.sub b).2
    have q := m.eq ⟨_, o⟩ z b
    have r := q.2.1.2.self_of_nhds.2.2.1
    rw [(c ⟨_, o⟩).left_inv q.2.1.1, q.1] at r
    rw [commuting_span_involution_bound, dif_pos o, ← (m.eq t z a).1, (c t).left_inv (m.eq t z a).2.1.1, Homeomorph.symm_apply_apply]
    exact r
end AnalyticCoordinates_3

open AnalyticCoordinates_3 in
theorem differential_condition_of_analytic_bounds : elimination_analytic_regularity → analytic_regularity_condition_7 → elimination_derivative_condition → weighted_evaluation_condition → exists_local_family_trivialization → chart_compatibility_of_local_smoothness → exists_local_linear_family_correction := by
  intro fl pt co eigenvalue_valuation_eq_of_integral_left_mul mul_idempotent_both cl n N k d a b J _ U G Z ε pro_100 pj s hs
  obtain ⟨O, h_loc_24446, scheme_over_field, h_mem_485, Φ, mv⟩ := mul_idempotent_both n N k d a b J U G Z ε pro_100 pj s hs
  have vr := eigenvalue_valuation_eq_of_integral_left_mul.2 n N k d a b J U G Z ε pro_100 pj
  have adjoin_bound_of_polynomial_relation := fun D c₀ c φ P (m : LocalFamilyTrivialization G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => exists_limit_polynomial_system m t v hy ((vr t (h_mem_485 t.2) v).2 (c t) P _ (m.integral_of_derivation_valuation_bounds t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, IsHypersurfacePresentation (G t) (has_deriv_at_matrix_subst d G t v) (ε t) (commuting_span_involution_bound ε Φ ⟨t, h⟩ v) c W p Y x → ResidueBasisLifts μ' c W x) ∧
      ∀ μ, bounded_algebraic_relation (n := n) d (G t) (has_deriv_at_matrix_subst d G t v) (ε t) μ → continuous_linear_family_condition (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (h_mem_485 h) v).1
      obtain ⟨μ', u, w⟩ := flat_bound_of_surjective_tests fl pt co (commuting_span_involution_bound ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, witt_polynomial_substitution⟩ := mv x t h
      obtain ⟨W, e, -⟩ := adjoin_bound_of_polynomial_relation D c₀ c φ P m ⟨t, h⟩ v _ witt_polynomial_substitution
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨O, scheme_over_field, h_mem_485, Φ, μ', ⟨h_loc_24446, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_mem_485 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, witt_polynomial_substitution⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.differential_at_center, m.integral_of_derivation_valuation_bounds, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => analytic_pairing_at (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, witt_polynomial_substitution⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => fubini_study_form_identity m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) analytic_pairing_at (fun _ _ _ => rfl) _ _
    · have := ((pj t (h_mem_485 t.2)).metric _ _ _ (m.integral_of_derivation_valuation_bounds t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [exists_local_analytic_test, exists_polynomial_eval_sum_det, exists_bounded_integral_realization (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := adjoin_bound_of_polynomial_relation D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, witt_polynomial_substitution⟩ := mv x t t.2
    have q := m.eq t _ witt_polynomial_substitution
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.differential_at_center, m.integral_of_derivation_valuation_bounds t, q.2.2.1, q.2.1, ?_, (flat_step_of_bounded_projectors m.isOpen witt_polynomial_substitution).mono fun y a => analytic_reduction_of_algebraic_bounds m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end ProjectiveVarieties_1.centralizes_rational_vector
