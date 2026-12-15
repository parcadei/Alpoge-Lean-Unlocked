import P.BoundedLatticePairsOfMem_M20449
import P.IsHypersurfacePresentation_M32434
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector

open AnalyticCoordinates_3 in
theorem continuous_polynomial_of_analytic_lattice : AnalyticLatticeHypotheses → linear_family_condition_of_trivialization := by
  intro o n N k d a b J _ U G Z ε pro_100 pj s O Φ h_loc_24446 scheme_over_field h_mem_485 mv
  have fl := o.first_variable_not_mem_ideal
  have pt := o.exists_minor_with_bounded_coordinates_1
  have co := o.dedekind_integrality_condition_5
  have eigenvalue_valuation_eq_of_integral_left_mul := o.box_residue
  have cl := o.IntegralCoordinates_1
  have hs := h_mem_485 scheme_over_field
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
  refine ⟨μ', ⟨h_loc_24446, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (h_mem_485 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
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
