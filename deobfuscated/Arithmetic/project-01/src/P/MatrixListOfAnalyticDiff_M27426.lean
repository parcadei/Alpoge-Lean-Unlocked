import P.WedgeDerivativePullbackSmul_M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector
namespace ProjectiveVarieties_1.centralizes_rational_vector
theorem matrix_list_of_analytic_diff : AnalyticContinuityHypotheses → log_deriv_pullback_derivative_condition → log_deriv_analytic_derivative_condition := by
  intro o mv σ J J' _ _ D hD p U G G' P hc s hs
  have h := fun t ht => hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ 0 0 J' U G' hc.top t ht)
  have pj : ∀ t ∈ U, HomogeneousMetricData σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht => (h t ht).1
  obtain ⟨O, scheme_over_field, h_mem_485, Φ, μ', mt, triangle_defect, -⟩ := mv σ J J' D hD p U G G' P hc s hs
  obtain ⟨rk, hig⟩ := o.SmoothCoordinates _ _ D.𝒢 (D.Z (G' s)) (D.K (G' s)) (E p) O (fun t => D.Z (G' t)) (fun t => D.K (G' t)) Φ μ' _ mt
  generalize (D.K (G' s)).exi_111 = r at rk
  classical
  choose β' ι ι' hβ' using fun t (ht : t ∈ O) => (h t (h_mem_485 ht)).2.1 r (rk t ht).1
  obtain ⟨β, e0⟩ : ∃ β : ∀ t, Fin r → Completion (D.K (G' t)).S, ∀ t ht, β' t ht = β t :=
    ⟨fun t => if ht : t ∈ O then β' t ht else 0, fun t ht => (dif_pos ht).symm⟩
  simp only [e0] at hβ'
  obtain ⟨θ', e, hi⟩ := hig r β fun t ht => (hβ' t ht).1
  refine ⟨r, O, θ', fun t => co (β t) ((D.K (G' t)).top (D.Ω (G' t) (P t))), scheme_over_field, ⟨hi.isOpen, hi.comm, hi.nil, hi.transfer_invariant_valuation_predicate,
    fun t ht => ?_⟩, fun t ht => ?_⟩
  · obtain ⟨C, A, Y, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := hi.frame t ht
    exact ⟨C, A, Y, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, fun x m => iterate_ack_le_higher_ack x ⟨_, rfl, m⟩⟩
  obtain ⟨fr, h1, h2⟩ := hβ' t ht
  choose μ hμ using fun v => (o.box_residue.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj t (h_mem_485 ht) v).1
  have key : ∀ v, θ' t v = completion_tuple (β t) ((D.K (G' t)).translated_coordinate_estimate (μ v)) := fun v => (e t ht v).trans
    ((o.analytic_subfield_condition _ _ D.𝒢 _ (D.K (G' t)) r (β t) fr _ (μ v) ((rk t ht).2 v)
      ((o.box_residue.1 _ _ _ J' _ _ _ _ (pj t (h_mem_485 ht))).2.2 _ (hμ v)).1).2.1 (triangle_defect t ht v _ (hμ v)))
  refine ⟨(rk t ht).1, fun v => ?_, ι' t ht, fun j v => (h2 (P t) j _ (fun i => μ (v i)) fun i => hμ (v i)).trans ?_⟩
  · rw [exists_rational_intertwiner_of_weight_vanishing, h1 _ _ (hμ v), ← key, norm_smul, LinearIsometry.norm_map, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    rcases r with _ | r
    · rw [Subsingleton.elim (θ' t v) 0, map_zero, norm_zero, mul_zero, mul_zero]
    · rw [mul_inv_cancel_left₀ (by positivity)]
  · rw [funext fun i => key (v i), ProjectiveImageCriterion.exists_multiple_of_eigenvalue_mem, List.map_ofFn]
    rfl

end ProjectiveVarieties_1.centralizes_rational_vector
