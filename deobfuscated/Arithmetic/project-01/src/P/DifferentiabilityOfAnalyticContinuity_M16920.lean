import P.WedgeDerivativePullbackSmul_M39739
import P.PolynomialExpressionBoundMapOfMonomial_M35196

set_option autoImplicit false

noncomputable section

open Filter Topology MvPolynomial SmoothHypersurfaces_1
open scoped ContDiff

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem differentiability_of_analytic_continuity : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → local_section_representation_under_presentation := by
  intro o pa σ J J' _ _ D hD p U G G' P hc s O Φ A c₀ c φ Q hO hm q hq
  have h_mem_716 : ∀ q ∈ A, q.2 ∈ O := fun q hq => (hm.sub hq).2
  have aQ : ∀ q ∈ A, AnalyticAt ℂ Q (φ q, q.2) := fun q hq => (hm.eq ⟨q.2, h_mem_716 q hq⟩ q.1 hq).2.2.2.1
  have differential_coefficient_eval : Q (φ q, q.2) ∈ con_100 (G' q.2) := (hm.eq ⟨q.2, h_mem_716 q hq⟩ q.1 hq).2.2.2.2.1.self_of_nhds
  obtain ⟨β, hβ⟩ := ((hc.patch q.2 (hO (h_mem_716 q hq))).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) _ ((o.PolynomialReduction_3 _ _ (G' q.2) _).1.2 differential_coefficient_eval)).1
  have h_mem_2181 : ∀ q ∈ A, ContDiffAt ℝ ∞ (fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q := fun q hq =>
    (hm.smooth.contDiffAt (hm.isOpen.mem_nhds hq)).prodMk contDiffAt_snd
  have relation_witness_weight : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (φ q, q.2) := fun q hq =>
    (aQ q hq).prod analyticAt_snd
  have padic_series_coeff : ∀ q ∈ A, AnalyticAt ℂ (fun z : E (σ.r * σ.n) × E p => eval (Q z) ((P z.2).h β)) (φ q, q.2) := fun q hq =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => (Q z, z.2)) (x := (φ q, q.2))
      (pa σ J J' p U G G' P hc q.2 (hO (h_mem_716 q hq)) (Q (φ q, q.2)) β).1 (relation_witness_weight q hq)
  have ch : ContinuousOn (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) A := fun q hq =>
    (ContinuousAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) (x := q) (padic_series_coeff q hq).continuousAt
      (h_mem_2181 q hq).continuousAt).continuousWithinAt
  let W : E (σ.r * σ.n) × E p → Fin σ.r × Fin σ.n → E σ.N' := fun z a => fderiv ℂ Q z (Pi.single (finProdFinEquiv a) 1, 0)
  let H : E (σ.r * σ.n) × E p → ℂ := fun z => (P z.2).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (Q z) (W z)
  have scale_by_seven_fifths : ∀ q ∈ A, AnalyticAt ℂ W (φ q, q.2) := fun q hq => AnalyticAt.pi fun a =>
    ((ContinuousLinearMap.apply ℂ (E σ.N') ((Pi.single (finProdFinEquiv a) 1, 0) : E (σ.r * σ.n) × E p)).analyticAt _).comp
      (aQ q hq).fderiv
  have aH : ∀ q ∈ A, eval (Q (φ q, q.2)) ((P q.2).h β) ≠ 0 → AnalyticAt ℂ H (φ q, q.2) := fun q hq h0 =>
    AnalyticAt.comp (f := fun z : E (σ.r * σ.n) × E p => ((Q z, z.2), W z)) (x := (φ q, q.2))
      (((pa σ J J' p U G G' P hc q.2 (hO (h_mem_716 q hq)) (Q (φ q, q.2)) β).2.2 h0).2 (W (φ q, q.2))) ((relation_witness_weight q hq).prod (scale_by_seven_fifths q hq))
  refine ⟨A ∩ (fun q : E (σ.r * σ.n) × E p => eval (Q (φ q, q.2)) ((P q.2).h β)) ⁻¹' {0}ᶜ,
    ch.isOpen_inter_preimage hm.isOpen isOpen_compl_singleton, ⟨hq, hβ⟩, Set.inter_subset_left,
    fun q => H (φ q, q.2), fun q hq => ?_, fun q hq => ?_, fun t y hy => ?_⟩
  · have h1 : ContDiffAt ℝ ∞ H (φ q, q.2) := ((aH q hq.1 hq.2).contDiffAt (n := ∞)).restrict_scalars ℝ
    exact (ContDiffAt.comp (f := fun q : E (σ.r * σ.n) × E p => (φ q, q.2)) q h1 (h_mem_2181 q hq.1)).contDiffWithinAt
  · exact DifferentiableAt.comp (f := fun t : E p => (φ (q.1, t), t)) q.2 (aH q hq.1 hq.2).differentiableAt
      ((hm.holo q hq.1).prodMk differentiableAt_id)
  · obtain ⟨e1, e2, -, spe_100, -⟩ := hm.eq t y hy.1
    have top := ((hD (G' t) (o.spanning_family_vanishing_criterion _ _ _ _ _ _ J' U G' hc.top t (hO t.2))).2.2 (G t) (P t) (hc.patch t (hO t.2))).1.2
    have k : ∀ z, c t (Φ t (c₀.symm y)) = z → eval (Q (z, t)) ((P t).h β) ≠ 0 → local_section_value_1 (D.Ω (G' t) (P t)) (c t) z =
        (P t).gram_form_eq_quadratic_of_sum (RingHom.id ℂ) β (Q (z, t)) (exists_homogeneous_of_bounded_polynomial (fun y' => Q (y', t)) z) := by
      rintro _ rfl h0
      exact top (c t) (fun y' => Q (y', t)) _ β (hm.integral_of_derivation_valuation_bounds t) e2 h0
    refine (k _ e1 hy.2).trans ?_
    have finite_prime_condition_of_max_valuation_diff : exists_homogeneous_of_bounded_polynomial (fun y' => Q (y', t)) (φ (y, t)) = W (φ (y, t), t) := funext fun a => AnalyticCoordinates_3.exists_bounded_integral_realization spe_100 _
    rw [finite_prime_condition_of_max_valuation_diff]

end ProjectiveVarieties_1.centralizes_rational_vector
