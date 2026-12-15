import P.WedgeDerivativePullbackSmul_M39739
import P.FieldRangeLeOfRatiosGenerate_M81546
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology SmoothHypersurfaces_1
open Matrix hiding vec
namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem differentiability_of_analytic_continuity_1 : AnalyticContinuityHypotheses → log_deriv_pullback_differential_condition → eventually_trace_mul_ne_zero := by
  intro o pa σ J J' _ _ D ok p U G G' P commuting_span_involution_bound s O hs Φ sub hΦ mv
  refine ContinuousEvaluation.addition_formula_derivatives (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [matrix_family_bilinear_form] at h
    have exi_122 : b ≠ 0 := by
      rintro rfl
      simp [matrix_family_bilinear_form] at h
    exact (((o.PolynomialReduction_3 σ.N J (G s) a).2.2.2.1 a0).2.2 b exi_122).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (commuting_span_involution_bound.patch s (sub hs)).homogeneous_system_of_integral_extension ℂ (RingHom.id ℂ) x ((o.PolynomialReduction_3 _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P commuting_span_involution_bound s (sub hs) x β
    refine ⟨fun i q => (P q.2).field_range_le_of_ratios_generate (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.PolynomialReduction_3 σ.N J (G s) _).2.2.2.1 ((o.PolynomialReduction_3 _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.spanning_family_vanishing_criterion _ _ _ _ _ _ _ U G' commuting_span_involution_bound.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (commuting_span_involution_bound.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end ProjectiveVarieties_1.centralizes_rational_vector
