import P.WeightedSumOnCountFibre_M36137
import P.IsIntegralOfPrimeLocalTests_M78918

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.IntegralFieldExtensions_4.A
open MvPolynomial
attribute [local instance] MvPolynomial.algebraMvPolynomial

theorem quotient_domain_of_ordered_iso : intermediate_field_valuation_compatibility_1 := fun e => ⟨0, fun R _ _ V x δ 𝔇 d h => ⟨fun B k r i ar A Y a b hy =>
  exists_normal_closure_valuations h AnalyticActionHypotheses fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₀ => by
  rw [complex_scalar_tuple_condition, ← e₀] at i
  obtain ⟨Q, q0, -, definable_formula_exists_arrays, eva_104⟩ := exists_map_of_cone_preserving (integral_mvpoly_mem_range AnalyticActionHypotheses mem_of_integral_1) i
  refine (W.PolynomialDifferentials_4.analytic_action_orthogonality _ _ _ _ _).2 ⟨Q, definable_formula_exists_arrays, fun y m => ?_, fun τ p t z => ?_⟩
  · obtain ⟨χ, c1, c2⟩ := hy y m
    have := congrArg χ.toRingHom eva_104
    rw [Polynomial.aeval_def, Polynomial.hom_eval₂, map_zero, e₀] at this
    rw [← c1, ← c2, ← this]
    congr 1
    exact ringHom_ext (fun a => by simp [automorphy_factor_norm_bounds]) fun i => by simp [automorphy_factor_norm_bounds]
  obtain ⟨χ, c⟩ := ext (Polynomial.aeval r).toRingHom (RingHom.IsIntegral.tower_top Polynomial.C _ fun u => by
    rw [show (Polynomial.aeval r).toRingHom.comp Polynomial.C = algebraMap (MvPolynomial (Fin (e + 1)) ℂ) R from
      RingHom.ext fun a => Polynomial.aeval_C r a]
    exact Algebra.IsIntegral.isIntegral u)
    (Polynomial.eval₂RingHom (eval₂Hom τ.toRingHom p) t) fun P w => by
      obtain ⟨G, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral r) w
      rw [map_mul, ← q0, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_map]
      refine mul_eq_zero_of_left (.trans ?_ z) _
      congr 1
      exact ringHom_ext (fun a => (congrArg (eval₂Hom τ.toRingHom p) (map_C _ a)).trans (by simp; rfl))
        fun i => (congrArg (eval₂Hom τ.toRingHom p) (map_X _ i)).trans (by simp)
  have := ar τ χ fun a => by simpa [e₁] using c (.C (C a))
  rwa [show χ r = t by simpa using c .X, show χ ∘ x = p from funext fun i => by simpa [e₁] using c (.C (X i))] at this,
  fun _ _ => exists_conjugate_integral_order h⟩⟩

end finite_scale_index.IntegralFieldExtensions_4.A
