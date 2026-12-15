import P.Bounded_M94421

noncomputable section
namespace w_arith.UniformTestBounds.separates_subsets
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential
open SmoothCurve_1 SmoothCurve_1.witt_homogeneous_certificate SmoothCurve_1.CyclicInvariantDivisor

open Polynomial in
theorem field_condition_of_polynomial_hypotheses (_ : PolynomialAbsoluteValueHypotheses) : local_valuation_condition_49 := by
  intro 𝒰 E _ K _ e he hE
  refine IsAlgClosed.of_exists_root K fun p hp hi => ?_
  obtain ⟨r, rfl, d, m⟩ := lifts_and_natDegree_eq_and_monic (f := e) (p := p)
    ((lifts_iff_coeff_lifts _).2 fun n => he.1 _) hp
  have : ∀ k, ∃ x, (r.map (Pi.evalRingHom E k)).IsRoot x := fun k => IsAlgClosed.exists_root _ (by
    rw [m.degree_map, degree_eq_natDegree m.ne_zero, d]
    exact_mod_cast hi.natDegree_pos.ne')
  choose x hx using this
  refine ⟨e x, ?_⟩
  have : r.eval x = 0 := funext fun k => by
    have := hx k
    rwa [IsRoot.def, show x k = Pi.evalRingHom E k x from rfl, eval_map_apply] at this
  rw [eval_map_apply, this, map_zero]

end w_arith.UniformTestBounds.separates_subsets
