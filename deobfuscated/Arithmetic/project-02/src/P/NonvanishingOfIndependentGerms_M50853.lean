import P.LevelBoundOfFreeFamily_M23703
import P.SiegelFamilyMonicEstimate_M57324

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace LocalFunctionBounds

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n}

private theorem nonvanishing_of_independent_germs (sh : extend_family_off_zero_locus) (hU : U.radial_contraction_and_connected) {f : Fin n → X → ℂ} {h g : X → ℂ}
    (hf : ∀ i, U.DifferentiablePointGerm (f i)) (hh : U.DifferentiablePointGerm h) (hg : U.DifferentiablePointGerm g) (hg₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hi : U.Indep f h)
    {q : MvPolynomial (Fin n) ℂ} (hq : q ≠ 0) :
    ∃ x ∈ U.Ω, h x ≠ 0 ∧ g x ≠ 0 ∧ MvPolynomial.eval (fun i => f i x / h x) q ≠ 0 := by
  obtain ⟨-, -, -, -, -, hc, hd, -⟩ := sh n X U hU.1
  obtain ⟨x, hx, hhx, h_loc_6467⟩ := hi q hq
  have h1 : ContinuousWithinAt (fun y => MvPolynomial.eval (fun i => f i y / h y) q) U.Ω x :=
    (differentiable_mv_polynomial_eval q).continuous.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_pi.2 fun i => (hc _ (hf i) x hx).div (hc _ hh x hx) hhx)
  have h2 := eventually_nhdsWithin_iff.1 (((hc _ hh x hx).eventually (isOpen_ne.mem_nhds hhx)).and
    (h1.eventually (isOpen_ne.mem_nhds h_loc_6467)))
  obtain ⟨y, hy, hy'⟩ :=
    ((mem_closure_iff_frequently.1 ((hd hU.2.isPreconnected g hg hg₀).1 hx)).and_eventually h2).exists
  exact ⟨y, hy.1, (hy' hy.1).1, hy.2, (hy' hy.1).2⟩

end LocalFunctionBounds

open LocalFunctionBounds in
theorem absolute_value_valuation_condition_4 : valuation_norm_compatibility := by
  intro sh bifiltration_and_deriv_compatibility_of_over n X _ U h hU hh
  refine ⟨fun f hf => elliptic_polynomial_vanishing sh bifiltration_and_deriv_compatibility_of_over hU hh hf, fun f g g' hf hi hg hg' hg₀ => ?_⟩
  have h_linIndep_45 := elliptic_polynomial_vanishing sh bifiltration_and_deriv_compatibility_of_over hU (admissible_mul_discriminant hh hg')
    (f := Fin.cons (fun x => g x * h x) fun i x => f i x * g' x)
    (Fin.cases (admissible_mul_discriminant hg hh) fun i => admissible_mul_discriminant (hf i) hg')
  simp only [BoundaryClosedFlags.Indep, not_forall, not_exists, not_and, not_not] at h_linIndep_45
  obtain ⟨Q, hQ, hz⟩ := h_linIndep_45
  obtain ⟨P, hP, y, hy⟩ := siegel_family_monic_estimate (Y := {x // x ∈ U.Ω ∧ h x ≠ 0 ∧ g' x ≠ 0})
    (fun y i => f i y / h y) (fun y => g y / g' y) (fun q hq => by
      obtain ⟨x, hx, h1, h2, h3⟩ := nonvanishing_of_independent_germs sh hU (fun i => (hf i).1) hh.1 hg'.1 hg₀ hi hq
      exact ⟨⟨x, hx, h1, h2⟩, h3⟩) hQ (by
      rintro ⟨x, hx, h1, h2⟩
      refine Eq.trans (congrArg (MvPolynomial.eval · Q) (funext fun i => ?_)) (hz x hx (mul_ne_zero h1 h2))
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        field_simp
      · simp only [Fin.cons_succ]
        field_simp)
  exact ⟨P, fun x hx h1 h2 => hP ⟨x, hx, h1, h2⟩, y, y.2.1, y.2.2.1, y.2.2.2, hy⟩

end w_arith.PolynomialLinearAlgebra_1.GeneratedSubspace
