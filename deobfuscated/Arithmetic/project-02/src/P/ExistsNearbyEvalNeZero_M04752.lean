import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Topology.Algebra.Polynomial

namespace w_arith.Hyperbolic_1.PolynomialIntegration_3

theorem exists_nearby_eval_ne_zero {s : ℕ} {N : MvPolynomial (Fin s) ℂ} (hN : N ≠ 0)
    {c : Fin s → ℂ} {U : Set (Fin s → ℂ)} (hU : U ∈ nhds c) :
    ∃ y ∈ U, MvPolynomial.eval y N ≠ 0 := by
  by_contra! h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  refine hN (MvPolynomial.funext_set (fun i ↦ Metric.ball (c i) ε)
    (fun i ↦ infinite_of_mem_nhds (c i) (Metric.ball_mem_nhds (c i) hε)) fun x hx ↦ ?_)
  rw [map_zero]
  exact h x (hball (by rwa [ball_pi c hε]))

end w_arith.Hyperbolic_1.PolynomialIntegration_3
