import P.AevalPderivPolynomialAeval_M24923
import P.ExistsLocalEvaluationCharts_M18942

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
open GeneratedSubspace
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

variable {B : Type} {k d : ℕ}

def exists_valuation_adapted_coordinates (ξ : Space_1 2) : Space_1 1 := fun _ => ξ 0

def plane_boundary_flags (U : BoundaryClosedFlags B 1) (u : B → GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 2) ℂ) : BoundaryClosedFlags (B × ℂ × ℂ) 2 :=
  ⟨{z | z.1 ∈ U.Ω ∧ MvPolynomial.eval ![U.p z.1 0, z.2.1] Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2},
    fun z => ![U.p z.1 0, z.2.1], Δ⟩

def boundary_plane_regularity (U : BoundaryClosedFlags B 1) (u : B → GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 2) ℂ) : Prop :=
  ∀ ξ : Space_1 2, MvPolynomial.eval ξ Δ ≠ 0 →
    MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) U.Δ ≠ 0 ∧ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (exists_valuation_adapted_coordinates ξ), ((u x).F (ξ 1)).Separable

theorem project_first_pair (v : Space_1 1) (t : ℂ) : exists_valuation_adapted_coordinates ![v 0, t] = v :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

theorem analytic_at_adapted_coordinates (ξ : Space_1 2) : AnalyticAt ℂ exists_valuation_adapted_coordinates ξ :=
  AnalyticAt.pi fun _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt ξ

theorem continuous_adapted_coordinates : Continuous exists_valuation_adapted_coordinates := continuous_pi fun _ => continuous_apply 0

theorem eval_rename_first (ξ : Space_1 2) (Q : MvPolynomial (Fin 1) ℂ) :
    MvPolynomial.eval ξ (MvPolynomial.rename (fun _ => 0) Q) = MvPolynomial.eval (exists_valuation_adapted_coordinates ξ) Q :=
  MvPolynomial.eval_rename _ _ _

theorem radical_bound_adapted_le (ξ : Space_1 2) : exists_bounded_radical_certificate (exists_valuation_adapted_coordinates ξ) ≤ exists_bounded_radical_certificate ξ := by
  rw [Hyperbolic_1.exists_bounded_radical_certificate, Fin.sum_univ_one]
  exact norm_sq_le_energy ξ 0

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem.AnalyticDifferentiation
