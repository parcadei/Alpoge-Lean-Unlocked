import P.SumPullbackEqOfBilinearFormEq_M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure AnalyticGroupCoordinatesAtOne (φ f : B) (b : Fin k → B) (u : GaloisEquivariantPlaneData k d) (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop where
  pos : 0 < k
  basis : Dua_100 φ b
  finite : ∀ T, (homogeneous_system_of_integral_extension φ T).Finite
  cofinite : ∀ᶠ T in cofinite, (u.F T).Separable
  monic : ∀ T, (u.F T).Monic
  natDegree : ∀ T, (u.F T).natDegree = k
  bijOn : ∀ T, (u.F T).Separable → BijOn (fun w => w f) (homogeneous_system_of_integral_extension φ T) ((u.F T).rootSet ℂ)
  point : ∀ z ∈ u.has_100 univ, x z φ = z.1 ∧ x z f = z.2

def plane_polynomial_condition (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ) : Prop :=
  ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 ↔ (u.F (ξ 0)).Separable

def plane_parametrization_condition (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ) (h : ℂ × ℂ → ℂ) : Prop :=
  (exists_bounded_integer_arrays u Δ).is_differentiable_function h ∧ ∀ β : ℂ, ∃ r > 0, ∃ M, ∀ z ∈ u.has_100 (ball β r), ‖h z‖ ≤ M

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
