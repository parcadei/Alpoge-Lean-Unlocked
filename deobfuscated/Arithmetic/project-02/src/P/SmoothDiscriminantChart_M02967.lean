import P.AnalyticGroupCoordinatesAtOne_M52838

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
open Genus_1

variable {B : Subalgebra ℂ ℂ⸨X⸩} {k d : ℕ}

structure SmoothDiscriminantChart (φ f : B) (b : Fin k → B) (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ)
    (x : ℂ × ℂ → B →ₐ[ℂ] ℂ) : Prop extends AnalyticGroupCoordinatesAtOne φ f b u x where
  eventually_transfer_to_alg_closed_fields : (exists_bounded_integer_arrays u Δ).radial_contraction_condition
  binary_witt_polynomials : plane_polynomial_condition u Δ
  regular : ∀ h : ℂ × ℂ → ℂ, (∃ y, ∀ z ∈ u.has_100 univ, h z = x z y) ↔ plane_parametrization_condition u Δ h

structure RamifiedBranchData (u : GaloisEquivariantPlaneData k d) (Δ : MvPolynomial (Fin 1) ℂ) (β : ℂ) {ι : Type} [Fintype ι] (e : ι → ℕ)
    (σ : ι → ℂ → ℂ × ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  index_pos : ∀ i, 0 < e i
  sum : ∑ i, e i = k
  mem : ∀ i, ∀ s ∈ meromorphic_domain (e i) r, σ i s ∈ u.has_100 univ ∧ (σ i s).1 = β + s ^ e i
  unique : ∀ z ∈ u.has_100 (ball β r), ∃! p : ι × ℂ, p.2 ∈ meromorphic_domain (e p.1) r ∧ σ p.1 p.2 = z
  integral_of_derivation_valuation_bounds : ∀ h, (exists_bounded_integer_arrays u Δ).DifferentiablePointGerm h → ∀ i, DifferentiableOn ℂ (h ∘ σ i) (meromorphic_domain (e i) r)

end w_arith.PolynomialLinearAlgebra_1.ArithmeticProducts
