import P.EquivariantRadialContraction_M23568

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

def midpoint_dimension_inequality : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n) (φ B : X → ℝ), U.radial_contraction_and_connected →
  U.IsMeromorphicUnitAtCusp φ → U.SeparatedBasisData B → 2 * dim (U.exists_spanning_families_of_power_bound φ) ≤ dim (U.exists_spanning_families_of_power_bound (φ + B)) + dim (U.exists_spanning_families_of_power_bound (φ - B))

def BoundaryClosedFlags.gram_form_eq_quadratic_of_sum {X : Type} {n : ℕ} (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1)) (x : X) : ℂ :=
  U.p x 0 - (a 0 + ∑ i : Fin n, a i.succ * U.p x i.succ)

def slice_division_and_infinite_order_vanishing : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (a : Space_1 (n + 1))
  (f : X → ℂ), U.radial_contraction_condition → U.DifferentiablePointGerm f → ((∀ x ∈ U.Ω, U.gram_form_eq_quadratic_of_sum a x * f x = 0) → ∀ x ∈ U.Ω, f x = 0) ∧
  ((∀ x ∈ (U.slice a).Ω, f x = 0) → ∃ g, U.DifferentiablePointGerm g ∧ ∀ x ∈ U.Ω, f x = U.gram_form_eq_quadratic_of_sum a x * g x) ∧
  ((U.slice a).Δ ≠ 0 → (∀ u : ℕ, ∃ g, U.DifferentiablePointGerm g ∧ ∀ x ∈ U.Ω, f x = U.gram_form_eq_quadratic_of_sum a x ^ u * g x) → ∀ x ∈ U.Ω, f x = 0)

def local_prime_condition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (B : X → ℝ), U.radial_contraction_condition →
  U.SeparatedBasisData B → ∀ᶠ L in exists_finite_coordinates_of_rel_prime n, ∀ m : ℕ, 1 ≤ m →
    (fwdDiff 1)^[n] (fun k : ℕ => (dim (U.exists_spanning_families_of_power_bound (B + (k : ℝ) • U.α)) : ℤ)) m =
      dim ((U.exists_branched_fibers_and_pullback L).exists_spanning_families_of_power_bound (B + (m : ℝ) • (U.exists_branched_fibers_and_pullback L).α))

def measure_continuity_condition_3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (φ : X → ℝ), U.radial_contraction_condition →
  ContinuousOn φ U.Ω → U.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (φ x))) < ⊤ → ∀ᶠ L in exists_finite_coordinates_of_rel_prime n,
    (U.exists_branched_fibers_and_pullback L).paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (φ x + n * (U.exists_branched_fibers_and_pullback L).α x))) < ⊤

def simple_extension_condition : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (B : X → ℝ) (m : ℕ), C.radial_contraction_condition →
  C.SeparatedBasisData B → 1 ≤ m → (dim (C.exists_spanning_families_of_power_bound (B + (m : ℝ) • C.α)) : ℝ) = m * C.finrank_adjoin_le_card_of_galois_labels + C.residue_degree_eq_finrank_of_surjective B + C.prime_matrix_condition_of_siegel_geometry

def exponential_integrability_inequality : Prop := ∀ (X : Type) [TopologicalSpace X] (C : BoundaryClosedFlags X 1) (κ θ : X → ℝ) (ε : ℝ), C.radial_contraction_condition →
  C.regular_real_function κ → C.regular_real_function θ → C.Le 0 θ → 0 ≤ ε →
  C.paired_integrals_eq_diagonal (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤ → C.residue_degree_eq_finrank_of_surjective κ - (1 + ε) * C.residue_degree_eq_finrank_of_surjective θ ≤ 2 * C.prime_matrix_condition_of_siegel_geometry

def is_measure_continuous : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n), U.radial_contraction_condition → ∃ c : ℕ,
  ∀ x₀ ∈ U.Ω, ∃ f ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α), f x₀ = 1 ∧ ∀ x ∈ U.exists_nearby_value_with_bounded_finset (U.p x₀), x ≠ x₀ → f x = 0

structure IntegralityAndDegreeGrowthBounds : Prop where
  continuous_differential_condition_13 : midpoint_dimension_inequality
  arithmetic_polynomial_condition_18 : slice_division_and_infinite_order_vanishing
  differentiability_condition_20 : local_prime_condition_3
  differentiability_condition_19 : measure_continuity_condition_3
  chart_compatibility : simple_extension_condition
  adjunction : exponential_integrability_inequality
  separation : is_measure_continuous

end w_arith.PolynomialLinearAlgebra_1
