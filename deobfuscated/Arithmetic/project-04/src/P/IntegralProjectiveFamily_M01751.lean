import P.FixedPairDecomposition_M00017
import P.ContDiffClmApplyOfContDiff_M49245

noncomputable section

open Metric Set Filter Topology
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1

variable {X : Type} {n g : ℕ}

def FixedPairDecomposition.Smooth_1 {R : Type} [CommRing R] (C : FixedPairDecomposition R g) : Prop := ∀ (L : Type) [Field L] [IsAlgClosed L] (ρ : R →+* L),
  Function.Injective ρ → IsIntegrallyClosed (C.map ρ).ring

def IntegralProjectiveFamily (C : ℂ → FixedPairDecomposition ℂ g) (N : ℕ) (e : ℤ) (C' : ℂ → FixedPairDecomposition ℂ g) : Prop := 0 < N ∧ ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C' s).c j w) (ball 0 r)) ∧
  (∀ s ∈ ball (0 : ℂ) r, (C' s).card_mul_error_le = (C' 0).card_mul_error_le ∧ (C' s).theta_value_entry_nonvanishing) ∧ ∃ Φ : ℂ → ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩,
    (∀ j l, ContinuousOn (fun s => (Φ s ((C (s ^ N)).f j)).coeff l) (ball 0 r \ {0})) ∧
    ∀ s : ℂˣ, ‖(s : ℂ)‖ < r → (C (s ^ N)).OrderedFamilyIso (C' s) (s ^ e) (Φ s)

def flag_plane_bound [TopologicalSpace X] (U : BoundaryClosedFlags X n) (C : X → FixedPairDecomposition ℂ g) (ψ θ : X → ℝ) : Prop := ∀ σ, U.matrix_orbit_condition σ →
  (∃ N e C', IntegralProjectiveFamily (C ∘ σ) N e C' ∧ ¬ (C' 0).CoprimeTripleSequence ∧ complex_pullback_growth_condition σ ψ (-e / N) ∧
    (e = 0 → IsIntegrallyClosed (C' 0).ring → complex_pullback_growth_condition σ θ 0)) ∧
  (complex_pullback_growth_condition σ θ 0 → ∃ N C', IntegralProjectiveFamily (C ∘ σ) N 0 C' ∧ IsIntegrallyClosed (C' 0).ring)

def projective_family_differential_condition : Prop := ∀ (g : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R] (C : FixedPairDecomposition R g),
  0 < g → C.theta_value_entry_nonvanishing → C.Smooth_1 → ∃ h ≠ (0 : R), ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : BoundaryClosedFlags X n)
    (ρ : X → R →+* ℂ) (ψ θ : X → ℝ), (∀ a, Continuous fun x => ρ x a) → (∀ x, ρ x h ≠ 0) → IsPreconnected U.Ω →
    flag_plane_bound U (fun x => C.map (ρ x)) ψ θ → ∃ A : Tow_100 X, A.boundary_flag_condition U ψ ∧ A.bounded_polynomial_representation_1 U θ

end w_arith.PolynomialLinearAlgebra_1.Genus_1
