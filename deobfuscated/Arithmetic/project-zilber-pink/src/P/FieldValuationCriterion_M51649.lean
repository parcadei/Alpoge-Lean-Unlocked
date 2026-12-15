import P.ExistsMultipleOfEigenvalueMem_M57127
import P.ExistsBoundedAnnihilatorOfAeval_M86607
import P.ValuedPolynomialHypothesis_M93128
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PolynomialMethods.ArithmeticPolynomial_4.LocalScaleSystem]
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.period_coordinate_list.block_matrix_data
open Matrix RankedValueSpace RankedValueSpace.K RankedValueSpace.A IsHypersurfacePresentation MvPolynomial
open integral_matrix_polynomial_bound (WeightedPullbackData trdeg_of_independent_coordinate_polynomials intermediate_field_of_polynomial_hypotheses permutation_support_condition FiniteComparisonData PolynomialListBounds)
variable {D : IsHypersurfacePresentation} {𝒞 : D.LevelIndexedCoordinateFamily} {p : ℕ} [Fact p.Prime] {e : RationalMatrixAlgebraConditions D 𝒞 p} {L M N d k : ℕ} {a a' : OrthogonalParitySystem e L}
  {P B K : Type} [CommRing P] [CommRing B] {𝓗 : Set (transform_compatible D.n ℚ)} {ι : a.R →+* B} {ι' : a'.R →+* B} {ω : B} {ζ : e.w.V} {c : transform_compatible e.s.N B}
  {α : transform_compatible D.n ℚ} {y : complex_coordinate_condition D.n ℝ} {E E' : OrthogonalTripotentDecomposition e} {κ : transform_compatible D.n (EventuallyRingHom p)}
section
variable {j : e.W →+* P} {u : a.R → P} {u' : a'.R → P} {G Γ : transform_compatible e.s.N P} (T : FiniteComparisonData a a' 𝓗 B ι ι' ω ζ k c)
include T
end
section
variable (j : e.W →+* P) (x : a.R →+* P) (x' : a'.R →+* P) (Γ : transform_compatible e.s.N P)
end
variable {a a' : OrthogonalParitySystem e (3 * M)} (scaled_observable_family : M.Coprime p) (m : a ∈ e.𝒜 _) (m' : a' ∈ e.𝒜 _)
include scaled_observable_family m m'
omit scaled_observable_family m m' in
theorem field_valuation_criterion : polynomial_valuation_compatibility_2 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ scaled_observable_family _ m _ m' _ _ => ⟨fun _ _ _ => ⟨fun h =>
    let ⟨α, y, _, t⟩ := vanishing_of_monomial_relations scaled_observable_family m m' False fun f u => h f fun α y ζ ζ' Γ' => u α y ζ ζ' Γ' False.elim; ⟨α, y, t⟩, fun h =>
    let ⟨α, y, v, t⟩ := vanishing_of_monomial_relations scaled_observable_family m m' True fun f u => h f fun α y ζ ζ' Γ' v => u α y ζ ζ' Γ' fun _ => v; ⟨α, y, v trivial, t⟩⟩,
    hypersurface_bound_of_jacobian scaled_observable_family m m'⟩⟩
end finite_scale_index.period_coordinate_list.block_matrix_data
