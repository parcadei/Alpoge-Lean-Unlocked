import P.RationalMatrixFamilyBounds_M05871

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differential_condition_15.H
open MvPolynomial W V K
open PolynomialDifferentials_4 (AnalyticActionHypotheses)
open SiegelGeometry.F (Alg_100)

structure HypersurfaceCoordinateEstimates (D : IsHypersurfacePresentation) {r : ℕ} (w : ℕ) (z : complex_coordinate_condition D.n ℝ → Fin r → ℂ) (G : complex_coordinate_condition D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (differential_anticommutes_with_action D + 1) → Fin r → ℂ)
    (q : Fin (differential_anticommutes_with_action D) → MvPolynomial (Fin (differential_anticommutes_with_action D)) AnalyticActionHypotheses) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ BoundedAlgebraicInteger B d ∧ (Q : ℝ) ≤ B
  lin : coordinate_expansion_condition z A ∧ (∀ j i, A j i ∈ Alg_100) ∧ ∀ j, BoundedArithmeticTheta D.X B 1 (coordinate_row_pairing z A · j) z
  iterated_directional_deriv : BoundedArithmeticTheta D.X B (w * (differential_anticommutes_with_action D + 1) + 1) (fun y => d * G y) (coordinate_row_pairing z A)
  exi_200 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  eta_100 : ∀ y, complex_ideal_zero_locus D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ coordinate_row_pairing z A y 0 ≠ 0 ∧ (∀ j, specialize_integer_variables (prepend_two_weights (coordinate_row_pairing z A y)) (q j) ≠ 0) ∧
    ∀ i, ArithmeticProjectorData Q (prepend_two_weights (coordinate_row_pairing z A y)) (z y i / coordinate_row_pairing z A y 0) ∧ RationalMatrixFamilyBounds q (prepend_two_weights (coordinate_row_pairing z A y)) B w (d * (z y i * coordinate_row_pairing z A y 0 ^ (w * (differential_anticommutes_with_action D + 1)) / G y))
def valuation_cover_condition_1 : Prop := affine_embedding_principle fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, HypersurfaceCoordinateEstimates D w z (fun y => lam * exists_auxiliary_polynomial_degree_bound D β (coordinate_row_pairing z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure PeriodUniformization (D D' : IsHypersurfacePresentation) (β : Fin (differential_anticommutes_with_action D) → complex_coordinate_condition D.n ℂ) (β' : Fin (differential_anticommutes_with_action D') → complex_coordinate_condition D'.n ℂ) (π : complex_coordinate_condition D'.n ℝ → complex_coordinate_condition D.n ℝ) (J : complex_coordinate_condition D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  integral_of_derivation_valuation_bounds : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.DifferentiablePointGerm J ∧ ∀ f, D.DifferentiablePointGerm f → D'.DifferentiablePointGerm fun x => f (π x)
  wr : ∃ h : differential_anticommutes_with_action D' = differential_anticommutes_with_action D, ∀ s : complex_coordinate_condition D.n ℝ → Fin (differential_anticommutes_with_action D + 1) → ℂ, (∀ j, D.DifferentiablePointGerm (s · j)) → ∀ y ∈ D'.X,
    exists_auxiliary_polynomial_degree_bound D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * exists_auxiliary_polynomial_degree_bound D β s (π y)
  exists_valuation_comparison_family : ∀ M k f, D.OrthogonalTripotentDecomposition M k f → D'.OrthogonalTripotentDecomposition (M * L) k fun y => J y ^ k * f (π y)
def nonsingular_matrix_subspace_bound : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : IsHypersurfacePresentation) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_loc_24045
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  TaggedMatrixPreservation D M w z Δ → TaggedMatrixPreservation D' M' w' z' Δ → CompatibleLieEmbedding D M w z β lam ((Δ + 2) ^ c) B → CompatibleLieEmbedding D' M' w' z' β' h_loc_24045 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ BoundedAlgebraicInteger ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, PeriodUniformization D D' β β' π J L → InvariantPolynomialCorrespondence D'.X (fun y => z (π y)) z' ν → ∀ i,
    BoundedArithmeticTheta D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (h_loc_24045 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def polynomial_presentation_condition_4 : Prop := unit_valuation_locus_realization → polynomial_boundedness → nonsingular_matrix_subspace_bound → intermediate_field_valuation_condition_73

end finite_scale_index.polynomial_differential_condition_15.H
