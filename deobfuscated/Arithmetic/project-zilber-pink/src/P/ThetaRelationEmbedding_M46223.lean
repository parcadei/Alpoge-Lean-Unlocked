import P.PolynomialListBounds_M38413

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound
open Matrix

variable {p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds}
def ThetaRelationEmbedding (D : IsHypersurfacePresentation) (r m : ℕ) (U : RootCorootAxioms D.n) (α : transform_compatible D.n ℚ) : Prop := (∃ j, WeightedPullbackData D D (r ^ j) α) ∧ Eqv r m α 1 ∧ (∀ x ∈ U, α *ᵥ x ∈ U) ∧
  ∀ a, (∀ x ∈ U, ad D.L ℚ a *ᵥ x = 0) → α *ᵥ a = a
def local_section_root_condition (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) (r m : ℕ) (c : complex_coordinate_condition D.n ℝ) (𝔱 : RootCorootAxioms D.n) : Prop := ∀ M, M.Coprime p → ∀ a ∈ 𝒜 (3 * M),
  ∀ U, U = ⊤ ∨ root_coroot_compatibility c 𝔱 U → ∀ x, ∀ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U c, ∀ E (n : ℕ) (b : Fin n → v.V) (h : Fin n → a.R), a.power_series_evaluation_condition x y E →
    IsUnit (∑ l, b l * x (h l)) → ∃ α x' E', ThetaRelationEmbedding D r m U α ∧ a.power_series_evaluation_condition x' (trdeg_of_independent_coordinate_polynomials α c) E' ∧ IsUnit (∑ l, b l * x' (h l))
def local_section_family_condition_1 (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) : Prop := ∀ M, ∀ a ∈ 𝒜 M, ∀ c ∈ 𝒜 M, ∀ η g x y E, Over c a η g 1 →
  a.power_series_evaluation_condition (RingHom.comp x η) y E → ∃ E', c.power_series_evaluation_condition x y E'

end finite_scale_index.integral_matrix_polynomial_bound
