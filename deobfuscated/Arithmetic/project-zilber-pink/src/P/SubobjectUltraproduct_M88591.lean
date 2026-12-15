import P.ThetaRelationEmbedding_M46223

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_matrix_polynomial_bound

variable {p : ℕ} [Fact p.Prime] {v : PadicComplexValuation p} {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {s : ValuativeRankOneBounds}
def SubobjectUltraproduct (𝒜 : ∀ M, Set (AnalyticLocalSection v C s M)) : Prop := ∀ L M, L ∣ 3 * M → M.Coprime p → ∀ b ∈ 𝒜 L, ∀ x' y E', b.power_series_evaluation_condition x' y E' →
  ∃ a ∈ 𝒜 (3 * M), ∃ x η c, (∃ E, a.power_series_evaluation_condition x y E) ∧ RingHom.comp x η = x' ∧ Over a b η c 1

end finite_scale_index.integral_matrix_polynomial_bound
