module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.MatrixBoundsOfEntrywiseApprox_M44548
public import P.SubmoduleLeOfPrimeScale_M54925
public import P.BoundedFiltrationCoefficients_M02299
public import P.PadicUnitPowerEstimate_M61883

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {M : Fin_101.{0} (padic_matrix_set_transform p)} {N : Sig_100 M}

theorem exists_uniform_local_constant (measure_singleton_zero : ∀ a, N.up.exists_computable_theta_level {a} = 0) {y : M.F} {A : ℝ}
    (htop : ∀ a, a < -A → y.step a = ⊤) (hbot : ∀ a, A < a → y.step a = ⊥) {D₀ : ℕ} {c : ℝ}
    (hfp : ∀ D, D₀ ≤ D → N.local_approximation_bound p D c y) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ (D : ℕ) (t : (padic_matrix_set_transform p)ˣ), (t : padic_matrix_set_transform p) ^ p ^ D ≠ 1 →
      Ari_102.Pri_101.SquareCornerBounds (level_point_action N (C⁻¹ • y) ((t : padic_matrix_set_transform p) ^ p ^ D : padic_matrix_set_transform p)) (unit_action_hom (N.tor p D t)⁻¹ • C⁻¹ • y)
        (3 / (p : ℝ) ^ D) := by
  obtain ⟨C, hC, hs⟩ := PrimeMeasure_20.bounded_filtration_coefficients htop hbot hfp
  exact ⟨C, hC, fun D t ht => PrimeMeasures_1.padic_unit_power_estimate measure_singleton_zero hs D t ht⟩

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
