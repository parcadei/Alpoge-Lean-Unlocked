module

public import P.UltrascaleValuationFamily_M97227
public import P.ProjectionComponentEqZero_M69160
public import P.ValuationConditionComp_M44757

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem ultrascale_ball_residue_bound {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {Alg_100 : ν → ℕ} [∀ γ, NeZero (Alg_100 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {uniform_polynomial_criterion_bind : ℝ}
    {Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind} {X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω} (hG : UltrascaleValuationFamily K Alg_100 a Λ X pos ω W) {is_degree_bound : FilteredNilpotentGenerators} (hBX : is_degree_bound.Is (fun o α => X (pos α) o)) (t : κ → ℝ≥0)
    (ht : ∀ α, t α ≤ 1) :
    exists_iterate_close_to_constant (w.A.res p.1.P) (fun α o => residue_coordinates p (X (pos α)) o + residue_coordinates p (W α) o) t ⊞₂ is_degree_bound.top (w.A.res p.1.P) =
      exists_iterate_close_to_constant (w.A.res p.1.P) (fun α => residue_coordinates p (W α)) t ⊞₂ is_degree_bound.top (w.A.res p.1.P) := by
  rw [← AdelicMeasure_3.scale_ball_coordinate_estimate hG hBX t _ (Or.inl rfl),
    ← AdelicMeasure_3.scale_ball_coordinate_estimate hG hBX t _ (Or.inr rfl), AdelicMeasure_3.ultrascale_ball_average_bound hG hBX t ht]

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.GlobalVolume_1
