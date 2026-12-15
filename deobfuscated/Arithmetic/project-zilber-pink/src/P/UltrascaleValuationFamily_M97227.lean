module
public import P.ExtendCoordinateFamily_M91243
public import P.RelativeDifferentialPointData_M26888
public import P.GaloisNumberFieldCondition_M71675
public import P.ExistsColumnChoiceForDetProduct_M70893

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure UltrascaleValuationFamily {w : FlatUltrafilterModel L} {c cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c cF sc g measure_eq_2 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] (Alg_100 : ν → ℕ) [∀ γ, NeZero (Alg_100 γ)] (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) {uniform_polynomial_criterion_bind : ℝ}
    (Λ : w.Inv_100 sc ν Alg_100 a uniform_polynomial_criterion_bind) (X : ∀ γ, characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 γ)) (pos : κ → ν) (ω : ℕ) [NeZero ω]
    (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω) : Prop where
  self_le : uniform_polynomial_criterion_bind ≤ (sc.T ^ 5)⁻¹
  paired_bounds : K.galois_profile_condition Alg_100 a
  card : (Fintype.card ν : ℝ) ≤ measure_eq_2 ^ 4
  measure_data_identity : siegel_uniformization_1 (fun o γ => X γ o)
  fiber_value_sq_eq_sum_sq_mul_pairing : isi_100 (Λ.field_range_le_of_ratios_generate X) ^ 2 ≤ measure_eq_2 ^ 6
  inj : Function.Injective pos
  inherited_identity : siegel_uniformization_1 (fun o => ((fun γ => X γ o), (fun α => W α o)))
  dvd : place_index p ∣ ω
  side : ∀ α, (Fintype.card w.D : ℝ) * ω ≤ sc.τ * Alg_100 (pos α) / 4

def residue_coordinate_condition (w : FlatUltrafilterModel L) (p : PadicComplexValuation L) {κ : Type} {ω : ℕ} (W : κ → characteristic_locus → mem_of_coordinate_extension w.D ω)
    (C : (w.A.res p.1.P).M.F) : Prop :=
  ∃ (n : ℕ) (Γ : Fin n → Type) (f : ∀ i, (κ → mem_of_coordinate_extension w.D ω) → Γ i) (s : Fin n → ℝ≥0),
    C = prime_power_fiber_scaling_finset_sum Finset.univ fun i => s i • witt_lift_matrix_condition (w.A.res p.1.P) (fun o => f i fun α => W α o)

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData
