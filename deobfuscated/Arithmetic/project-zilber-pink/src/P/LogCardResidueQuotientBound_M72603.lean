module
public import P.RelativeDifferentialPointData_M26888

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.NumberFieldMeasure_18
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 com_125.Field.Quantitative_1.subspace_bound_condition

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_card_residue_quotient_bound {w : FlatUltrafilterModel L} {c₂ cF : ℕ} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {measure_eq_2 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : PadicComplexValuation L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : UltrascaleBallData w c₂ cF sc g measure_eq_2 σ p κ) :
    Real.log (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι)) ≤ measure_eq_2 := by
  classical
  have hd : Module.finrank ℤ (𝓞 L) = Fintype.card w.D := Module.finrank_eq_card_basis w.ω
  have hle : Ideal.span {((p.1.P : ℕ) : 𝓞 L)} ≤ RingHom.ker p.1.ι := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact prime_mem_ker p.1.ι
  have hN : Ideal.absNorm (Ideal.span {((p.1.P : ℕ) : 𝓞 L)}) = (p.1.P : ℕ) ^ Fintype.card w.D := by
    have hcast : ((p.1.P : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) ((p.1.P : ℕ) : ℤ) := by simp
    rw [Ideal.absNorm_span_singleton, hcast, Algebra.norm_algebraMap, hd]
    simp [Int.natAbs_pow]
  have hcard : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) ≤ (p.1.P : ℕ) ^ Fintype.card w.D := by
    have h1 := Ideal.absNorm_dvd_absNorm_of_le hle
    rw [hN] at h1
    have h2 := Nat.le_of_dvd (pow_pos p.1.P.2.pos _) h1
    rwa [Ideal.absNorm_apply, Submodule.cardQuot_apply] at h2
  have hT : (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ measure_eq_2 :=
    calc (Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) : ℝ) ≤ (((p.1.P : ℕ) ^ Fintype.card w.D : ℕ) : ℝ) := by
          exact_mod_cast hcard
      _ = (place_index p : ℝ) ^ Fintype.card w.D := by push_cast; rfl
      _ ≤ measure_eq_2 := K.sum_compl_coordinates_pow_nonneg
  exact (Real.log_le_self (Nat.cast_nonneg _)).trans hT

end com_125.Field.Quantitative_1.subspace_bound_condition.PoleBoundData.NumberFieldMeasure_18
