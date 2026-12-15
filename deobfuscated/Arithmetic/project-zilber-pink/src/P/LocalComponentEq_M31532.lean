module
public import P.PolynomialSumBound_M52273
public import P.IsTranscendenceBasisSumElim_M90161

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L}

open Classical in
def local_divisor_spaces_1 (Ps : Finset (PadicComplexValuation L)) (x : PadicComplexValuation L → h.W.M.F) : h.LocalDivisorSpaces where
  supp := Ps
  n := fun p => (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (if p ∈ Ps then x p else 0)
  compact_chart_density_gluing := fun p => ((h.exists_alg_closed_valuation_extension p).filtration_projection_properties _ 0).2.1

theorem local_divisor_spaces_support (Ps : Finset (PadicComplexValuation L)) (x : PadicComplexValuation L → h.W.M.F) : (local_divisor_spaces_1 Ps x).supp = Ps := rfl

theorem local_component_eq {Ps : Finset (PadicComplexValuation L)} (x : PadicComplexValuation L → h.W.M.F) {p : PadicComplexValuation L} (hp : p ∈ Ps) :
    (local_divisor_spaces_1 Ps x).n p = (h.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (x p) := by
  simp [local_divisor_spaces_1, hp]

theorem local_divisor_measure_le {Ps : Finset (PadicComplexValuation L)} (x : PadicComplexValuation L → h.W.M.F) (M : PadicComplexValuation L → ℝ)
    (hM : ∀ p ∈ Ps, isi_100 (x p).exists_maximal_ideal_of_valuation ≤ M p) : h.local_divisor_measure (local_divisor_spaces_1 Ps x) ≤ ∑ p ∈ Ps, h.log_place_weight p * M p := by
  unfold MaskedCoefficientBounds.local_divisor_measure
  rw [local_divisor_spaces_support]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [local_component_eq x hp, (h.exists_alg_closed_valuation_extension p).dist_basepoint_eq_filtration_value]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end com_125.Field.Quantitative_1
