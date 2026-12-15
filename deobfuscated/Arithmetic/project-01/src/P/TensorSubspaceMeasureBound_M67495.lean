module

public import P.InfinitePlaceWeightComparison_M75410
public import P.TendstoLogDivScale_M36651

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.ZetaMeasureBounds
open UltrafilterScale
variable {R : UltrafilterScale} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : PadicComplexValuation} {u v w : ℕ → ℕ}

theorem tensor_subspace_measure_bound (h_prime_4 : 𝔭.AffineRelationSystem R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.encard_ge_of_short_vector i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [h_prime_4.1] with i hu
  cases 𝔭 with
  | fin u => simp [PadicComplexValuation.encard_ge_of_short_vector, PadicComplexValuation.u]
  | inf u => simpa [PadicComplexValuation.encard_ge_of_short_vector] using one_le_two.trans hu

variable (W : ValuedEquivariantCone R a b c)

end Ari_102.number_field_zeta_condition.ZetaMeasureBounds
