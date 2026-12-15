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
  refine h_prime_4.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [PadicComplexValuation.encard_ge_of_short_vector, PadicComplexValuation.u, algebraic_relation_of_cofinite_specializations]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [PadicComplexValuation.encard_ge_of_short_vector, PadicComplexValuation.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : ValuedEquivariantCone R a b c)

end Ari_102.number_field_zeta_condition.ZetaMeasureBounds
