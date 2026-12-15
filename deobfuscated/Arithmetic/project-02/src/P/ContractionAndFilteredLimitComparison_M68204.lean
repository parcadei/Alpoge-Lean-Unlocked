module

public import P.DegreeNonnegOfRankZero_M60457
import P.AbsBSubLe_M97878

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace Ari_102.number_field_zeta_condition

open MetricCone
namespace ResidueDerivationData
variable {R : UltrafilterScale} (S : ResidueDerivationData R)

private theorem scale_sq_le_log_mul {u : ℕ → ℕ} (h : (PadicComplexValuation.inf u).AffineRelationSystem R) :
    ∃ c : ℝ, ∀ᶠ i in (R.U : Filter ℕ), (S.lam i : ℝ) ^ 2 ≤ c * Real.log (u i) := by
  have pos : 0 < R.hom_100 fun i => Real.log (u i) := h.2.2 u rfl
  refine ⟨2 / R.hom_100 fun i => Real.log (u i), ?_⟩
  filter_upwards [S.eventually_lambda_sq_le_tenth_power, (UltrafilterScale.finite_family_count_condition.tendsto_log_ratio_and_nonneg h.2.1).1.eventually_const_lt (half_lt_self pos),
    UltrafilterScale.index_tendsto_at_top.eventually_gt_atTop 0] with i hi exh_100 blo_104
  refine (hi.1.trans hi.2).trans ?_
  rw [lt_div_iff₀ blo_104] at exh_100
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  simp only [PadicComplexValuation.u] at exh_100
  linarith

theorem contraction_and_filtered_limit_comparison (u : ℕ → ℕ) : ∃ v : S.HadamardAction, (PadicComplexValuation.inf u).AffineRelationSystem R → v.EquivariantRadialContraction ∧ FilteredLimitComparison u v := by
  by_cases h : (PadicComplexValuation.inf u).AffineRelationSystem R
  · obtain ⟨P⟩ := S.d.ultrafilter_valuation_data_exists R.U R.hU u S.lam (S.tendsto_lambda_at_top_1.mono_left R.hU) (S.scale_sq_le_log_mul h)
    obtain ⟨ι, hι, exists_maximal_ideal_of_valuation, val⟩ := exists_common_closed_extension P
    exact ⟨induced_hadamard_action P ι, fun _ => ⟨induced_hadamard_equivariant_radial_contraction hι exists_maximal_ideal_of_valuation val, filtered_limit_comparison hι val⟩⟩
  · let : Had_100 PUnit := { exists_midpoint := fun x _ => ⟨x, fun z => by simp⟩ }
    let : IsIsometricSMul ProjectiveVarieties_1 PUnit := ⟨fun _ => Isometry.of_dist_eq fun _ _ => rfl⟩
    exact ⟨{ B := PUnit, ν := fun _ => ⟨⟩, modular_matrix_entry := fun _ _ => 0 }, fun h' => absurd h' h⟩
end ResidueDerivationData

end Ari_102.number_field_zeta_condition
