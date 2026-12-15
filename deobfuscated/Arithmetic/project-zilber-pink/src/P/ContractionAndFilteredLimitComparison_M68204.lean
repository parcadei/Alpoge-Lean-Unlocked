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
  have pos : 0 < (PadicComplexValuation.inf u).depth R := h.2.2 u rfl
  have lim := (h.2.1.tendsto_log_ratio_and_nonneg).1
  have h_loc_6549 := R.blo_104.mono_left R.hU
  refine ⟨2 / (PadicComplexValuation.inf u).depth R, ?_⟩
  filter_upwards [lim.eventually (lt_mem_nhds (half_lt_self pos)), R.hU S.bounded_basis_of_large_gap,
    h_loc_6549.eventually_ge_atTop 1] with i exh_100 homogeneous_pred blo_104
  have h_loc_16021 : (0 : ℝ) < R.J i := by linarith
  have exi_138 : (PadicComplexValuation.inf u).depth R / 2 * R.J i < Real.log (u i) := (lt_div_iff₀ h_loc_16021).1 exh_100
  have sq : (S.lam i : ℝ) ^ 2 ≤ R.J i := by
    calc (S.lam i : ℝ) ^ 2 ≤ (R.J i ^ (1 / 20 : ℝ)) ^ 2 := by gcongr
      _ = R.J i ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_loc_16021.le]
        norm_num
      _ ≤ R.J i ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le blo_104 (by norm_num)
      _ = R.J i := Real.rpow_one _
  rw [div_mul_eq_mul_div, le_div_iff₀ pos]
  nlinarith

private theorem nonempty_ultrafilter_valuation_data : Nonempty (S.d.UltrafilterValuationData R.U (fun i => 2 ^ S.lam i ^ 2) S.lam) := by
  refine S.d.ultrafilter_valuation_data_exists R.U R.hU _ S.lam (S.tendsto_lambda_at_top_1.mono_left R.hU)
    ⟨1 / Real.log 2, .of_forall fun i => ?_⟩
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_pow]
  field_simp
  rfl

theorem contraction_and_filtered_limit_comparison (u : ℕ → ℕ) : ∃ v : S.HadamardAction, (PadicComplexValuation.inf u).AffineRelationSystem R → v.EquivariantRadialContraction ∧ FilteredLimitComparison u v := by
  by_cases h : (PadicComplexValuation.inf u).AffineRelationSystem R
  · obtain ⟨c, hc⟩ := scale_sq_le_log_mul S h
    obtain ⟨P⟩ := S.d.ultrafilter_valuation_data_exists R.U R.hU u S.lam (S.tendsto_lambda_at_top_1.mono_left R.hU) ⟨c, hc⟩
    obtain ⟨ι, hι, exists_maximal_ideal_of_valuation, val⟩ := exists_common_closed_extension P
    exact ⟨induced_hadamard_action P ι, fun _ => ⟨induced_hadamard_equivariant_radial_contraction hι exists_maximal_ideal_of_valuation val, filtered_limit_comparison hι val⟩⟩
  · obtain ⟨P⟩ := nonempty_ultrafilter_valuation_data S
    exact ⟨induced_hadamard_action P (exists_common_closed_extension P).choose, fun h' => absurd h' h⟩

end ResidueDerivationData

end Ari_102.number_field_zeta_condition
