import P.Core_M06462
import P.CommutingLefschetzData_M97962
import P.IndependentSumOfProductMap_M97660
import P.NonemptyComplexEmbedding_M79121
import P.ExistsCommonClosedExtension_M74934
import P.DedekindArithmeticCondition_M12958
import P.FiniteGeometricResult_M18569
import P.ExistsRingMapsWithNilpotentImages_M29018
import P.LinearMapOfSpanningKernel_M13168
import P.ExistsUniformTraceBound_M06476
import P.WittCoordinateLift_M82723

namespace complex_coordinate_families_condition.Y

open int_106 PairedCoreHypotheses Matrix Complex ComplexConjugate
variable {m n M M' κ κ' : ℕ} {σ : RingAut ℂ}
section
open Filter Topology

theorem closed_subgroup_limit_direction {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : AddSubgroup V}
    (hc : IsClosed (S : Set V)) {g : ℕ → V} (hg : ∀ n, g n ∈ S) {r : ℕ → ℝ} (tendsto_inv_pow_at_top_zero : ∀ n, 0 < r n)
    (hr : Tendsto r atTop (𝓝 0)) {w : V} (hw : Tendsto (fun n => (r n)⁻¹ • g n) atTop (𝓝 w))
    (s : ℝ) : s • w ∈ S := by
  have t : Tendsto (fun n => (⌊s / r n⌋ : ℝ) * r n) atTop (𝓝 s) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n => s - r n) (h := fun _ => s)
      (by simpa using hr.const_sub s) tendsto_const_nhds (fun n => ?_) fun n => ?_
    · have := (div_lt_iff₀ (tendsto_inv_pow_at_top_zero n)).1 (Int.lt_floor_add_one (s / r n))
      simp only
      linarith
    · exact (le_div_iff₀ (tendsto_inv_pow_at_top_zero n)).1 (Int.floor_le _)
  refine hc.mem_of_tendsto (t.smul hw) (Eventually.of_forall fun n => ?_)
  rw [smul_smul, mul_inv_cancel_right₀ (tendsto_inv_pow_at_top_zero n).ne', Int.cast_smul_eq_zsmul]
  exact S.zsmul_mem (hg n) _

end

end complex_coordinate_families_condition.Y
