module

public import P.WeightedSequenceRelations_M40987
public import P.PadicComplexValuation_M68977
public import P.Value_M32970

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition.ZetaMeasureBounds
open UltrafilterScale
variable {R : UltrafilterScale}

theorem tendsto_log_div_scale_1 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp index_tendsto_at_top

theorem tendsto_linear_add_log_div (s k : ℝ) :
    Tendsto (fun i => (s * R.J i + k * Real.log (R.J i)) / R.J i) (R.U : Filter ℕ) (𝓝 s) := by
  have h := (tendsto_log_div_scale_1 (R := R).const_mul k).const_add s
  rw [mul_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [FinitePrimeMeasures.eventually_index_pos] with i blo_104
  field_simp

variable {A B : prime_residue_family} {x y : ℕ → ℝ}

end Ari_102.number_field_zeta_condition.ZetaMeasureBounds
