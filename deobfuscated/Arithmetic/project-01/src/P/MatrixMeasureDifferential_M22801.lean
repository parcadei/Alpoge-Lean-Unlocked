import P.IsIntegralOfPrimeLocalTests_M62199
import P.FgAdjoinAndIsTranscendenceBasis_M78400

noncomputable section

open Filter Topology Metric Complex MeasureTheory UniformSpace Asymptotics
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open SmoothHypersurfaces_1 SmoothHypersurfaces_1.centralizes_rational_vector

namespace ProjectiveVarieties_1.centralizes_rational_vector

theorem matrix_measure_differential : DifferentialHypotheses → differentiability_condition_1 → continuous_differential_condition_16 := by
  intro C St n V _ _ _ G Z K
  obtain ⟨def_101, -, -, -, -, h_loc_20641, h_loc_7324, -⟩ := C.ContinuousDifferentiation n V G Z K
  obtain ⟨-, t2, matrix_submodule_bound_combined, integral_base_of_positive_level, -⟩ := C.number_field_extension_property n V G Z
  obtain ⟨r1, -, add_le_mul_add_div, -⟩ := C.D2 n V G Z
  have hN : K.ContinuousAutomorphismLift K.P.N fun _ => G.N := def_101 _ (integral_base_of_positive_level _ (by simp))
  have hh : K.ContinuousAutomorphismLift K.P.h fun _ => G.h := def_101 _ (integral_base_of_positive_level _ (by simp))
  have hL : K.ContinuousAutomorphismLift K.P.L fun x => G.L (Z.g x) := def_101 _ (integral_base_of_positive_level _ (by simp))
  have hΛ : K.ContinuousAutomorphismLift K.P.Λ fun x => G.Λ (Z.g x) := def_101 _ (integral_base_of_positive_level _ (by simp))
  refine MultiplicativeEstimates.exists_quartic_duplication_matrix C.assemble_complex_blocks C.level_subgroup C.bounded_integral_relation_of_rational C.decode_assignment hN hh hL hΛ
    (MultiplicativeEstimates.lift_unique_of_jacobian (h_loc_7324 _ _ _ h_loc_20641) MultiplicativeEstimates.exists_bounded_local_ideal_expansion fun x => (C.bounded_integral_relation_of_rational n V G _ (Z.pos x)).1) (St n V G Z K) fun x => ?_
  obtain ⟨c, θ, hc, hx, hp⟩ := Z.wedge_derivative_formula x
  have hs := ((C.D1 n Z).1 c hc).1
  refine ⟨c, fun s s' e => ?_, ?_, fun f hf => ((((C.E8 n V G).1 _ θ _ hp).self_of_nhds).2 f hf).2⟩
  · exact ((r1 (K.ι s) x).2 c hs hx).1.trans ((congrArg _ e).trans ((r1 (K.ι s') x).2 c hs hx).1.symm)
  · filter_upwards [c.open_target.mem_nhds (c.map_source hx)] with y hy s
    have a1 := (add_le_mul_add_div _ ((K.range _).1 ⟨s, rfl⟩)).2 c hs y hy
    have a2 : ∀ X a, K.ContinuousAutomorphismLift X a → G.rep (K.ι (X s)) c y = G.section_operator_1 a c y (G.rep (K.ι s) c y) := fun X a h => by
      rw [show K.ι (X s) = fun x => a x (K.ι s x) from funext (h s)]
      exact ((t2 c hs y hy).1 a).2.1 _
    refine ⟨a1.1, by rw [K.d_eq]; exact a1.2, ?_, ?_, ?_⟩
    · rw [a2 _ _ hN, (matrix_submodule_bound_combined c hc y hy).2.2.1]
    · rw [a2 _ _ hh, (t2 c hs y hy).2.2.1]
    · rw [a2 _ _ hL, (matrix_submodule_bound_combined c hc y hy).2.2.2.1]

end ProjectiveVarieties_1.centralizes_rational_vector
