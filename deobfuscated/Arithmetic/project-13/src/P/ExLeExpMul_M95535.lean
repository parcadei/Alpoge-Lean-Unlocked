import P.SqrtLePrimeMeasureBound_M37473
import P.ExistsModularCoordinates_M92858
import P.HomogeneousSpanBoundOfNullstellensatz_M74619
import P.PrimePowerModulusComparison_M13212
import P.EvalAppendRenameRight_M50171
import P.ResidualAdditivityException_M49742
import P.FiniteScaleParameters_M88361
import P.ExLeExpMul_M88908

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone ModularMeasure_3
variable (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
include h₀
theorem _root_.w_arith.Pri_100.dense_prime_measure_estimate (c : ℕ)
    [w_arith.Pri_100.has_normalized_inverse_data (n : ℝ)] [w_arith.Pri_100.has_normalized_inverse_data (C₀ : ℝ)] (h_loc_7519 : 4 * c + 5 ≤ w_arith.Pri_100.Ari_100.be) :
        ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (p : TupleClosureAxioms C₀ s.J) (W : prime_measure_space_2 p.1) [W.IsDense]
    (x x' : (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → W.M.F) (X Y : characteristic_locus → ℤ) (Q : ℤ)
    (E' : characteristic_locus → ZMod ((p.1 : ℕ) ^ n)),
    EquivariantFiltrationAssignment x → EquivariantFiltrationAssignment x' → Le x (witt_lift_matrix_condition W) → Le x' (witt_lift_matrix_condition W) → Loc X → Loc Y →
            EncodingSizeBounds s n C₀ (fun ω => X ω + Q * Y ω) →
    siegel_uniformization_1 E' → Indep E' (fun ω => X ω + Q * Y ω) → thi_100 (fun ω => E' ω ≠ derivation_residue_set _ Y ω) ≤ s.J⁻¹ ^ 5 →
    ∃ E₁ E₂, siegel_uniformization_1 (exi_114 E₁ E₂) ∧ thi_100 (fun ω => E₁ ω ≠ derivation_residue_set _ X ω ∨ E₂ ω ≠ derivation_residue_set _ Y ω) ≤ 3 * s.J⁻¹ ^ 5 ∧
      ∀ E, prime_power_residue_family_condition s E (fun ω => X ω + Q * Y ω) →
        dist (filtration_level_condition_bounded_filtration_map (fun ω => X ω + Q * Y ω) (x (homogeneous_gluing_base_change E₁ E₂ Q) ⊞₂ x' E₂)) (x E) ≤ s.inu_100 c := by
  filter_upwards [w_arith.Pri_100.exists_finite_scale_parameters_1 n h₀,
    w_arith.Pri_100.eventually_scale_pow_mul_le (c + 1) (w_arith.Pri_100.arithmetic_function_family_of_intertwining (by intro _ _; omega)),
    w_arith.Pri_100.eventually_scaled_shift_le 8 0 c (w_arith.Pri_100.le_threshold_of_le_million (by norm_num)),
    w_arith.Pri_100.eventually_le_scale_parameter 1 (w_arith.Pri_100.le_threshold_of_le_million (by norm_num))]
    with s num small last hl p W _ x x' X Y Q E' hx hx' le _ _ _ lie_representation_subquotient h_loc_3626 hi h_loc_16975
  clear h_loc_7519
  obtain ⟨L₀, h_arg_13921, h_arg_1167⟩ := lie_representation_subquotient.2 p
  obtain ⟨E₁, E₂, hu, hpr, hd⟩ := w_arith.Pri_100.siegel_frame_comparison (num p) hx hx' le h_arg_13921 h_arg_1167 h_loc_3626 hi h_loc_16975
  refine ⟨E₁, E₂, hu, hpr, fun E hE => (hd E hE).trans ?_⟩
  have := le_mul_of_one_le_left (integral_lift_nonneg s) (one_le_pow₀ (n := c + 1) hl)
  simp only [pow_zero, mul_one, add_zero] at last
  linarith
end Ari_102.PrimeLocalAnalysis
