module
public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.PolynomialExpressionBoundMapOfMonomial_M92575
public import P.BoxGluingCoordinate_M38897
public import P.WeightedMatrixConditionZero_M79788
public import P.GluingAtSucc_M39147
public import P.GeneratorsAddEqBox_M12198
public import P.InverseTorusActionCongruentUpToUnit_M42964

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone

variable {p m : ℕ} [Fact p.Prime] {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {κ : ℝ} (X : EquivariantPrimeFamily m Ω κ)

theorem box_gluing_coordinate (k : ℕ →₀ ℤ) (w : weighted_polynomial_submodule_of_lattice_pairs p m) (j : ℕ) : signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => X.ζ (homogeneous_gluing_base_change w j) := by
  exact PrimeFiberMeasure_1.box_gluing_coordinate X k w j

theorem character_sum_coordinates (k : ℕ →₀ ℤ) {ι : Type} [Fintype ι] (w : ι → weighted_polynomial_submodule_of_lattice_pairs p m) (j : ι → ℕ) (a : ι → ℝ≥0) :
    signed_level_condition (X.sq_box_card_le_pow k) p fun _ (_ : Unit) => prime_power_fiber_scaling_finset_sum Finset.univ fun i => a i • X.ζ (homogeneous_gluing_base_change (w i) (j i)) := by
  exact PrimeRestriction.character_sum_coordinates X k w j a

theorem slice_measure_singleton_zero (hκ : 0 < κ) {k : ℕ →₀ ℤ} (hk : k ≠ 0) (a : ℝ) : (X.sq_box_card_le_pow k).up.exists_computable_theta_level {a} = 0 := by
  exact LocalMeasureContinuity.slice_measure_singleton_zero X hκ hk a

theorem box_lift_add (k k' : ℕ →₀ ℤ) : (X.sq_box_card_le_pow (k + k')).up = (X.sq_box_card_le_pow k).up ⊞₂ (X.sq_box_card_le_pow k').up := by
  exact PrimeDensity_4.box_lift_add X k k'

theorem lie_equations_linearized_chart {k : ℕ →₀ ℤ} (hk : ∀ l, 0 ≤ k l) :
    (X.sq_box_card_le_pow k).up = prime_power_fiber_scaling_finset_sum k.support fun l => ((k l).toNat : ℝ≥0) • X.ζ (map_aeval_eq_zero_of_ker_le (lie_preservation_equations l : weighted_polynomial_submodule_of_lattice_pairs p m)) := by
  exact PrimeDensity_4.lie_equations_linearized_chart X hk

theorem inverse_torus_action_congruent_up_to_unit {k : ℕ →₀ ℤ} {ι : Type} {y : ℕ → ι → Ω.F} (h : signed_level_condition (X.sq_box_card_le_pow k) p y) (t : ι → (padic_matrix_set_transform p)ˣ) :
    con_103 p (fun D i => unit_action_hom ((X.sq_box_card_le_pow (-k)).tor p D (t i))⁻¹ • y D i)
      fun D i => unit_action_hom ((X.sq_box_card_le_pow k).tor p D (t i)) • y D i := by
  exact PrimeMassNormalization.inverse_torus_action_congruent_up_to_unit X h t

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
