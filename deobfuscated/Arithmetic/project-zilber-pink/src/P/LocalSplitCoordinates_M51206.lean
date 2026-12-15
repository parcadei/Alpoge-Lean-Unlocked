module
public import P.FiniteSystemHypotheses_M63480
public import P.ComparisonFactorsNeZero_M86731
public import P.ValuationMatrixComp_M19817
public import P.CoordinateFactorsNeZero_M88714
public import P.MaximalIdealMapFixed_M92488
public import P.PreservedUnderNonnegShift_M98724
public import P.MaximalIdealMapFixed_M66853
public import P.EntropyLeLogCardOfLoc_M03106
public import P.BoundedAndZeroSmul_M44795
public import P.MaskedCoefficientConditionOfBounds_M59638

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

namespace RankOneComparisonData
variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair}

theorem local_pair_observes_coordinate (p : PadicComplexValuation L) (i : κ × Fin D.N) : observable_relation (D.local_coordinate_pair X p i) (X i) := by
  intro o o' h
  simp only [local_coordinate_pair, integral_coordinate_lift, coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, h]

theorem split_fiber_coordinate_observable (i : κ × Fin D.N) : observable_relation (D.split_fiber_coordinates X i) (X i) := by
  intro o o' h
  simp only [split_fiber_coordinates, integral_coordinate_lift, coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, h]

theorem observable_local_pair (p : PadicComplexValuation L) : observable_relation (fun o i => D.local_coordinate_pair X p i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.local_pair_observes_coordinate p i o o' (congrFun h i)

theorem split_coordinates_observable : observable_relation (fun o i => D.split_fiber_coordinates X i o) (fun o i => X i o) := by
  intro o o' h
  funext i
  exact D.split_fiber_coordinate_observable i o o' (congrFun h i)

theorem uniformization_components (hX : siegel_uniformization_1 fun o i => X i o) : (∀ i, siegel_uniformization_1 (X i)) ∧ joint_observable_condition X := joint_iff_marginals_and_independence.mp hX

theorem loc_local_coordinate_pair (hX : siegel_uniformization_1 fun o i => X i o) (p : PadicComplexValuation L) (i : κ × Fin D.N) : Loc (D.local_coordinate_pair X p i) :=
  ((D.uniformization_components hX).1 i).1.smooth_curve_pair_function (D.local_pair_observes_coordinate p i)

theorem joint_local_coordinate_pair (hX : siegel_uniformization_1 fun o i => X i o) (p : PadicComplexValuation L) : joint_observable_condition (D.local_coordinate_pair X p) :=
  com_125.joint_observable_condition.joint_observable_of_related (D.uniformization_components hX).2 (D.local_pair_observes_coordinate p)

theorem local_split_coordinates (hX : siegel_uniformization_1 fun o i => X i o) : Loc fun o i => D.split_fiber_coordinates X i o :=
  Loc.wei_100 fun i => ((D.uniformization_components hX).1 i).1.smooth_curve_pair_function (D.split_fiber_coordinate_observable i)

open Classical in
theorem padic_coordinate_mem_polar_cone (hX : siegel_uniformization_1 fun o i => X i o) (p : PadicComplexValuation L) : mem_polar_cone_1 (D.padic_coordinate_value X p) := by
  unfold padic_coordinate_value
  split_ifs
  · exact ScaleStepHypotheses.weighted_iterate_mem_polar w.toMaskedCoefficientBounds _ _ (D.joint_local_coordinate_pair hX p) (D.loc_local_coordinate_pair hX p)
  · exact (mem_polar_cone_of_local (D.local_split_coordinates hX)).smul _

open Classical in
theorem bounded_padic_coordinates (hX : siegel_uniformization_1 fun o i => X i o) (p : PadicComplexValuation L) : bou_100 (fun o i => X i o) (D.padic_coordinate_value X p) := by
  unfold padic_coordinate_value
  split_ifs
  · exact (ScaleStepHypotheses.bounded_parameter_of_local_family w.toMaskedCoefficientBounds _ _ (D.loc_local_coordinate_pair hX p)).mono (D.observable_local_pair p)
  · exact Ari_102.PrimeLocalAnalysis.WeightFiltrationSplitting.bounded_and_zero_smul ((bounded_parameter_set_of_loc (D.local_split_coordinates hX)).mono D.split_coordinates_observable) _

open Classical in
theorem padic_masked_bounds (hX : siegel_uniformization_1 fun o i => X i o) (p : PadicComplexValuation L) : satisfies_masked_bounds w.toMaskedCoefficientBounds (D.padic_coordinate_value X p) := by
  unfold padic_coordinate_value
  split_ifs
  · exact ScaleStepHypotheses.masked_bounds_of_iterate w.toMaskedCoefficientBounds _ _ (D.joint_local_coordinate_pair hX p) (D.loc_local_coordinate_pair hX p)
  · exact (valuation_condition_of_local_1 (D.local_split_coordinates hX)).smul _

theorem section_finite_action (hX : siegel_uniformization_1 fun o i => X i o) :
    (D.section_coordinate_condition X).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧ mem_polar_cone_1 (D.section_coordinate_condition X) ∧ bou_100 (fun o i => X i o) (D.section_coordinate_condition X) :=
  ⟨(mem_polar_cone_of_local (D.local_split_coordinates hX)).mul_volume_ball_le_lintegral_of_circle_average, mem_polar_cone_of_local (D.local_split_coordinates hX), (bounded_parameter_set_of_loc (D.local_split_coordinates hX)).mono D.split_coordinates_observable⟩


theorem one_le_beta_1 : 1 ≤ D.g.β := (one_le_pow₀ D.one_le_radius).trans D.pow_le_beta

theorem two_le_scale_2 : (2 : ℝ) ≤ D.sc.T := by
  have h : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  exact h.trans D.modulus_le_two_mul_pow

theorem beta_mul_scale_pos : 0 < D.g.β * D.sc.T := mul_pos (by linarith [D.one_le_beta_1]) (by linarith [D.two_le_scale_2])

theorem log_card_coordinate_extension_le : Real.log (Fintype.card (mem_of_coordinate_extension w.D representation_mem_of_pair)) ≤ D.z := by
  have h : Real.log (Fintype.card (mem_of_coordinate_extension w.D representation_mem_of_pair)) = (Fintype.card w.D : ℝ) * Real.log representation_mem_of_pair := by
    show Real.log (Fintype.card (w.D → ZMod representation_mem_of_pair)) = _
    rw [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
  rw [h]; exact D.card_mul_log_le

theorem z_nonneg : 0 ≤ D.z := by
  have h : (1 : ℝ) ≤ Fintype.card (mem_of_coordinate_extension w.D representation_mem_of_pair) := by exact_mod_cast Fintype.card_pos
  exact (Real.log_nonneg h).trans D.log_card_coordinate_extension_le

open Classical in
theorem padic_coordinate_norm_le (hX : siegel_uniformization_1 fun o i => X i o) {p : PadicComplexValuation L} (hp : p ∈ D.Ps ∪ D.P₂) :
    isi_100 (D.padic_coordinate_value X p) ≤ min (D.padic_complex_weight p) (D.g.β * D.sc.T) * Real.sqrt (Fintype.card κ * D.N * D.z) := by
  set m := min (D.padic_complex_weight p) (D.g.β * D.sc.T) with hm
  have hz := D.z_nonneg
  have hcard : (Fintype.card (κ × Fin D.N) : ℝ) = Fintype.card κ * D.N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hA : 0 ≤ (Fintype.card κ : ℝ) * D.N * D.z := by positivity
  have hsq : (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
    rw [mul_pow, Real.sq_sqrt hA]
  have h_cont_93 : ∀ i, H (X i) ≤ D.z := fun i => by
    rw [((D.uniformization_components hX).1 i).H]; exact D.log_card_coordinate_extension_le
  by_cases hP : p ∈ D.Ps
  · have hm0 : 0 ≤ m := le_min (by simp only [padic_complex_weight, if_pos hP]; exact D.weight_nonneg_2 p) D.beta_mul_scale_pos.le
    have hs : ∀ i : κ × Fin D.N, ((D.s i.1 p).toNNReal : ℝ) ≤ m := fun i => by
      rw [Real.coe_toNNReal']
      refine max_le (le_min ?_ ?_) hm0
      · simp only [padic_complex_weight, if_pos hP]; exact D.valuation_map_le_one_of_mem _ _
      · rcases D.scale_eq_zero_or_bounded i.1 p with h | h
        · rw [h]; exact D.beta_mul_scale_pos.le
        · exact h.2
    have key : isi_100 (D.padic_coordinate_value X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [padic_coordinate_value, if_pos hP]
      rw [ScaleStepHypotheses.height_recurrence_bound w.toMaskedCoefficientBounds _ _ (D.joint_local_coordinate_pair hX p) (D.loc_local_coordinate_pair hX p)]
      calc ∑ i, ((D.s i.1 p).toNNReal : ℝ) ^ 2 * H (D.local_coordinate_pair X p i)
          ≤ ∑ _i : κ × Fin D.N, m ^ 2 * D.z := by
            refine Finset.sum_le_sum fun i _ => ?_
            have h1 : H (D.local_coordinate_pair X p i) ≤ D.z :=
              (entropy_le_of_observable ((D.uniformization_components hX).1 i).1 (D.local_pair_observes_coordinate p i)).trans (h_cont_93 i)
            exact mul_le_mul (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hs i) 2) h1 (entropy_nonneg _) (sq_nonneg _)
        _ = m ^ 2 * (Fintype.card κ * D.N * D.z) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; ring
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by positivity) two_ne_zero).1 key
  · have hQ : p ∈ D.P₂ := (Finset.mem_union.1 hp).resolve_left hP
    have ha₂ : 0 ≤ D.a₂ := (div_nonneg (by linarith [D.one_le_beta_1]) (by linarith [D.two_le_scale_2])).trans D.beta_div_scale_le
    have h_loc_17229 : m = D.a₂ := by
      simp only [hm, padic_complex_weight, if_neg hP, if_pos hQ]; exact min_eq_left D.second_parameter_le_beta_mul
    have key : isi_100 (D.padic_coordinate_value X p) ^ 2 ≤ (m * Real.sqrt (Fintype.card κ * D.N * D.z)) ^ 2 := by
      rw [hsq]
      simp only [padic_coordinate_value, if_neg hP]
      rw [MetricCone.gauss_valuation_smul, mul_pow, section_coordinate_condition, local_value_sq_eq (D.local_split_coordinates hX), Real.coe_toNNReal _ ha₂, h_loc_17229]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      calc H (fun o i => D.split_fiber_coordinates X i o) ≤ H (fun o i => X i o) := entropy_le_of_observable (hX.1) D.split_coordinates_observable
        _ = (Fintype.card (κ × Fin D.N) : ℝ) * Real.log (Fintype.card (mem_of_coordinate_extension w.D representation_mem_of_pair)) := by
            rw [hX.H, Fintype.card_fun, Nat.cast_pow, Real.log_pow]
        _ ≤ (Fintype.card (κ × Fin D.N) : ℝ) * D.z :=
            mul_le_mul_of_nonneg_left D.log_card_coordinate_extension_le (Nat.cast_nonneg _)
        _ = Fintype.card κ * D.N * D.z := by rw [hcard]
    exact (pow_le_pow_iff_left₀ (dist_nonneg) (by rw [h_loc_17229]; positivity) two_ne_zero).1 key

open Classical in
theorem local_divisor_measure_le_1 (hX : siegel_uniformization_1 fun o i => X i o) :
    w.local_divisor_measure (D.ν X) ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * (min (D.padic_complex_weight p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)) :=
  local_divisor_measure_le (D.padic_coordinate_value X) _ fun p hp => by
    rw [maximal_ideal_map_fixed (D.padic_coordinate_mem_polar_cone hX p).mul_volume_ball_le_lintegral_of_circle_average]
    exact D.padic_coordinate_norm_le hX hp

open Classical in
theorem sum_reduced_coordinate_pairs (hX : siegel_uniformization_1 fun o i => X i o) {p : PadicComplexValuation L} (hp : p ∈ D.Ps ∪ D.P₂) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun i : κ × Fin D.N => (D.affine_product_remainder_le i.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family 1 (fun o => reduce_coordinates (add_le_pow_add_succ i.1) (X i o)) o),
        optional_coordinate_row (D.Ω i.1) (reduce_coordinates (add_le_pow_add_succ i.1) (X i o)), integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)))) = D.padic_coordinate_value X p :=
  AdelicHaarMeasure.sum_reduced_combined_coordinates D hX hp

open Classical in
theorem sum_reduced_conjugates (hX : siegel_uniformization_1 fun o i => X i o) {p : PadicComplexValuation L} (hp : p ∈ D.Ps ∪ D.P₂) :
    prime_power_fiber_scaling_finset_sum Finset.univ (fun i : κ × Fin D.N => (D.affine_product_remainder_le i.1 p).toNNReal • witt_lift_matrix_condition w.W (fun o =>
      (Ideal.Quotient.mk (D.padic_prime_ideal p) (w.conjugate_integer_family D.σ (X i) o), optional_coordinate_row (D.Ω i.1) (X i o), ()))) = D.padic_coordinate_value X p :=
  ContinuousFieldMeasure.weighted_conjugate_residue_sum D hX hp

open Classical in
theorem weighted_log_sum_bound_1 (hX : siegel_uniformization_1 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ i : κ × Fin D.N, D.affine_product_remainder_le i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) ≤
      polynomial_sum_bound (D.ν X) (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) +
        polynomial_sum_bound (D.ν X) (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) :=
  FundamentalDomainMeasure.lifted_coordinate_log_bound D hX

end RankOneComparisonData
end com_125.Field.Quantitative_1
