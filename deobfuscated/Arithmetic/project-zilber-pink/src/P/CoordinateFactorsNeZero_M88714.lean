module
public import P.FiniteSystemHypotheses_M63480
public import P.MaximalIdealMapFixed_M92488
public import P.FinsetSumMemCone_M52545
public import P.EntropyLeLogCardOfLoc_M03106
public import P.PrimePowerLiftConditionReindex_M74183

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace com_125.Field.Quantitative_1.FundamentalDomainMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels MetricCone com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : FlatUltrafilterModel L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {add_le_pow_add_succ : κ → ℕ} [∀ α, NeZero (add_le_pow_add_succ α)] {representation_mem_of_pair : ℕ} [NeZero representation_mem_of_pair]

variable (D : RankOneComparisonData w c c₁ k κ add_le_pow_add_succ representation_mem_of_pair) {X : κ × Fin D.N → characteristic_locus → mem_of_coordinate_extension w.D representation_mem_of_pair}

theorem coordinate_factors_ne_zero (α : κ) : D.M α ≠ 0 ∧ D.v' α ≠ 0 := by
  have h1 : add_le_pow_add_succ α ≠ 0 := NeZero.ne _
  have h2 : representation_mem_of_pair ≠ 0 := NeZero.ne _
  rw [D.factor_eq_prime_prod α] at h1
  rw [D.eq_mul_factor α] at h2
  simp only [RankOneComparisonData.M, RankOneComparisonData.N₀, ne_eq, mul_eq_zero, not_or] at h1 h2 ⊢
  tauto

theorem first_vector_ne_zero : D.v₁ ≠ 0 := by
  intro h
  have h1 := D.scale_pow_le_1
  rw [h, Nat.cast_zero] at h1
  have : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.hundred_le_thirtieth_power]) c
  linarith

open Classical in
theorem lifted_coordinate_log_bound (hX : siegel_uniformization_1 fun o i => X i o) :
    ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * ∑ i : κ × Fin D.N, D.affine_product_remainder_le i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) ≤
      polynomial_sum_bound (D.ν X) (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) +
        polynomial_sum_bound (D.ν X) (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) := by
  haveI : NeZero w.m0 := ⟨w.radial_contraction.initial_index_pos_1.ne'⟩
  haveI : NeZero D.v₁ := ⟨first_vector_ne_zero D⟩
  haveI : ∀ α, NeZero (D.M α) := fun α => ⟨(coordinate_factors_ne_zero D α).1⟩
  haveI : ∀ α, NeZero (D.v' α) := fun α => ⟨(coordinate_factors_ne_zero D α).2⟩
  haveI : ∀ α, NeZero (D.v₁ * D.v' α) := fun α => ⟨mul_ne_zero (first_vector_ne_zero D) (coordinate_factors_ne_zero D α).2⟩
  have hlo_100 : ∀ α, add_le_pow_add_succ α = w.m0 * D.M α * D.v₁ := fun α => by
    rw [D.factor_eq_prime_prod α]; simp only [RankOneComparisonData.M, RankOneComparisonData.N₀]; ring
  have h_loc_18040 : ∀ α, representation_mem_of_pair = add_le_pow_add_succ α * D.v' α := D.eq_mul_factor
  have h_le_5808 := joint_iff_marginals_and_independence.mp hX
  have exists_det_difference_representation : ∀ α (x y : mem_of_coordinate_extension w.D representation_mem_of_pair),
      split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) x = split_witt_coordinates w.m0 (D.M α) (D.v₁ * D.v' α) y →
      split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) x = split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) y ∧
        integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) x = integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) y := by
    intro α x y hxy
    have h := split_lift_pair_identity (D := w.D) (hlo_100 α) (h_loc_18040 α)
    have h' : Setoid.ker (fun x : mem_of_coordinate_extension w.D representation_mem_of_pair =>
        (split_modular_coordinates w.m0 (D.M α) D.v₁ (add_le_pow_add_succ α) x, integral_coordinate_lift_1 (add_le_pow_add_succ α) (D.v' α) x)) x y := by
      rw [← h]; exact Setoid.ker_def.mpr hxy
    exact Prod.ext_iff.mp (Setoid.ker_def.mp h')
  have htop : ∀ i : κ × Fin D.N, siegel_uniformization_1 fun o => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o) := fun i =>
    uniformization_right (integral_coordinate_lift_relation (hlo_100 i.1) (h_loc_18040 i.1) (h_le_5808.1 i))
  have h_loc_11894 : ∀ i : κ × Fin D.N, siegel_uniformization_1 fun o => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o) := fun i =>
    uniformization_right (change_modulus_split_modular (hlo_100 i.1) (h_loc_18040 i.1) (h_le_5808.1 i))
  have hcard : ∀ α, Real.log (Nat.card (D.FiniteSystemHypotheses α)) =
      Real.log (Fintype.card (w.D → ZMod (D.v' α))) +
        Real.log (Fintype.card ((w.D → ZMod D.v₁) × mem_of_coordinate_extension w.D w.m0)) := by
    intro α
    have e : Nat.card (D.FiniteSystemHypotheses α) = Fintype.card (w.D → ZMod (D.v' α)) *
        Fintype.card ((w.D → ZMod D.v₁) × mem_of_coordinate_extension w.D w.m0) := by
      rw [Nat.card_eq_fintype_card]
      simp only [RankOneComparisonData.FiniteSystemHypotheses, mem_of_coordinate_extension, Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow]
      ring
    rw [e, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have local_exponent_sum_sub_correction : ∀ {Γ : κ × Fin D.N → Type} (Z : ∀ i, characteristic_locus → Γ i), joint_observable_condition Z → (∀ i, Loc (Z i)) →
      (∀ i, observable_relation (D.coordinate_system_data X i) (Z i)) → ∀ (t : κ × Fin D.N → ℝ) (p : PadicComplexValuation L),
      ∑ i, t i * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) ≤
        (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o))
            ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W Z fun i => (t i).toNNReal)) +
          (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o))
            ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (exists_iterate_close_to_constant w.W Z fun i => (t i).toNNReal)) := by
    intro Γ Z int_109 hL hR t p
    have hT := ScaleStepHypotheses.weighted_log_card_estimate w.toMaskedCoefficientBounds Z (fun i => (t i).toNNReal) int_109 hL
      (A := fun i o => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) htop
      (fun i o o' h => (exists_det_difference_representation i.1 _ _ (hR i o o' h)).2) p
    have hC := ScaleStepHypotheses.weighted_log_card_estimate w.toMaskedCoefficientBounds Z (fun i => (t i).toNNReal) int_109 hL
      (A := fun i o => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o)) h_loc_11894
      (fun i o o' h => (exists_det_difference_representation i.1 _ _ (hR i o o' h)).1) p
    refine le_trans ?_ (add_le_add hT hC)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [hcard i.1, ← mul_add]
    exact mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _)
      (add_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos))
        (Real.log_nonneg (Nat.one_le_cast.mpr Fintype.card_pos)))
  have h_loc_7251 : ∀ p ∈ D.Ps ∪ D.P₂, ∑ i : κ × Fin D.N, D.affine_product_remainder_le i.1 p * Real.log (Nat.card (D.FiniteSystemHypotheses i.1)) ≤
      (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W fun o i => integral_coordinate_lift_1 (add_le_pow_add_succ i.1) (D.v' i.1) (X i o)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (D.padic_coordinate_value X p)) +
        (w.exists_alg_closed_valuation_extension p).b (witt_lift_matrix_condition w.W fun o i => split_modular_coordinates w.m0 (D.M i.1) D.v₁ (add_le_pow_add_succ i.1) (X i o))
          ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (D.padic_coordinate_value X p)) := by
    intro p hp
    by_cases hPs : p ∈ D.Ps
    · have int_109 : joint_observable_condition (D.local_coordinate_pair X p) := com_125.joint_observable_condition.joint_observable_of_related h_le_5808.2 fun i o o' h => by
        simp only [RankOneComparisonData.local_coordinate_pair, RankOneComparisonData.integral_coordinate_lift, RankOneComparisonData.coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, h]
      have hR : ∀ i, observable_relation (D.coordinate_system_data X i) (D.local_coordinate_pair X p i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.padic_coordinate_value X p = exists_iterate_close_to_constant w.W (D.local_coordinate_pair X p) fun i => (D.affine_product_remainder_le i.1 p).toNNReal := by
        simp only [RankOneComparisonData.padic_coordinate_value, RankOneComparisonData.affine_product_remainder_le, hPs, if_true]
      rw [ht]
      exact local_exponent_sum_sub_correction _ int_109 int_109.1 hR _ p
    · have hP₂ : p ∈ D.P₂ := by
        rcases Finset.mem_union.mp hp with h | h
        · exact absurd h hPs
        · exact h
      have int_109 : joint_observable_condition (D.split_fiber_coordinates X) := com_125.joint_observable_condition.joint_observable_of_related h_le_5808.2 fun i o o' h => by
        simp only [RankOneComparisonData.split_fiber_coordinates, RankOneComparisonData.integral_coordinate_lift, RankOneComparisonData.coordinate_system_data, FlatUltrafilterModel.conjugate_integer_family, h]
      have hR : ∀ i, observable_relation (D.coordinate_system_data X i) (D.split_fiber_coordinates X i) := fun i o o' h => congrArg Prod.snd h
      have ht : D.padic_coordinate_value X p = exists_iterate_close_to_constant w.W (D.split_fiber_coordinates X) fun i => (D.affine_product_remainder_le i.1 p).toNNReal := by
        have e : (fun i : κ × Fin D.N => (D.affine_product_remainder_le i.1 p).toNNReal) =
            D.a₂.toNNReal • (1 : κ × Fin D.N → ℝ≥0) := by
          funext i
          simp [RankOneComparisonData.affine_product_remainder_le, hPs, hP₂]
        rw [e, com_125.close_to_constant_smul, com_125.first_iterate_eq_joint_value w.W int_109 int_109.1]
        simp only [RankOneComparisonData.padic_coordinate_value, hPs, if_false, RankOneComparisonData.section_coordinate_condition]
      rw [ht]
      exact local_exponent_sum_sub_correction _ int_109 int_109.1 hR _ p
  have hwt : ∀ p : PadicComplexValuation L, 0 ≤ w.log_place_weight p := fun p => by
    unfold Ext.log_place_weight
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)) (Nat.cast_nonneg _)
  have hb : ∀ y, polynomial_sum_bound (D.ν X) y =
      ∑ p ∈ D.Ps ∪ D.P₂, w.log_place_weight p * (w.exists_alg_closed_valuation_extension p).b y ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent (D.padic_coordinate_value X p)) := by
    intro y
    unfold polynomial_sum_bound
    rw [RankOneComparisonData.ν, local_divisor_spaces_support]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [local_component_eq _ hp]
  rw [hb, hb, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (h_loc_7251 p hp) (hwt p)

end com_125.Field.Quantitative_1.FundamentalDomainMeasure
