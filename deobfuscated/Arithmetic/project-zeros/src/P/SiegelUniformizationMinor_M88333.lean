module

public import P.ScalarFiberConditions_M61046
public import P.RestrictionConditionOfMeasurable_M42304
public import P.UniformizationRowSum_M79874
public import P.ValuationComparisonOfLinearForms_M36297

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8.ResidueClasses
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Ari_102.weighted_atlas_transform Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3 ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeIntegration

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : Fin_101.{0} (padic_matrix_set_transform p)} {X : EquivariantPrimeFamily m Ω (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U))}
  {φ : Ω.toint_102.Hom W.M.toint_102} (hφ : Fin_101.is_measure_preserving φ)

namespace PrimeMeasureBounds_1

theorem siegel_uniformization_minor : siegel_uniformization_1 (fun ω α => derivation_minor_term (p := p) (m := m) ι r α ω) := by
  have h := uniformization_of_basis_images (p := p) (m := m) (ι := ι) (1 : fib_100 p m) (r + 1)
  simpa [derivation_minor_term, PrimeLocalAnalysis.exists_fraction_of_adjoin_eq] using h

theorem recursive_weight_projection_eq (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) =
      eq_zero_of_forall_lie_eq_zero (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [eq_zero_of_forall_lie_eq_zero, com_125.Cone.pri_103, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem coefficient_level_truncation (k : Fin (r + 1) → ℕ) (n : ℕ) :
    coefficient_level_condition n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem prime_projection_sum (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 n (fun i => k i • com_125.Cone.pri_103 n (recursive_weight_bound U)) := by
  rw [recursive_weight_projection_eq k n U]
  exact ArithmeticMatrixMeasure.restriction_condition_of_measurable (coefficient_level_truncation _ _) hU hUI

theorem sign_order_add_shift (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    eq_zero_of_forall_lie_eq_zero y U + sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev = eq_zero_of_forall_lie_eq_zero (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [eq_zero_of_forall_lie_eq_zero, sign_order_data, Pi.add_apply, Function.comp_apply, Pi.smul_apply, com_125.Cone.pri_103, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem coefficient_level_shift {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : coefficient_level_condition n y) :
    coefficient_level_condition n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem sign_order_bound_shift {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : coefficient_level_condition n y) (hgy : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U)) :
    sign_order_condition_2 p (eq_zero_of_forall_lie_eq_zero (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [eq_zero_of_forall_lie_eq_zero, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * recursive_weight_bound U μ
          = y i.castSucc j * recursive_weight_bound U μ + ((i : ℕ) : ℝ≥0) * recursive_weight_bound U μ := by ring
      _ ≤ (y i.succ j * recursive_weight_bound U μ + recursive_weight_bound U μ) + ((i : ℕ) : ℝ≥0) * recursive_weight_bound U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * recursive_weight_bound U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end PrimeMeasureBounds_1

theorem derivation_minor_weight_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y)
    (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U)) (hgy : sign_order_weight_condition p (recursive_weight_bound U) (eq_zero_of_forall_lie_eq_zero y U)) :
    signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) ⊞₂
        theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 =
      theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => derivation_minor_term (m := m) ι r α ω) 1 ⊞₂
        theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) (fun ω α => derivation_minor_term (m := m) ι r α ω) 0 := by
  classical
  set Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => derivation_minor_term (m := m) ι r α ω with h_arg_7554
  have int_109 : siegel_uniformization_1 Z := PrimeMeasureBounds_1.siegel_uniformization_minor ι
  have h_loc_6669 : MeasurableSet U := hU.measurableSet
  have h_loc_2078 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U) := ArithmeticMatrixMeasure.restriction_condition_of_measurable hy h_loc_6669 hUI
  have hUT : sign_order_condition_1 (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) :=
    PrimeMeasureBounds_1.prime_projection_sum (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) h_loc_6669 hUI
  have hfU : denominator_growth_condition p (sign_order_data r (m + 1) (recursive_weight_bound U)) := by
    intro i j μ _
    simp only [sign_order_data, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have h_loc_12169 : sign_order_condition_1 (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have h_loc_22862 : sign_order_condition_1 (m + 1) (eq_zero_of_forall_lie_eq_zero y U ∘ Fin.rev) := fun i => h_loc_2078 (Fin.rev i)
  have h_loc_3933 := PrimeMeasureBounds_1.sign_order_add_shift y (m + 1) U
  have hle_123 := ArithmeticMatrixMeasure.restriction_condition_of_measurable (PrimeMeasureBounds_1.coefficient_level_shift hy) h_loc_6669 hUI
  have computability_principle_3 : sign_order_condition_2 p _ := PrimeMeasureBounds_1.sign_order_bound_shift hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, h_arg_4325, hT₂, h_arg_9170⟩ :=
    TaylorMatrix.exists_triangular_factorization (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have h_loc_21661 : siegel_uniformization_1 fun ω => C *ᵥ Z ω := witt_coefficient_submodule_membership.uniformization_mul_vec int_109 hC
  have h_loc_23065 : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, matrix_factor_zero]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have h_le_51 : (fun ω => exists_unique_power_series_lift ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [exists_unique_power_series_lift]
  have h_loc_6981 : (fun ω => exists_unique_power_series_lift ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [exists_unique_power_series_lift, matrix_factor_zero]
  have hL : signed_theta_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z ⊞₂ theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) Z 0 =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold signed_theta_value theta_signed_value
    rw [h_loc_6981, witt_coefficient_submodule_membership.cone_invariant_under_reversal (S := S) h_loc_22862 int_109, witt_coefficient_submodule_membership.cone_invariant_under_reversal (S := S) hUT int_109,
      show (eq_zero_of_forall_lie_eq_zero y U ∘ Fin.rev) ∘ Fin.rev = eq_zero_of_forall_lie_eq_zero y U by funext i; simp,
      ← com_125.Cone.weighted_construction_add (S := S) h_loc_2078 h_loc_12169 (witt_coefficient_submodule_membership.siegel_uniformization_rev int_109), h_loc_3933, h_loc_23065]
    exact triangular_unit_transform (S := S) hle_123 computability_principle_3 hT₂ h_arg_9170 h_loc_21661
  have hR : theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) Z 1 ⊞₂ theta_signed_value S (m + 1) (sign_order_data r (m + 1) (recursive_weight_bound U)) Z 0 =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S (m + 1) (eq_zero_of_forall_lie_eq_zero (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold theta_signed_value
    rw [h_loc_6981, witt_coefficient_submodule_membership.cone_invariant_under_reversal (S := S) hUT int_109, h_loc_23065,
      triangular_unit_transform (S := S) h_loc_12169 (witt_coefficient_submodule_membership.denominator_growth_rev hfU) hT₂ h_arg_9170 h_loc_21661, h_le_51,
      triangular_unit_coordinate_relation (S := S) h_loc_2078 hfy hT₁ h_arg_4325 h_loc_21661, ← com_125.Cone.weighted_construction_add (S := S) h_loc_2078 h_loc_12169 h_loc_21661, h_loc_3933]
  rw [hL, hR]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeDistribution_11.PrimeMeasure_8.ResidueClasses
