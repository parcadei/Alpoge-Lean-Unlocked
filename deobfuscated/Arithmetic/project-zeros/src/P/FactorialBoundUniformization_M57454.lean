module
public import P.FieldRangeLeOfRatiosGenerate_M31020
public import P.WeightLeOfValuationLe_M06871
public import P.ReduceLieEquation_M12329
public import P.FamilyBoundSmul_M19925

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

omit [W.IsDense] in
theorem factorial_bound_uniformization : siegel_uniformization_1 (sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r) := by
  have h := uniformization_of_basis_images (ι := ι) (1 : fib_100 p 0) (r + 1)
  have e : (fun ω (l : Fin (r + 1)) => exists_valuation_comparison_family ι (PrimeLocalAnalysis.exists_fraction_of_adjoin_eq (1 : fib_100 p 0) l) ω) = sum_sq_norm_inner_matrix_mul_vec_eq (p := p) ι r := by
    funext ω l
    simp only [sum_sq_norm_inner_matrix_mul_vec_eq]
    rw [PrimeLinearIndependence_1.is_algebraic_of_polynomial_relation]
  rwa [e] at h

omit [W.IsDense] in
theorem sign_order_of_open (hW : com_125.pri_102) (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) : sign_order_condition_1 1 (sign_order_data r 1 (recursive_weight_bound U)) := by
  intro i
  have h := com_125.Cone.PrimeMeasures_2.prime_projection_bound (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  have e : sign_order_data r 1 (recursive_weight_bound U) i = ((r - (i : ℕ) : ℕ) : ℝ≥0) • com_125.Cone.pri_103 1 (recursive_weight_bound U) := by
    funext k μ
    simp only [sign_order_data, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
  rw [e]
  exact com_125.PrimeMeasureEstimates_2.family_bound_smul_1 _ h

theorem sign_order_zero_outside : ∀ i j, ∀ μ ∉ U, sign_order_data r 1 (recursive_weight_bound U) i j μ = 0 := by
  intro i j μ hμ
  simp only [sign_order_data, Pi.smul_apply]
  unfold com_125.Cone.pri_103
  split_ifs
  · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
  · simp

theorem prime_sign_of_recursive_bound : prime_sign_condition p (sign_order_data r 1 (recursive_weight_bound U)) := by
  refine ⟨fun i j μ _ => ?_, fun i j μ _ => ?_⟩
  · simp only [sign_order_data, Pi.smul_apply]
    exact nsmul_le_nsmul_left zero_le (by simp only [Fin.val_succ, Fin.coe_castSucc]; omega)
  · simp only [sign_order_data, Pi.smul_apply]
    unfold com_125.Cone.pri_103
    rw [if_neg (by omega)]
    simp

theorem recursive_sign_data_prime_condition : sign_order_weight_condition p (fun μ => μ.toNNReal) (sign_order_data r 1 (recursive_weight_bound U)) := by
  intro i j μ _
  have hir := i.isLt
  have hi : r - (i.castSucc : ℕ) = (r - (i.succ : ℕ)) + 1 := by
    simp only [Fin.val_succ, Fin.coe_castSucc]; omega
  have hb : com_125.Cone.pri_103 1 (recursive_weight_bound U) j μ ≤ μ.toNNReal := by
    unfold com_125.Cone.pri_103
    split_ifs
    · by_cases hμ : μ ∈ U
      · simp [recursive_weight_bound, Set.indicator_of_mem hμ]
      · simp [recursive_weight_bound, Set.indicator_of_notMem hμ]
    · exact zero_le
  simp only [sign_order_data, Pi.smul_apply, hi, succ_nsmul]
  exact add_le_add le_rfl hb

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeUltrascale
