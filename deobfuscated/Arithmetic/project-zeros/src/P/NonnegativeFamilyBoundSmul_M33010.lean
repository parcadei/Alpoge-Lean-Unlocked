module

public import P.PadicPointProximity_M70871

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field com_125.Field.Quantitative_1 ExtendedRiemannHypothesis_1.DiscreteScaleBounds

theorem nonnegative_family_bound_smul_4 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : nonnegative_function_family_bound n a) (t : ℝ≥0) : nonnegative_function_family_bound n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa only [Pi.smul_apply] using (hm m).const_smul t
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · funext μ
    simp [hz m hm']

theorem sign_order_family_bound {n r : ℕ} {b c : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b) (hc : nonnegative_function_family_bound n c) (i : Fin (r + 1)) :
    nonnegative_function_family_bound n (sign_order_of_bounds r b c i) := by
  obtain ⟨dedekind_bound_of_eliminant, ⟨B, hB⟩, noe_100, hbz⟩ := hb
  obtain ⟨commute_adjoin_of_commute_pow, ⟨C, hC⟩, hcd, hcz⟩ := hc
  refine ⟨fun m => ?_, ⟨((r - (i : ℕ) : ℕ) : ℝ≥0) * B + C, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b m μ + c m μ
    exact (measurable_const.mul (dedekind_bound_of_eliminant m)).add (commute_adjoin_of_commute_pow m)
  · simp only [sign_order_of_bounds]
    exact add_le_add (mul_le_mul_of_nonneg_left (hB m μ) (by positivity)) (hC m μ)
  · simp only [sign_order_of_bounds]
    exact add_le_add (mul_le_mul_of_nonneg_left (noe_100 m μ) (by positivity)) (hcd m μ)
  · funext μ
    simp [sign_order_of_bounds, hbz m hm, hcz m hm]

theorem adjoint_weight_to_nnreal_le {r : ℕ} {a μ : ℝ} (ha : 0 < a) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 2 * a) (i : Fin (r + 1)) :
    ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal ≤ (r : ℝ≥0) := by
  rw [Real.toNNReal_le_iff_le_coe]
  push_cast
  have exc_101 : 0 ≤ 2 * μ / (3 * a) := by positivity
  have mem_base_of_mem_dvr_localizations : 2 * μ / (3 * a) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have mul_vec_mem_kernel : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hir : ((i : ℕ) : ℝ) ≤ r := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  simp only [ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation]
  nlinarith [mul_nonneg exc_101 (sub_nonneg.2 hir), mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) mul_vec_mem_kernel]

theorem sign_order_profile_nonnegative_bound {n r : ℕ} {a : ℝ} (ha : 0 < a) {b c : ℕ → ℝ → ℝ≥0} (hb : nonnegative_function_family_bound n b)
    (hc : nonnegative_function_family_bound n c) (hbs : ∀ j μ, b j μ ≠ 0 → 0 ≤ μ ∧ μ ≤ 2 * a) (i : Fin (r + 1)) :
    nonnegative_function_family_bound n (sign_order_of_profiles r a b c i) := by
  obtain ⟨dedekind_bound_of_eliminant, ⟨B, hB⟩, noe_100, hbz⟩ := hb
  obtain ⟨commute_adjoin_of_commute_pow, ⟨C, hC⟩, hcd, hcz⟩ := hc
  have co_mul_vec_eq_map_of_real_mul_vec : ∀ j μ, ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * b j μ ≤
      (r : ℝ≥0) * B := by
    intro j μ
    by_cases h0 : b j μ = 0
    · simp [h0]
    obtain ⟨hμ0, hμ1⟩ := hbs j μ h0
    exact mul_le_mul' (adjoint_weight_to_nnreal_le ha hμ0 hμ1 i) (hB j μ)
  refine ⟨fun m => ?_, ⟨C + (r : ℝ≥0) * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · show Measurable fun μ => c m μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * ExtendedRiemannHypothesis_1.PrimeMeasureTheory.lie_representation_of_adjoint_generation r i).toNNReal * b m μ
    exact (commute_adjoin_of_commute_pow m).add ((Measurable.real_toNNReal (by fun_prop)).mul (dedekind_bound_of_eliminant m))
  · simp only [sign_order_of_profiles]
    exact add_le_add (hC m μ) (co_mul_vec_eq_map_of_real_mul_vec m μ)
  · simp only [sign_order_of_profiles]
    exact add_le_add (hcd m μ) (mul_le_mul_of_nonneg_left (noe_100 m μ) (by positivity))
  · funext μ
    simp [sign_order_of_profiles, hbz m hm, hcz m hm]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.ArithmeticMatrixMeasure
