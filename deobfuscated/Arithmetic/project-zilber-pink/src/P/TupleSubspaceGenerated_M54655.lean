module
public import P.SubmoduleValueEqLimit_M62837
public import P.WeightParityTransform_M27182
public import P.ExistsUniformIndepResiduePair_M41742
public import P.AevalPreservesCongruence_M34102
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.DataReindexShift_M26028
public import P.IsUnitOfSpecializedBlockMatrix_M20613
public import P.ArithmeticCompatibilityOfThreeComparis_M54693

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis
namespace ArithmeticMeasures
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {k : ℕ}

theorem tuple_subspace_generated (E : h.IntegralUnimodularLifts k) (s : Fin k → ℕ) (n : ℤ) (e : ℕ) : h.W.GeneratedSublattice (unimodular_tuple_subspace E s n e) := by
  unfold unimodular_tuple_subspace unimodular_coordinate_submodule
  exact weighted_atlas_transform.PolynomialMatrices_2.generated_sublattice_finset_inf fun v =>
    int_102.GeneratedSublattice.map _ (weighted_atlas_transform.PolynomialMatrixFamilies.generated_sublattice_product fun _ => (E.fin v).2 _)

theorem unimodular_tuple_subspace_neg_eq_top (E : h.IntegralUnimodularLifts k) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (m * s v)) (e : ℕ) : unimodular_tuple_subspace E s (-(m : ℤ)) e = ⊤ := by
  simp only [unimodular_tuple_subspace, unimodular_coordinate_submodule]
  refine iInf_eq_top.mpr fun v => ?_
  have exists_square_parameter_configuration : ∀ i : Fin e, (E.z v).step (((-(m : ℤ) * (s v : ℤ) : ℤ) : ℝ) - (i : ℝ)) = ⊤ := by
    intro i
    apply top_unique
    rw [← (hm v).2.1]
    apply (E.z v).anti
    push_cast
    have : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
    linarith
  simp only [exists_square_parameter_configuration, weighted_atlas_transform.product_top_eq_top]
  apply int_102.Sub.map_top_of_surjective_1
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (weighted_atlas_transform.det_symmetric_power_ne_zero (E.det v) e)

def of_integral_unimodular_tuple (E : h.IntegralUnimodularLifts k) (R : Fin k → ℕ) (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v)) : weighted_atlas_transform.Data_1 h.W.M k where
  g := E.g
  det := E.det
  exists_uniform_weight_relation := E.exists_uniform_weight_relation
  z := E.z
  R := R
  int := hR

theorem fiber_invariant_at_infinity (E : h.IntegralUnimodularLifts k) (R : Fin k → ℕ) (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (R v))
    (h₀ : E.uniform_polynomial_criterion (0, 1)) : (of_integral_unimodular_tuple E R hR).exi_113 (0, 1) = E.exi_113 (0, 1) := by
  have h₀' : (of_integral_unimodular_tuple E R hR).uniform_polynomial_criterion (0, 1) := h₀
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀', ← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀]
  have key := weighted_atlas_transform.data_reindex_shift E.toData_1 (of_integral_unimodular_tuple E R hR) (Function.Embedding.refl _) (fun _ => 0)
    (fun v => ⟨1, by simp [of_integral_unimodular_tuple]⟩) (fun v => by simp [of_integral_unimodular_tuple])
    (fun w hw => (hw ⟨w, rfl⟩).elim) ((0 : L), (1 : L)) 1 one_ne_zero
  simpa using key

theorem fiber_weight_parity (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) : h.type_a_weight_parity_condition (E.exi_113 (0, 1)) := by
  exact AdelicHeight.weight_parity_transform h E h₀

theorem fiber_integral_filtration_bound (E : h.IntegralUnimodularLifts k) (h₀ : E.uniform_polynomial_criterion (0, 1)) {s : Fin k → ℕ} {m : ℕ}
    (hm : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (E.z v) (m * s v)) : weighted_atlas_transform.is_bounded_integral_filtration (E.exi_113 (0, 1)) (m * ∑ v, s v) := by
  have key := weighted_atlas_transform.Data_1.integral_filtration_at_infty (of_integral_unimodular_tuple E (fun v => m * s v) hm) (p := ((0 : L), (1 : L)))
    (by simp)
  have h₀' : (of_integral_unimodular_tuple E (fun v => m * s v) hm).uniform_polynomial_criterion (0, 1) := h₀
  rw [weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ h₀', fiber_invariant_at_infinity E _ hm h₀] at key
  have h_loc_4634 : (of_integral_unimodular_tuple E (fun v => m * s v) hm).arithmetic_compatibility_of_three_comparisons = m * ∑ v, s v := by
    simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, of_integral_unimodular_tuple, Finset.mul_sum]
  rwa [h_loc_4634] at key

theorem statistic_step_zero_outside {y : h.W.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) (x : ℤ)
    (hx : x < -(R : ℤ) + 1 ∨ (R : ℤ) + 1 ≤ x) : h.finite_model_statistic (y.step (x : ℝ)) = 0 := by
  rcases hx with hx | hx
  · have : y.step (x : ℝ) = ⊤ := by
      apply top_unique
      rw [← hy.2.1]
      apply y.anti
      have : (x : ℝ) ≤ -(R : ℝ) := by exact_mod_cast (by omega : x ≤ -(R : ℤ))
      exact this
    rw [this, h.sublattice_weight_top]
  · have : y.step (x : ℝ) = ⊥ := by
      apply bot_unique
      rw [← hy.2.2]
      apply y.anti
      have : (R : ℝ) + 1 ≤ (x : ℝ) := by exact_mod_cast hx
      exact this
    rw [this, h.submodule_measure_bot]

theorem height_eq_neg_step_sum {y : h.W.M.F} (hy : h.type_a_weight_parity_condition y) {R : ℕ} (hR : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    h.height_1 y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, h.finite_model_statistic (y.step i) := by
  show -∫ a, h.finite_model_statistic (y.step a) = _
  rw [hR.integral_step_eq_sum_1 (fun S => h.finite_model_statistic S) h.submodule_measure_bot h.sublattice_weight_top]

theorem unit_rank_le_one (S : h.W.M.Sub Unit) : Fin_101.eta_100 S ≤ 1 := by
  calc _ ≤ Fin_101.eta_100 (⊤ : h.W.M.Sub Unit) := Fin_101.subspace_measure_strict_mono.monotone le_top
    _ = 1 := by rw [Fin_101.rank_top_eq_card, h.W.mass]; simp

end ArithmeticMeasures
end com_125.Field
