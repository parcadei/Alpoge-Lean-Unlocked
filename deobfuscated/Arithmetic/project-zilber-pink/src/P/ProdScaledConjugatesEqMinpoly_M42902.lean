module
public import P.ExistsMaximalIdealOfValuation_M25131
public import P.LocalizedIndicatorWeightSubEq_M07097
public import P.EstimateAddLimitLeTranslate_M74262
public import P.IntegrableStepSubIndicator_M81303

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open MeasureTheory
noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis weighted_atlas_transform
namespace ArithmeticMeasure_12
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L) {k : ℕ} (E : h.IntegralUnimodularLifts k)

theorem coefficient_bound_le_of_transcendental {p : L × L} (hp : p ≠ 0) :
    E.exi_107.coefficient_bound_of_algebraic_independence ≤ ∑ v, matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-(E.g v 0 1), E.g v 0 0)) - isi_100 (E.exi_107.exi_113 p) ^ 2 := by
  have h1 := E.toData_1.measure_constant_eq
  have h2 := E.exi_107.invariant_eq_square hp
  have h3 : ∀ v, E.exi_107.matrix_action_weight (E.g v) (E.z v) (E.R v) ≤ matrix_family_bilinear_form (E.z v) (E.exi_107.exi_113 (-(E.g v 0 1), E.g v 0 0)) :=
    fun v => (weighted_atlas_transform.matrix_action_weight_le (E.det v) E.exi_107 (E.z v) (E.R v) (E.int v)).2
  simp only [weighted_atlas_transform.Data_1.PolynomialGrowthFiltration] at h1
  have := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h3 v
  linarith

theorem coordinate_index_eq_succ {j : ℕ} {a : ℝ} (ha : a ∈ Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j)) :
    E.toData_1.exists_common_coordinate_indexing a = j + 1 := by
  have hc : ⌈a⌉ = (E.arithmetic_compatibility_of_three_comparisons : ℤ) - j := by
    rw [Int.ceil_eq_iff]
    push_cast
    constructor <;> linarith [ha.1, ha.2]
  simp only [weighted_atlas_transform.Data_1.exists_common_coordinate_indexing, hc]
  omega

theorem sum_integrals_le_coefficient_bound : ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence ≤ E.exi_107.coefficient_bound_of_algebraic_independence := by
  set f : ℝ → ℝ := fun a => (E.exi_107.step a).coefficient_bound_of_algebraic_independence with hf
  have eq_zero_of_rat_mul_integral : ∀ a, 0 ≤ f a := fun a => weighted_atlas_transform.SaturatedSiegelFamilyData.algebraic_independence_coefficient_bound_nonneg _
  have hint : Integrable f := weighted_atlas_transform.PolynomialIntegrals_3.integrable_step_coefficient E.exi_107
  set s : ℕ → Set ℝ := fun j => Set.Ioc ((E.arithmetic_compatibility_of_three_comparisons : ℝ) - j - 1) (E.arithmetic_compatibility_of_three_comparisons - j) with hs
  have hdisj : Set.Pairwise (↑(Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons)) : Set ℕ) (Function.onFun Disjoint s) := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hy
    simp only [hs, Set.mem_Ioc] at hx hy
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith
  have com_102 : ∀ j, ∫ a in s j, f a = (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence := by
    intro j
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence)
      (fun a ha => by simp only [hf]; rw [show E.exi_107.step a = E.toData_1.model_at_level (E.toData_1.exists_common_coordinate_indexing a) from rfl,
        coordinate_index_eq_succ h E    ha])]
    simp [setIntegral_const, Real.volume_real_Ioc]
  calc ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), (E.toData_1.model_at_level (j + 1)).coefficient_bound_of_algebraic_independence
      = ∑ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), ∫ a in s j, f a := Finset.sum_congr rfl fun j _ => (com_102 j).symm
    _ = ∫ a in ⋃ j ∈ Finset.range (2 * E.arithmetic_compatibility_of_three_comparisons), s j, f a :=
        (integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hdisj fun _ _ => hint.integrableOn).symm
    _ ≤ ∫ a, f a := setIntegral_le_integral hint (Filter.Eventually.of_forall eq_zero_of_rat_mul_integral)
    _ = E.exi_107.coefficient_bound_of_algebraic_independence := rfl

theorem prod_scaled_conjugates_eq_minpoly (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) (v : Fin k) (i j : Fin 2) :
    E.g v i j = ((!![1, ((v : ℕ) : 𝓞 L); 0, 1] : Matrix (Fin 2) (Fin 2) (𝓞 L)) i j : L) := by
  rw [E.cast v, hg v]
  rfl

theorem uniform_polynomial_criterion_nat (hg : ∀ v, E.exists_factorial_unit_threshold_of_std v = !![1, ((v : ℕ) : 𝓞 L); 0, 1]) {Q : ℕ} (hQ : 1 ≤ Q) :
    E.uniform_polynomial_criterion ((Q : L), 1) := by
  refine ⟨fun h0 => one_ne_zero (congrArg Prod.snd h0), fun v => ?_⟩
  simp only [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, prod_scaled_conjugates_eq_minpoly h E hg]
  simp
  exact_mod_cast (show Q + (v : ℕ) ≠ 0 by omega)

theorem model_statistic_zero : h.finite_model_statistic (E.map_111 0) = 0 := by
  have : h.e (Fin 0) (E.map_111 0) = ⊥ := Subtype.ext (Subsingleton.elim _ _)
  simp only [Ext.finite_model_statistic, this, ← SubspaceDegree.trivial_divisor_degree h.deg, SubspaceDegree.local_divisor_weight_bot, zero_div]

theorem quadratic_cubic_parameter_bounds {d k R : ℝ} (exists_normalized_moment_derivative : 1 ≤ d) (val_151 : 1 ≤ k) (hR1 : 1 ≤ R) :
    1 ≤ 4 * d * k ^ 2 * R ∧ 2 * k * (k * R + 1) ≤ 4 * d * k ^ 2 * R ∧
      4 * d * (k * R + 1) ≤ (4 * d * k ^ 2 * R) ^ 2 ∧ k ^ 2 ≤ k ^ 3 ∧ k * R + 1 ≤ 2 * (k * R) ∧ 1 ≤ k * R := by
  have h_le_515 : k ≤ k ^ 2 := by nlinarith
  have h_loc_23798 : 1 ≤ k * R := by nlinarith
  have h_le_8641 : k ^ 2 ≤ k ^ 2 * R := by nlinarith
  have bounded_field_representation_one : 1 ≤ k ^ 2 * R := by nlinarith
  have hdk : k ^ 2 * R ≤ d * (k ^ 2 * R) := by nlinarith
  have hx : 4 ≤ 4 * d * k ^ 2 * R := by nlinarith
  refine ⟨by linarith, by nlinarith, ?_, by nlinarith, by linarith, h_loc_23798⟩
  have hxx : 4 * (4 * d * k ^ 2 * R) ≤ (4 * d * k ^ 2 * R) ^ 2 := by nlinarith
  have e1 : d * (k * R) ≤ d * (k ^ 2 * R) := by nlinarith
  nlinarith

theorem rational_parameter_estimate {c1 arithmetic_compatibility_of_three_comparisons K Λ h_le_5680 : ℝ} (hc1 : 0 ≤ c1) (hK : 0 ≤ K) (h_loc_4634 : arithmetic_compatibility_of_three_comparisons = K) (h_le_389 : arithmetic_compatibility_of_three_comparisons + 1 ≤ 2 * K)
    (h_arg_8120 : 0 ≤ h_le_5680) (h_le_7457 : h_le_5680 ≤ 2 * Λ) : 2 * arithmetic_compatibility_of_three_comparisons * (c1 * (arithmetic_compatibility_of_three_comparisons + 1) * h_le_5680) ≤ 8 * c1 * K ^ 2 * Λ := by
  subst h_loc_4634
  have h1 : (arithmetic_compatibility_of_three_comparisons + 1) * h_le_5680 ≤ (2 * arithmetic_compatibility_of_three_comparisons) * (2 * Λ) := mul_le_mul h_le_389 h_le_7457 h_arg_8120 (by linarith)
  have h2 : 0 ≤ 2 * arithmetic_compatibility_of_three_comparisons * c1 := by positivity
  have := mul_le_mul_of_nonneg_left h1 h2
  nlinarith

end ArithmeticMeasure_12
end com_125.Field
