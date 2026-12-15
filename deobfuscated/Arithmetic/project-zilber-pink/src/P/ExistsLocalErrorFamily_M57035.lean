module
public import P.DerivationExpansionComparison_M85044
public import P.PolynomialMatrixMap_M29869
public import P.SumLogBoundsLe_M55225
public import P.GeneratedSublatticeOfWeightParity_M92383
public import P.HouseZero_M71051
public import P.SumLogBoundsLe_M06049
public import P.LogEstimateOfParameterBounds_M82175

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal ENNReal
namespace com_125.Field.AdelicMeasure_6
open Ari_102 MetricCone Had_100

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

def unimodular_lift_bound_2 (c : ℝ) {k : ℕ} (E : h.IntegralUnimodularLifts k) (Hp : ℕ) : ℝ :=
  c * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * (∑ v, h.height_1 (E.z v) +
    ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) ^ 2 * Real.log (2 * E.H * ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1)) + ((E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * Real.log Hp)

theorem exists_local_error_family : ∃ c : ℝ, 0 ≤ c ∧ ∀ {k : ℕ} (E : h.IntegralUnimodularLifts k) (p : 𝓞 L × 𝓞 L) (Hp : ℕ), p ≠ 0 → 1 ≤ Hp →
    NumberField.house (p.1 : L) ≤ Hp → NumberField.house (p.2 : L) ≤ Hp →
    ∃ ε : ℕ → PadicComplexValuation L → ℝ, ∀ j < 2 * E.arithmetic_compatibility_of_three_comparisons, (∀ q, 0 ≤ ε j q) ∧
      (∀ s : Finset (PadicComplexValuation L), ∑ q ∈ s, ε j q * h.log_place_weight q ≤ unimodular_lift_bound_2 h c E Hp) ∧
      -h.finite_model_statistic ((E.exi_107.exi_113 ((p.1 : L), (p.2 : L))).step (E.arithmetic_compatibility_of_three_comparisons - j)) ≤ unimodular_lift_bound_2 h c E Hp ∧
      ∀ (q : PadicComplexValuation L) (E' : weighted_atlas_transform.Data_1 (h.A.res q.1.P).M k), E.IsValuationRingSpecialization q E' → (q.1.ι p.1, q.1.ι p.2) ≠ 0 →
        Con_101.is_term_conditional_prod ((h.res q).red ((E.exi_107.exi_113 ((p.1 : L), (p.2 : L))).step (E.arithmetic_compatibility_of_three_comparisons - j)))
          ((E'.exi_107.exi_113 (q.1.ι p.1, q.1.ι p.2)).step (E.arithmetic_compatibility_of_three_comparisons - j)) ≤ ε j q := by
  obtain ⟨c1, hc1, H1⟩ := GaloisMeasure_2.neg_model_statistic_le h
  obtain ⟨c2, nor_101, H2⟩ := GaloisMeasure_2.exists_unimodular_filtration_bound h
  obtain ⟨curve_point_vanishing_of_fiber_hypotheses, hc3, binary_cubic_covariant⟩ := GaloisMeasure_2.exists_unimodular_degree_shift_bound h
  obtain ⟨integer_ring_criterion_of_saturation, hlo_110, valuation_absolute_value_bound_2⟩ := GaloisMeasure_2.exists_degree_statistic_bound h
  obtain ⟨curve_point_bound_of_auxiliary_bounds, h_loc_9592, polynomial_descent_property⟩ := GaloisMeasure_2.valuation_derivation_change_le h
  have hm : (0 : ℝ) ≤ 2 * max 1 c1 := by positivity
  refine ⟨2 * max 1 c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds, by positivity, ?_⟩
  intro k E p Hp hp hHp hp1 hp2
  obtain ⟨ε, hε⟩ := polynomial_descent_property E p Hp hp hHp hp1 hp2
  refine ⟨fun j q => ε (j + 1) q, fun j hj => ?_⟩
  have he1 : 1 ≤ j + 1 := by omega
  have intertwine_transformed_operator : j + 1 ≤ 2 * E.arithmetic_compatibility_of_three_comparisons := by omega
  obtain ⟨hε0, h_loc_8476, h_lt_963⟩ := hε (j + 1) he1 intertwine_transformed_operator
  have hq : ((p.1 : L), (p.2 : L)) ≠ 0 := by
    intro h0
    apply hp
    have a1 : (p.1 : L) = 0 := congrArg Prod.fst h0
    have a2 : (p.2 : L) = 0 := congrArg Prod.snd h0
    ext
    · exact_mod_cast a1
    · exact_mod_cast a2
  have exists_square_parameter_configuration := GaloisMeasure_2.polynomial_matrix_map E.toData_1 hq j
  have hlb : ∀ c, unimodular_lift_bound_2 h c E Hp = GaloisMeasure_2.unimodular_lift_bound_3 h c E Hp := fun _ => rfl
  refine ⟨hε0, fun s => ?_, ?_, ?_⟩
  · rw [hlb]
    refine (h_loc_8476 s).trans (GaloisMeasure_2.unimodular_lift_bound_mono h ?_ E hHp)
    linarith
  · rw [exists_square_parameter_configuration, hlb]
    have g1 := H1 E (j + 1) he1 intertwine_transformed_operator
    have g2 := H2 E (j + 1) he1 intertwine_transformed_operator
    have lift_compatibility_of_intertwining := binary_cubic_covariant E (j + 1) he1 intertwine_transformed_operator
    have level_subgroup_of_matrix_and_polynomial := valuation_absolute_value_bound_2 E p Hp hp hHp hp1 hp2 (j + 1) he1 intertwine_transformed_operator
    have blm_100 := GaloisMeasure_2.lift_bound_one_le h nor_101 E hHp
    have def_100 := GaloisMeasure_2.lift_bound_one_le h hc3 E hHp
    have evr_100 := GaloisMeasure_2.log_term_le_lift_bound h (c := c1) E hHp
    have h_loc_4634 : (0 : ℝ) ≤ 2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1 := by positivity
    have backward_orbit_level_compatibility : (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * -h.finite_model_statistic (E.map_111 (j + 1)) ≤ (2 * (E.arithmetic_compatibility_of_three_comparisons : ℝ) + 1) * GaloisMeasure_2.unimodular_lift_bound h c1 E :=
      mul_le_mul_of_nonneg_left g1 h_loc_4634
    have hsum : GaloisMeasure_2.unimodular_lift_bound_3 h (2 * max 1 c1) E Hp + GaloisMeasure_2.unimodular_lift_bound_3 h c2 E Hp + GaloisMeasure_2.unimodular_lift_bound_3 h curve_point_vanishing_of_fiber_hypotheses E Hp +
        GaloisMeasure_2.unimodular_lift_bound_3 h integer_ring_criterion_of_saturation E Hp + GaloisMeasure_2.unimodular_lift_bound_3 h curve_point_bound_of_auxiliary_bounds E Hp =
        GaloisMeasure_2.unimodular_lift_bound_3 h (2 * max 1 c1 + c2 + curve_point_vanishing_of_fiber_hypotheses + integer_ring_criterion_of_saturation + curve_point_bound_of_auxiliary_bounds) E Hp := by
      simp only [GaloisMeasure_2.unimodular_lift_bound_add]
    have auxiliary_height_bound : 0 ≤ GaloisMeasure_2.unimodular_lift_bound_3 h curve_point_bound_of_auxiliary_bounds E Hp := by
      rw [GaloisMeasure_2.lift_bound_eq_mul]
      have := GaloisMeasure_2.derivation_expansion_comparison_nonneg h E hHp
      have : (0 : ℝ) ≤ E.arithmetic_compatibility_of_three_comparisons := Nat.cast_nonneg _
      positivity
    linarith
  · intro q E' hE hq'
    have h_loc_6735 : E'.arithmetic_compatibility_of_three_comparisons = E.arithmetic_compatibility_of_three_comparisons := by
      unfold weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons
      rw [hE.2.2]
    have h_loc_3723 := GaloisMeasure_2.polynomial_matrix_map E' hq' j
    rw [h_loc_6735] at h_loc_3723
    rw [exists_square_parameter_configuration, h_loc_3723]
    exact h_lt_963 q E' hE hq'

end com_125.Field.AdelicMeasure_6
