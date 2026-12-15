module
public import P.MapPolynomialFamilyComp_M57794
public import P.TupleSubspaceGenerated_M54655

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring

open Ari_102 com_125 com_125.Field MetricCone
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : MaskedCoefficientBounds L)

theorem statistic_eq_neg_sum_height {k : ℕ} (z : Fin k → h.W.M.F) (hz : ∀ v, h.type_a_weight_parity_condition (z v)) (R : ℕ) (hR : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R) :
    h.finite_model_statistic (siegel_geometry_of_analytic_data h z R) = -∑ v, h.height_1 (z v) := by
  have hw : ∀ p : Fin k × Fin (2 * R), h.W.GeneratedSublattice ((z p.1).step ((R : ℝ) - ((p.2 : ℕ) : ℝ))) :=
    fun p => (hz p.1).2 _
  rw [siegel_geometry_of_analytic_data, h.toExt.statistic_weighted_sum _ hw, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [ArithmeticMeasures.height_eq_neg_step_sum (hz v) (hR v), neg_neg]
  rw [Fin.sum_univ_eq_sum_range (fun i => h.finite_model_statistic ((z v).step ((R : ℝ) - (i : ℝ)))) (2 * R)]
  symm
  refine Finset.sum_nbij' (fun j : ℤ => ((R : ℤ) - j).toNat) (fun i : ℕ => (R : ℤ) - i) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    simp only [Finset.mem_range]
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_Ioc]
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_range] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Ioc] at hj
    have e : ((((R : ℤ) - j).toNat : ℕ) : ℝ) = (R : ℝ) - (j : ℝ) := by
      rw [show ((((R : ℤ) - j).toNat : ℕ) : ℝ) = ((((R : ℤ) - j).toNat : ℤ) : ℝ) by norm_cast,
        Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    simp only [e, sub_sub_cancel]

end ExtendedRiemannHypothesis_1.DiscreteScaleBounds.valuation_matrix_subring
