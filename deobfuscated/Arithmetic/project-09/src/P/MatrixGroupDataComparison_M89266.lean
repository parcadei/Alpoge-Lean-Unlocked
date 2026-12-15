module

public import P.ExistsBoundedLocalIdealExpansion_M28492
public import P.GeodesicFunctionalEstimate_M83922
public import P.ExistsLocalReconstructionChart_M01257
import P.OddStepTranslation_M96181

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
open MetricCone Had_100 weighted_atlas_transform Matrix
variable {K : Type} [Field K] [IsAlgClosed K] {M : Fin_101.{0} K}

theorem SpecialLinearAction.matrix_group_data_comparison (S : SpecialLinearAction M) {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) {k : ℕ} (D D' : Data_1 M k) (b : Fin k → K)
    (l : Fin k → OnePoint K) (n : Fin k → ℕ) (hg : ∀ v, D.g v = projective_point_matrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.UniformTestBounds ((D.z v).step a)) (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_loc_2824 : ∀ f' g', IsCoprime f' g' → weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.exi_107.exi_113 (s, 1) = ((weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.exists_compatible_valuation_family (rational_map_apply f g s) ⊞₂ D.exi_107.exi_113 (s, 1) := by
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) := fun _ _ _ _ h =>
    PolynomialMatrices_6.injective_of_projective_separation hg (OnePoint.coe_injective h)
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_analytic_evaluation_pair n Finset.univ (fun v => (b v : OnePoint K)) l hb
  have split := @PolynomialMatrices_6.projective_cross_difference_bound _ _ _ _ _ _ S hS D D' b l n hg hg' hy hz G x y x' y' hG h h' hd
  have field_tower_derivation_property_of_uniformity := analytic_evaluation_comparison hb hG h h' hd hfg
  by_cases to_homogeneous_elimination_data : f * y = g * x
  · rw [field_tower_derivation_property_of_uniformity.1 to_homogeneous_elimination_data, split hfg to_homogeneous_elimination_data s]
    congr 3
  ·
    obtain ⟨f', g', hc, h_loc_5534⟩ := PolynomialMatrices_6.exists_integral_curve_polynomial (x := x) (y := y) <| by
      by_contra! h₀
      rw [h₀.1, h₀.2, PolynomialMatrices_6.weighted_root_polynomial_eq_square, zero_mul, zero_mul, sub_zero] at hd
      exact mul_ne_zero (PolynomialMatrices_6.auxiliary_polynomial_ne_zero_1 b n) (PolynomialMatrices_6.auxiliary_polynomial_ne_zero_1 b n) hd.symm
    have exists_integral_tuple_of_valuation_bounds := h_loc_2824 f' g' hc
    rw [(analytic_evaluation_comparison hb hG h h' hd hc).1 h_loc_5534] at exists_integral_tuple_of_valuation_bounds
    have low := field_tower_derivation_property_of_uniformity.2 to_homogeneous_elimination_data
    obtain rfl : G = 0 := by omega
    rw [split hc h_loc_5534 s, Int.toNat_eq_zero.2 (by omega)]
    simp
end Ari_102.PrimeLocalAnalysis
