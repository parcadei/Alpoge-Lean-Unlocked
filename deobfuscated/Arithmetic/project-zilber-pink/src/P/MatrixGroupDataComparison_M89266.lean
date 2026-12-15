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

theorem SpecialLinearAction.matrix_group_data_comparison (S : SpecialLinearAction M) {m : ℕ} (hS : S.toSquareSummableGrading.DifferentialComparisonFamily m) {k : ℕ} (D D' : Data_1 M k)
    (b : Fin k → K) (l : Fin k → OnePoint K) (n : Fin k → ℕ)
    (hg : ∀ v, D.g v = projective_point_matrix (b v : OnePoint K)) (hg' : D'.g = D.g)
    (hy : ∀ v a, S.UniformTestBounds ((D.z v).step a))
    (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.exists_compatible_valuation_family (l v) ⊞₂ D.z v)
    {f g : K[X]} (hfg : IsCoprime f g)
    (h_loc_2824 : ∀ f' g', IsCoprime f' g' →
      weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f' g' ≤
      weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g) (s : K) :
    D'.exi_107.exi_113 (s, 1) =
      ((weighted_order_difference (fun v => 2 * n v) Finset.univ (fun v => (b v : OnePoint K)) l f g).toNat : ℝ≥0) •
      S.exists_compatible_valuation_family (rational_map_apply f g s) ⊞₂ D.exi_107.exi_113 (s, 1) := by
  classical
  have hb : Set.InjOn (fun v => (b v : OnePoint K)) (Finset.univ : Finset (Fin k)) :=
    (OnePoint.coe_injective.comp (PolynomialMatrices_6.injective_of_projective_separation hg)).injOn
  obtain ⟨G, x, y, x', y', hG, h, h', hd⟩ := exists_analytic_evaluation_pair n Finset.univ _ l hb
  have key {f g} := analytic_evaluation_comparison (f := f) (g := g) hb hG h h' hd
  have fib {f g} := PolynomialMatrices_6.projective_cross_difference_bound (f := f) (f' := g) hS hg hg' hy hz hG h h' hd
  by_cases to_homogeneous_elimination_data : f * y = g * x
  · rw [(key hfg).1 to_homogeneous_elimination_data, fib hfg to_homogeneous_elimination_data s]
    norm_cast
  obtain ⟨f₀, g₀, h₀, e₀⟩ : ∃ f₀ g₀ : K[X], IsCoprime f₀ g₀ ∧ f₀ * y = g₀ * x := by
    by_cases h0 : gcd x y = 0
    · exact ⟨1, 0, isCoprime_one_left, by simp [(gcd_eq_zero_iff _ _).1 h0]⟩
    refine ⟨x / gcd x y, y / gcd x y, isCoprime_div_gcd_div_gcd_of_gcd_ne_zero h0, ?_⟩
    rw [mul_comm, ← EuclideanDomain.mul_div_assoc _ (gcd_dvd_left x y), mul_comm,
      EuclideanDomain.mul_div_assoc _ (gcd_dvd_right x y), mul_comm]
  have := (key h₀).1 e₀; have := h_loc_2824 f₀ g₀ h₀; have h2 := (key hfg).2 to_homogeneous_elimination_data
  obtain rfl : G = 0 := by omega
  rw [fib h₀ e₀ s, Int.toNat_eq_zero.2 (h2.trans (by simp))]
  simp [MetricCone.zero_smul']

end Ari_102.PrimeLocalAnalysis
