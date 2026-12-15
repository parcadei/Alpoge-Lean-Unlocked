module

public import P.ExistsBoundedLocalIdealExpansion_M50631

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section

lemma integral_test_bound_mono {D D' : ℕ} (h0 : 0 < D) (h : D ≤ D') (w : DifferentialHeightData) : isi_100 D' w ≤ isi_100 D w := by
  unfold isi_100 Finsupp.sum
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_) (abs_nonneg _)
  have : (0 : ℝ) < D := by exact_mod_cast h0
  gcongr
lemma IndicatorDecomposition.dist_le_of_approximates_linear {D D' i : ℕ} {p : MonomialParameters} {I : Prop} {g : finite_support_data → DifferentialHeightData} (H : IndicatorDecomposition D i p I g) (h0 : 0 < D) (h : D ≤ D') :
    IndicatorDecomposition D' i p I g := ⟨H.f670928, H.sum, H.small, H.pole, H.div, fun s => (integral_test_bound_mono h0 h _).trans (H.norm s)⟩

end
end Ari_102.PolynomialEliminationData
