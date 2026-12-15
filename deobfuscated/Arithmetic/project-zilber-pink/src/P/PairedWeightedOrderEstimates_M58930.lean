module

public import P.TangentMinorCrossIdentity_M64412
import P.FgAdjoinAndIsTranscendenceBasis_M54101
import P.ProjectiveCombinationCommutesWithMap_M57807

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis

variable {k : Type} [Field k] [DecidableEq k] {ι : Type}
def fractional_linear_transform (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) : k[X] :=
  ∑ i ∈ Finset.range (D + 1),
    C (q.coeff i) * (C (γ 0 0) * X + C (γ 0 1)) ^ i * (C (γ 1 0) * X + C (γ 1 1)) ^ (D - i)
omit [DecidableEq k] in
private theorem polynomial_matrix_construction_eq (γ : GL (Fin 2) k) (D : ℕ) (q : k[X]) :
    fractional_linear_transform γ D q = PolynomialMatrices_4.fg_adjoin_and_is_transcendence_basis γ D q := by
  simp only [fractional_linear_transform, PolynomialMatrices_4.fg_adjoin_and_is_transcendence_basis, PolynomialMatrices_4.gram_form_basis_expansion, algebraMap_eq]
theorem paired_weighted_order_estimates (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) : IsCoprime (fractional_linear_transform γ (polynomial_pair_index f g) f) (fractional_linear_transform γ (polynomial_pair_index f g) g) ∧
      weighted_order_difference a N b l (fractional_linear_transform γ (polynomial_pair_index f g) f) (fractional_linear_transform γ (polynomial_pair_index f g) g) =
        weighted_order_difference a N (fun v => γ • b v) l f g ∧
      ∀ s, rational_map_apply (fractional_linear_transform γ (polynomial_pair_index f g) f) (fractional_linear_transform γ (polynomial_pair_index f g) g) s =
        rational_map_apply f g (γ • s) := by
  simp only [polynomial_matrix_construction_eq]
  exact ⟨PolynomialMatrices_4.coprime_after_subtraction γ h,
    by simp only [weighted_order_difference, PolynomialMatrices_4.pair_index_transform_1 γ h, PolynomialMatrices_4.source_action_preserves_local_order γ _ _ _ h],
    PolynomialMatrices_4.rational_map_precomposition γ h⟩
theorem weighted_order_under_matrix_action (γ : GL (Fin 2) k) (a : ι → ℕ) (N : Finset ι) (b l : ι → OnePoint k)
    {f g : k[X]}
    (h : IsCoprime f g) :
    IsCoprime (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) ∧
      weighted_order_difference a N b (fun v => γ • l v) (C (γ 1 0) * g + C (γ 1 1) * f)
          (C (γ 0 0) * g + C (γ 0 1) * f) =
        weighted_order_difference a N b l f g ∧
      ∀ s, rational_map_apply (C (γ 1 0) * g + C (γ 1 1) * f) (C (γ 0 0) * g + C (γ 0 1) * f) s =
        γ • rational_map_apply f g s := by
  exact ⟨PolynomialMatrices_4.coprime_linear_fractional_pair γ h,
    by simp only [weighted_order_difference, PolynomialMatrices_4.pair_index_linear_combination γ h, PolynomialMatrices_4.target_action_preserves_local_order γ _ _ _ h],
    PolynomialMatrices_4.rational_map_postcomposition γ h⟩
omit [DecidableEq k] in
theorem weighted_order_and_evaluation_map {k' : Type} [Field k'] (φ : k →+* k') (a : ι → ℕ) (N : Finset ι)
    (b l : ι → OnePoint k)
    (f g : k[X]) : weighted_order_difference a N (fun v => (b v).map φ) (fun v => (l v).map φ) (f.map φ) (g.map φ) =
      weighted_order_difference a N b l f g ∧
      ∀ s, rational_map_apply (f.map φ) (g.map φ) (s.map φ) = (rational_map_apply f g s).map φ := by
  exact ⟨by simp only [weighted_order_difference, PolynomialMatrices_4.polynomial_pair_index_map, PolynomialMatrices_4.prime_scale_invariant_under_map],
    PolynomialMatrices_4.rational_map_apply_map φ f g⟩
end Ari_102.PrimeLocalAnalysis
