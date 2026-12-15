import P.LocalSubgroupData_M31581
import P.DisjointAverageNormDistBounds_M15439

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6
open finite_scale_index Matrix
open finite_scale_index.Top (BoundedLieFiltration)
open finite_scale_index.LT.M (NormalLevelSubgroup)
def finite_matrix_bound : Prop := ∀ R (E : BoundedLieFiltration) (K : NormalLevelSubgroup E) (ι : Type) [Fintype ι] [DecidableEq ι], ContainsSpecialLinear_1 R → valuation_tuple_equivalent R K.a → valuation_tuple_equivalent R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.DifferentialGeneratingSystem β γ K ∧ WeightedIrreducibilityBounds R β ∧ WeightedIrreducibilityBounds R γ
def finite_matrix_family_condition_1 (F : Sc) : Prop := ∀ (D : IsHypersurfacePresentation) R 𝔱 y (l : complex_coordinate_condition D.n ℚ → ℂ) x (E : BoundedLieFiltration), EvenHeightInequalities R D.L → D.SmallRangeSequence 𝔱 y → D.exists_common_valuation_denominator 𝔱 = 𝔱 → InvariantLieSubalgebra R 𝔱 → x ∉ exists_uniform_bound_of_small_sq_integral 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (block_mem_lie_algebra_iff (cartier_operator_of_perfect_field a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, valuation_tuple_equivalent R a → is_dependent_over_set (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ valuation_tuple_equivalent (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end PolynomialMethods.prime_finset_condition_6
