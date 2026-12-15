module

public import P.ExistsBoundedCounterexampleCondition_M84136
public import P.PowUnit_M60539

@[expose] public section

open Matrix Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixFamily
open int_102 int_102.Sub

variable {M N : int_102.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem test_columns_map_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    (exists_independent_test_columns q U).map p = exists_independent_test_columns (p * q) U := by
  rw [exists_independent_test_columns, apply_sup_eq_sup_comp _ (subspace_correspondence_map_sup p) (map_bot_1 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Sub.gradient_map_eq_gradient_mul_vec]
  congr 1

theorem test_columns_append_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit)
    (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' := by
  rw [exists_independent_test_columns, ← univ_disjSum_univ, sup_disjSum]; rfl

theorem identity_matrix_constructions_eq [DecidableEq κ] (K : κ → M.Sub Unit) :
    exists_independent_test_columns (1 : Matrix κ κ ℚ) K = exists_complementary_rank_minor (1 : Matrix κ κ ℚ) K := by
  apply le_antisymm
  · refine Finset.sup_le fun k _ => Finset.le_inf fun j _ => ?_
    refine Sub.map_le_iff_le_comap_1.1 ((Sub.gradient_map_eq_gradient_mul_vec _ _ _).le.trans ?_)
    rw [Sub.homogeneous_gradient_estimate.eq_1]
    by_cases h : j = k
    · subst h
      convert (Sub.map_one_1 (K j)).le using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply]
    · convert bot_le
      convert map_zero_matrix (K k) using 2
      ext; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, h]
  · refine inf_matrix_bounds_le (fun j => of fun _ m => (1 : Matrix κ κ ℚ) j m)
      (fun j => of fun m _ => (1 : Matrix κ κ ℚ) m j) ?_ fun j => ?_
    · ext m n; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply]
    · exact (Sub.homogeneous_gradient_estimate.eq_1 _ _).symm.le.trans
        (Finset.le_sup (f := fun k => Sub.homogeneous_gradient_estimate (fun m => (1 : Matrix κ κ ℚ) m k) (K k)) (mem_univ j))

theorem map_complementary_minor (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (exists_complementary_rank_minor p K).exi_108 q = exists_complementary_rank_minor (p * q) K := by
  rw [exists_complementary_rank_minor, apply_inf_eq_inf_comp _ (comap_inf_1 q) (matrix_comap_top q)]
  refine Finset.inf_congr rfl fun k _ => ?_
  exact (Sub.matrix_pullback_comp _ q (K k)).trans (by congr 1)

theorem map_independent_test_columns (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (exists_independent_test_columns q U) = exists_independent_test_columns q (φ.app Unit ∘ U) := by
  simp [exists_independent_test_columns, map_finset_sup, Hom.map_gradient, Function.comp_def]

theorem map_complementary_rank_minor (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (exists_complementary_rank_minor p K) = exists_complementary_rank_minor p (φ.app Unit ∘ K) := by
  simp only [exists_complementary_rank_minor, map_finset_inf]
  exact Finset.inf_congr rfl fun k _ => φ.matrix_identity_2 _ _

end Ari_102.FiniteConfigurations.MatrixFamily
