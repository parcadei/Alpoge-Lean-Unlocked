module

public import P.ExistsBoundedCounterexampleCondition_M84136
public import P.PowUnit_M60539

@[expose] public section

open Matrix Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixFamily
open int_102 int_102.Sub

variable {M N : int_102.{0} ℚ} {ι ι' κ μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype μ]

theorem test_columns_map_mul (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) : (exists_independent_test_columns q U).map p = exists_independent_test_columns (p * q) U := by
  unfold exists_independent_test_columns
  rw [Finset.apply_sup_eq_sup_comp (Sub.map p) (Sub.subspace_correspondence_map_sup p) (Sub.map_bot_1 p)]
  refine Finset.sup_congr rfl fun i _ => ?_
  exact Sub.ring_map_comp_compatible p _ (U i)

theorem test_columns_append_eq_sup (q : Matrix μ ι ℚ) (q' : Matrix μ ι' ℚ) (U : ι → M.Sub Unit) (U' : ι' → M.Sub Unit) :
    exists_independent_test_columns (fromCols q q') (Sum.elim U U') = exists_independent_test_columns q U ⊔ exists_independent_test_columns q' U' := by
  unfold exists_independent_test_columns
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem identity_matrix_constructions_eq [DecidableEq κ] (K : κ → M.Sub Unit) :
    exists_independent_test_columns (1 : Matrix κ κ ℚ) K = exists_complementary_rank_minor (1 : Matrix κ κ ℚ) K := by
  refine le_antisymm (Finset.sup_le fun i _ => Finset.le_inf fun k _ => ?_) ?_
  · rintro _ ⟨x, hx, rfl⟩
    change (fun _ => ∑ m, (1 : Matrix κ κ ℚ) k m • ∑ u, (1 : Matrix κ κ ℚ) m i • x u) ∈ (K k).1
    by_cases h : k = i
    · subst h
      simpa [one_apply] using hx
    · convert (K k).1.zero_mem using 1
      funext
      simp [one_apply, h]
  · refine inf_matrix_bounds_le (fun k => of fun _ m => (1 : Matrix κ κ ℚ) k m)
      (fun k => of fun m _ => (1 : Matrix κ κ ℚ) m k) ?_
      fun k => Finset.le_sup (f := fun i => Sub.homogeneous_gradient_estimate (fun m => (1 : Matrix κ κ ℚ) m i) (K i)) (mem_univ k)
    ext k l
    simp [Matrix.sum_apply, mul_apply, one_apply]

theorem map_complementary_minor (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ) (K : κ → M.Sub Unit) :
    (exists_complementary_rank_minor p K).exi_108 q = exists_complementary_rank_minor (p * q) K := by
  unfold exists_complementary_rank_minor
  rw [Finset.apply_inf_eq_inf_comp (Sub.exi_108 q) (Sub.comap_inf_1 q) (Sub.matrix_comap_top q)]
  refine Finset.inf_congr rfl fun i _ => ?_
  exact Sub.matrix_pullback_comp _ q (K i)

theorem map_independent_test_columns (φ : M.Hom N) (q : Matrix μ ι ℚ) (U : ι → M.Sub Unit) :
    φ.app μ (exists_independent_test_columns q U) = exists_independent_test_columns q (φ.app Unit ∘ U) := by
  unfold exists_independent_test_columns
  rw [map_finset_sup]
  exact Finset.sup_congr rfl fun i _ => φ.map_polynomial_action _ _

theorem map_complementary_rank_minor (φ : M.Hom N) (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit) :
    φ.app μ (exists_complementary_rank_minor p K) = exists_complementary_rank_minor p (φ.app Unit ∘ K) := by
  unfold exists_complementary_rank_minor
  rw [map_finset_inf]
  exact Finset.inf_congr rfl fun i _ => φ.matrix_identity_2 _ _

end Ari_102.FiniteConfigurations.MatrixFamily
