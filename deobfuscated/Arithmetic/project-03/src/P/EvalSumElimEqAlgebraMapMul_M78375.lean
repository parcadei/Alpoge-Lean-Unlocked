module

public import P.TransferInvariantValuationPredicate_M24813
public import P.RatioMultiplierMono_M87874
public import P.SubspaceBoundOfTrivialKernel_M18360

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

namespace MeasuredSubspaces_1
open int_102 int_102.Sub
variable {R : Type} [CommRing R] {ι κ J : Type} [Fintype ι] [Fintype κ] [Fintype J]

open Classical in
def exists_pos_of_local_eval_bounds (μ : Type) (t : Matrix κ ι R) : Matrix (κ × μ) (ι × μ) R :=
  Matrix.kroneckerMap (· * ·) t (1 : Matrix μ μ R)

omit [Fintype κ] in
theorem arithmetic_action_product_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ] (t : Matrix κ ι R)
    (x : ι × μ → W) (k : κ) (m : μ) : arithmeticAction_1 W (exists_pos_of_local_eval_bounds μ t) x (k, m) = arithmeticAction_1 W t (fun i => x (i, m)) k := by
  classical
  simp [exists_pos_of_local_eval_bounds, binary_map_apply_eq_sum, Fintype.sum_prod_type, Matrix.one_apply]

section FilteredNilpotentGenerators
variable {M N : int_102.{u} R}
def eval_sum_elim_eq_algebra_map_mul (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) := (Sub.wei_100 Y).exi_108 (complexity_select_option R fun p : ι × J => (p.1, (), p.2))

theorem mem_product_iff {Y : J → M.Sub ι} {x} : x ∈ (eval_sum_elim_eq_algebra_map_mul Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  mem_selection_preimage_iff.trans mem_weighted_product_iff

theorem block_det_bound_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : eval_sum_elim_eq_algebra_map_mul Y ≤ eval_sum_elim_eq_algebra_map_mul Z := monotone_setoid_comap _ (weighted_product_mono h)

theorem family_transform_inf (Y Z : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => Y j ⊓ Z j) = eval_sum_elim_eq_algebra_map_mul Y ⊓ eval_sum_elim_eq_algebra_map_mul Z := by
  rw [eval_sum_elim_eq_algebra_map_mul, weighted_product_inf, Sub.comap_inf_1, eval_sum_elim_eq_algebra_map_mul, eval_sum_elim_eq_algebra_map_mul]

theorem block_minor_sup (Y Z : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => Y j ⊔ Z j) = eval_sum_elim_eq_algebra_map_mul Y ⊔ eval_sum_elim_eq_algebra_map_mul Z := by
  refine le_antisymm (fun x hx => ?_) (sup_le (block_det_bound_mono fun _ => le_sup_left) (block_det_bound_mono fun _ => le_sup_right))
  choose a ha b hb e using fun j => mem_adjoin_inv_iff_mul_pow_mem.1 (mem_product_iff.1 hx j)
  exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨fun p => a p.2.2 p.1, mem_product_iff.2 ha, fun p => b p.2.2 p.1, mem_product_iff.2 hb,
    funext fun p => congrFun (e p.2.2) p.1⟩

theorem minor_power_identity (U : J → M.Sub Unit) : (Sub.wei_100 U).exists_complementary_rank_minor ι = eval_sum_elim_eq_algebra_map_mul fun j => (U j).pow ι :=
  ext_apply_of_mem fun x => by
    simp only [mem_swapped_product_iff, mem_product_iff, aeval_mem_submodule_pow]
    exact (forall_congr' fun _ => Sub.mem_weighted_product_iff).trans forall_comm

theorem assemble_subfamily_product_map (t : Matrix κ ι R) (Y : J → M.Sub κ) : eval_sum_elim_eq_algebra_map_mul (fun j => (Y j).exi_108 t) =
    (eval_sum_elim_eq_algebra_map_mul Y).exi_108 (exists_pos_of_local_eval_bounds (Unit × J) t) :=
  ext_apply_of_mem fun x => by simp only [mem_product_iff, Sub.mem_matrix_preimage_iff, arithmetic_action_product_apply]

theorem map_block_minor_matrix (t : Matrix κ ι R) (Y : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => (Y j).map t) =
    (eval_sum_elim_eq_algebra_map_mul Y).map (exists_pos_of_local_eval_bounds (Unit × J) t) := by
  refine ext_apply_of_mem fun y => ⟨fun hy => ?_, ?_⟩
  · choose x hx e using fun j => Sub.variable_pow_eq_sum_iff_map.1 (mem_product_iff.1 hy j)
    refine ⟨fun p => x p.2.2 p.1, mem_product_iff.2 hx, funext fun p => ?_⟩
    exact (arithmetic_action_product_apply t (fun p : ι × Unit × J => x p.2.2 p.1) p.1 p.2).trans (congrFun (e p.2.2) p.1)
  · rintro ⟨x, hx, rfl⟩
    exact mem_product_iff.2 fun j => ⟨_, mem_product_iff.1 hx j, funext fun k => (arithmetic_action_product_apply t x k ((), j)).symm⟩

theorem map_block_construction (φ : M.Hom N) (Y : J → M.Sub ι) : φ.app _ (eval_sum_elim_eq_algebra_map_mul Y) = eval_sum_elim_eq_algebra_map_mul fun j => φ.app ι (Y j) := by
  rw [eval_sum_elim_eq_algebra_map_mul, φ.matrix_identity_2, φ.app_weighted_product, eval_sum_elim_eq_algebra_map_mul]

def exists_prime_le_of_derivative_det_not_mem (X : M.Sub (ι × Unit)) : M.Sub ι := X.exi_108 (complexity_select_option R Prod.fst)

theorem mem_descended_relation {X : M.Sub (ι × Unit)} {x} : x ∈ (exists_prime_le_of_derivative_det_not_mem X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := mem_selection_preimage_iff

theorem descend_relation_mono {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : exists_prime_le_of_derivative_det_not_mem X ≤ exists_prime_le_of_derivative_det_not_mem Y := monotone_setoid_comap _ h

theorem descend_relation_inf (X Y : M.Sub (ι × Unit)) : exists_prime_le_of_derivative_det_not_mem (X ⊓ Y) = exists_prime_le_of_derivative_det_not_mem X ⊓ exists_prime_le_of_derivative_det_not_mem Y := Sub.comap_inf_1 _ X Y

theorem descend_relation_sup (X Y : M.Sub (ι × Unit)) : exists_prime_le_of_derivative_det_not_mem (X ⊔ Y) = exists_prime_le_of_derivative_det_not_mem X ⊔ exists_prime_le_of_derivative_det_not_mem Y := by
  refine le_antisymm (fun x hx => ?_) (sup_le (descend_relation_mono le_sup_left) (descend_relation_mono le_sup_right))
  obtain ⟨a, ha, b, hb, e⟩ := mem_adjoin_inv_iff_mul_pow_mem.1 (mem_descended_relation.1 hx)
  exact mem_adjoin_inv_iff_mul_pow_mem.2 ⟨fun i => a (i, ()), mem_descended_relation.2 ha, fun i => b (i, ()), mem_descended_relation.2 hb,
    funext fun i => congrFun e (i, ())⟩

theorem descend_minor_eq_power (U : M.Sub Unit) : exists_prime_le_of_derivative_det_not_mem (U.exists_complementary_rank_minor ι) = U.pow ι :=
  ext_apply_of_mem fun x => by simp only [mem_descended_relation, mem_swapped_product_iff, aeval_mem_submodule_pow]

theorem recover_relation_after_option_map (S : M.Sub ι) : exists_prime_le_of_derivative_det_not_mem (S.exi_108 (complexity_select_option R fun i => (i, ()))) = S :=
  ext_apply_of_mem fun _ => mem_descended_relation.trans mem_selection_preimage_iff

theorem descent_preimage_int_matrix (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    exists_prime_le_of_derivative_det_not_mem (X.exi_108 (exists_pos_of_local_eval_bounds Unit t)) = (exists_prime_le_of_derivative_det_not_mem X).exi_108 t :=
  ext_apply_of_mem fun x => by
    rw [mem_descended_relation, Sub.mem_matrix_preimage_iff, Sub.mem_matrix_preimage_iff, mem_descended_relation]
    exact iff_of_eq (congrArg (· ∈ X.1) (funext fun p => arithmetic_action_product_apply t _ p.1 p.2))

theorem descent_map_int_matrix (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    exists_prime_le_of_derivative_det_not_mem (X.map (exists_pos_of_local_eval_bounds Unit t)) = (exists_prime_le_of_derivative_det_not_mem X).map t := by
  refine ext_apply_of_mem fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨x, hx, e⟩ := Sub.variable_pow_eq_sum_iff_map.1 (mem_descended_relation.1 hy)
    exact ⟨fun i => x (i, ()), mem_descended_relation.2 hx, funext fun k => (arithmetic_action_product_apply t x k ()).symm.trans (congrFun e (k, ()))⟩
  · rintro ⟨x, hx, rfl⟩
    exact mem_descended_relation.2 ⟨_, mem_descended_relation.1 hx, funext fun p => arithmetic_action_product_apply t _ p.1 p.2⟩
end FilteredNilpotentGenerators

section h_arg_10039
open Fin_101
variable {M : Fin_101.{u} R}

theorem rank_bound_indexed_family (Y : J → M.Sub ι) : eta_100 (M := M) (eval_sum_elim_eq_algebra_map_mul Y) = ∑ j, eta_100 (Y j) :=
  (subspace_reindex_of_indicator ((Equiv.refl ι).prodCongr (Equiv.punitProd J).symm) _).trans (product_dimension_eq_sum Y)

theorem bounded_ratio_multiplier_limit (X : M.Sub (ι × Unit)) : eta_100 (M := M) (exists_prime_le_of_derivative_det_not_mem X) = eta_100 X := subspace_reindex_of_indicator (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem complementary_rank_le_lift (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : B.exists_complementary_rank_minor ι ≤ CompleteStrictRank.lift S :=
  CompleteStrictRank.lift_bot_1.symm.trans_le (CompleteStrictRank.power_growth_estimate.2 bot_le)

theorem strict_rank_lift_le_complement (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : CompleteStrictRank.lift S ≤ A.exists_complementary_rank_minor ι :=
  (CompleteStrictRank.power_growth_estimate.2 le_top).trans_eq CompleteStrictRank.exists_uniform_witt_bound

theorem tensor_hom_ext_1 (t : Matrix J ι R) (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    CompleteStrictRank.lift (S.map t : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub J) = (CompleteStrictRank.lift S).map (exists_pos_of_local_eval_bounds κ t) ⊔ B.exists_complementary_rank_minor J := CompleteStrictRank.tensor_hom_ext_1 t S

theorem kronecker_submodule_intersection (t : Matrix J ι R) (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub J) :
    CompleteStrictRank.lift (S.exi_108 t : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) = (CompleteStrictRank.lift S).exi_108 (exists_pos_of_local_eval_bounds κ t) ⊓ A.exists_complementary_rank_minor ι :=
  CompleteStrictRank.kronecker_submodule_intersection t S

theorem rank_reindex_eq (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    eta_100 S = eta_100 (M := M) (CompleteStrictRank.lift S) - eta_100 (M := M) (B.exists_complementary_rank_minor ι) :=
  (CompleteStrictRank.measure_eq_relative_rank S).trans (relative_rank_eq_sub (complementary_rank_le_lift S))
end h_arg_10039
end MeasuredSubspaces_1

end Ari_102
