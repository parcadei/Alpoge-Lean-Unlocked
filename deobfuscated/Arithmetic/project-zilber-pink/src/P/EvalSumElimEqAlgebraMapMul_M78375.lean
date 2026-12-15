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
theorem arithmetic_action_product_apply {W : Type u} [AddCommGroup W] [Module R W] {μ : Type} [Fintype μ]
    (t : Matrix κ ι R) (x : ι × μ → W) (k : κ) (m : μ) :
    arithmeticAction_1 W (exists_pos_of_local_eval_bounds μ t) x (k, m) = arithmeticAction_1 W t (fun i => x (i, m)) k := by
  classical
  simp [binary_map_apply_eq_sum, exists_pos_of_local_eval_bounds, Matrix.one_apply, Fintype.sum_prod_type, ite_smul]

section FilteredNilpotentGenerators
variable {M N : int_102.{u} R}
def eval_sum_elim_eq_algebra_map_mul (Y : J → M.Sub ι) : M.Sub (ι × Unit × J) :=
  (Sub.wei_100 Y).exi_108 (complexity_select_option R fun p : ι × J => (p.1, (), p.2))

theorem mem_product_iff {Y : J → M.Sub ι} {x} :
    x ∈ (eval_sum_elim_eq_algebra_map_mul Y).1 ↔ ∀ j, (fun i => x (i, (), j)) ∈ (Y j).1 :=
  Sub.mem_selection_preimage_iff.trans Sub.mem_weighted_product_iff

private theorem weighted_product_map_drop_unit (Y : J → M.Sub ι) :
    eval_sum_elim_eq_algebra_map_mul Y = (Sub.wei_100 Y).map (complexity_select_option R fun q : ι × Unit × J => (q.1, q.2.2)) := by
  classical
  exact (Sub.map_eq_comap_of_inverse_2 ((selection_matrix_mul_1 _ _).trans selection_complexity_id) ((selection_matrix_mul_1 _ _).trans selection_complexity_id) _).symm

theorem block_det_bound_mono {Y Z : J → M.Sub ι} (h : ∀ j, Y j ≤ Z j) : eval_sum_elim_eq_algebra_map_mul Y ≤ eval_sum_elim_eq_algebra_map_mul Z :=
  Sub.monotone_setoid_comap _ (Sub.weighted_product_mono h)

theorem family_transform_inf (Y Z : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => Y j ⊓ Z j) = eval_sum_elim_eq_algebra_map_mul Y ⊓ eval_sum_elim_eq_algebra_map_mul Z := by
  simp only [eval_sum_elim_eq_algebra_map_mul, Sub.weighted_product_inf, Sub.comap_inf_1]

theorem block_minor_sup (Y Z : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => Y j ⊔ Z j) = eval_sum_elim_eq_algebra_map_mul Y ⊔ eval_sum_elim_eq_algebra_map_mul Z := by
  simp only [weighted_product_map_drop_unit, Sub.weighted_product_sup, Sub.subspace_correspondence_map_sup]

theorem minor_power_identity (U : J → M.Sub Unit) : (Sub.wei_100 U).exists_complementary_rank_minor ι = eval_sum_elim_eq_algebra_map_mul fun j => (U j).pow ι := by
  ext x
  simp only [Sub.mem_swapped_product_iff, Sub.mem_weighted_product_iff, mem_product_iff, Sub.aeval_mem_submodule_pow]
  exact forall_comm

theorem assemble_subfamily_product_map (t : Matrix κ ι R) (Y : J → M.Sub κ) : eval_sum_elim_eq_algebra_map_mul (fun j => (Y j).exi_108 t) =
    (eval_sum_elim_eq_algebra_map_mul Y).exi_108 (exists_pos_of_local_eval_bounds (Unit × J) t) := by
  ext x
  simp only [mem_product_iff, Sub.mem_matrix_preimage_iff, arithmetic_action_product_apply]

theorem map_block_minor_matrix (t : Matrix κ ι R) (Y : J → M.Sub ι) : eval_sum_elim_eq_algebra_map_mul (fun j => (Y j).map t) =
    (eval_sum_elim_eq_algebra_map_mul Y).map (exists_pos_of_local_eval_bounds (Unit × J) t) := by
  ext y
  simp only [mem_product_iff, Sub.variable_pow_eq_sum_iff_map]
  refine ⟨fun hy => ?_, ?_⟩
  · choose x hx hxy using hy
    exact ⟨fun q => x q.2.2 q.1, hx,
      funext fun ⟨k, _, j⟩ => (arithmetic_action_product_apply t _ k _).trans (congrFun (hxy j) k)⟩
  · rintro ⟨x, hx, rfl⟩ j
    exact ⟨_, hx j, funext fun k => (arithmetic_action_product_apply t x k ((), j)).symm⟩

theorem map_block_construction (φ : M.Hom N) (Y : J → M.Sub ι) :
    φ.app _ (eval_sum_elim_eq_algebra_map_mul Y) = eval_sum_elim_eq_algebra_map_mul fun j => φ.app ι (Y j) := by
  simp only [eval_sum_elim_eq_algebra_map_mul, φ.matrix_identity_2, Hom.app_weighted_product]

def exists_prime_le_of_derivative_det_not_mem (X : M.Sub (ι × Unit)) : M.Sub ι := X.exi_108 (complexity_select_option R Prod.fst)

theorem mem_descended_relation {X : M.Sub (ι × Unit)} {x} :
    x ∈ (exists_prime_le_of_derivative_det_not_mem X).1 ↔ (fun p : ι × Unit => x p.1) ∈ X.1 := Sub.mem_selection_preimage_iff

private theorem descend_eq_map_unit (X : M.Sub (ι × Unit)) :
    exists_prime_le_of_derivative_det_not_mem X = X.map (complexity_select_option R fun i : ι => (i, ())) := by
  classical
  exact (Sub.map_eq_comap_of_inverse_2 ((selection_matrix_mul_1 _ _).trans selection_complexity_id) ((selection_matrix_mul_1 _ _).trans selection_complexity_id) _).symm

theorem descend_relation_mono {X Y : M.Sub (ι × Unit)} (h : X ≤ Y) : exists_prime_le_of_derivative_det_not_mem X ≤ exists_prime_le_of_derivative_det_not_mem Y := Sub.monotone_setoid_comap _ h

theorem descend_relation_inf (X Y : M.Sub (ι × Unit)) : exists_prime_le_of_derivative_det_not_mem (X ⊓ Y) = exists_prime_le_of_derivative_det_not_mem X ⊓ exists_prime_le_of_derivative_det_not_mem Y := Sub.comap_inf_1 _ _ _

theorem descend_relation_sup (X Y : M.Sub (ι × Unit)) : exists_prime_le_of_derivative_det_not_mem (X ⊔ Y) = exists_prime_le_of_derivative_det_not_mem X ⊔ exists_prime_le_of_derivative_det_not_mem Y := by
  simp only [descend_eq_map_unit, Sub.subspace_correspondence_map_sup]

theorem descend_minor_eq_power (U : M.Sub Unit) : exists_prime_le_of_derivative_det_not_mem (U.exists_complementary_rank_minor ι) = U.pow ι := by
  ext x
  simp only [mem_descended_relation, Sub.mem_swapped_product_iff, Sub.aeval_mem_submodule_pow]

theorem recover_relation_after_option_map (S : M.Sub ι) : exists_prime_le_of_derivative_det_not_mem (S.exi_108 (complexity_select_option R fun i => (i, ()))) = S := by
  ext
  exact mem_descended_relation.trans Sub.mem_selection_preimage_iff

private theorem arithmetic_action_prod_unit {W : Type u} [AddCommGroup W] [Module R W] (t : Matrix κ ι R)
    (x : ι → W) : arithmeticAction_1 W (exists_pos_of_local_eval_bounds Unit t) (fun p : ι × Unit => x p.1) = fun p => arithmeticAction_1 W t x p.1 :=
  funext fun p => arithmetic_action_product_apply t _ p.1 p.2

theorem descent_preimage_int_matrix (t : Matrix κ ι R) (X : M.Sub (κ × Unit)) :
    exists_prime_le_of_derivative_det_not_mem (X.exi_108 (exists_pos_of_local_eval_bounds Unit t)) = (exists_prime_le_of_derivative_det_not_mem X).exi_108 t := by
  ext x
  simp only [mem_descended_relation, Sub.mem_matrix_preimage_iff, arithmetic_action_prod_unit]

theorem descent_map_int_matrix (t : Matrix κ ι R) (X : M.Sub (ι × Unit)) :
    exists_prime_le_of_derivative_det_not_mem (X.map (exists_pos_of_local_eval_bounds Unit t)) = (exists_prime_le_of_derivative_det_not_mem X).map t := by
  ext y
  simp only [mem_descended_relation, Sub.variable_pow_eq_sum_iff_map]
  refine ⟨fun ⟨x, hx, hxy⟩ => ?_, ?_⟩
  · exact ⟨fun i => x (i, ()), hx,
      funext fun k => (arithmetic_action_product_apply t x k ()).symm.trans (congrFun hxy (k, ()))⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, arithmetic_action_prod_unit t z⟩
end FilteredNilpotentGenerators

section h_arg_10039
open Fin_101
variable {M : Fin_101.{u} R}

theorem rank_bound_indexed_family (Y : J → M.Sub ι) : eta_100 (M := M) (eval_sum_elim_eq_algebra_map_mul Y) = ∑ j, eta_100 (Y j) :=
  (subspace_reindex_of_indicator (M := M) ((Equiv.refl ι).prodCongr (Equiv.punitProd J)).symm _).trans (product_dimension_eq_sum Y)

theorem bounded_ratio_multiplier_limit (X : M.Sub (ι × Unit)) : eta_100 (M := M) (exists_prime_le_of_derivative_det_not_mem X) = eta_100 X :=
  subspace_reindex_of_indicator (M := M) (Equiv.prodPUnit ι) X

variable {A B : M.Sub κ} {hBA : B ≤ A} {h : M.rel A B ≠ ∞}
theorem complementary_rank_le_lift (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : B.exists_complementary_rank_minor ι ≤ CompleteStrictRank.lift S :=
  CompleteStrictRank.lift_bot_1.ge.trans (CompleteStrictRank.power_growth_estimate.2 bot_le)

theorem strict_rank_lift_le_complement (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) : CompleteStrictRank.lift S ≤ A.exists_complementary_rank_minor ι :=
  (CompleteStrictRank.power_growth_estimate.2 le_top).trans CompleteStrictRank.exists_uniform_witt_bound.le

theorem tensor_hom_ext_1 (t : Matrix J ι R) (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    CompleteStrictRank.lift (S.map t : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub J) =
      (CompleteStrictRank.lift S).map (exists_pos_of_local_eval_bounds κ t) ⊔ B.exists_complementary_rank_minor J :=
  CompleteStrictRank.tensor_hom_ext_1 t S

theorem kronecker_submodule_intersection (t : Matrix J ι R) (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub J) :
    CompleteStrictRank.lift (S.exi_108 t : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) =
      (CompleteStrictRank.lift S).exi_108 (exists_pos_of_local_eval_bounds κ t) ⊓ A.exists_complementary_rank_minor ι :=
  CompleteStrictRank.kronecker_submodule_intersection t S

theorem rank_reindex_eq (S : (M.toCompleteStrictRank.sq_le_sum_norm_pow_sq A B hBA h).Sub ι) :
    eta_100 S = eta_100 (M := M) (CompleteStrictRank.lift S) - eta_100 (M := M) (B.exists_complementary_rank_minor ι) := by
  rw [CompleteStrictRank.measure_eq_relative_rank, relative_rank_eq_sub (complementary_rank_le_lift S)]
end h_arg_10039
end MeasuredSubspaces_1

end Ari_102
