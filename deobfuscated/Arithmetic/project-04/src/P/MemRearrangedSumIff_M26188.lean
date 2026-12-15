module

public import P.ScaleConditionTransfer_M76861

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace FiniteCoordinateOrbit
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem scale_condition_direct_sum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.submodule_scale_condition S α s) (hT : A.submodule_scale_condition T α s') :
    A.submodule_scale_condition (is_big_o_finset_sum S T) α (s + s') := by
  have h1 : flat (is_big_o_finset_sum S T) = T := subobject_ext fun x => by
    rw [mem_right_pullback_iff, mem_sum_submodule_iff]
    exact and_iff_right S.1.zero_mem
  have h2 : height_bound_of_log_estimate (is_big_o_finset_sum S T) = S := subobject_ext fun x => by
    simp only [mem_left_projection_iff, mem_sum_submodule_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (submodule_scale_condition.exists_log_bound_of_flat (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def interleave_submodules (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  exists_perm_iff_constant_on_classes (Equiv.sumSumSumComm ι κ μ ν) (is_big_o_finset_sum X (is_big_o_finset_sum Y Z))

theorem mem_rearranged_sum_iff (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (interleave_submodules X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [interleave_submodules, mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem flat_block_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (interleave_submodules X Y Z) = is_big_o_finset_sum (flat X) Z :=
  subobject_ext fun x => by
    rw [mem_right_pullback_iff, mem_rearranged_sum_iff, mem_sum_submodule_iff, mem_right_pullback_iff]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem height_projection_block_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    height_bound_of_log_estimate (interleave_submodules X Y Z) = is_big_o_finset_sum (height_bound_of_log_estimate X) Y :=
  subobject_ext fun x => by
    simp only [mem_left_projection_iff, mem_rearranged_sum_iff, mem_sum_submodule_iff]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem projection_measure_le_block_measure (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.matrix_subspace_measure (left_projection_matrix ι κ) X ≤ A.matrix_subspace_measure (left_projection_matrix _ _) (interleave_submodules X Y Z) := by
  rw [interleave_submodules, matrix_subspace_measure_reindex _ (.refl _) (t := Matrix.fromBlocks (left_projection_matrix ι κ) 0 0 (left_projection_matrix μ ν)), matrix_measure_block_diagonal]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [left_projection_matrix, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [left_projection_matrix, Equiv.sumSumSumComm, hi]
    all_goals simp [left_projection_matrix]

theorem scale_condition_comparison {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.GeneratedSublattice X) (hY : A.GeneratedSublattice Y)
    (int_109 : A.GeneratedSublattice Z) (hopen : A.submodule_scale_condition (is_big_o_finset_sum (flat X) Z) α s') (h_arg_12033 : A.submodule_scale_condition (is_big_o_finset_sum (height_bound_of_log_estimate X) Y) α s) :
    A.submodule_scale_condition (is_big_o_finset_sum X (is_big_o_finset_sum Y Z)) α (s + s' + A.local_component_lifting (left_projection_matrix ι κ) X) := by
  rw [← flat_block_sum X Y Z] at hopen
  rw [← height_projection_block_sum X Y Z] at h_arg_12033
  have hw : A.GeneratedSublattice (interleave_submodules X Y Z) := generated_sublattice_map_2 _ (generated_sublattice_combine hX (generated_sublattice_combine hY int_109))
  refine (OrderedFamilyIso.symm ⟨_, rfl⟩).scale_condition_transfer ((hopen.exists_log_bound_of_flat h_arg_12033).mono ?_)
  rw [local_component_eq_to_real (matrix_index_ne_top _ hX)]
  gcongr
  · exact matrix_index_ne_top _ hw
  · exact projection_measure_le_block_measure X Y Z

theorem block_lifting_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) (hmid : A.submodule_scale_condition (is_big_o_finset_sum (flat X) (height_bound_of_log_estimate X)) α s)
    (q : ℕ) :
    A.submodule_scale_condition (is_big_o_finset_sum (height_bound_of_log_estimate X) (weighted_product_bound_2 q X)) α (α * Fin_101.eta_100 (height_bound_of_log_estimate X) + q * (s + A.local_component_lifting (left_projection_matrix ι κ) X)) := by
  induction q with
  | zero => simpa using (sum_empty_iso _ (weighted_product_bound_2 0 X)).symm.scale_condition_transfer (submodule_scale_condition.constant_weight_log_bound (height_bound_of_log_estimate X) α)
  | succ q ih =>
    have h := scale_condition_comparison hX (generated_sublattice_weighted_product q hX) (generated_sublattice_map_2 _ hX) hmid ih
    have e : OrderedFamilyIso (is_big_o_finset_sum X (is_big_o_finset_sum (weighted_product_bound_2 q X) (height_bound_of_log_estimate X))) (is_big_o_finset_sum (height_bound_of_log_estimate X) (weighted_product_bound_2 (q + 1) X)) :=
      (sum_assoc_equiv _ _ _).symm.trans (((ordered_family_iso_weighted_succ q X).is_big_o_finset_sum (.exists_root_reflection_matrix _)).trans (ordered_family_iso_sum_comm _ _))
    refine (e.scale_condition_transfer h).mono (le_of_eq ?_)
    push_cast
    ring

theorem block_measure_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) (hmid : A.submodule_scale_condition (is_big_o_finset_sum (flat X) (height_bound_of_log_estimate X)) α s)
    (q : ℕ) : A.submodule_scale_condition (weighted_product_bound_2 (q + 1) X) α (α * Fin_101.eta_100 X + q * s + (q + 1) * A.local_component_lifting (left_projection_matrix ι κ) X) := by
  have h := scale_condition_comparison hX (generated_sublattice_weighted_product q hX) (generated_sublattice_bot_1 (ι := Empty))
    ((sum_empty_iso _ _).symm.scale_condition_transfer (submodule_scale_condition.constant_weight_log_bound (flat X) α)) (block_lifting_bound hX hmid q)
  have e : OrderedFamilyIso (is_big_o_finset_sum X (is_big_o_finset_sum (weighted_product_bound_2 q X) (⊥ : A.M.Sub Empty))) (weighted_product_bound_2 (q + 1) X) :=
    ((OrderedFamilyIso.exists_root_reflection_matrix X).is_big_o_finset_sum (sum_empty_iso _ _)).trans (ordered_family_iso_weighted_succ q X)
  refine (e.scale_condition_transfer h).mono (le_of_eq ?_)
  rw [← rank_measure_multiplier_eq X]
  ring

theorem direct_sum_subspace_comparison {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) (hc : OrderedFamilyIso (is_big_o_finset_sum (is_big_o_finset_sum I K) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (is_big_o_finset_sum S T))
    (hl : Fin_101.eta_100 K + Fin_101.eta_100 I = Fin_101.eta_100 S) (n : ℕ) (h : A.submodule_scale_condition (weighted_product_bound_2 n S) α s) :
    A.submodule_scale_condition (is_big_o_finset_sum (weighted_product_bound_2 n K) (weighted_product_bound_2 n I)) α (s - n * ∑ j, Real.binEntropy (Fin_101.eta_100 (U j))) := by
  have hT : Fin_101.eta_100 T = ∑ j, Fin_101.eta_100 (U j) := by
    have := hc.relation_eq_of_same_power_classes
    simp only [Fin_101.measure_sum_index_submodule, rank_direct_sum_eq_sum] at this
    linarith
  have e : OrderedFamilyIso (is_big_o_finset_sum (weighted_product_bound_2 n S) (weighted_product_bound_2 n T))
      (is_big_o_finset_sum (is_big_o_finset_sum (weighted_product_bound_2 n K) (weighted_product_bound_2 n I)) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum fun p : μ × Fin n => U p.1)) := by
    rw [← weighted_product_family]
    exact (weighted_product_sum_iso n S T).symm.trans <| (hc.symm.weighted_product_bound_2 n).trans <|
      (weighted_product_sum_iso n (is_big_o_finset_sum I K) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).trans <|
        ((weighted_product_sum_iso n I K).trans (ordered_family_iso_sum_comm _ _)).is_big_o_finset_sum (.exists_root_reflection_matrix _)
  have h' := submodule_scale_condition.scaled_box_comparison (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.scale_condition_transfer (scale_condition_direct_sum h (submodule_scale_condition.constant_weight_log_bound (weighted_product_bound_2 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [weighted_subspace_sum, rank_weighted_product, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
