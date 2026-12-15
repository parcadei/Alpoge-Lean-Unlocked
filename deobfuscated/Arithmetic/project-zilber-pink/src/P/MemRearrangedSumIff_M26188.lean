module
public import P.ScaleConditionTransfer_M76861

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace FiniteCoordinateOrbit
variable {A : DenseRationalPlaceSystem} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem zero_function_mem (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem flat_direct_sum (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (is_big_o_finset_sum S T) = T :=
  subobject_ext fun x => by
    rw [mem_right_pullback_iff, mem_sum_submodule_iff]
    simp [zero_function_mem]

private theorem first_projection_direct_sum (S : A.M.Sub ι) (T : A.M.Sub κ) : height_bound_of_log_estimate (is_big_o_finset_sum S T) = S :=
  subobject_ext fun x => by
    rw [mem_left_projection_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ((mem_sum_submodule_iff _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (mem_sum_submodule_iff _ _ _).2 ⟨hx, zero_function_mem T⟩⟩

private theorem rank_sum_le (S : A.M.Sub ι) (T : A.M.Sub κ) : Fin_101.eta_100 (is_big_o_finset_sum S T) = Fin_101.eta_100 S + Fin_101.eta_100 T := by
  have h := rank_measure_multiplier_eq (is_big_o_finset_sum S T)
  rw [flat_direct_sum, first_projection_direct_sum] at h
  linarith

theorem scale_condition_direct_sum {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.submodule_scale_condition S α s) (hT : A.submodule_scale_condition T α s') :
    A.submodule_scale_condition (is_big_o_finset_sum S T) α (s + s') := by
  have h1 : A.submodule_scale_condition (flat (is_big_o_finset_sum S T)) α s' := by rw [flat_direct_sum]; exact hT
  have h2 : A.submodule_scale_condition (height_bound_of_log_estimate (is_big_o_finset_sum S T)) α s := by rw [first_projection_direct_sum]; exact hS
  exact (submodule_scale_condition.exists_log_bound_of_flat h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.matrix_subspace_measure (left_projection_matrix ι κ) (is_big_o_finset_sum S T))])

def interleave_submodules (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  exists_perm_iff_constant_on_classes (Equiv.sumSumSumComm ι κ μ ν) (is_big_o_finset_sum X (is_big_o_finset_sum Y Z))

theorem mem_rearranged_sum_iff (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (interleave_submodules X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [interleave_submodules, mem_reindex_iff, mem_sum_submodule_iff, mem_sum_submodule_iff, h]
  rfl

theorem flat_block_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (interleave_submodules X Y Z) = is_big_o_finset_sum (flat X) Z :=
  subobject_ext fun z => by
    rw [mem_right_pullback_iff, mem_rearranged_sum_iff, mem_sum_submodule_iff, mem_right_pullback_iff]
    simp [zero_function_mem]

theorem height_projection_block_sum (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    height_bound_of_log_estimate (interleave_submodules X Y Z) = is_big_o_finset_sum (height_bound_of_log_estimate X) Y :=
  subobject_ext fun x => by
    rw [mem_left_projection_iff, mem_sum_submodule_iff, mem_left_projection_iff]
    constructor
    · rintro ⟨z, hz⟩
      rw [mem_rearranged_sum_iff] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [mem_rearranged_sum_iff]
      exact ⟨hz, hy, zero_function_mem Z⟩

private theorem matrix_measure_direct_sum_bound (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.matrix_subspace_measure (left_projection_matrix (ι ⊕ μ) (κ ⊕ ν)) (interleave_submodules X Y Z) = A.matrix_subspace_measure (left_projection_matrix ι κ) X + A.matrix_subspace_measure (left_projection_matrix μ ν) (is_big_o_finset_sum Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have spe_100 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have finite_prime_condition_of_max_valuation_diff : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, left_projection_matrix (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (left_projection_matrix ι κ) 0 0 (left_projection_matrix μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [spe_100] | rw [finite_prime_condition_of_max_valuation_diff]) <;> simp [left_projection_matrix, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [interleave_submodules, matrix_subspace_measure_reindex _ _ h, matrix_measure_block_diagonal]

theorem projection_measure_le_block_measure (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.matrix_subspace_measure (left_projection_matrix ι κ) X ≤ A.matrix_subspace_measure (left_projection_matrix _ _) (interleave_submodules X Y Z) := by
  rw [matrix_measure_direct_sum_bound]
  exact le_self_add

theorem scale_condition_comparison {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.GeneratedSublattice X) (hY : A.GeneratedSublattice Y)
    (int_109 : A.GeneratedSublattice Z) (hopen : A.submodule_scale_condition (is_big_o_finset_sum (flat X) Z) α s') (h_arg_12033 : A.submodule_scale_condition (is_big_o_finset_sum (height_bound_of_log_estimate X) Y) α s) :
    A.submodule_scale_condition (is_big_o_finset_sum X (is_big_o_finset_sum Y Z)) α (s + s' + A.local_component_lifting (left_projection_matrix ι κ) X) := by
  have h1 : A.submodule_scale_condition (flat (interleave_submodules X Y Z)) α s' := by rw [flat_block_sum]; exact hopen
  have h2 : A.submodule_scale_condition (height_bound_of_log_estimate (interleave_submodules X Y Z)) α s := by rw [height_projection_block_sum]; exact h_arg_12033
  have hfin : A.matrix_subspace_measure (left_projection_matrix (ι ⊕ μ) (κ ⊕ ν)) (interleave_submodules X Y Z) ≠ ∞ := by
    rw [matrix_measure_direct_sum_bound]
    exact ENNReal.add_ne_top.2 ⟨matrix_index_ne_top _ hX, matrix_index_ne_top _ (generated_sublattice_combine hY int_109)⟩
  have hle := ENNReal.toReal_mono hfin (projection_measure_le_block_measure X Y Z)
  rw [← local_component_eq_to_real (matrix_index_ne_top _ hX)] at hle
  have h3 : A.submodule_scale_condition (interleave_submodules X Y Z) α (s + s' + A.local_component_lifting (left_projection_matrix ι κ) X) :=
    (submodule_scale_condition.exists_log_bound_of_flat h1 h2).mono (by linarith)
  exact (OrderedFamilyIso.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : OrderedFamilyIso (interleave_submodules X Y Z) (is_big_o_finset_sum X (is_big_o_finset_sum Y Z))).scale_condition_transfer h3

theorem block_lifting_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) (hmid : A.submodule_scale_condition (is_big_o_finset_sum (flat X) (height_bound_of_log_estimate X)) α s)
    (q : ℕ) :
    A.submodule_scale_condition (is_big_o_finset_sum (height_bound_of_log_estimate X) (weighted_product_bound_2 q X)) α (α * Fin_101.eta_100 (height_bound_of_log_estimate X) + q * (s + A.local_component_lifting (left_projection_matrix ι κ) X)) := by
  induction q with
  | zero =>
    exact ((sum_empty_iso (height_bound_of_log_estimate X) (weighted_product_bound_2 0 X)).symm.scale_condition_transfer (submodule_scale_condition.constant_weight_log_bound _ α)).mono (by simp)
  | succ q ih =>
    have h_loc_19495 : A.GeneratedSublattice (height_bound_of_log_estimate X) := generated_sublattice_map_2 _ hX
    have h1 := scale_condition_comparison hX (generated_sublattice_weighted_product q hX) h_loc_19495 hmid ih
    have hiso : OrderedFamilyIso (is_big_o_finset_sum X (is_big_o_finset_sum (weighted_product_bound_2 q X) (height_bound_of_log_estimate X))) (is_big_o_finset_sum (height_bound_of_log_estimate X) (weighted_product_bound_2 (q + 1) X)) :=
      ((sum_assoc_equiv X (weighted_product_bound_2 q X) (height_bound_of_log_estimate X)).symm.trans (ordered_family_iso_sum_comm _ _)).trans
        ((OrderedFamilyIso.exists_root_reflection_matrix _).is_big_o_finset_sum (ordered_family_iso_weighted_succ q X))
    exact (hiso.scale_condition_transfer h1).mono (le_of_eq (by push_cast; ring))

theorem block_measure_bound {X : A.M.Sub (ι ⊕ κ)} (hX : A.GeneratedSublattice X) (hmid : A.submodule_scale_condition (is_big_o_finset_sum (flat X) (height_bound_of_log_estimate X)) α s)
    (q : ℕ) : A.submodule_scale_condition (weighted_product_bound_2 (q + 1) X) α (α * Fin_101.eta_100 X + q * s + (q + 1) * A.local_component_lifting (left_projection_matrix ι κ) X) := by
  have h0 : A.submodule_scale_condition (is_big_o_finset_sum (flat X) (weighted_product_bound_2 0 X)) α (α * Fin_101.eta_100 (flat X)) :=
    (sum_empty_iso (flat X) (weighted_product_bound_2 0 X)).symm.scale_condition_transfer (submodule_scale_condition.constant_weight_log_bound _ α)
  have h1 := scale_condition_comparison hX (generated_sublattice_weighted_product q hX) (generated_sublattice_weighted_product 0 hX) h0 (block_lifting_bound hX hmid q)
  have hiso : OrderedFamilyIso (is_big_o_finset_sum X (is_big_o_finset_sum (weighted_product_bound_2 q X) (weighted_product_bound_2 0 X))) (weighted_product_bound_2 (q + 1) X) :=
    ((OrderedFamilyIso.exists_root_reflection_matrix X).is_big_o_finset_sum (sum_empty_iso _ _)).trans (ordered_family_iso_weighted_succ q X)
  have h_loc_11894 := rank_measure_multiplier_eq X
  exact (hiso.scale_condition_transfer h1).mono (le_of_eq (by linear_combination (-α) * h_loc_11894))

theorem direct_sum_subspace_comparison {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale) (hc : OrderedFamilyIso (is_big_o_finset_sum (is_big_o_finset_sum I K) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (is_big_o_finset_sum S T))
    (hl : Fin_101.eta_100 K + Fin_101.eta_100 I = Fin_101.eta_100 S) (n : ℕ) (h : A.submodule_scale_condition (weighted_product_bound_2 n S) α s) :
    A.submodule_scale_condition (is_big_o_finset_sum (weighted_product_bound_2 n K) (weighted_product_bound_2 n I)) α (s - n * ∑ j, Real.binEntropy (Fin_101.eta_100 (U j))) := by
  have hT : Fin_101.eta_100 T = ∑ j, Fin_101.eta_100 (U j) := by
    have h' := hc.relation_eq_of_same_power_classes
    simp only [rank_sum_le, rank_direct_sum_eq_sum] at h'
    linarith
  have h2 : A.submodule_scale_condition (is_big_o_finset_sum (weighted_product_bound_2 n S) (weighted_product_bound_2 n T)) α (s + α * (n * Fin_101.eta_100 T)) := by
    have h' := scale_condition_direct_sum h (submodule_scale_condition.constant_weight_log_bound (weighted_product_bound_2 n T) α)
    rwa [rank_weighted_product] at h'
  have ist_101 : OrderedFamilyIso (is_big_o_finset_sum (weighted_product_bound_2 n S) (weighted_product_bound_2 n T)) (weighted_product_bound_2 n (is_big_o_finset_sum S T)) := (weighted_product_sum_iso n S T).symm
  have ite_101 : OrderedFamilyIso (weighted_product_bound_2 n (is_big_o_finset_sum S T)) (weighted_product_bound_2 n (is_big_o_finset_sum (is_big_o_finset_sum I K) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U))) := hc.symm.weighted_product_bound_2 n
  have ite_102 : OrderedFamilyIso (weighted_product_bound_2 n (is_big_o_finset_sum (is_big_o_finset_sum I K) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U))) (is_big_o_finset_sum (weighted_product_bound_2 n (is_big_o_finset_sum I K)) (weighted_product_bound_2 n (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U))) :=
    weighted_product_sum_iso n _ _
  have fou_104 : OrderedFamilyIso (weighted_product_bound_2 n (is_big_o_finset_sum I K)) (is_big_o_finset_sum (weighted_product_bound_2 n K) (weighted_product_bound_2 n I)) :=
    (weighted_product_sum_iso n I K).trans (ordered_family_iso_sum_comm _ _)
  have iterate_five_apply : OrderedFamilyIso (is_big_o_finset_sum (weighted_product_bound_2 n (is_big_o_finset_sum I K)) (weighted_product_bound_2 n (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)))
      (is_big_o_finset_sum (is_big_o_finset_sum (weighted_product_bound_2 n K) (weighted_product_bound_2 n I)) (weighted_product_bound_2 n (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U))) := fou_104.is_big_o_finset_sum (OrderedFamilyIso.exists_root_reflection_matrix _)
  have h3 := (ist_101.trans (ite_101.trans (ite_102.trans iterate_five_apply))).scale_condition_transfer h2
  rw [weighted_product_family] at h3
  have h4 := submodule_scale_condition.scaled_box_comparison (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [weighted_subspace_sum, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
