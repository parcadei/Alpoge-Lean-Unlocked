module
public import P.SubspaceDegree_M33392

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
namespace FiniteCoordinateOrbit
variable {A : DenseRationalPlaceSystem} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem subobject_ext {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' := int_102.Sub.ext h

omit [Fintype κ] in
theorem binary_map_apply_eq_sum (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : arithmeticAction_1 A.M.W t x k = ∑ i, t k i • x i := rfl

theorem variable_pow_eq_sum_iff_map (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (int_102.Sub.map t S).1 ↔ ∃ y ∈ S.1, arithmeticAction_1 A.M.W t y = x := Iff.rfl

theorem mem_matrix_preimage_iff (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (int_102.Sub.exi_108 t S).1 ↔ arithmeticAction_1 A.M.W t x ∈ S.1 := Iff.rfl

theorem mem_sum_submodule_iff (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (is_big_o_finset_sum S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem mem_weighted_product_iff {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (int_102.Sub.wei_100 S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  int_102.Sub.mem_weighted_product_iff

theorem mem_bot_of_empty_variables (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot _

theorem mem_inf_iff_1 (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem permutation_matrix_action (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) x = fun k => x (e.symm k) := by
  funext k
  rw [binary_map_apply_eq_sum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexing_matrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by rw [← h, Equiv.symm_apply_apply])
    simp [reindexing_matrix, this]
  · simp

theorem projection_action_eq_comp_inl (x : ι ⊕ κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) x = fun i => x (.inl i) := by
  funext i
  simp [binary_map_apply_eq_sum, cast_int_matrix, left_projection_matrix]

omit [Fintype ι] in
theorem right_inclusion_matrix_action (x : κ → A.M.W) : arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  funext j
  cases j with
  | inl i => simp [binary_map_apply_eq_sum, cast_int_matrix, inr_matrix]
  | inr k =>
    rw [binary_map_apply_eq_sum, Finset.sum_eq_single k]
    · simp [cast_int_matrix, inr_matrix]
    · intro i _ hik
      have : (Sum.inr k : ι ⊕ κ) ≠ .inr i := fun h => hik (Sum.inr_injective h).symm
      simp [cast_int_matrix, inr_matrix, this]
    · simp

theorem mem_reindex_iff (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) y = x) ↔ _
  simp only [permutation_matrix_action]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨_, h, funext fun k => by simp⟩

theorem mem_left_projection_iff (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  change (∃ y ∈ S.1, arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) y = x) ↔ _
  simp only [projection_action_eq_comp_inl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    funext j; cases j <;> rfl
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, rfl⟩

theorem mem_right_pullback_iff (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  change arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x ∈ S.1 ↔ _
  rw [right_inclusion_matrix_action]

open Classical in
theorem coordinate_action_eq_projection (j : ι) (x : ι → A.M.W) :
    arithmeticAction_1 A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  funext u
  show (∑ i, (if i = j then (1 : ℚ) else 0) • x i) = x j
  simp

theorem weighted_transform_eq_inf (U : ι → A.M.Sub Unit) : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U = exists_perm_iff_constant_on_classes (Equiv.uniqueProd ι Unit) (int_102.Sub.wei_100 U) := by
  refine le_antisymm (int_102.Sub.le_iff_pointwise.2 fun x hx => ?_) ?_
  · rw [mem_reindex_iff, mem_weighted_product_iff]
    intro j
    have hle : weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U ≤ _ := iInf_le _ j
    have hj := int_102.Sub.le_iff_pointwise.1 hle hx
    change arithmeticAction_1 A.M.W _ x ∈ (U j).1 at hj
    rw [coordinate_action_eq_projection] at hj
    simpa using hj
  · unfold weighted_atlas_transform.deriv_eq_sum_of_weighted_sum
    refine le_iInf fun j => int_102.Sub.le_iff_pointwise.2 fun x hx => ?_
    change arithmeticAction_1 A.M.W _ x ∈ (U j).1
    rw [coordinate_action_eq_projection]
    rw [mem_reindex_iff, mem_weighted_product_iff] at hx
    simpa using hx j

theorem mem_coordinate_product_iff (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [weighted_transform_eq_inf, mem_reindex_iff, mem_weighted_product_iff]
  simp

end FiniteCoordinateOrbit
end DenseRationalPlaceSystem
end Ari_102
