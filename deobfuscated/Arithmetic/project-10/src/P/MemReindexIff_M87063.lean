module

public import P.SubspaceDegree_M33392
public import P.MemBotOfEmptyVariables_M47759

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace DenseRationalPlaceSystem
open int_102.Sub
variable {A : DenseRationalPlaceSystem} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  have key : ∀ z : ι → A.M.W, Ari_102.arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) z = fun k => z (e.symm k) :=
    matrix_action_eq_reindex e.symm _ (by simp [reindexing_matrix]) fun k i hi => by simpa [reindexing_matrix, ← Equiv.eq_symm_apply] using hi
  refine ⟨fun ⟨z, hz, e'⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩
  · rw [← e', key]; simpa using hz
  · rw [key]; simp

private theorem mem_right_pullback_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  have key : Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
    classical
    ext (j | j) <;> simp [binary_map_apply_eq_sum, inr_matrix, Sum.inr.injEq]
  rw [mem_matrix_preimage_iff, key]

private theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  have key : ∀ z : ι ⊕ κ → A.M.W, Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) z = fun i => z (.inl i) :=
    matrix_action_eq_reindex Sum.inl _ (by simp [left_projection_matrix]) (by simp +contextual [left_projection_matrix])
  simp only [variable_pow_eq_sum_iff_map, key]

private def graph_matrix [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def augmented_block_matrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem graph_matrix_mul_vec_injective [DecidableEq ι] (t : Matrix κ ι ℤ) : Function.Injective (graph_matrix t).mulVec := by
  intro x y h
  funext i
  simpa [graph_matrix, Matrix.fromRows_mulVec] using congrFun h (.inr i)

private theorem augmented_matrix_mul_vec_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (augmented_block_matrix t).mulVec := by
  intro x y h
  have h₁ : x ∘ Sum.inl = y ∘ Sum.inl := funext fun i => by
    simpa [augmented_block_matrix, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have h₂ : x ∘ Sum.inr = y ∘ Sum.inr := funext fun k => by
    simpa [augmented_block_matrix, Matrix.fromBlocks_mulVec, h₁, Matrix.neg_mulVec] using congrFun h (.inl k)
  rw [← Sum.elim_comp_inl_inr x, h₁, h₂, Sum.elim_comp_inl_inr]

omit [Fintype ι] in
private theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

omit [Fintype κ] in
private theorem arithmetic_action_graph_eq [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (graph_matrix t)) x = Sum.elim (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x) x := by
  rw [graph_matrix, cast_int_matrix, Matrix.fromRows_map, arithmetic_action_from_rows, ← cast_int_matrix, ← cast_int_matrix, cast_int_matrix_one_1, one_matrix_action]

private theorem arithmetic_action_block_difference [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (augmented_block_matrix t)) x =
      Sum.elim (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k)) fun i => x (.inl i) := by
  have e : cast_int_matrix ℚ (augmented_block_matrix t) = Matrix.fromBlocks (cast_int_matrix ℚ t) (-1) 1 0 := by
    ext (k | i) (i' | k') <;> simp [augmented_block_matrix, Matrix.one_apply]
  rw [e, matrix_action_from_blocks, arithmetic_action_neg_1, one_matrix_action, one_matrix_action, zero_matrix_action, add_zero, sub_eq_add_neg]

private theorem graph_matrix_auxiliary_space [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix (graph_matrix t) S) = prime_degree_bounds_map_cast_int_matrix t S := by
  refine ext_apply_of_mem fun y => ?_
  rw [mem_left_projection_iff]
  exact ⟨fun ⟨_, ⟨x, hx, e⟩, e'⟩ => ⟨x, hx, by rw [← e', ← e, arithmetic_action_graph_eq]; rfl⟩,
    fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, by rw [arithmetic_action_graph_eq, e]; rfl⟩⟩

private theorem derivation_transport_linear_combination [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) (S' : A.M.Sub κ) :
    flat (prime_degree_bounds_map_cast_int_matrix (augmented_block_matrix t) (is_big_o_finset_sum S S')) = S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) S' := by
  refine ext_apply_of_mem fun x => ?_
  rw [mem_right_pullback_iff, mem_inf_iff_1, mem_matrix_preimage_iff, variable_pow_eq_sum_iff_map]
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, e⟩
    rw [arithmetic_action_block_difference] at e
    have e₁ : (fun i => z (.inl i)) = x := funext fun i => congrFun e (.inr i)
    have e₂ : Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) (fun i => z (.inl i)) = fun k => z (.inr k) :=
      sub_eq_zero.1 (funext fun k => congrFun e (.inl k))
    rw [← e₁, e₂]
    exact ⟨hz, hz'⟩
  · rintro ⟨hx, hx'⟩
    refine ⟨Sum.elim x (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x), ⟨hx, hx'⟩, ?_⟩
    rw [arithmetic_action_block_difference]
    simp

private theorem auxiliary_space_from_cols_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromCols 1 1) (is_big_o_finset_sum S S') = S ⊔ S' := by
  have key : ∀ z : ι ⊕ ι → A.M.W, Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := fun z => by
    rw [cast_int_matrix, Matrix.fromCols_map, arithmetic_action_from_cols, ← cast_int_matrix, cast_int_matrix_one_1, one_matrix_action, one_matrix_action]
  refine ext_apply_of_mem fun x => ?_
  rw [mem_adjoin_inv_iff_mul_pow_mem, variable_pow_eq_sum_iff_map]
  exact ⟨fun ⟨z, hz, e⟩ => ⟨_, hz.1, _, hz.2, by rw [← e, key]; rfl⟩,
    fun ⟨y, hy, y', hy', e⟩ => ⟨Sum.elim y y', ⟨hy, hy'⟩, by rw [key, ← e]; rfl⟩⟩

private theorem exists_unit_smul_integer_matrix (t : Matrix κ ι ℚ) : ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • cast_int_matrix ℚ t' :=
  ⟨(t.den : ℚ)⁻¹, t.num, (inv_ne_zero (Nat.cast_ne_zero.2 t.den_ne_zero)).isUnit, t.inv_denom_smul_num.symm⟩

structure SubspaceClosure (Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop) : Prop where
  top : Q Unit ⊤
  sum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub ι} {S' : A.M.Sub κ}, Q ι S → Q κ S' →
    Q (ι ⊕ κ) (is_big_o_finset_sum S S')
  perm : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) {S : A.M.Sub ι}, Q ι S → Q κ (exists_perm_iff_constant_on_classes e S)
  prime_degree_bounds_map_cast_int_matrix : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : A.M.Sub ι},
    Function.Injective g.mulVec → Q ι S → Q κ (prime_degree_bounds_map_cast_int_matrix g S)
  flat : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q κ (flat S)
  height_bound_of_log_estimate : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {S : A.M.Sub (ι ⊕ κ)}, Q (ι ⊕ κ) S → Q ι (height_bound_of_log_estimate S)

namespace SubspaceClosure
variable {Q : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop} (hQ : SubspaceClosure Q)
include hQ

theorem property_of_empty_index [IsEmpty κ] (S : A.M.Sub κ) : Q κ S := by
  have := hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  rwa [sub_eq_of_is_empty (DenseRationalPlaceSystem.flat _) S] at this

theorem condition_at_bot (ι : Type) [Fintype ι] : Q ι ⊥ := by
  have := hQ.prime_degree_bounds_map_cast_int_matrix (0 : Matrix ι Empty ℤ) (Function.injective_of_subsingleton _) (hQ.property_of_empty_index ⊥)
  rwa [DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix, int_102.Sub.map_bot_1] at this

theorem top_property_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  have e' : DenseRationalPlaceSystem.exists_perm_iff_constant_on_classes e (⊤ : A.M.Sub ι) = ⊤ := ext_apply_of_mem fun x => iff_of_true (mem_reindex_iff.2 (subfield_condition_top _)) (subfield_condition_top x)
  exact e' ▸ hQ.perm e h

theorem smul_differential_mem_top (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine Fintype.induction_empty_option (P := fun ι _ => Q ι ⊤)
    (fun α β _ e h => @top_property_equiv _ _ _ (Fintype.ofEquiv β e.symm) _ _ hQ e h) (hQ.property_of_empty_index ⊤)
    (fun α _ h => ?_) ι
  have := hQ.sum h hQ.top
  rw [is_big_o_finset_sum, sum_index_top_top] at this
  exact hQ.top_property_equiv (Equiv.optionEquivSumPUnit α).symm this

theorem property_matrix_image (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) := by
  classical
  exact graph_matrix_auxiliary_space t S ▸ hQ.height_bound_of_log_estimate (hQ.prime_degree_bounds_map_cast_int_matrix _ (graph_matrix_mul_vec_injective t) h)

theorem inf_matrix_preimage (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S) (h' : Q κ S') :
    Q ι (S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) S') := by
  classical
  exact derivation_transport_linear_combination t S S' ▸ hQ.flat (hQ.prime_degree_bounds_map_cast_int_matrix _ (augmented_matrix_mul_vec_injective t) (hQ.sum h h'))

theorem generated_sublattice_induction {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι} (h : int_102.GeneratedSublattice 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen h => exact h𝒰 _ h
  | bot ι => exact hQ.condition_at_bot ι
  | inf _ _ h h' =>
    have := hQ.inf_matrix_preimage 1 h h'
    rwa [cast_int_matrix_one_1, comap_valuation_eq_one_iff_3] at this
  | sup _ _ h h' =>
    rw [← auxiliary_space_from_cols_eq_sup]
    exact hQ.property_matrix_image _ (hQ.sum h h')
  | map t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    rw [map_unit_smul hc]
    exact hQ.property_matrix_image t' h
  | comap t _ h =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    have := hQ.inf_matrix_preimage t' (hQ.smul_differential_mem_top _) h
    rwa [top_inf_eq, ← matrix_map_unit_smul hc] at this
end SubspaceClosure

end DenseRationalPlaceSystem
end Ari_102
