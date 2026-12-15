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

private theorem permutation_matrix_action (e : ι ≃ κ) (y : ι → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (reindexing_matrix ℚ e) y = fun k => y (e.symm k) :=
  matrix_action_eq_reindex _ _ (fun k => by simp [reindexing_matrix]) (fun k i hi => by
    simp only [reindexing_matrix, ite_eq_right_iff, one_ne_zero]; rintro rfl; simp at hi) y
private theorem right_inclusion_matrix_action (x : κ → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (inr_matrix ι κ)) x = Sum.elim (0 : ι → A.M.W) x := by
  classical
  funext j; cases j <;> simp [binary_map_apply_eq_sum, inr_matrix]
private theorem projection_action_eq_comp_inl (z : ι ⊕ κ → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (left_projection_matrix ι κ)) z = fun i => z (.inl i) := by
  classical
  funext i; simp [binary_map_apply_eq_sum, left_projection_matrix]
private theorem mem_reindex_iff {e : ι ≃ κ} {S : A.M.Sub ι} {x : κ → A.M.W} :
    x ∈ (exists_perm_iff_constant_on_classes e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [show exists_perm_iff_constant_on_classes e S = int_102.Sub.map (reindexing_matrix ℚ e) S from rfl, int_102.Sub.variable_pow_eq_sum_iff_map]
  refine ⟨fun ⟨y, hy, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ <;> simp only [permutation_matrix_action] at * <;> subst_vars
  · simpa using hy
  · simp
private theorem mem_right_pullback_iff {S : A.M.Sub (ι ⊕ κ)} {x : κ → A.M.W} :
    x ∈ (flat S).1 ↔ Sum.elim (0 : ι → A.M.W) x ∈ S.1 := by
  rw [← right_inclusion_matrix_action]; rfl
private theorem mem_left_projection_iff {S : A.M.Sub (ι ⊕ κ)} {x : ι → A.M.W} :
    x ∈ (height_bound_of_log_estimate S).1 ↔ ∃ z ∈ S.1, (fun i => z (.inl i)) = x := by
  exact int_102.Sub.variable_pow_eq_sum_iff_map.trans (by simp only [projection_action_eq_comp_inl])

private def graph_matrix [DecidableEq ι] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) ι ℤ := Matrix.fromRows t 1
private def augmented_block_matrix [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) : Matrix (κ ⊕ ι) (ι ⊕ κ) ℤ :=
  Matrix.fromBlocks t (-1) 1 0

omit [Fintype κ] in
private theorem graph_matrix_mul_vec_injective [DecidableEq ι] (t : Matrix κ ι ℤ) :
    Function.Injective (graph_matrix t).mulVec := by
  intro v w h
  funext i
  simpa [graph_matrix, Matrix.fromRows_mulVec] using congrFun h (.inr i)
private theorem augmented_matrix_mul_vec_injective [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) :
    Function.Injective (augmented_block_matrix t).mulVec := by
  intro v w h
  have h1 : ∀ i, v (.inl i) = w (.inl i) := fun i => by
    simpa [augmented_block_matrix, Matrix.fromBlocks_mulVec] using congrFun h (.inr i)
  have e : v ∘ Sum.inl = w ∘ Sum.inl := funext h1
  funext j
  cases j with
  | inl i => exact h1 i
  | inr k => simpa [augmented_block_matrix, Matrix.fromBlocks_mulVec, Matrix.neg_mulVec, e] using congrFun h (.inl k)
omit [Fintype ι] in
private theorem cast_int_matrix_one_1 [DecidableEq ι] : cast_int_matrix ℚ (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; simp [Matrix.one_apply]
omit [Fintype κ] in
private theorem arithmetic_action_graph_eq [DecidableEq ι] (t : Matrix κ ι ℤ) (x : ι → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (graph_matrix t)) x = Sum.elim (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x) x := by
  funext j; cases j <;> simp [binary_map_apply_eq_sum, graph_matrix, Matrix.one_apply]
private theorem arithmetic_action_block_difference [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (x : ι ⊕ κ → A.M.W) :
    Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (augmented_block_matrix t)) x =
      Sum.elim (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) (fun i => x (.inl i)) - fun k => x (.inr k))
        fun i => x (.inl i) := by
  funext j
  cases j <;> simp [binary_map_apply_eq_sum, augmented_block_matrix, Fintype.sum_sum_type, Matrix.one_apply, sub_eq_add_neg]
private theorem graph_matrix_auxiliary_space [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix (graph_matrix t) S) = prime_degree_bounds_map_cast_int_matrix t S := by
  exact ext_apply_of_mem fun x => by simp [arithmetic_action_graph_eq, projection_action_eq_comp_inl]
private theorem derivation_transport_linear_combination [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι ℤ) (S : A.M.Sub ι)
    (S' : A.M.Sub κ) :
    flat (prime_degree_bounds_map_cast_int_matrix (augmented_block_matrix t) (is_big_o_finset_sum S S')) = S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) S' := by
  refine ext_apply_of_mem fun x => ?_
  simp only [right_inclusion_matrix_action, int_102.Sub.variable_pow_eq_sum_iff_map, arithmetic_action_block_difference, int_102.Sub.mem_inf_iff_1, int_102.Sub.mem_matrix_preimage_iff,
    int_102.Sub.mem_sum_index_submodule_iff]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, e⟩
    obtain ⟨e1, rfl⟩ := Sum.elim_eq_iff.1 e
    exact ⟨h1, by rwa [sub_eq_zero.1 e1]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Sum.elim x (Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ t) x), ⟨h1, h2⟩, by simp⟩
private theorem auxiliary_space_from_cols_eq_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    prime_degree_bounds_map_cast_int_matrix (Matrix.fromCols 1 1) (is_big_o_finset_sum S S') = S ⊔ S' := by
  have h (z : ι ⊕ ι → A.M.W) : Ari_102.arithmeticAction_1 A.M.W (cast_int_matrix ℚ (Matrix.fromCols 1 1)) z =
      (fun i => z (.inl i)) + fun i => z (.inr i) := by
    funext i; simp [binary_map_apply_eq_sum, Fintype.sum_sum_type, Matrix.one_apply]
  refine ext_apply_of_mem fun x => ?_
  simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.mem_adjoin_inv_iff_mul_pow_mem, h]
  constructor
  · rintro ⟨z, ⟨h1, h2⟩, rfl⟩; exact ⟨_, h1, _, h2, rfl⟩
  · rintro ⟨y, hy, w, hw, rfl⟩; exact ⟨Sum.elim y w, ⟨hy, hw⟩, rfl⟩
private theorem exists_unit_smul_integer_matrix (t : Matrix κ ι ℚ) :
    ∃ (c : ℚ) (t' : Matrix κ ι ℤ), IsUnit c ∧ t = c • cast_int_matrix ℚ t' := by
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    fun p : κ × ι => t p.1 p.2
  choose t' ht' using fun p => RingHom.mem_rangeS.1 (hb p)
  have analytic_polynomial_condition_of_special_linear : ((b : ℤ) : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero b
  refine ⟨((b : ℤ) : ℚ)⁻¹, fun k i => t' (k, i), isUnit_iff_ne_zero.2 (inv_ne_zero analytic_polynomial_condition_of_special_linear), ?_⟩
  ext k i
  have h := ht' (k, i)
  simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul] at h
  show t k i = _ * ((t' (k, i) : ℤ) : ℚ)
  rw [h, inv_mul_cancel_left₀ analytic_polynomial_condition_of_special_linear]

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
  convert hQ.flat (hQ.perm (Equiv.sumEmpty Unit κ).symm hQ.top)
  exact int_102.Sub.sub_eq_of_is_empty _ _
theorem condition_at_bot (ι : Type) [Fintype ι] : Q ι ⊥ := by
  convert hQ.prime_degree_bounds_map_cast_int_matrix (0 : Matrix ι Empty ℤ) (fun _ _ _ => Subsingleton.elim _ _) (hQ.property_of_empty_index ⊥)
  exact (int_102.Sub.map_bot_1 _).symm
theorem top_property_equiv (e : ι ≃ κ) (h : Q ι ⊤) : Q κ ⊤ := by
  convert hQ.perm e h
  exact ext_apply_of_mem fun x => iff_of_true (int_102.Sub.subfield_condition_top x) (mem_reindex_iff.2 (int_102.Sub.subfield_condition_top _))
theorem smul_differential_mem_top (ι : Type) [Fintype ι] : Q ι ⊤ := by
  refine hQ.top_property_equiv (Fintype.equivFin ι).symm ?_
  generalize Fintype.card ι = n
  induction n with
  | zero => exact hQ.property_of_empty_index ⊤
  | succ n ih =>
    refine hQ.top_property_equiv finSumFinEquiv ?_
    simpa [DenseRationalPlaceSystem.is_big_o_finset_sum] using hQ.sum ih (hQ.top_property_equiv (Equiv.ofUnique Unit (Fin 1)) hQ.top)
theorem property_matrix_image (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : Q ι S) : Q κ (DenseRationalPlaceSystem.prime_degree_bounds_map_cast_int_matrix t S) := by
  classical
  rw [← graph_matrix_auxiliary_space]
  exact hQ.height_bound_of_log_estimate (hQ.prime_degree_bounds_map_cast_int_matrix _ (graph_matrix_mul_vec_injective t) h)
theorem inf_matrix_preimage (t : Matrix κ ι ℤ) {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : Q ι S)
    (h' : Q κ S') :
    Q ι (S ⊓ int_102.Sub.exi_108 (cast_int_matrix ℚ t) S') := by
  classical
  rw [← derivation_transport_linear_combination]
  exact hQ.flat (hQ.prime_degree_bounds_map_cast_int_matrix _ (augmented_matrix_mul_vec_injective t) (hQ.sum h h'))
theorem generated_sublattice_induction {𝒰 : Set (A.M.Sub Unit)} (h𝒰 : ∀ U ∈ 𝒰, Q Unit U) {S : A.M.Sub ι}
    (h : int_102.GeneratedSublattice 𝒰 ι S) :
    Q ι S := by
  classical
  induction h with
  | gen hU => exact h𝒰 _ hU
  | bot ι => exact hQ.condition_at_bot ι
  | inf _ _ a b => simpa [cast_int_matrix_one_1] using hQ.inf_matrix_preimage 1 a b
  | sup _ _ a b => rw [← auxiliary_space_from_cols_eq_sup]; exact hQ.property_matrix_image _ (hQ.sum a b)
  | map t _ a =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    rw [int_102.Sub.map_unit_smul hc]; exact hQ.property_matrix_image t' a
  | comap t _ b =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_integer_matrix t
    simpa [int_102.Sub.matrix_map_unit_smul hc] using hQ.inf_matrix_preimage t' (hQ.smul_differential_mem_top _) b
end SubspaceClosure

end DenseRationalPlaceSystem
end Ari_102
