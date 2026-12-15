module

public import P.ExistsBoundedIndexSpanningFamily_M22145
public import P.PrimeIdealExtensionStep_M57646
public import P.ExistsEqOfMixedMoments_M78848
import P.MemCoordinateProductIff_M53674
import P.MemCoordinateProductIff_M17767
import P.MatrixActionMemOfMapsLe_M48381

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι ι' κ J : Type} [Fintype ι] [Fintype ι'] [Fintype κ]
  [Fintype J] [DecidableEq J]

omit [Fintype ι] [Fintype κ] [Fintype J] in
theorem cast_int_matrix_block_diagonal_1 (t : J → Matrix κ ι ℤ) :
    cast_int_matrix ℚ (blockDiagonal t) = blockDiagonal fun j => cast_int_matrix ℚ (t j) :=
  blockDiagonal_map _ _ Int.cast_zero

private theorem matrix_weight_block_diagonal : ∀ (I : Type) [Fintype I] [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.GeneratedSublattice (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rational_matrix_weight_1 (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.rational_matrix_weight_1 (S j) (t j) := by
  intro I _
  refine Fintype.induction_empty_option (P := fun I _ => ∀ [DecidableEq I] (S : I → A.M.Sub ι),
    (∀ j, A.GeneratedSublattice (S j)) → ∀ t : I → Matrix κ ι ℚ,
      d.rational_matrix_weight_1 (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.rational_matrix_weight_1 (S j) (t j)) ?_ ?_ ?_ I
  · intro I I' _ e ih _ S hS t
    let := Fintype.ofEquiv I' e.symm
    classical
    rw [← e.sum_comp, ← ih (fun j => S (e j)) (fun j => hS (e j)) (fun j => t (e j)),
      ← d.matrix_weight_reindex ((Equiv.refl ι).prodCongr e) ((Equiv.refl κ).prodCongr e)
        (generated_sublattice_weighted_product_1 fun j => hS (e j))]
    congr 1
    · exact HasComplexityBound.subobject_ext fun x => by
        rw [HasComplexityBound.mem_reindex_iff, mem_weighted_product_iff, mem_weighted_product_iff]; exact e.forall_congr_right.symm
    · ext ⟨k, j⟩ ⟨i, j'⟩
      by_cases h : j = j' <;> simp [blockDiagonal_apply, h]
  · intro _ S hS t
    simp [d.matrix_log_eq_zero_of_map_bot (generated_sublattice_weighted_product_1 hS) (HasComplexityBound.sub_eq_of_is_empty _ _)]
  · intro I _ ih _ S hS t
    classical
    let e (X : Type) : X ⊕ X × I ≃ X × Option I :=
      ⟨Sum.elim (·, none) fun p => (p.1, some p.2),
        fun p => p.2.elim (.inl p.1) fun j => .inr (p.1, j),
        by rintro (_ | _) <;> rfl, by rintro ⟨_, _ | _⟩ <;> rfl⟩
    have hS' j : A.GeneratedSublattice (S (some j)) := hS _
    rw [Fintype.sum_option, ← ih _ hS' fun j => t (some j), ← d.matrix_weight_block_diagonal_1 (hS none) (generated_sublattice_weighted_product_1 hS'),
      ← d.matrix_weight_reindex (e ι) (e κ) (generated_sublattice_combine (hS none) (generated_sublattice_weighted_product_1 hS'))]
    congr 1
    · exact HasComplexityBound.subobject_ext fun x => by rw [HasComplexityBound.mem_reindex_iff, mem_sum_index_submodule_iff, mem_weighted_product_iff, mem_weighted_product_iff, Option.forall]; rfl
    · ext ⟨k, _ | j⟩ ⟨i, _ | j'⟩ <;> simp [e, blockDiagonal_apply, fromBlocks]

theorem block_diagonal_density_sum {S : J → A.M.Sub ι} (hS : ∀ j, A.GeneratedSublattice (S j)) (t : J → Matrix κ ι ℤ) :
    d.compact_chart_density_gluing (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.compact_chart_density_gluing (S j) (t j) := by
  rw [← d.density_cast_int_matrix (generated_sublattice_weighted_product_1 hS), cast_int_matrix_block_diagonal_1, matrix_weight_block_diagonal d J S hS]
  simp [d.density_cast_int_matrix (hS _)]
theorem rational_matrix_weight_block_diagonal {S : J → A.M.Sub ι} (hS : ∀ j, A.GeneratedSublattice (S j)) (t : J → Matrix κ ι ℚ) :
    d.rational_matrix_weight_1 (int_102.Sub.wei_100 S) (blockDiagonal t) = ∑ j, d.rational_matrix_weight_1 (S j) (t j) :=
  matrix_weight_block_diagonal d J S hS t
variable {S₀ : A.M.Sub ι} {t : Matrix Unit ι ℚ}

theorem scaled_columns_weight_le (h₀ : A.GeneratedSublattice S₀) (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : A.M.Sub Unit}
    (hU : A.GeneratedSublattice U) {c q : ℚ} (hc : 0 < c) (hq : 0 < q) (hn : rational_matrix_height_bound t (q / c : ℚ)) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ U) (fromCols (c • t) (q • 1)) ≤ (1 - Fin_101.eta_100 U) * Real.log c +
      Fin_101.eta_100 U * Real.log q + d.rational_matrix_weight_1 S₀ t - d.finite_support_mul_log_norm S₀ t U + 3 * scaled_observable_preserves_invariant_tensors (2 * Fintype.card ι + 1) := by
  have e1 : fromCols (c • t) (q • 1) = c • fromCols t ((q / c) • (1 : Matrix Unit Unit ℚ)) := by
    ext k (i | u) <;> simp [smul_smul, mul_div_cancel₀ q hc.ne']
  have key := (abs_le.1 (d.abs_log_norm_sub_le h₀ ht hU (div_pos hq hc) hn)).2
  rw [Rat.cast_div, Real.log_div (Rat.cast_ne_zero.2 hq.ne') (Rat.cast_ne_zero.2 hc.ne')] at key
  rw [e1, d.rational_weight_bound (generated_sublattice_combine h₀ hU) _ hc.ne', map_sum_index_from_cols, ht, top_sup_eq, Fin_101.rank_top_eq_card, A.mass,
    abs_of_pos (Rat.cast_pos.2 hc), Fintype.card_unit, Nat.cast_one, mul_one, one_mul]
  linear_combination key
theorem generated_sublattice_matrix_estimate {Γ : A.M.Sub ι'} (hΓ : A.GeneratedSublattice Γ) (h₀ : A.GeneratedSublattice S₀)
    (ht : (S₀.map t : A.M.Sub Unit) = ⊤) {U : J → A.M.Sub Unit} (hU : ∀ j, A.GeneratedSublattice (U j))
    {r : Matrix J ι' ℚ} {g : J → Matrix ι ι' ℚ} {c : J → ℚ} {q : ℚ} (hc : ∀ j, c j ≠ 0)
    (hg : ∀ j, rational_matrix_height_bound (g j) 1) (is_unit_of_matrix_base_change : ∀ j, (Γ.map (g j) : A.M.Sub ι) ≤ S₀)
    (hr : ∀ j i, r j i = c j * (t * g j) () i)
    (top : ((is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).map (fromCols r (q • 1)) : A.M.Sub J) = ⊤) :
    d.rational_matrix_weight_1 (is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) (fromCols r (q • 1)) ≤
      ∑ j, d.rational_matrix_weight_1 (is_big_o_finset_sum S₀ (U j)) (fromCols (c j • t) (q • 1)) +
      3 * scaled_observable_preserves_invariant_tensors ((Fintype.card ι + 1) * Fintype.card J + (Fintype.card ι' + Fintype.card J)) := by
  let T : Matrix J ((ι ⊕ Unit) × J) ℚ := fun j =>
    blockDiagonal (fun j => fromCols (c j • t) (q • 1)) ((), j)
  let G : Matrix ((ι ⊕ Unit) × J) (ι' ⊕ J) ℚ := fun p a =>
    Sum.elim (fun i => fromCols (g p.2) 0 i a) (fun _ => fromCols 0 1 p.2 a) p.1
  have hw j : A.GeneratedSublattice (is_big_o_finset_sum S₀ (U j)) := generated_sublattice_combine h₀ (hU j)
  have hT : fromCols r (q • 1) = T * G := by
    ext j (i' | j') <;> simp only [Matrix.mul_apply] <;> simp [T, G, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, blockDiagonal_apply, hr, Finset.mul_sum,
      mul_assoc, ite_mul]
  have hG : rational_matrix_height_bound G 1 := by
    rintro ⟨i | u, j⟩ (i' | j') <;> simp [G]
    · exact hg j i i'
    · rw [Matrix.one_apply]; split_ifs <;> simp
  have h₁ : ((is_big_o_finset_sum Γ (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)).map G : A.M.Sub _) ≤ int_102.Sub.wei_100 fun j => is_big_o_finset_sum S₀ (U j) := by
    rintro _ ⟨x, hx, rfl⟩
    refine mem_weighted_product_iff.2 fun j => mem_sum_index_submodule_iff.2 ⟨?_, ?_⟩
    · convert is_unit_of_matrix_base_change j ⟨_, (mem_sum_index_submodule_iff.1 hx).1, rfl⟩ using 1
      funext i; rw [binary_map_apply_eq_sum, binary_map_apply_eq_sum]; simp [G, Fintype.sum_sum_type]
    · convert HasComplexityBound.mem_coordinate_product_iff.1 (mem_sum_index_submodule_iff.1 hx).2 j using 1
      funext u; rw [binary_map_apply_eq_sum]; simp [G, Fintype.sum_sum_type, Matrix.one_apply]
  have le := map_monomial_1 T h₁
  rw [int_102.Sub.ring_map_comp_compatible, ← hT, top] at le
  have key := d.compare_compatible_matrix_images (generated_sublattice_weighted_product_1 hw) (generated_sublattice_combine hΓ (generated_sublattice_product hU)) one_pos hG h₁ (by simp [hT])
    (top.trans (top_unique le).symm)
  have wed_100 := rational_matrix_weight_block_diagonal d hw fun j => fromCols (c j • t) (q • 1)
  rw [← d.matrix_weight_reindex (Equiv.refl _) (Equiv.punitProd J) (generated_sublattice_weighted_product_1 hw), HasComplexityBound.reindex_refl_1] at wed_100
  erw [wed_100] at key
  simpa using key
omit [DecidableEq J] in
theorem exists_period_endomorphism (t : Matrix Unit ι ℚ) {c : J → ℚ} (hc : ∀ j, 0 < c j) :
    ∃ q : ℚ, 0 < q ∧ ∀ j, rational_matrix_height_bound t (q / c j : ℚ) := by
  obtain ⟨q, hq, h⟩ := ((Filter.eventually_gt_atTop 0).and (Filter.eventually_all.2 fun j =>
    Filter.eventually_all.2 fun k => Filter.eventually_all.2 fun i =>
      Filter.eventually_ge_atTop (|t k i| * c j))).exists
  exact ⟨q, hq, fun j k i => by exact_mod_cast (le_div_iff₀ (hc j)).2 (h j k i)⟩
end IntegralMatrices
end Ari_102
