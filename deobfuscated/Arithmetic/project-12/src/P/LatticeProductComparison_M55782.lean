module

public import P.ExistsThresholdForLogBound_M45441
public import P.ExistsBoundedIndexSpanningFamily_M22145
import P.Core_M38654

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Ari_102
namespace IntegralMatrices
open DenseRationalPlaceSystem int_102.Sub Matrix
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_from_cols_one : cast_int_matrix ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (cast_int_matrix ℚ r) 1 := by
  ext k (i | i) <;> simp [one_apply]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem cast_from_cols_one_zero : cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext k (i | i) <;> simp [one_apply]

theorem lattice_product_comparison (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    prime_degree_bounds_map_cast_int_matrix (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) =
            Γ ⊓ S.exi_108 (cast_int_matrix ℚ r) ∧
      local_bound_matrix_image (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) = ⊥ := by
  have mem_iff_height_zero : ∀ {x}, x ∈ (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)).1 ↔
      ((fun i => x (.inl i)) ∈ Γ.1 ∧ (fun k => x (.inr k)) ∈ S.1) ∧
        arithmeticAction_1 A.M.W (cast_int_matrix ℚ r) (fun i => x (.inl i)) = -fun k => x (.inr k) := by
    intro x
    simp only [local_bound_matrix_image, cast_from_cols_one, mem_inf_iff_1, mem_sum_index_submodule_iff, mem_matrix_preimage_iff, mem_bot_of_empty_variables, arithmetic_action_from_cols, one_matrix_action,
      eq_neg_iff_add_eq_zero]
  have fst : ∀ x, arithmeticAction_1 A.M.W (cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))) x = fun i => x (.inl i) :=
    fun x => by rw [cast_from_cols_one_zero, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero]
  refine ⟨ext_apply_of_mem fun y => ⟨?_, fun hy => ?_⟩, le_bot_iff.1 fun x hx => mem_bot_of_empty_variables.2 ?_⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨⟨h₁, h₂⟩, e⟩ := mem_iff_height_zero.1 hx
    rw [fst]
    exact ⟨h₁, mem_matrix_preimage_iff.2 (e ▸ S.1.neg_mem h₂)⟩
  · exact ⟨Sum.elim y (-arithmeticAction_1 A.M.W (cast_int_matrix ℚ r) y), mem_iff_height_zero.2 ⟨⟨hy.1, S.1.neg_mem hy.2⟩, (neg_neg _).symm⟩, fst _⟩
  · have h₁ : (fun i => x (.inl i)) = 0 := fst x ▸ mem_bot_of_empty_variables.1 (mem_matrix_preimage_iff.1 hx.2)
    have h₂ := (mem_iff_height_zero.1 hx.1).2
    rw [h₁, LinearMap.map_zero, zero_eq_neg] at h₂
    funext k
    cases k
    exacts [congrFun h₁ _, congrFun h₂ _]

theorem augmented_matrix_space_eq_top (h : Fin_101.eta_100 Γ + Fin_101.eta_100 S = Fin_101.eta_100 (Γ ⊓ S.exi_108 (cast_int_matrix ℚ r)) + Fintype.card κ) :
    prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S) = ⊤ := by
  have h₁ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (fromCols r (1 : Matrix κ κ ℤ))) (is_big_o_finset_sum Γ S)
  have h₂ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S))
  have e₁ := congrArg Fin_101.eta_100 (lattice_product_comparison r Γ S).1
  have e₂ := congrArg Fin_101.eta_100 (lattice_product_comparison r Γ S).2
  rw [Fin_101.bottom_weight_eq_zero] at e₂
  rw [Fin_101.measure_sum_index_submodule] at h₁
  refine Fin_101.eq_of_le_of_rank_ge le_top ?_
  rw [Fin_101.rank_top_eq_card, A.mass]
  linarith

theorem local_divisor_weight_sum (ν : LocalDivisorSpaces A) (hΓ : A.GeneratedSublattice Γ) (hS : A.GeneratedSublattice S)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S) = ⊤) (s : Finset Nat.Primes) (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.local_divisor_weight_1 ν Γ + d.local_divisor_weight_1 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S) +
        Fin_101.eta_100 S * Real.log q - d.rational_matrix_weight_1 (is_big_o_finset_sum Γ S) (fromCols (cast_int_matrix ℚ r) (q • 1)) -
        scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ d.local_divisor_weight_1 ν (Γ ⊓ S.exi_108 (cast_int_matrix ℚ r)) := by
  have hsum := generated_sublattice_combine hΓ hS
  have hK := generated_sublattice_map_3 (fromCols r (1 : Matrix κ κ ℤ)) hsum
  have h₁ := d.sum_log_prime_weight_le ν (fromCols r (1 : Matrix κ κ ℤ)) hsum s hs
  have h₂ := d.sum_log_prime_weight_le ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅ (Finset.disjoint_empty_left _)
  have scale := d.generated_sublattice_inf_matrix hΓ hS (cast_int_matrix ℚ r) (1 : Matrix κ κ ℚ) hq.ne'
  have cut := d.matrix_size_le_reciprocal_bound (generated_sublattice_inf hsum (generated_sublattice_comap (fromCols (cast_int_matrix ℚ r) (q • (1 : Matrix κ κ ℚ))) generated_sublattice_bot_1))
  rw [top, d.local_divisor_weight_top, d.local_divisor_weight_add ν hΓ hS, ← d.density_cast_int_matrix hsum, cast_from_cols_one] at h₁
  rw [(lattice_product_comparison r Γ S).1, (lattice_product_comparison r Γ S).2, d.local_divisor_weight_bot, Finset.sum_empty, ← d.density_cast_int_matrix hK, cast_from_cols_one_zero] at h₂
  rw [int_102.Sub.map_one_1, abs_of_pos (Rat.cast_pos.2 hq), ← cast_from_cols_one] at scale
  rw [← cast_from_cols_one] at h₁
  linarith

end IntegralMatrices
end Ari_102
