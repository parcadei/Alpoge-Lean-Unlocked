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
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]
  {Γ : A.M.Sub ι} {S : A.M.Sub κ} (r : Matrix κ ι ℤ)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem cast_from_cols_one : cast_int_matrix ℚ (fromCols r (1 : Matrix κ κ ℤ)) = fromCols (cast_int_matrix ℚ r) 1 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem cast_from_cols_one_zero : cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) = fromCols 1 0 := by
  ext i (j | j) <;> simp [Matrix.one_apply]
theorem lattice_product_comparison (Γ : A.M.Sub ι) (S : A.M.Sub κ) :
    prime_degree_bounds_map_cast_int_matrix (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
          (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) =
            Γ ⊓ S.exi_108 (cast_int_matrix ℚ r) ∧
      local_bound_matrix_image (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ))
        (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) = ⊥ := by
  simp only [prime_degree_bounds_map_cast_int_matrix, local_bound_matrix_image, is_big_o_finset_sum, cast_from_cols_one_zero, cast_from_cols_one]
  refine ⟨int_102.Sub.ext fun y => ?_, bot_unique fun x hx => ?_⟩
  · simp only [int_102.Sub.variable_pow_eq_sum_iff_map, int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff,
      int_102.Sub.mem_sum_index_submodule_iff, int_102.Sub.bot_val, Submodule.mem_bot, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action,
      add_zero]
    constructor
    · rintro ⟨x, ⟨⟨h₁, h₂⟩, h₃⟩, rfl⟩
      exact ⟨h₁, eq_neg_of_add_eq_zero_left h₃ ▸ neg_mem h₂⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨Sum.elim y (-arithmeticAction_1 _ (cast_int_matrix ℚ r) y), ⟨⟨h₁, neg_mem h₂⟩, add_neg_cancel _⟩, rfl⟩
  · simp only [int_102.Sub.inf_val, Submodule.mem_inf, int_102.Sub.mem_matrix_preimage_iff, int_102.Sub.bot_val,
      Submodule.mem_bot, arithmetic_action_from_cols, one_matrix_action, zero_matrix_action, add_zero] at hx ⊢
    obtain ⟨⟨-, h₁⟩, h₂⟩ := hx
    rw [h₂, map_zero, zero_add] at h₁
    ext (i | k)
    exacts [congrFun h₂ i, congrFun h₁ k]
theorem augmented_matrix_space_eq_top
    (h : Fin_101.eta_100 Γ + Fin_101.eta_100 S = Fin_101.eta_100 (Γ ⊓ S.exi_108 (cast_int_matrix ℚ r)) + Fintype.card κ) :
    prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S) = ⊤ := by
  obtain ⟨h₁, h₂⟩ := lattice_product_comparison r Γ S
  have e₁ : Fin_101.eta_100 (is_big_o_finset_sum Γ S) = Fin_101.eta_100 (prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) +
      Fin_101.eta_100 (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S)) := Fin_101.weight_eq_map_add_inf_ker _ _
  have e₂ := Fin_101.weight_eq_map_add_inf_ker (cast_int_matrix ℚ (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)))
    (local_bound_matrix_image (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S))
  rw [show int_102.Sub.map _ _ = _ from h₁, show _ ⊓ _ = _ from h₂, Fin_101.bottom_weight_eq_zero, add_zero] at e₂
  refine Fin_101.eq_of_le_of_rank_ge le_top ?_
  rw [Fin_101.rank_top_eq_card, A.mass, mul_one]
  linarith [Fin_101.measure_sum_index_submodule Γ S]
theorem local_divisor_weight_sum (ν : LocalDivisorSpaces A) (hΓ : A.GeneratedSublattice Γ) (hS : A.GeneratedSublattice S)
    (top : prime_degree_bounds_map_cast_int_matrix (fromCols r (1 : Matrix κ κ ℤ)) (is_big_o_finset_sum Γ S) = ⊤) (s : Finset Nat.Primes)
    (hs : Disjoint s ν.supp)
    {q : ℚ} (hq : 0 < q) :
    d.local_divisor_weight_1 ν Γ + d.local_divisor_weight_1 ν S + ∑ ℓ ∈ s, Real.log ℓ * A.prime_subspace_weight ℓ (fromCols r (1 : Matrix κ κ ℤ))
          (is_big_o_finset_sum Γ S) +
        Fin_101.eta_100 S * Real.log q - d.rational_matrix_weight_1 (is_big_o_finset_sum Γ S) (fromCols (cast_int_matrix ℚ r) (q • 1)) -
        scaled_observable_preserves_invariant_tensors (Fintype.card ι + Fintype.card κ) ≤ d.local_divisor_weight_1 ν (Γ ⊓ S.exi_108 (cast_int_matrix ℚ r)) := by
  have hX := generated_sublattice_combine hΓ hS
  have hK := generated_sublattice_map_3 (fromCols r (1 : Matrix κ κ ℤ)) hX
  obtain ⟨h₁, h₂⟩ := lattice_product_comparison r Γ S
  have a := d.sum_log_prime_weight_le ν (fromCols r (1 : Matrix κ κ ℤ)) hX s hs
  have b := d.sum_log_prime_weight_le ν (fromCols (1 : Matrix ι ι ℤ) (0 : Matrix ι κ ℤ)) hK ∅
    (Finset.disjoint_empty_left _)
  rw [← d.density_cast_int_matrix hX, cast_from_cols_one, top, d.local_divisor_weight_top, d.local_divisor_weight_add ν hΓ hS] at a
  rw [← d.density_cast_int_matrix hK, cast_from_cols_one_zero, h₁, h₂, d.local_divisor_weight_bot, Finset.sum_empty] at b
  have c := d.generated_sublattice_inf_matrix hΓ hS (cast_int_matrix ℚ r) 1 hq.ne'
  have e := d.matrix_size_le_reciprocal_bound (generated_sublattice_inf hX (generated_sublattice_comap (fromCols (cast_int_matrix ℚ r) (q • 1)) generated_sublattice_bot_1))
  rw [int_102.Sub.map_one_1, abs_of_pos (Rat.cast_pos.2 hq)] at c
  simp only [local_bound_matrix_image, cast_from_cols_one] at a b
  linarith
end IntegralMatrices
end Ari_102
