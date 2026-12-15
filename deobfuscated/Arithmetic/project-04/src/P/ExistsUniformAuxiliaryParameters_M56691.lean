module

public import P.ExistsPermIffConstantOnClasses_M66127
import P.MemRearrangedSumIff_M26188

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
open MetricCone Had_100
namespace DenseRationalPlaceSystem
variable {A : DenseRationalPlaceSystem}

structure GeneratedSublatticeEmbedding (A : DenseRationalPlaceSystem) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ] where
  S : A.M.Sub ι
  word : A.GeneratedSublattice S
  g : Matrix (κ₁ ⊕ κ₂) ι ℤ
  inj : Function.Injective g.mulVec
  r : ℝ
  bound : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ r
  U : μ → A.M.Sub Unit
  steps : ∀ j, U j ∈ A.arithmetic_bounds_of_common_scale
  T : A.M.Sub θ
  e : (κ₁ ⊕ κ₂) ⊕ μ ≃ ι ⊕ θ
  map_auxiliary_sum : exists_perm_iff_constant_on_classes e (is_big_o_finset_sum (is_big_o_finset_sum (height_bound_of_log_estimate (prime_degree_bounds_map_cast_int_matrix g S)) (flat (prime_degree_bounds_map_cast_int_matrix g S))) (weighted_atlas_transform.deriv_eq_sum_of_weighted_sum U)) = is_big_o_finset_sum S T

namespace GeneratedSublatticeEmbedding
variable {ι κ₁ κ₂ μ θ : Type} [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ] [Fintype θ]
  (c : GeneratedSublatticeEmbedding A ι κ₁ κ₂ μ θ)
def local_exponent_sum_sub_correction : ℝ := A.local_component_lifting c.g c.S + A.local_component_lifting (left_projection_matrix κ₁ κ₂) (prime_degree_bounds_map_cast_int_matrix c.g c.S) - Fin_101.eta_100 c.S * c.r - integer_matrix_height c.g -
  ∑ j, Real.binEntropy (Fin_101.eta_100 (c.U j))
theorem modular_transition (q N : ℕ) {α s : ℝ} (h : A.submodule_scale_condition (weighted_product_bound_2 N c.S) (α - c.r) s) :
    A.submodule_scale_condition (weighted_product_bound_2 (N * (q + 1)) c.S) α
      ((α - c.r) * (N * Fin_101.eta_100 c.S) + q * (s - N * ∑ j, Real.binEntropy (Fin_101.eta_100 (c.U j))) +
        (q + 1) * N * (A.local_component_lifting c.g c.S + A.local_component_lifting (left_projection_matrix κ₁ κ₂) (prime_degree_bounds_map_cast_int_matrix c.g c.S) - integer_matrix_height c.g)) := by
  have hw : A.GeneratedSublattice (prime_degree_bounds_map_cast_int_matrix c.g c.S) := generated_sublattice_map_2 _ c.word
  have hl := (FiniteCoordinateOrbit.rank_measure_multiplier_eq (prime_degree_bounds_map_cast_int_matrix c.g c.S)).trans (FiniteCoordinateOrbit.auxiliary_space_measure_eq c.inj c.S)
  have hmid := FiniteCoordinateOrbit.direct_sum_subspace_comparison c.steps ⟨c.e, c.map_auxiliary_sum⟩ hl N h
  rw [← FiniteCoordinateOrbit.flat_of_repeated_subspace, ← FiniteCoordinateOrbit.height_of_repeated_subspace] at hmid
  have h_loc_3944 := FiniteCoordinateOrbit.block_measure_bound (FiniteCoordinateOrbit.generated_sublattice_iterate N hw) hmid q
  rw [FiniteCoordinateOrbit.left_projection_rank_of_repetition N hw, ← (FiniteCoordinateOrbit.ordered_family_iso_iterate N _).relation_eq_of_same_power_classes, FiniteCoordinateOrbit.rank_weighted_product, FiniteCoordinateOrbit.auxiliary_space_measure_eq c.inj] at h_loc_3944
  have e := ((FiniteCoordinateOrbit.ordered_family_iso_iterate N (prime_degree_bounds_map_cast_int_matrix c.g c.S)).symm.weighted_product_bound_2 (q + 1)).trans (FiniteCoordinateOrbit.weighted_product_mul _ _ _)
  refine (FiniteCoordinateOrbit.repeated_space_scale_condition c.inj c.word c.bound _ (e.scale_condition_transfer h_loc_3944)).mono (le_of_eq ?_)
  push_cast
  ring

private theorem mixed_power_sum_recurrence (L : ℝ) (k : ℕ) : ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [Nat.add_sub_add_right, pow_zero, one_mul, Nat.sub_zero, add_left_inj]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem mixed_power_sum_lower_bound {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_325 : 0 < L := by linarith
  have h (j : ℕ) (hj : j ∈ Finset.range k) : L ^ k / 2 ≤ (L - 1) ^ j * L ^ (k - j) := by
    have hjk := (Finset.mem_range.1 hj).le
    have hb := one_add_mul_le_pow (a := -L⁻¹) (by linarith [inv_le_one_of_one_le₀ (by linarith : 1 ≤ L)]) j
    have hj2 : (j : ℝ) * L⁻¹ ≤ 1 / 2 := by
      rw [← div_eq_mul_inv, div_le_iff₀ h_lt_325]
      linarith [(Nat.cast_le (α := ℝ)).2 hjk]
    have e : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -L⁻¹) ^ j := by
      rw [show L - 1 = L * (1 + -L⁻¹) by field_simp; ring, mul_pow, mul_right_comm, ← pow_add,
        Nat.add_sub_cancel' hjk]
    rw [e, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (pow_pos h_lt_325 k).le
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum h

set_option linter.unusedVariables false in
theorem exists_uniform_auxiliary_parameters (hc : 0 ≤ c.local_exponent_sum_sub_correction) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) : A.submodule_scale_condition (weighted_product_bound_2 (L ^ k) c.S) α
    (α * (L ^ k * Fin_101.eta_100 c.S) + c.local_exponent_sum_sub_correction * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  obtain ⟨q, rfl⟩ : ∃ q, L = q + 1 := ⟨L - 1, by omega⟩
  induction k generalizing α with
  | zero => exact (submodule_scale_condition.constant_weight_log_bound _ α).mono (by rw [FiniteCoordinateOrbit.rank_weighted_product]; simp)
  | succ k ih =>
    rw [pow_succ (q + 1) k, mixed_power_sum_recurrence]
    refine (c.modular_transition q _ (ih (α - c.r))).mono ?_
    have hH : 0 ≤ ((q : ℝ) + 1) ^ k * ∑ j, Real.binEntropy (Fin_101.eta_100 (c.U j)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ => FiniteCoordinateOrbit.bin_entropy_rank_nonneg _)
    unfold local_exponent_sum_sub_correction
    push_cast
    rw [pow_succ]
    linarith

theorem weighted_lower_bound_nonpos : c.local_exponent_sum_sub_correction ≤ 0 := by
  by_contra hpos
  have hpos : 0 < c.local_exponent_sum_sub_correction := not_le.1 hpos
  obtain ⟨B, hB⟩ := generated_sublattice_has_witness c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (2 * B / c.local_exponent_sum_sub_correction))
  have matrix_comparison_of_local_data : 0 < k := by exact_mod_cast (le_max_left _ _).trans_lt hk
  have h_le_3745 : 2 * B < k * c.local_exponent_sum_sub_correction := (div_lt_iff₀ hpos).1 ((le_max_right _ _).trans_lt hk)
  have h := hB.le _ (c.exists_uniform_auxiliary_parameters hpos.le (2 * k) (by omega) k 0)
  have h' := mul_le_mul_of_nonneg_left (mixed_power_sum_lower_bound matrix_comparison_of_local_data (L := ((2 * k : ℕ) : ℝ)) (by simp)) hpos.le
  have hL : (0 : ℝ) < ((2 * k : ℕ) : ℝ) ^ k := by positivity
  rw [Nat.cast_pow] at h
  nlinarith

end GeneratedSublatticeEmbedding

end DenseRationalPlaceSystem
end Ari_102
