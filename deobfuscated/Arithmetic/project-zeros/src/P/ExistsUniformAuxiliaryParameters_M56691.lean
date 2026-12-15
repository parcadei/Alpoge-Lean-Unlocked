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

structure GeneratedSublatticeEmbedding (A : DenseRationalPlaceSystem) (ι κ₁ κ₂ μ θ : Type) [Fintype ι] [Fintype κ₁] [Fintype κ₂] [Fintype μ]
    [Fintype θ] where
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
  have hmid := FiniteCoordinateOrbit.direct_sum_subspace_comparison c.steps ⟨c.e, c.map_auxiliary_sum⟩
    (by rw [FiniteCoordinateOrbit.rank_measure_multiplier_eq, FiniteCoordinateOrbit.auxiliary_space_measure_eq c.inj]) N h
  rw [← FiniteCoordinateOrbit.flat_of_repeated_subspace, ← FiniteCoordinateOrbit.height_of_repeated_subspace] at hmid
  have hs := FiniteCoordinateOrbit.block_measure_bound (FiniteCoordinateOrbit.generated_sublattice_iterate N hw) hmid q
  rw [FiniteCoordinateOrbit.left_projection_rank_of_repetition N hw, ← (FiniteCoordinateOrbit.ordered_family_iso_iterate N _).relation_eq_of_same_power_classes, FiniteCoordinateOrbit.rank_weighted_product,
    FiniteCoordinateOrbit.auxiliary_space_measure_eq c.inj] at hs
  have hg := FiniteCoordinateOrbit.repeated_space_scale_condition c.inj c.word c.bound (N * (q + 1))
    ((((FiniteCoordinateOrbit.ordered_family_iso_iterate N _).symm.weighted_product_bound_2 (q + 1)).trans
      (FiniteCoordinateOrbit.weighted_product_mul (q + 1) N _)).scale_condition_transfer hs)
  refine hg.mono (le_of_eq ?_)
  push_cast
  ring

private theorem mixed_power_sum_recurrence (L : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (L - 1) ^ j * L ^ (k + 1 - j) =
    (L - 1) * ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) + L ^ (k + 1) := by
  rw [Finset.sum_range_succ', Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.add_sub_add_right]
    ring
  · simp

private theorem mixed_power_sum_lower_bound {k : ℕ} (hk : 0 < k) {L : ℝ} (hL : L = 2 * k) :
    L ^ k * (k / 2) ≤ ∑ j ∈ Finset.range k, (L - 1) ^ j * L ^ (k - j) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_325 : 0 < L := by rw [hL]; linarith
  have hp : 0 < L ^ k := pow_pos h_lt_325 k
  calc L ^ k * (k / 2) = ∑ _j ∈ Finset.range k, L ^ k / 2 := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun j hjm => ?_
  have hjk := (Finset.mem_range.1 hjm).le
  have hj : (j : ℝ) ≤ k := by exact_mod_cast hjk
  have hb := one_add_mul_le_pow (a := -1 / L) (by rw [le_div_iff₀ h_lt_325]; rw [hL]; linarith) j
  have he : (L - 1) ^ j * L ^ (k - j) = L ^ k * (1 + -1 / L) ^ j := by
    rw [show L ^ k = L ^ j * L ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk],
      show (1 + -1 / L) = (L - 1) / L by field_simp; try ring, div_pow]
    field_simp
    try ring
  have h_loc_132 : (j : ℝ) * (-1 / L) ≥ -1 / 2 := by
    rw [ge_iff_le, mul_div_assoc', le_div_iff₀ h_lt_325]; rw [hL]; linarith
  rw [he]
  nlinarith

set_option linter.unusedVariables false in
theorem exists_uniform_auxiliary_parameters (hc : 0 ≤ c.local_exponent_sum_sub_correction) (L : ℕ) (hL : 1 ≤ L) (k : ℕ) (α : ℝ) :
    A.submodule_scale_condition (weighted_product_bound_2 (L ^ k) c.S) α (α * (L ^ k * Fin_101.eta_100 c.S) +
      c.local_exponent_sum_sub_correction * ∑ j ∈ Finset.range k, ((L : ℝ) - 1) ^ j * L ^ (k - j)) := by
  induction k generalizing α with
  | zero =>
    refine (submodule_scale_condition.constant_weight_log_bound (weighted_product_bound_2 (L ^ 0) c.S) α).mono (le_of_eq ?_)
    rw [FiniteCoordinateOrbit.rank_weighted_product]
    simp
  | succ k ih =>
    have h := c.modular_transition (L - 1) (L ^ k) (ih (α - c.r))
    rw [Nat.sub_add_cancel hL, ← pow_succ] at h
    refine h.mono ?_
    have hH : 0 ≤ ∑ j, Real.binEntropy (Fin_101.eta_100 (c.U j)) :=
      Finset.sum_nonneg fun j _ => FiniteCoordinateOrbit.bin_entropy_rank_nonneg _
    rw [mixed_power_sum_recurrence]
    push_cast [Nat.cast_sub hL, pow_succ]
    unfold local_exponent_sum_sub_correction
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ L ^ k) hH]

theorem weighted_lower_bound_nonpos : c.local_exponent_sum_sub_correction ≤ 0 := by
  by_contra! hpos
  obtain ⟨B, hB⟩ := generated_sublattice_has_witness c.word
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * B / c.local_exponent_sum_sub_correction)
  rw [div_lt_iff₀ hpos] at hk
  have hr := hB.le _ (c.exists_uniform_auxiliary_parameters hpos.le (2 * (k + 1)) (by omega) (k + 1) 0)
  have hs := mixed_power_sum_lower_bound (by omega : 0 < k + 1) (L := ((2 * (k + 1) : ℕ) : ℝ)) (by push_cast; ring)
  push_cast at hr hs
  have hp : (0 : ℝ) < (2 * (k + 1)) ^ (k + 1) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hs hpos.le, mul_lt_mul_of_pos_left hk hp, mul_pos hp hpos]

end GeneratedSublatticeEmbedding

end DenseRationalPlaceSystem
end Ari_102
