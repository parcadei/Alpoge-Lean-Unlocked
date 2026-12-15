import P.FlatUltrafilterModel_M36416

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeSums.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

private theorem prime_window_bounds_3 {J : ℝ} (blo_104 : 0 ≤ J) {P : Nat.Primes} (hP : P ∈ ExplicitBounds_1.prime_window_1 J) :
    J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  have hP' : (P : ℕ) ∈ (Finset.Icc ⌈J ^ 10⌉₊ ⌊2 * J ^ 10⌋₊).filter Nat.Prime := Finset.mem_subtype.1 hP
  rw [Finset.mem_filter, Finset.mem_Icc] at hP'
  obtain ⟨⟨h1, h2⟩, -⟩ := hP'
  exact ⟨Nat.ceil_le.1 h1, (Nat.le_floor_iff (by positivity)).1 h2⟩

theorem finite_residue_criterion_2 : ultrafilter_prime_residue_condition := by
  intro A d n W P hP
  have blo_104 : (0 : ℝ) ≤ W.J := by linarith [W.contains_special_linear_2.twenty_le_index]
  obtain ⟨h, h'⟩ := prime_window_bounds_3 blo_104 hP
  obtain ⟨𝒥, h_arg_1708, -⟩ := W.residue_weight_bounds_2.exists_nonsingular_derivative_matrix
  have eq := (h_arg_1708 P h h').2
  have B := W.extend_valuation_transfer P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact normalized_moment_sum_bound (𝒥 P h h') (scale_index_1 W.b W.t) (weight_pairing_bounds W.residue_weight_bounds_2.fil_101) fun x hx =>
      ⟨(W.residue_weight_bounds_2.mem x hx).1, (W.residue_weight_bounds_2.mem x hx).2.trans (by exact_mod_cast pow_le_majorant)⟩
  · refine (B.mab_100 E a hE).trans (le_of_eq ?_)
    simp only [FlatUltrafilterModel.prime_residue_constant_2]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end w_arith.E.PrimeSums.FlatUltrafilterModel
