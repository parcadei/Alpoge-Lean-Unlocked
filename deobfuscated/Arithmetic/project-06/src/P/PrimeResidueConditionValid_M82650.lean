import P.MemSupMultiplesIff_M70776

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.FlatUltrafilterModel
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone Ari_102.Pri_101.PrimeResidues_6

theorem prime_residue_condition_valid_1 : prime_residue_condition_102 := by
  classical
  intro A d c₀ n b C J hA hB exists_nonsingular_derivative_matrix
  have ht : (20 : ℝ) ≤ Real.log J := by
    have := hB.two_le_order.2.1
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have height_affine_pair_le : 3 ≤ Real.log J := by linarith
  have blo_104 : (20 : ℝ) ≤ J := hB.scale_power_mul_succ_le
  have hb2 : 2 ≤ b := le_trans (by norm_num) hB.twenty_le_exponent
  obtain ⟨hη, complex_coordinates⟩ := weight_pairing_bounds height_affine_pair_le
  have h0 : (1 : ℝ) / 2 ≤ 1 / 2 := le_rfl
  have h1 : (1 : ℝ) / 2 < 1 := by norm_num
  have small : 3 * weight_pairing_of_twisted_conjugacy J < 1 - 1 / 2 := by
    have e1 : weight_pairing_of_twisted_conjugacy J ≤ 1 / 400 := by
      rw [weight_pairing_of_twisted_conjugacy, inv_pow]
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hL : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := finite_evaluation_bound (1 / 2) (weight_pairing_of_twisted_conjugacy J) (Real.log J ^ b) with hΛ
  have mem := evaluation_index_bounds h0 h1 hη complex_coordinates hL
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := exists_nonsingular_derivative_matrix Λ (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩) (specialization_le_lower_endpoint h0 hη complex_coordinates hL)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have p1 : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) := pow_le_pow_right₀ (by linarith) (by omega)
    have p2 := hB.parameter_pow_le
    have projection_eq_of_bracket_eq_zero : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  choose ζ' extend_valuation_transfer using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    spectrum_bound_of_card_le (hKN P h.1 h.2).2 hη.le (finite_evaluation_bound_nonempty h0 h1 hη complex_coordinates hL small)
      (evaluation_sets_subset h0 h1 hη complex_coordinates low (high.trans h.1)) (card_mul_weight_le_two h0 h1 hη complex_coordinates) (lam := scale_index_1 b J)
      fun l hl => (mem l hl).2.trans pow_le_majorant
  let ζ : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then tendsto_centered_value_log (𝒥 P h.1 h.2) else fun _ _ => 0
  let h_loc_16897 : ∀ P : Nat.Primes, IndependentSum (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have residue_weight_bounds_2 : PrimeSumParameters_1 d b C J Λ ζ := ⟨height_affine_pair_le, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
    (evaluation_card_le h0 h1 hη complex_coordinates).trans_eq ?_, 𝒥, fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩
  rotate_left
  · rw [weight_pairing_of_twisted_conjugacy, inv_pow, div_inv_eq_mul]
  · have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    funext σ _
    exact dif_pos hh
  have h_loc_13555 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
      IndependentSumNormalForm (weight_pairing_of_twisted_conjugacy J) Λ (scale_index_1 b J) (h_loc_16897 P) (ζ P) := by
    intro P h h'
    have hh : J ^ 10 ≤ ((P : ℕ) : ℝ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := ⟨h, h'⟩
    exact (extend_valuation_transfer P hh).congr (by funext σ _; exact dif_pos hh) (by funext σ _; exact dif_pos hh)
  exact ⟨⟨b, C, c₀, J, hA, hB, ζ, h_loc_16897, residue_weight_bounds_2, h_loc_13555⟩, rfl, rfl, rfl, rfl⟩

end w_arith.E.FlatUltrafilterModel
