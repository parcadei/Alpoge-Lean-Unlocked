import P.ExistsAlgClosedValuationExtension_M43609

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace MultiplicativeMajorantFamily

theorem substitution_degree_and_growth_bound (N n k t H len : ℕ) :
    (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * (H + 2) ^ (2 * len)) + n * N + N + 1) ≤
      ((N + n + k + t + 2) * (H + 2) ^ len) ^ 10 := by
  have hh : 1 ≤ (H + 2) ^ len := Nat.one_le_pow _ _ (by omega)
  rw [mul_comm 2 len, pow_mul]
  generalize (H + 2) ^ len = h at hh ⊢
  obtain ⟨s, hs⟩ : ∃ s, s = N + n + k + t + 2 := ⟨_, rfl⟩
  rw [← hs]
  have h2 : 2 ≤ s := by omega
  have ht : t + 1 ≤ s := by omega
  have hn : n + 1 ≤ s := by omega
  have hnN : n * N + 1 ≤ s ^ 2 := by nlinarith
  have hw : (N + 2) * (k + 1) ≤ s ^ 2 := by nlinarith
  have hB : n * N + N + 1 ≤ s ^ 2 := by nlinarith
  have h_loc_110 : h ^ 2 ≤ h ^ 10 := Nat.pow_le_pow_right hh (by norm_num)
  have h_le_3732 : 1 ≤ h ^ 2 := Nat.one_le_pow _ _ hh
  have h_le_1065 : 9 ≤ s ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h2 4)
  have h_le_6222 : s ^ 2 ≤ s ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
  calc (t + 1) * (4 * (n + 1) * (n * N + 1) * (2 * ((N + 2) * (k + 1)) * h ^ 2) + n * N + N + 1)
      = (t + 1) * (8 * ((n + 1) * (n * N + 1) * ((N + 2) * (k + 1))) * h ^ 2 + (n * N + N + 1)) := by ring
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 2) := by gcongr
    _ ≤ s * (8 * (s * s ^ 2 * s ^ 2) * h ^ 2 + s ^ 5 * h ^ 2) := by
        gcongr
        exact le_trans h_le_6222 (Nat.le_mul_of_pos_right _ h_le_3732)
    _ = 9 * s ^ 6 * h ^ 2 := by ring
    _ ≤ s ^ 4 * s ^ 6 * h ^ 10 := Nat.mul_le_mul (Nat.mul_le_mul_right _ h_le_1065) h_loc_110
    _ = (s * h) ^ 10 := by ring

end MultiplicativeMajorantFamily

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ] (D : Data_1 p α β κ)

theorem four_le_weight_parameter : 4 ≤ D.c := by
  have hh : 1 ≤ (D.H + 2) ^ D.len := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 ≤ (D.N + D.n + D.k + D.t + 2) * (D.H + 2) ^ D.len :=
    le_trans (by omega) (Nat.mul_le_mul (le_refl _) hh)
  rw [D.deriv_variable_eq_neg_sum]
  exact le_trans (by norm_num) (Nat.pow_le_pow_left h1 10)

theorem four_mul_square_le : 4 * D.c ^ 2 ≤ D.k' :=
  calc 4 * D.c ^ 2 ≤ D.c * D.c ^ 2 := Nat.mul_le_mul_right _ D.four_le_weight_parameter
    _ = D.c ^ 3 := by ring
    _ ≤ D.k' := D.cube_le

theorem degree_expression_le_cutoff :
    (D.t + 1) * (4 * (D.n + 1) * (D.n * D.N + 1) * D.length_height_power_bound + D.n * D.N + D.N + 1) ≤ D.c := by
  rw [D.deriv_variable_eq_neg_sum]
  exact MultiplicativeMajorantFamily.substitution_degree_and_growth_bound D.N D.n D.k D.t D.H D.len

theorem indexed_polynomial_succ_le {a : ℕ} (ha : a < D.len) :
    D.polynomial_list_entry (a + 1) + D.eq_pairing_of_step_bounds * ((D.H + 1) * (D.H + 2) ^ (a + 1)) ≤ D.polynomial_list_entry a := by
  have hle : (D.H + 2) ^ (a + 1 + 1) ≤ (D.H + 2) ^ (D.len + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hsplit : (D.H + 2) ^ (a + 1 + 1) = (D.H + 2) ^ (a + 1) + (D.H + 1) * (D.H + 2) ^ (a + 1) := by ring
  unfold polynomial_list_entry
  rw [hsplit] at hle ⊢
  generalize (D.H + 1) * (D.H + 2) ^ (a + 1) = R at hle ⊢
  generalize (D.H + 2) ^ (a + 1) = Q at hle ⊢
  generalize (D.H + 2) ^ (D.len + 1) = P at hle ⊢
  generalize D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len = L
  have hPQ : P - (Q + R) + R = P - Q := by omega
  rw [← hPQ, Nat.mul_add]
  omega

theorem indexed_degree_le_bound {a : ℕ} (ha : a ≤ D.len) :
    D.polynomial_list_entry a + (D.H + 2) ^ a * ((D.N + 1) * D.k) ≤ D.length_height_power_bound := by
  have hk : (D.N + 1) * D.k ≤ D.eq_pairing_of_step_bounds := by unfold eq_pairing_of_step_bounds; nlinarith
  unfold polynomial_list_entry length_height_power_bound
  rcases Nat.eq_zero_or_pos D.len with h0 | hpos
  · obtain rfl : a = 0 := by omega
    simp only [h0, Nat.sub_self, Nat.mul_zero, Nat.zero_add, pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  · have hX : 0 < D.H + 2 := by omega
    have hQ : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (D.len + 1) := Nat.pow_le_pow_right hX (by omega)
    have hP : (D.H + 2) ^ (D.len + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hL : (D.H + 2) ^ D.len ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right hX (by omega)
    have hA : (D.H + 2) ^ a ≤ (D.H + 2) ^ (a + 1) := Nat.pow_le_pow_right hX (by omega)
    calc D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len +
          (D.H + 2) ^ a * ((D.N + 1) * D.k)
        ≤ D.eq_pairing_of_step_bounds * ((D.H + 2) ^ (D.len + 1) - (D.H + 2) ^ (a + 1)) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len +
          D.eq_pairing_of_step_bounds * (D.H + 2) ^ (a + 1) := by
          rw [Nat.mul_comm D.eq_pairing_of_step_bounds ((D.H + 2) ^ (a + 1))]
          exact Nat.add_le_add_left (Nat.mul_le_mul hA hk) _
      _ = D.eq_pairing_of_step_bounds * (D.H + 2) ^ (D.len + 1) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ D.len := by
          rw [Nat.add_right_comm, ← Nat.mul_add, Nat.sub_add_cancel hQ]
      _ ≤ D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) + D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hP) (Nat.mul_le_mul_left _ hL)
      _ = 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := by ring

theorem indexed_polynomial_growth_lower_bound : (D.H + 2) ^ D.len * D.k ≤ D.polynomial_list_entry D.len := by
  have hk : D.k ≤ D.eq_pairing_of_step_bounds := by unfold eq_pairing_of_step_bounds; nlinarith
  unfold polynomial_list_entry
  rw [Nat.sub_self, Nat.mul_zero, Nat.zero_add, Nat.mul_comm D.eq_pairing_of_step_bounds]
  exact Nat.mul_le_mul_left _ hk

theorem step_le_polynomial_degree_bound {a : ℕ} (ha : a < D.len) : (D.H + 2) ^ (a + 1) * D.eq_pairing_of_step_bounds ≤ D.length_height_power_bound := by
  have hle : (D.H + 2) ^ (a + 1) ≤ (D.H + 2) ^ (2 * D.len) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold length_height_power_bound
  calc (D.H + 2) ^ (a + 1) * D.eq_pairing_of_step_bounds ≤ (D.H + 2) ^ (2 * D.len) * D.eq_pairing_of_step_bounds := Nat.mul_le_mul_right _ hle
    _ ≤ 2 * ((D.H + 2) ^ (2 * D.len) * D.eq_pairing_of_step_bounds) := Nat.le_mul_of_pos_left _ (by norm_num)
    _ = 2 * D.eq_pairing_of_step_bounds * (D.H + 2) ^ (2 * D.len) := by ring

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system
