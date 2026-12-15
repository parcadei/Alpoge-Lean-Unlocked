module
public import P.PoleBoundData_M70210

@[expose] public section

namespace w_arith.ridout_form_condition

namespace has_algebraic_point

theorem add_le_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem stage_le_lifting_add_final_stage {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    geometric_stage_bound d q s l m κ j ≤ lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : number_field_size_bound_1 s l m ≤ arithmetic_growth_bound q m * number_field_size_bound_1 s l m :=
      Nat.le_mul_of_pos_left _ (by unfold arithmetic_growth_bound; positivity)
    simp only [geometric_stage_bound, lifting_degree_bound]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [geometric_stage_bound]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem eight_mul_degree_le_final_stage {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ geometric_stage_bound d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ arithmetic_growth_bound_1 q s l m κ := by unfold arithmetic_growth_bound_1; omega
  simp only [geometric_stage_bound]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * arithmetic_growth_bound_1 q s l m κ := Nat.le_mul_of_pos_right _ h₂

end has_algebraic_point

open has_algebraic_point in
theorem exists_algebraic_point : has_algebraic_point := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ marked_ideal_order q t := by unfold marked_ideal_order; nlinarith
  have hl : 5 * s + 2 ≤ six_mul_shifted_parameter_product s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold six_mul_shifted_parameter_product
    omega
  have hK : 12 ≤ arithmetic_growth_bound q m := by unfold arithmetic_growth_bound; nlinarith
  have hlast := eight_mul_degree_le_final_stage (q := q) (s := s) (l := six_mul_shifted_parameter_product s q t) (m := m) (κ := κ) hd
  have hC : combined_polynomial_complexity_bound s m κ d q t = 100 * d * q * marked_ideal_order q t ^ 4 *
      (arithmetic_growth_bound q m + arithmetic_degree_bound_4 s (six_mul_shifted_parameter_product s q t) m + lifting_degree_bound q s (six_mul_shifted_parameter_product s q t) m +
        geometric_stage_bound d q s (six_mul_shifted_parameter_product s q t) m κ (d + 1)) := rfl
  generalize marked_ideal_order q t = r at hr hC ⊢
  generalize six_mul_shifted_parameter_product s q t = l at hl hC hlast ⊢
  generalize hS : arithmetic_growth_bound q m + arithmetic_degree_bound_4 s l m + lifting_degree_bound q s l m + geometric_stage_bound d q s l m κ (d + 1) = S at hC
  have hSK : arithmetic_growth_bound q m + geometric_stage_bound d q s l m κ (d + 1) ≤ S := by omega
  have h_le_2559 : ∀ j ≤ d, geometric_stage_bound d q s l m κ j ≤ S := fun j hj => by
    have := stage_le_lifting_add_final_stage (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have h_loc_20398 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC h_loc_20398 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hdi_100 : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have h_monic_15 : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hdi_100
  have h_loc_13041 : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ h_monic_15
  have h_loc_3991 : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have h_loc_14536 : 100 * d * q * R ≤ combined_polynomial_complexity_bound s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ combined_polynomial_complexity_bound s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (h_le_2559 j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ arithmetic_growth_bound q m := by unfold arithmetic_growth_bound; nlinarith
    omega
  · have h := add_le_mul_add_one (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (arithmetic_growth_bound q m + 8 * d) ≤ combined_polynomial_complexity_bound s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
