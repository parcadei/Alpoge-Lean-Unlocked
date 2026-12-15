module
public import P.LocalRepresentationCondition_M94832

@[expose] public section

namespace w_arith.Variants_1.is_surjective_mod_prime

open Corollaries_1 Matrix

private lemma exists_cyclotomic_root_mod_prime {p : ℕ} [Fact p.Prime] (hp : p % 3 = 1) :
    ∃ ω : ZMod p, ω ^ 2 + ω + 1 = 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hcard : 3 ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]
    omega
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card 3 hcard
  refine ⟨u, ?_⟩
  have h_loc_14487 : (u : ZMod p) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hu, pow_orderOf_eq_one, Units.val_one]
  have eva_108 : (u : ZMod p) ≠ 1 := by
    intro h
    rw [Units.val_eq_one.1 h, orderOf_one] at hu
    norm_num at hu
  have height_bound_prod : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + u + 1) = 0 := by
    linear_combination h_loc_14487
  rcases mul_eq_zero.1 height_bound_prod with h | h
  · exact absurd (sub_eq_zero.1 h) eva_108
  · exact h

private lemma matrix_lower_left_ne_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J) :
    J 1 0 ≠ 0 := by
  intro hc
  have trace_bound_of_entry_bounds : J 1 1 = -J 0 0 := by
    have := blo_104.1
    rw [trace_fin_two] at this
    linear_combination this
  apply blo_104.2 (J 0 0)
  rw [det_fin_two, hc, trace_bound_of_entry_bounds]
  ring

private lemma commuting_matrix_linear_combination {p : ℕ} [Fact p.Prime] {J g : Matrix (Fin 2) (Fin 2) (ZMod p)} (blo_104 : zmod_two_by_two_matrix_condition J)
    (hcomm : g * J = J * g) : ∃ x y : ZMod p, g = x • 1 + y • J := by
  have hc := matrix_lower_left_ne_zero blo_104
  have trace_bound_of_entry_bounds : J 1 1 = -J 0 0 := by
    have := blo_104.1
    rw [trace_fin_two] at this
    linear_combination this
  have symplectic_entry_eq_dot_product := congrFun (congrFun hcomm 0) 0
  have frame_sub_ne_zero := congrFun (congrFun hcomm 1) 0
  simp only [mul_apply, Fin.sum_univ_two] at symplectic_entry_eq_dot_product frame_sub_ne_zero
  refine ⟨g 0 0 - J 0 0 * (g 1 0 / J 1 0), g 1 0 / J 1 0, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp
  · ring
  · linear_combination symplectic_entry_eq_dot_product
  · linear_combination frame_sub_ne_zero

private lemma trace_zero_matrix_square {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0) :
    J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at trace_bound_of_entry_bounds
    linear_combination trace_bound_of_entry_bounds
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two, det_fin_two, h_loc_5274] <;> ring

private lemma det_scalar_add_trace_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J).det = x ^ 2 + J.det * y ^ 2 := by
  have h_loc_5274 : J 1 1 = -J 0 0 := by
    rw [trace_fin_two] at trace_bound_of_entry_bounds
    linear_combination trace_bound_of_entry_bounds
  simp [det_fin_two, h_loc_5274]
  ring

private lemma cube_scalar_add_trace_zero {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)} (trace_bound_of_entry_bounds : J.trace = 0)
    (x y : ZMod p) : (x • 1 + y • J) ^ 3 =
      (x ^ 3 - 3 * J.det * x * y ^ 2) • 1 + (3 * x ^ 2 * y - J.det * y ^ 3) • J := by
  have h_le_2654 := trace_zero_matrix_square trace_bound_of_entry_bounds
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul, smul_smul, h_le_2654, mul_assoc]
  module

theorem prime_residue_relation : elliptic_torsion_condition := by
  intro p _ hp J g blo_104 dif_105 h_loc_25190 h_loc_14487
  have hcomm : g * J = J * g := by
    rcases h_loc_25190 with h | h
    · exact h
    have hsq : g ^ 2 * J = J * g ^ 2 := by
      rw [pow_two, mul_assoc, h, mul_neg, ← mul_assoc, h, neg_mul, neg_neg, mul_assoc]
    have hg : g = g ^ 2 * g ^ 2 := by
      rw [← pow_add, show 2 + 2 = 3 + 1 by rfl, pow_succ, h_loc_14487, one_mul]
    rw [hg, mul_assoc, hsq, ← mul_assoc, hsq, mul_assoc]
  obtain ⟨x, y, rfl⟩ := commuting_matrix_linear_combination blo_104 hcomm
  rw [cube_scalar_add_trace_zero blo_104.1] at h_loc_14487
  rw [det_scalar_add_trace_zero blo_104.1] at dif_105
  have hc := matrix_lower_left_ne_zero blo_104
  have symplectic_entry_eq_dot_product := congrFun (congrFun h_loc_14487 0) 0
  have frame_sub_ne_zero := congrFun (congrFun h_loc_14487 1) 0
  simp at symplectic_entry_eq_dot_product frame_sub_ne_zero
  have hQ : 3 * x ^ 2 * y - J.det * y ^ 3 = 0 := frame_sub_ne_zero.resolve_right hc
  rw [hQ, zero_mul, add_zero] at symplectic_entry_eq_dot_product
  by_cases hy : y = 0
  · subst hy
    have hx : x = 1 := by
      linear_combination (-x) * dif_105 + symplectic_entry_eq_dot_product
    simp [hx]
  · exfalso
    have hsq : J.det * y ^ 2 = 3 * x ^ 2 := by
      have : y * (3 * x ^ 2 - J.det * y ^ 2) = 0 := by linear_combination hQ
      linear_combination -(mul_eq_zero.1 this).resolve_left hy
    obtain ⟨ω, hω⟩ := exists_cyclotomic_root_mod_prime hp
    apply blo_104.2 ((2 * ω + 1) * x / y)
    field_simp
    linear_combination (4 * x ^ 2) * hω + hsq

end w_arith.Variants_1.is_surjective_mod_prime
