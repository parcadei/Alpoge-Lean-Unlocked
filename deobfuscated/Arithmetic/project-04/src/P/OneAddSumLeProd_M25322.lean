module
public import P.TracesZeroOfAnticommute_M36844

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private lemma cast_ne_zero_of_pos_lt_prime {n : ℕ} (hn : 0 < n) (h : n < p) : (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  exact fun hd => absurd (Nat.le_of_dvd hn hd) (by omega)

private lemma two_ne_zero_mod_odd_prime (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have h := (Fact.out : p.Prime).two_le
  exact_mod_cast cast_ne_zero_of_pos_lt_prime (p := p) (n := 2) (by norm_num) (by omega)

private lemma bottom_diag_eq_neg_top_diag (blo_104 : zmod_two_by_two_matrix_condition J) : J 1 1 = -J 0 0 := by
  have h := blo_104.1
  rw [Matrix.trace_fin_two] at h
  linear_combination h

private lemma symplectic_off_diagonal_product_ne_zero (blo_104 : zmod_two_by_two_matrix_condition J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h0
  apply blo_104.2 (J 0 0)
  rw [Matrix.det_fin_two, bottom_diag_eq_neg_top_diag blo_104]
  linear_combination -h0

private lemma identity_upper_entry_eq_zero : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = 0 :=
  Matrix.one_apply_ne (by decide)

private lemma identity_lower_left_eq_zero : (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) 1 0 = 0 :=
  Matrix.one_apply_ne (by decide)

theorem zmod_two_by_two_matrix_condition.one_add_sum_le_prod (blo_104 : zmod_two_by_two_matrix_condition J) (hp : p ≠ 2) :
    (1 + J).det ≠ 0 ∧ (1 + J).trace ≠ 0 ∧ ¬ is_scalar_matrix (1 + J) := by
  have h_loc_5274 := bottom_diag_eq_neg_top_diag blo_104
  refine ⟨?_, ?_, ?_⟩
  · have e : (1 + J).det = 1 ^ 2 + J.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, identity_upper_entry_eq_zero, identity_lower_left_eq_zero, h_loc_5274]
      ring
    rw [e]
    exact blo_104.2 1
  · have e : (1 + J).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp only [Matrix.add_apply, Matrix.one_apply_eq, h_loc_5274]
      ring
    rw [e]
    exact two_ne_zero_mod_odd_prime hp
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    simp only [Matrix.add_apply, Matrix.smul_apply, identity_upper_entry_eq_zero, smul_eq_mul, mul_zero,
      zero_add] at e
    exact symplectic_off_diagonal_product_ne_zero blo_104 (by rw [e, zero_mul])

theorem zmod_two_by_two_matrix_condition.trace_adjugate_mul_eq_zero_of_anticommute (blo_104 : zmod_two_by_two_matrix_condition J) {α : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (h : α * J = -(J * α)) : (α.adjugate * (1 + J)).trace = 0 := by
  have h_loc_5274 := bottom_diag_eq_neg_top_diag blo_104
  have symplectic_entry_eq_dot_product := congrFun (congrFun h 0) 0
  have h_loc_17818 := congrFun (congrFun h 0) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, h_loc_5274] at symplectic_entry_eq_dot_product h_loc_17818
  have trace_bound_of_entry_bounds : α 0 0 + α 1 1 = 0 := by
    have e : J 0 1 * (α 0 0 + α 1 1) = 0 := by linear_combination h_loc_17818
    exact (mul_eq_zero.1 e).resolve_left (left_ne_zero_of_mul (symplectic_off_diagonal_product_ne_zero blo_104))
  rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.one_apply_eq,
    identity_upper_entry_eq_zero, identity_lower_left_eq_zero, h_loc_5274, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
  linear_combination (1 + J 0 0) * trace_bound_of_entry_bounds - symplectic_entry_eq_dot_product

private lemma exists_invertible_anticommuting_matrix (blo_104 : zmod_two_by_two_matrix_condition J) (h2 : (2 : ZMod p) ≠ 0) (t : ZMod p)
    (ht : t ≠ 0) (h1 : 1 + t ^ 2 * (J 0 1 * J 1 0) ≠ 0) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ is_scalar_matrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h_loc_5274 := bottom_diag_eq_neg_top_diag blo_104
  have hbc := symplectic_off_diagonal_product_ne_zero blo_104
  refine ⟨!![0, t * J 0 1; -(t * J 1 0), 0], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : (!![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two_of]
      ring
    rw [e]
    exact mul_ne_zero (pow_ne_zero 2 ht) hbc
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, h_loc_5274] <;> ring
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).det =
        1 + t ^ 2 * (J 0 1 * J 1 0) := by
      rw [Matrix.det_fin_two]
      simp
      ring
    rw [e]
    exact h1
  · have e : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)).trace = 2 := by
      rw [Matrix.trace_fin_two]
      simp
      norm_num
    rw [e]
    exact h2
  · rintro ⟨s, hs⟩
    have e := congrFun (congrFun hs 0) 1
    have e1 : (1 + !![0, t * J 0 1; -(t * J 1 0), 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) 0 1 = t * J 0 1 := by
      simp
    have e2 : (s • (1 : Matrix (Fin 2) (Fin 2) (ZMod p))) 0 1 = 0 := by
      simp
    rw [e1, e2] at e
    exact mul_ne_zero ht (left_ne_zero_of_mul hbc) e
  · intro y
    rw [Matrix.trace_fin_two, Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, h_loc_5274]
    ring

theorem zmod_two_by_two_matrix_condition.exists_trace_orthogonal_matrix (blo_104 : zmod_two_by_two_matrix_condition J) (hp : 5 ≤ p) :
    ∃ K : Matrix (Fin 2) (Fin 2) (ZMod p), K.det ≠ 0 ∧ K * J = -(J * K) ∧ (1 + K).det ≠ 0 ∧ (1 + K).trace ≠ 0 ∧
      ¬ is_scalar_matrix (1 + K) ∧ ∀ y : ZMod p, ((y • J).adjugate * (1 + K)).trace = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_mod_odd_prime (by omega)
  by_cases h1 : 1 + J 0 1 * J 1 0 = 0
  · refine exists_invertible_anticommuting_matrix blo_104 h2 2 h2 ?_
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) ≠ 0 := cast_ne_zero_of_pos_lt_prime (by norm_num) (by omega)
    apply h3
    push_cast
    linear_combination 4 * h1 - h0
  · exact exists_invertible_anticommuting_matrix blo_104 h2 1 one_ne_zero (by rwa [one_pow, one_mul])

end Corollaries_1.SubspaceDegree
