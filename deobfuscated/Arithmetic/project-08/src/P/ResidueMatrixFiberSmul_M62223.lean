module
public import P.ResiduePair_M46644

public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open AbcStatement_1 Real Module Matrix Complex
open scoped Classical

namespace period_matrix_independence_of_residue_bound

theorem residue_matrix_fiber_smul {p : ℕ} [Fact p.Prime] (c : ZMod p) (hc : c ≠ 0) (w : Fin 2 → ZMod p) :
    residue_matrix_fiber (c • w) = residue_matrix_fiber w := by
  ext a
  change (∃ s : ZMod p, (c • w) ᵥ* a = s • (c • w)) ↔ ∃ s : ZMod p, w ᵥ* a = s • w
  simp only [Matrix.smul_vecMul]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s, ?_⟩
    have h := congrArg (fun v => c⁻¹ • v) hs
    simpa [smul_smul, smul_comm s c, ← mul_assoc, inv_mul_cancel₀ hc] using h
  · rintro ⟨s, hs⟩
    exact ⟨s, by rw [hs, smul_comm]⟩

theorem cast_basis_eq_residue_pair (p : ℕ) :
    (fun i => (((![1, 0] : Fin 2 → ℤ) i : ℤ) : ZMod p)) = residue_pair p := by
  funext i
  fin_cases i <;> simp [residue_pair]

theorem prime_quartic_mul_sq_le (q P d : ℝ) (hq : 2 ≤ q) (hP : 0 ≤ P) (hd : 5 * P ≤ d) :
    q ^ 4 * (180 * P) ^ 2 ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 := by
  have h5 : (5 * P) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hP2 : 0 ≤ q ^ 3 * P ^ 2 := by positivity
  have key : q ^ 3 * P ^ 2 * (32400 * q) ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) :=
    mul_le_mul_of_nonneg_left (by linarith) hP2
  calc q ^ 4 * (180 * P) ^ 2 = q ^ 3 * P ^ 2 * (32400 * q) := by ring
    _ ≤ q ^ 3 * P ^ 2 * (250000 * (q - 1)) := key
    _ = 10 ^ 4 * (q - 1) * q ^ 3 * (5 * P) ^ 2 := by ring
    _ ≤ 10 ^ 4 * (q - 1) * q ^ 3 * d ^ 2 :=
      mul_le_mul_of_nonneg_left h5 (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hq3)

end period_matrix_independence_of_residue_bound

open period_matrix_independence_of_residue_bound in
theorem linear_independence_prime_criterion : prime_dependence_condition := by
  intro hC hF hD p _ Λ ν hp hΛ hν h_loc_24452
  have hp3 : 3 ≤ p := le_trans (by norm_num) hp
  have hoff : ∀ t : ZMod p, residue_pair p ≠ t • ν := by
    intro t ht
    have exc_101 : t ≠ 0 := by
      rintro rfl
      have h0 := congrFun ht 0
      simp [residue_pair] at h0
    have hμ := h_loc_24452 ![1, 0] (by
        rw [cast_basis_eq_residue_pair]
        intro h
        have h0 := congrFun h 0
        simp [residue_pair] at h0)
      (by rw [cast_basis_eq_residue_pair, ht, residue_matrix_fiber_smul t exc_101])
    simp at hμ
    omega
  obtain ⟨S, x, hcard, h0, log_height_add_le_of_finrank_le, hmul, hdisj, hdiag⟩ := hF p ν hp3 hν hoff
  have hδ := hD p Λ ν hp hΛ hν h_loc_24452
  refine hC p Λ (residue_matrix_fiber ν) (ZMod p)ˣ S x (torsion_subset_value Λ (paired_residue_vectors (residue_pair p) ν)) hΛ h0 log_height_add_le_of_finrank_le hmul
    hdisj (fun i => by rw [hdiag i]) ?_
  rw [hcard, ZMod.card_units]
  have hp1 : 1 ≤ p := le_trans (by norm_num) hp3
  push_cast [Nat.cast_sub hp1]
  have hq : (2 : ℝ) ≤ p := by exact_mod_cast le_trans (by norm_num) hp3
  have hP : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have h5 : 5 * ((p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4) ≤ ‖torsion_subset_value Λ (paired_residue_vectors (residue_pair p) ν)‖ := by
    rw [← mul_div_assoc]; exact hδ
  have := prime_quartic_mul_sq_le (p : ℝ) _ _ hq hP h5
  rw [mul_div_assoc]
  linarith

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
