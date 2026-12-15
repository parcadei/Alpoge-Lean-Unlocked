module
public import P.ResiduePair_M46644

@[expose] public section

namespace Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1

open AbcStatement_1

namespace period_matrix_estimate

theorem card_nonzero_plane (p : ℕ) [Fact p.Prime] :
    (Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} : ℝ) = (p : ℝ) ^ 2 - 1 := by
  have h1 : Fintype.card {v : Fin 2 → ZMod p // v ≠ 0} = p ^ 2 - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Fintype.card_fin]
  have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  rw [h1, Nat.cast_sub h2]
  push_cast
  ring

theorem prime_quartic_mul_sq_le (p b d : ℝ) (hp : 2 ≤ p) (hb : 0 ≤ b) (hd : 5 * b ≤ d) :
    p ^ 4 * (180 * b) ^ 2 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by
  have hsq : 25 * b ^ 2 ≤ d ^ 2 := by nlinarith
  have hp2 : 4 ≤ p ^ 2 := by nlinarith
  have hnum : 32400 * p ^ 4 ≤ 250000 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  have hc : 0 ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 := by nlinarith
  calc p ^ 4 * (180 * b) ^ 2 = 32400 * p ^ 4 * b ^ 2 := by ring
    _ ≤ 250000 * (p ^ 2 - 1) * p ^ 2 * b ^ 2 := by gcongr
    _ = 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * (25 * b ^ 2) := by ring
    _ ≤ 10 ^ 4 * (p ^ 2 - 1) * p ^ 2 * d ^ 2 := by gcongr

end period_matrix_estimate

theorem prime_independence_condition_9 : prime_dimension_bound := by
  intro hC hF hD p _ Λ J hp hΛ blo_104
  obtain ⟨S, x, hcard, h0, log_height_add_le_of_finrank_le, hmul, hdisj, hdiag⟩ := hF p J (by omega) blo_104
  refine hC p Λ (matrix_orbit J) _ S x (torsion_subset_value Λ {residue_pair p}) hΛ h0 log_height_add_le_of_finrank_le hmul hdisj
    (fun i => by rw [hdiag i]) ?_
  have hδ := hD p Λ hp hΛ
  rw [period_matrix_estimate.card_nonzero_plane, hcard]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hb : (0 : ℝ) ≤ (p : ℝ) ^ 4 / ‖Λ.ω₁‖ ^ 4 := by positivity
  have key := period_matrix_estimate.prime_quartic_mul_sq_le p _ ‖torsion_subset_value Λ {residue_pair p}‖ hp2 hb
    (by rw [← mul_div_assoc]; exact hδ)
  rw [mul_div_assoc]
  push_cast
  linarith

end Corollaries_1.zilber_pink_conjecture_1.ResidueLinearAlgebra_1
