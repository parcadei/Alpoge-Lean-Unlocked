module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem zmod_two_by_two_matrix_condition.torsion_matrix_sq_eq_neg_det_smul (blo_104 : zmod_two_by_two_matrix_condition J) : J * J = (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using blo_104.1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  · linear_combination J 0 0 * ht
  · linear_combination J 0 1 * ht
  · linear_combination J 1 0 * ht
  · linear_combination J 1 1 * ht

theorem zmod_two_by_two_matrix_condition.derivation_complement_of_bracket (blo_104 : zmod_two_by_two_matrix_condition J) : J.det ≠ 0 := by
  simpa using blo_104.2 0

theorem zmod_two_by_two_matrix_condition.sq_ne_separable_of_pos_degree (blo_104 : zmod_two_by_two_matrix_condition J) (a : ZMod p) : a ^ 2 ≠ -J.det := by
  intro h
  exact blo_104.2 a (by rw [h]; ring)

theorem zmod_two_by_two_matrix_condition.off_diagonal_product_ne_zero (blo_104 : zmod_two_by_two_matrix_condition J) : J 0 1 * J 1 0 ≠ 0 := by
  intro h
  have ht : J 0 0 + J 1 1 = 0 := by simpa [Matrix.trace_fin_two] using blo_104.1
  apply blo_104.2 (J 0 0)
  rw [Matrix.det_fin_two]
  linear_combination J 0 0 * ht - h

theorem zmod_two_by_two_matrix_condition.not_scalar_of_torsion_condition (blo_104 : zmod_two_by_two_matrix_condition J) (hp : p ≠ 2) : ¬ is_scalar_matrix J := by
  rintro ⟨c, hc⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have hc0 : c = 0 := by
    have ht := blo_104.1
    rw [hc] at ht
    have ht' : c = 0 ∨ (2 : ZMod p) = 0 := by simpa [Matrix.trace_fin_two] using ht
    exact ht'.resolve_right h2
  apply zmod_two_by_two_matrix_condition.derivation_complement_of_bracket blo_104
  rw [hc, hc0]
  simp

end Corollaries_1.SubspaceDegree
