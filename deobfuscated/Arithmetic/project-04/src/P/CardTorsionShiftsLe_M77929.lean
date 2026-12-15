module
public import P.ExistsHomogeneousPowerCertificate_M77728

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open Matrix
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

theorem zmod_two_by_two_matrix_condition.card_torsion_shifts_le (blo_104 : zmod_two_by_two_matrix_condition J) (hp : p ≠ 2) {k : ℕ} (hk : 0 < k) (hkp : k < p) :
    (Finset.univ.filter fun t : ZMod p => is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)).card ≤ k - 1 := by
  obtain ⟨P, Q, exists_weighted_homogeneous_monic_relation, hcoeff, ten_101⟩ := zmod_two_by_two_matrix_condition.exists_homogeneous_power_certificate blo_104 k
  have matrix_comparison_of_local_data : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hQ : Q ≠ 0 := by
    rintro rfl
    exact matrix_comparison_of_local_data (by simpa using hcoeff.symm)
  have hsub : (Finset.univ.filter fun t : ZMod p =>
      is_scalar_matrix ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k)) ⊆ Q.roots.toFinset := by
    intro t ht
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp ht).2
    rw [ten_101] at hc
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ, Polynomial.IsRoot.def]
    by_contra eva_108
    have h_le_6143 := eq_sub_of_add_eq' hc
    refine zmod_two_by_two_matrix_condition.not_scalar_of_torsion_condition blo_104 hp ⟨(Q.eval t)⁻¹ * (c - P.eval t), ?_⟩
    rw [mul_smul, sub_smul, ← h_le_6143, smul_smul, inv_mul_cancel₀ eva_108, one_smul]
  calc _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ k - 1 := exists_weighted_homogeneous_monic_relation

end Corollaries_1.SubspaceDegree
