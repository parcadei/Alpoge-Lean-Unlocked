module
public import P.MatrixFactor_M98314
import P.EqScalarAddSmulIffEntries_M05836

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem eq_or_neg_of_commute (hp : p ≠ 2) {J J' g : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (blo_104 : zmod_two_by_two_matrix_condition J) (hJ' : zmod_two_by_two_matrix_condition J') (dif_105 : J'.det = J.det) (h_loc_14347 : g * J = J * g)
    (h_arg_447 : g * J' = J' * g) (hg : ¬ is_scalar_matrix g) : J' = J ∨ J' = -J := by
  have two : (2 : ZMod p) ≠ 0 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h2)
  have h_le_4400 : J.det ≠ 0 := by simpa using blo_104.2 0
  have hJs : ∀ c : ZMod p, J ≠ c • 1 := by
    rintro c rfl
    have trace_bound_of_entry_bounds : c * 2 = 0 := by simpa [Matrix.trace_smul] using blo_104.1
    have hc : c = 0 := (mul_eq_zero.mp trace_bound_of_entry_bounds).resolve_right two
    apply h_le_4400
    simp [hc]
  have hgs : ∀ c : ZMod p, g ≠ c • 1 := fun c hc => hg ⟨c, hc⟩
  obtain ⟨x, y, hxy⟩ := commutant_nonscalar_eq_span hJs h_loc_14347
  obtain ⟨u, v, huv⟩ := commutant_nonscalar_eq_span hgs h_arg_447.symm
  have h_loc_16458 : J' = (u + v * x) • 1 + (v * y) • J := by
    rw [huv, hxy]
    module
  have trace_bound_of_entry_bounds : (u + v * x) * 2 = 0 := by
    have := hJ'.1
    rw [h_loc_16458] at this
    simpa [Matrix.trace_add, Matrix.trace_smul, blo_104.1] using this
  have hc : u + v * x = 0 := (mul_eq_zero.mp trace_bound_of_entry_bounds).resolve_right two
  rw [hc, zero_smul, zero_add] at h_loc_16458
  have hw : (v * y) * (v * y) = 1 := by
    have := dif_105
    rw [h_loc_16458, Matrix.det_smul, Fintype.card_fin] at this
    have h1 : ((v * y) ^ 2 - 1) * J.det = 0 := by rw [sub_mul, this]; ring
    have h2 := (mul_eq_zero.mp h1).resolve_right h_le_4400
    rw [sub_eq_zero, sq] at h2
    exact h2
  rcases mul_self_eq_one_iff.mp hw with h | h
  · left
    rw [h_loc_16458, h, one_smul]
  · right
    rw [h_loc_16458, h, neg_one_smul]

end Corollaries_1.SubspaceDegree
