module
public import P.DiagonalLevelMatrix_M18996

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem slash_prime_matrix_invariant {N p : ℕ} [NeZero p] (g : ℍ → ℂ)
    (hg : ∀ γ ∈ Gamma0 (p * N), g ∣[(2 : ℤ)] γ = g) {δ : SL(2, ℤ)} (h_mem_1783 : (p : ℤ) ∣ δ 0 1)
    (h_loc_17525 : (N : ℤ) ∣ δ 1 0) :
    (g ∣[(2 : ℤ)] level_matrix p) ∣[(2 : ℤ)] δ = g ∣[(2 : ℤ)] level_matrix p := by
  obtain ⟨b, hb⟩ := h_mem_1783
  obtain ⟨c, hc⟩ := h_loc_17525
  have dif_105 := δ.det_coe
  rw [Matrix.det_fin_two, hb, hc] at dif_105
  obtain ⟨δ', h_loc_19828, hei_103, hlo_156, h_loc_5274⟩ : ∃ δ' : SL(2, ℤ), δ' 0 0 = δ 0 0 ∧ δ' 0 1 = b ∧
      δ' 1 0 = p * N * c ∧ δ' 1 1 = δ 1 1 :=
    ⟨⟨!![δ 0 0, b; p * N * c, δ 1 1], by rw [Matrix.det_fin_two_of]; linear_combination dif_105⟩,
      rfl, rfl, rfl, rfl⟩
  have hmem : δ' ∈ Gamma0 (p * N) := by
    rw [Gamma0_mem, hlo_156]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ⟨c, by push_cast; ring⟩
  have h_loc_21243 : level_matrix p * (δ : GL (Fin 2) ℝ) = (δ' : GL (Fin 2) ℝ) * level_matrix p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [diagonal_level_matrix, Matrix.mul_apply, Fin.sum_univ_two, hb, hc, h_loc_19828, hei_103, hlo_156, h_loc_5274,
        Matrix.SpecialLinearGroup.map_apply_coe,
        RingHom.mapMatrix_apply, Matrix.map_apply] <;> ring
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, h_loc_21243, SlashAction.slash_mul,
    ← ModularForm.SL_slash, hg δ' hmem]

end Corollaries_1
