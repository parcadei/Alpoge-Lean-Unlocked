module
public import P.WeierstrassUniformizationPoint_M37826

@[expose] public section

namespace Corollaries_1

variable {p : ℕ} [Fact p.Prime]

private theorem eq_scalar_add_smul_iff_entries {N R : Matrix (Fin 2) (Fin 2) (ZMod p)} {a b : ZMod p} :
    R = a • 1 + b • N ↔ R 0 0 = a + b * N 0 0 ∧ R 0 1 = b * N 0 1 ∧ R 1 0 = b * N 1 0 ∧
      R 1 1 = a + b * N 1 1 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h_loc_19828, hei_103, hlo_156, h_loc_5274⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h_loc_19828, hei_103, hlo_156, h_loc_5274]
theorem commutant_nonscalar_eq_span {N R : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h : Commute R N) : ∃ a b : ZMod p, R = a • 1 + b • N := by
  have e : ∀ i j, (R * N) i j = (N * R) i j := fun i j => by rw [h.eq]
  have symplectic_entry_eq_dot_product := e 0 0
  have h_loc_17818 := e 0 1
  have frame_sub_ne_zero := e 1 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at symplectic_entry_eq_dot_product h_loc_17818 frame_sub_ne_zero
  by_cases hei_103 : N 0 1 = 0
  · by_cases hlo_156 : N 1 0 = 0
    · have hd : N 0 0 - N 1 1 ≠ 0 := by
        intro hd
        apply hN (N 0 0)
        have hN' : N = N 0 0 • 1 + (0 : ZMod p) • N :=
          eq_scalar_add_smul_iff_entries.2 ⟨by ring, by simp [hei_103], by simp [hlo_156], by linear_combination -hd⟩
        rwa [zero_smul, add_zero] at hN'
      have h_loc_5584 : R 0 1 * (N 0 0 - N 1 1) = 0 := by
        linear_combination -h_loc_17818 + (R 0 0 - R 1 1) * hei_103
      have h_loc_11671 : R 1 0 * (N 0 0 - N 1 1) = 0 := by
        linear_combination frame_sub_ne_zero - (R 1 1 - R 0 0) * hlo_156
      refine ⟨R 0 0 - (R 0 0 - R 1 1) / (N 0 0 - N 1 1) * N 0 0,
        (R 0 0 - R 1 1) / (N 0 0 - N 1 1), eq_scalar_add_smul_iff_entries.2 ⟨by ring, ?_, ?_, ?_⟩⟩
      · rw [hei_103, mul_zero]
        exact (mul_eq_zero.mp h_loc_5584).resolve_right hd
      · rw [hlo_156, mul_zero]
        exact (mul_eq_zero.mp h_loc_11671).resolve_right hd
      · field_simp
        ring
    · refine ⟨R 0 0 - R 1 0 / N 1 0 * N 0 0, R 1 0 / N 1 0,
        eq_scalar_add_smul_iff_entries.2 ⟨by ring, ?_, by field_simp, ?_⟩⟩
      · field_simp
        linear_combination symplectic_entry_eq_dot_product
      · field_simp
        linear_combination frame_sub_ne_zero
  · refine ⟨R 0 0 - R 0 1 / N 0 1 * N 0 0, R 0 1 / N 0 1,
      eq_scalar_add_smul_iff_entries.2 ⟨by ring, by field_simp, ?_, ?_⟩⟩
    · field_simp
      linear_combination -symplectic_entry_eq_dot_product
    · field_simp
      linear_combination -h_loc_17818

theorem scalar_of_commuting_outside_span {N R X : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hN : ∀ c : ZMod p, N ≠ c • 1) (h_mem_710 : Commute R N) (h_le_3251 : Commute R X)
    (hX : ∀ a b : ZMod p, X ≠ a • 1 + b • N) : ∃ c : ZMod p, R = c • 1 := by
  obtain ⟨a, b, rfl⟩ := commutant_nonscalar_eq_span hN h_mem_710
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  · exfalso
    have hR : ∀ c : ZMod p, a • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + b • N ≠ c • 1 := by
      intro c hc
      apply hN (b⁻¹ * (c - a))
      have h_le_3292 : b • N = (c - a) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [sub_smul, ← hc]
        abel
      rw [mul_smul, ← h_le_3292, smul_smul, inv_mul_cancel₀ hb, one_smul]
    obtain ⟨a', b', hX'⟩ := commutant_nonscalar_eq_span hR h_le_3251.symm
    apply hX (a' + b' * a) (b' * b)
    rw [hX']
    module

end Corollaries_1
