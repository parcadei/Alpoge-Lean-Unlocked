module
public import P.UpperHalfPlanePoint_M88599

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane ModularGroup
open scoped MatrixGroups

def special_linear_representatives (c : ℕ) : Finset SL(2, ℤ) :=
  if c = 0 then {1, -1, S * T, -(S * T), T⁻¹ * S, -(T⁻¹ * S)} else {1, -1, S, -S}

theorem upper_half_plane_point_zero : upper_half_plane_point 0 = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  simp [upper_half_plane_point, UpperHalfPlane.ρ, Complex.ext_iff]

theorem fixes_point_iff_representative (c : ℕ) (U : SL(2, ℤ)) :
    U • upper_half_plane_point c = upper_half_plane_point c ↔ U ∈ special_linear_representatives c := by
  by_cases hc : c = 0
  · subst hc
    rw [upper_half_plane_point_zero]
    simp only [special_linear_representatives, ↓reduceIte]
    exact ModularGroup.stabilizer_ρ
  · have h : upper_half_plane_point c = UpperHalfPlane.I := by simp [upper_half_plane_point, hc]
    rw [h]
    simp only [special_linear_representatives, hc, ↓reduceIte]
    exact ModularGroup.stabilizer_I

theorem card_special_linear_representatives_le_six (c : ℕ) : (special_linear_representatives c).card ≤ 6 := by
  unfold special_linear_representatives
  split_ifs
  · exact Finset.card_le_six
  · exact Finset.card_le_four.trans (by norm_num)

theorem one_mem_special_linear_representatives (c : ℕ) : 1 ∈ special_linear_representatives c := by
  unfold special_linear_representatives
  split_ifs <;> simp

end Corollaries_1
