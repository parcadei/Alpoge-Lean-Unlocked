module
public import P.AffineRatioCoverPointCoordinates_M24388

@[expose] public section

namespace w_arith.PolynomialMeasure_10.PrimeAverages_1

namespace affine_ratio_cover_point_coordinates

theorem abs_height_error_le {N a b : ℤ} (ha : 2 * N ≤ a ∧ a ≤ 4 * N) (hb : 2 * N ≤ b ∧ b ≤ 4 * N) :
    3 * |a - b| ≤ a + b := by
  obtain ⟨ha₁, ha₂⟩ := ha
  obtain ⟨hb₁, hb₂⟩ := hb
  rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end affine_ratio_cover_point_coordinates

open affine_ratio_cover_point_coordinates in
theorem exists_derivation_test_family : affine_ratio_cover_point_coordinates := by
  intro N x hx
  have h := fun i => Finset.mem_Icc.mp (hx i)
  obtain ⟨h0, h_loc_23187⟩ := h 0
  obtain ⟨h1, h_loc_21736⟩ := h 1
  obtain ⟨h2, h2'⟩ := h 2
  obtain ⟨h3, h_loc_24669⟩ := h 3
  simp only [Fin.sum_univ_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := abs_height_error_le (N := (N : ℤ)) (a := x 0 + x 1) (b := x 2 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 + x 1 - x 2 - x 3 = x 0 + x 1 - (x 2 + x 3) by ring]
    linarith
  · have := abs_height_error_le (N := (N : ℤ)) (a := x 0 + x 2) (b := x 1 + x 3)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 + x 2 - x 3 = x 0 + x 2 - (x 1 + x 3) by ring]
    linarith
  · have := abs_height_error_le (N := (N : ℤ)) (a := x 0 + x 3) (b := x 1 + x 2)
      ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
    rw [show x 0 - x 1 - x 2 + x 3 = x 0 + x 3 - (x 1 + x 2) by ring]
    linarith
  · ring

end w_arith.PolynomialMeasure_10.PrimeAverages_1
