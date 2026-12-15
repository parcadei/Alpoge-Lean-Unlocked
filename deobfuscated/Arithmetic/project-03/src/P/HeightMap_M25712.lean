module
public import P.PadicCoordinateEval_M99718

@[expose] public section

noncomputable section
namespace Corollaries_1.Integral
open NumberField Height Module Polynomial w_arith.V AbcStatement_1 Corollaries_1.Curves_1

private lemma weighted_coordinate_sum_square {F : Type} [Field F] [NumberField F] (t : F) :
    weighted_coordinate_sum 1 (t ^ 2) 0 = ht t / 3 := by
  have wed_100 : ![(0 : F) ^ 6, 1 ^ 3, (t ^ 2) ^ 2] = ![0, 1, t ^ 4] := by
    ext i; fin_cases i <;> simp; ring
  unfold weighted_coordinate_sum ht
  rw [wed_100, logHeight_cons_zero, logHeight_swap, ← logHeight₁_eq_logHeight, logHeight₁_pow]
  push_cast
  field_simp
  ring

private lemma height_map_of_discriminant_ne_zero (eventually_uniform_galois_estimate : padic_coordinate_height_condition) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (t : F) (exc_101 : 4 + 27 * t ^ 4 ≠ 0) : ht (f t) = ht t := by
  obtain ⟨C, -, h⟩ := eventually_uniform_galois_estimate
  have hd : 4 * (1 : F) ^ 3 + 27 * (t ^ 2) ^ 2 ≠ 0 := by
    convert exc_101 using 1; ring
  have h1 := (h F 1 (t ^ 2) 0 t (by ring) hd).2.2.2.2 E f
  rw [map_one, map_pow, map_zero, weighted_coordinate_sum_square, weighted_coordinate_sum_square] at h1
  linarith

theorem height_map_4 (eventually_uniform_galois_estimate : padic_coordinate_height_condition) {F E : Type} [Field F] [NumberField F] [Field E]
    [NumberField E] (f : F →+* E) (z : F) : ht (f z) = ht z := by
  by_cases h0 : 4 + 27 * z ^ 4 = 0
  · have hz : z ≠ 0 := by
      rintro rfl; norm_num at h0
    have hi : 4 + 27 * z⁻¹ ^ 4 ≠ 0 := by
      intro h'
      have h'' : 4 * z ^ 4 + 27 = 0 := by
        have h_loc_4792 : z ^ 4 ≠ 0 := pow_ne_zero 4 hz
        field_simp at h'
        linear_combination h'
      have h_loc_1507 : (713 : F) = 0 := by linear_combination 27 * h'' - 4 * h0
      norm_num at h_loc_1507
    have key := height_map_of_discriminant_ne_zero eventually_uniform_galois_estimate f z⁻¹ hi
    rw [map_inv₀] at key
    unfold ht at key ⊢
    rwa [logHeight₁_inv, logHeight₁_inv] at key
  · exact height_map_of_discriminant_ne_zero eventually_uniform_galois_estimate f z h0

end Corollaries_1.Integral
