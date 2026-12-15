import P.LogResidueNorm_M68960
import P.EtaleSolution_M71087
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

noncomputable section

namespace ExplicitBounds_1.NumberFieldIdeals_2

open NumberField

theorem height_square_and_product (F : Type) [Field F] [NumberField F] (y : F) :
    AbcStatement_1.ht (y + 1) ≤ AbcStatement_1.ht y + Real.log 2 ∧ AbcStatement_1.ht (2 * y) ≤ AbcStatement_1.ht y + Real.log 2 ∧
      AbcStatement_1.ht y⁻¹ = AbcStatement_1.ht y ∧ AbcStatement_1.ht (y ^ 2) = 2 * AbcStatement_1.ht y ∧
      AbcStatement_1.ht (-y) = AbcStatement_1.ht y := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := mod_cast Module.finrank_pos
  have exists_ring_maps_with_nilpotent_images : ((Height.totalWeight F : ℕ) : ℝ) = Module.finrank ℚ F :=
    mod_cast totalWeight_eq_finrank F
  have h2 : Height.logHeight₁ (2 : F) ≤ Module.finrank ℚ F * Real.log 2 := by
    have := Height.logHeight₁_add_le (1 : F) 1
    rw [Height.logHeight₁_one, exists_ring_maps_with_nilpotent_images] at this
    norm_num at this ⊢
    linarith
  have h1 := Height.logHeight₁_add_le y (1 : F)
  rw [Height.logHeight₁_one, exists_ring_maps_with_nilpotent_images] at h1
  have h3 := Height.logHeight₁_mul_le (2 : F) y
  have key (a b : ℝ) (h : a ≤ Module.finrank ℚ F * Real.log 2 + b) :
      a / Module.finrank ℚ F ≤ b / Module.finrank ℚ F + Real.log 2 := by
    rw [div_add' _ _ _ hd.ne', div_le_div_iff_of_pos_right hd]
    linarith
  unfold AbcStatement_1.ht
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow, Height.logHeight₁_neg]
  exact ⟨key _ _ (by linarith), key _ _ (by linarith), rfl, by push_cast; ring, rfl⟩

private theorem height_cayley_transform_le {F : Type} [Field F] [NumberField F] (y : F) :
    AbcStatement_1.ht (2 * (1 + y)⁻¹ - 1) ≤ AbcStatement_1.ht y + 3 * Real.log 2 := by
  obtain ⟨A, -, -, -, -⟩ := height_square_and_product F y
  obtain ⟨-, -, B, -, -⟩ := height_square_and_product F (y + 1)
  obtain ⟨-, C, -, -, -⟩ := height_square_and_product F (y + 1)⁻¹
  obtain ⟨-, -, -, -, D⟩ := height_square_and_product F (2 * (y + 1)⁻¹)
  obtain ⟨E, -, -, -, -⟩ := height_square_and_product F (-(2 * (y + 1)⁻¹))
  obtain ⟨-, -, -, -, G⟩ := height_square_and_product F (-(2 * (y + 1)⁻¹) + 1)
  have e : 2 * (1 + y)⁻¹ - 1 = -(-(2 * (y + 1)⁻¹) + 1) := by rw [add_comm y]; ring
  calc AbcStatement_1.ht (2 * (1 + y)⁻¹ - 1) = AbcStatement_1.ht (-(2 * (y + 1)⁻¹) + 1) := e ▸ G
    _ ≤ AbcStatement_1.ht (2 * (y + 1)⁻¹) + Real.log 2 := D ▸ E
    _ ≤ AbcStatement_1.ht (y + 1) + Real.log 2 + Real.log 2 := by
      gcongr
      exact B ▸ C
    _ ≤ AbcStatement_1.ht y + Real.log 2 + Real.log 2 + Real.log 2 := by gcongr
    _ = AbcStatement_1.ht y + 3 * Real.log 2 := by ring

theorem field_transform_height_bounds {F : Type} [Field F] [NumberField F] (X : F) (hX : X ≠ -1) :
    2 * AbcStatement_1.ht X - 5 ≤ AbcStatement_1.ht (field_transform X) ∧ AbcStatement_1.ht (field_transform X) ≤ 2 * AbcStatement_1.ht X + 5 := by
  have hX1 : 1 + X ≠ 0 := fun h => hX (eq_neg_of_add_eq_zero_right h)
  have exh_100 : 7 * Real.log 2 < 5 := by linarith [Real.log_two_lt_d9]
  set Y := 2 * (1 + X)⁻¹ - 1 with h_loc_21456
  have hXY : 2 * (1 + Y)⁻¹ - 1 = X := by
    rw [h_loc_21456, add_sub_cancel]
    field_simp
    ring
  have h_loc_1544 : field_transform X = -(Y ^ 2) + 1 := by
    rw [field_transform, h_loc_21456]
    field_simp
    ring
  have hY := height_cayley_transform_le Y
  rw [hXY] at hY
  have hX' := height_cayley_transform_le X
  rw [← h_loc_21456] at hX'
  obtain ⟨-, -, -, hsq, -⟩ := height_square_and_product F Y
  obtain ⟨dedekind_valuation_condition_1, -, -, -, -⟩ := height_square_and_product F (-(Y ^ 2))
  obtain ⟨-, -, -, -, matrix_inv_and_det_derivative_formulas⟩ := height_square_and_product F (Y ^ 2)
  obtain ⟨half_support_integral, -, -, -, -⟩ := height_square_and_product F (-field_transform X)
  obtain ⟨-, -, -, -, paired_coordinate_map_2⟩ := height_square_and_product F (field_transform X)
  rw [← h_loc_1544, matrix_inv_and_det_derivative_formulas, hsq] at dedekind_valuation_condition_1
  rw [show -field_transform X + 1 = Y ^ 2 by rw [h_loc_1544]; ring, paired_coordinate_map_2, hsq] at half_support_integral
  have lin (a b c : ℝ) (hab : a ≤ b + 3 * Real.log 2) (hba : b ≤ a + 3 * Real.log 2)
      (hcb : c ≤ 2 * b + Real.log 2) (hbc : 2 * b ≤ c + Real.log 2) :
      2 * a - 5 ≤ c ∧ c ≤ 2 * a + 5 := by
    constructor <;> linarith
  exact lin _ _ _ hY hX' dedekind_valuation_condition_1 half_support_integral

end ExplicitBounds_1.NumberFieldIdeals_2
