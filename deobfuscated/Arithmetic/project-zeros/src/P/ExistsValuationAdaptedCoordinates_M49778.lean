module

public import P.ExistsAlgClosedValuationExtension_M75689

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2

namespace FiniteCounting_3

variable {g κ h s : ℕ}

def mul_eq_map_inv_of_inv_eq (e : PairedFrameCondition g) : ℤ × ℤ :=
  (2 * (e.2.1 : ℕ) + 2 * (e.2.2 : ℕ) + 1,
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1
    else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def exists_valuation_adapted_coordinates (e : Moc_101 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1
    else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def eli_100 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_combined_iff {p : ℤ × ℤ} :
    p ∈ eli_100 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ :=
  mem_Icc

theorem dist_le_four_mul_scale {p q : ℤ × ℤ} (hp : p ∈ eli_100 κ) (hq : q ∈ eli_100 κ) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) ≤ 4 * κ := by
  rw [mem_combined_iff] at hp hq
  exact (distance_le_of_coordinate_bounds (m := 4 * κ) (by rw [abs_le]; omega) (by rw [abs_le]; omega)).trans_eq
    (by simp)

theorem adapted_coordinate_mem (e : Moc_101 κ) : exists_valuation_adapted_coordinates e ∈ eli_100 κ := by
  obtain ⟨i, c, j⟩ := e
  have := j.isLt
  rw [mem_combined_iff]
  simp only [exists_valuation_adapted_coordinates]
  split_ifs <;> omega

theorem dist_paired_coordinates (i : Fin 2) (j : Fin κ) :
    dist (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (i, true, j))) (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (i, false, j))) = κ := by
  have := j.isLt
  refine dist_eq_of_equal_coordinate_gaps ?_ ?_ <;> simp only [exists_valuation_adapted_coordinates, ↓reduceIte, Bool.false_eq_true] <;>
    (try split_ifs) <;> rw [abs_eq (by positivity)] <;> omega

theorem box_mem_elimination_bound (hs : s < h) (e : PairedFrameCondition (κ * h)) : box h s (mul_eq_map_inv_of_inv_eq e) ∈ eli_100 κ := by
  obtain ⟨i, a, b⟩ := e
  have ha : ((a : ℕ) : ℤ) ≤ κ * h := by exact_mod_cast Nat.lt_succ_iff.1 a.isLt
  have hb : ((b : ℕ) : ℤ) + 1 ≤ κ * h := by exact_mod_cast b.isLt
  have a0 := Int.natCast_nonneg (a : ℕ)
  have exi_122 := Int.natCast_nonneg (b : ℕ)
  have lo : ∀ t : ℤ, -(4 * (κ * h : ℤ)) ≤ t → -(2 * κ : ℤ) ≤ slice_intersection_dimension_bound h s t := fun t ht =>
    le_slice_intersection_bound (by omega) (by linarith)
  have hi : ∀ t : ℤ, t ≤ 4 * (κ * h : ℤ) → slice_intersection_dimension_bound h s t ≤ 2 * κ := fun t ht =>
    double_block_index_le hs (by linarith)
  rw [mem_combined_iff]
  simp only [box, mul_eq_map_inv_of_inv_eq]
  split_ifs <;>
    exact ⟨⟨lo _ (by linarith), lo _ (by linarith)⟩, hi _ (by linarith), hi _ (by linarith)⟩

theorem abs_slice_dimension_sub_le_one (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |slice_intersection_dimension_bound h s t - m| ≤ 1 := by
  have := le_slice_intersection_bound (s := s) (by omega) h₁
  have := double_block_index_le hs (t := t) (m := m + 1) (by linarith)
  rw [abs_le]
  constructor <;> linarith

theorem rescaled_coordinate_bound (hs : s < h) (e : Moc_101 (κ * h)) :
    dist (exists_alg_closed_valuation_extension (box h s (mul_eq_map_inv_of_inv_eq (measure_condition_of_local_transfer e)))) (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (rescale_ultrascale e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hq : ((j.divNat : ℕ) : ℤ) * h ≤ (j : ℕ) := by
    exact_mod_cast Nat.div_mul_le_self (j : ℕ) h
  have hr : ((j : ℕ) : ℤ) + 1 ≤ (j.divNat : ℕ) * h + h := by
    exact_mod_cast Nat.lt_div_mul_add (a := (j : ℕ)) (by omega : 0 < h)
  refine (distance_le_of_coordinate_bounds (m := 1) ?_ ?_).trans_eq Int.cast_one <;> cases c <;>
    simp only [box, mul_eq_map_inv_of_inv_eq, measure_condition_of_local_transfer, exists_valuation_adapted_coordinates, rescale_ultrascale, Fin.val_last, Fin.val_zero, ↓reduceIte,
      Bool.false_eq_true] <;> (try split_ifs) <;> apply abs_slice_dimension_sub_le_one hs <;> push_cast <;>
    linarith

end FiniteCounting_3

end finite_index_family_2

end Ari_102
