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
    if e.1 = 0 then 2 * (e.2.1 : ℕ) - 2 * (e.2.2 : ℕ) - 1 else 2 * (e.2.2 : ℕ) + 1 - 2 * (e.2.1 : ℕ))

def exists_valuation_adapted_coordinates (e : Moc_101 κ) : ℤ × ℤ :=
  ((if e.2.1 then κ else 0 : ℕ) + (e.2.2 : ℕ),
    if e.1 = 0 then (if e.2.1 then κ else 0 : ℕ) - (e.2.2 : ℕ) - 1 else (e.2.2 : ℕ) - (if e.2.1 then κ else 0 : ℕ))

def eli_100 (κ : ℕ) : Finset (ℤ × ℤ) := Icc (-(2 * κ), -(2 * κ)) (2 * κ, 2 * κ)

theorem mem_combined_iff {p : ℤ × ℤ} :
    p ∈ eli_100 κ ↔ (-(2 * κ) ≤ p.1 ∧ -(2 * κ) ≤ p.2) ∧ p.1 ≤ 2 * κ ∧ p.2 ≤ 2 * κ := by
  simp only [eli_100, mem_Icc, Prod.le_def]

theorem dist_le_four_mul_scale {p q : ℤ × ℤ} (hp : p ∈ eli_100 κ) (hq : q ∈ eli_100 κ) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) ≤ 4 * κ := by
  rw [mem_combined_iff] at hp hq
  have := distance_le_of_coordinate_bounds (p := p) (q := q) (m := 4 * κ) (abs_le.2 (by omega)) (abs_le.2 (by omega))
  exact_mod_cast this

theorem adapted_coordinate_mem (e : Moc_101 κ) : exists_valuation_adapted_coordinates e ∈ eli_100 κ := by
  have := e.2.2.2
  simp only [mem_combined_iff, exists_valuation_adapted_coordinates]
  split_ifs <;> omega

theorem dist_paired_coordinates (i : Fin 2) (j : Fin κ) : dist (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (i, true, j))) (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (i, false, j))) = κ := by
  refine dist_eq_of_equal_coordinate_gaps ?_ ?_
  · simp [exists_valuation_adapted_coordinates]
  · simp only [exists_valuation_adapted_coordinates, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [abs_of_nonneg] <;> omega
    · rw [abs_of_nonpos] <;> omega

theorem box_mem_elimination_bound (hs : s < h) (e : PairedFrameCondition (κ * h)) : box h s (mul_eq_map_inv_of_inv_eq e) ∈ eli_100 κ := by
  have hh : 0 < h := by omega
  have ha : ((e.2.1 : ℕ) : ℤ) < κ * h + 1 := by exact_mod_cast e.2.1.2
  have hb : ((e.2.2 : ℕ) : ℤ) < κ * h := by exact_mod_cast e.2.2.2
  have e₁ : (-(2 * κ) : ℤ) * h = -(2 * (κ * h)) := by ring
  have e₂ : (2 * κ : ℤ) * h = 2 * (κ * h) := by ring
  rw [mem_combined_iff]
  refine ⟨⟨le_slice_intersection_bound hh ?_, le_slice_intersection_bound hh ?_⟩, double_block_index_le hs ?_, double_block_index_le hs ?_⟩ <;> simp only [mul_eq_map_inv_of_inv_eq, e₁, e₂]
  · omega
  · split_ifs <;> omega
  · omega
  · split_ifs <;> omega

theorem abs_slice_dimension_sub_le_one (hs : s < h) {t m : ℤ} (h₁ : 2 * (m * h) ≤ t) (h₂ : t ≤ 2 * (m * h + h)) :
    |slice_intersection_dimension_bound h s t - m| ≤ 1 := by
  have hei_109 : m ≤ slice_intersection_dimension_bound h s t := le_slice_intersection_bound (by omega) h₁
  have height_linear_forms_le : slice_intersection_dimension_bound h s t ≤ m + 1 := double_block_index_le hs (by rwa [add_one_mul])
  exact abs_le.2 (by omega)

theorem rescaled_coordinate_bound (hs : s < h) (e : Moc_101 (κ * h)) :
    dist (exists_alg_closed_valuation_extension (box h s (mul_eq_map_inv_of_inv_eq (measure_condition_of_local_transfer e)))) (exists_alg_closed_valuation_extension (exists_valuation_adapted_coordinates (rescale_ultrascale e))) ≤ 1 := by
  obtain ⟨i, c, j⟩ := e
  have hh : 0 < h := by omega
  have hei_109 : ((j / h : ℕ) : ℤ) * h ≤ (j : ℕ) := by exact_mod_cast Nat.div_mul_le_self j h
  have height_linear_forms_le : ((j : ℕ) : ℤ) < (j / h : ℕ) * h + h := by exact_mod_cast Nat.lt_div_mul_add hh
  obtain ⟨a, h_loc_12630, hbase⟩ : ∃ a : ℤ,
      mul_eq_map_inv_of_inv_eq (measure_condition_of_local_transfer (i, c, j)) = (2 * (a * h) + 2 * (j : ℕ) + 1,
        if i = 0 then 2 * (a * h) - 2 * (j : ℕ) - 1 else 2 * (j : ℕ) + 1 - 2 * (a * h)) ∧
      exists_valuation_adapted_coordinates (rescale_ultrascale (i, c, j)) = (a + (j / h : ℕ), if i = 0 then a - (j / h : ℕ) - 1 else (j / h : ℕ) - a) :=
    ⟨(if c then κ else 0 : ℕ), by cases c <;> simp [mul_eq_map_inv_of_inv_eq, measure_condition_of_local_transfer], rfl⟩
  have := distance_le_of_coordinate_bounds (p := box h s (mul_eq_map_inv_of_inv_eq (measure_condition_of_local_transfer (i, c, j)))) (q := exists_valuation_adapted_coordinates (rescale_ultrascale (i, c, j))) (m := 1)
    (abs_slice_dimension_sub_le_one hs ?_ ?_) (abs_slice_dimension_sub_le_one hs ?_ ?_)
  · exact_mod_cast this
  all_goals simp only [h_loc_12630, hbase]
  · linarith
  · linarith
  · split_ifs <;> linarith
  · split_ifs <;> linarith

end FiniteCounting_3

end finite_index_family_2

end Ari_102
