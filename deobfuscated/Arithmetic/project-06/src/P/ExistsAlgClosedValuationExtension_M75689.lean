module

public import P.LocalValuationTransfer_M87689

@[expose] public section

open Finset

namespace Ari_102

namespace finite_index_family_2

namespace FiniteCounting_3

noncomputable def exists_alg_closed_valuation_extension (p : ℤ × ℤ) : double_block_equiv := !₂[((p.1 : ℝ) + p.2) / 2, ((p.1 : ℝ) - p.2) / 2]

theorem valuation_extension_injective : Function.Injective exists_alg_closed_valuation_extension := by
  intro p q hpq
  have h₀ : ((p.1 : ℝ) + p.2) / 2 = ((q.1 : ℝ) + q.2) / 2 := congrArg (fun z : double_block_equiv => z 0) hpq
  have h₁ : ((p.1 : ℝ) - p.2) / 2 = ((q.1 : ℝ) - q.2) / 2 := congrArg (fun z : double_block_equiv => z 1) hpq
  have e₁ : (p.1 : ℝ) = q.1 := by linarith
  have e₂ : (p.2 : ℝ) = q.2 := by linarith
  exact Prod.ext (by exact_mod_cast e₁) (by exact_mod_cast e₂)

theorem dist_eq_root_mean_square (p q : ℤ × ℤ) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) = √((((p.1 : ℝ) - q.1) ^ 2 + ((p.2 : ℝ) - q.2) ^ 2) / 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  simp only [exists_alg_closed_valuation_extension, Fin.sum_univ_two, Real.dist_eq, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem dist_lattice_le_manhattan (p q : ℤ × ℤ) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) ≤ √2 / 2 * ((|p.1 - q.1| + |p.2 - q.2| : ℤ) : ℝ) := by
  push_cast
  rw [dist_eq_root_mean_square, Real.sqrt_le_left (by positivity), mul_pow, div_pow, Real.sq_sqrt (by norm_num),
    ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2)]
  nlinarith [mul_nonneg (abs_nonneg ((p.1 : ℝ) - q.1)) (abs_nonneg ((p.2 : ℝ) - q.2))]

theorem distance_le_of_coordinate_bounds {p q : ℤ × ℤ} {m : ℤ} (h₁ : |p.1 - q.1| ≤ m) (h₂ : |p.2 - q.2| ≤ m) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) ≤ m := by
  have h₁' : |(p.1 : ℝ) - q.1| ≤ m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| ≤ m := by exact_mod_cast h₂
  have hm : (0 : ℝ) ≤ m := (abs_nonneg _).trans h₁'
  rw [dist_eq_root_mean_square, Real.sqrt_le_left hm]
  linarith [sq_le_sq' (abs_le.1 h₁').1 (abs_le.1 h₁').2, sq_le_sq' (abs_le.1 h₂').1 (abs_le.1 h₂').2]

theorem dist_eq_of_equal_coordinate_gaps {p q : ℤ × ℤ} {m : ℕ} (h₁ : |p.1 - q.1| = m) (h₂ : |p.2 - q.2| = m) :
    dist (exists_alg_closed_valuation_extension p) (exists_alg_closed_valuation_extension q) = m := by
  have h₁' : |(p.1 : ℝ) - q.1| = m := by exact_mod_cast h₁
  have h₂' : |(p.2 : ℝ) - q.2| = m := by exact_mod_cast h₂
  rw [dist_eq_root_mean_square, ← sq_abs ((p.1 : ℝ) - q.1), ← sq_abs ((p.2 : ℝ) - q.2), h₁', h₂', add_self_div_two,
    Real.sqrt_sq m.cast_nonneg]

def slice_intersection_dimension_bound (h s : ℕ) (t : ℤ) : ℤ := (t + 2 * s) / (2 * h)

variable {h s : ℕ}

theorem polynomial_condition_mono_2 (hh : 0 < h) {t t' : ℤ} (h_loc_16547 : t ≤ t') : slice_intersection_dimension_bound h s t ≤ slice_intersection_dimension_bound h s t' :=
  Int.ediv_le_ediv (by positivity) (by omega)

theorem le_slice_intersection_bound (hh : 0 < h) {t m : ℤ} (hm : 2 * (m * h) ≤ t) : m ≤ slice_intersection_dimension_bound h s t :=
  Int.le_ediv_of_mul_le (by positivity) (by nlinarith [Int.natCast_nonneg s])

theorem double_block_index_le (hs : s < h) {t m : ℤ} (hm : t ≤ 2 * (m * h)) : slice_intersection_dimension_bound h s t ≤ m := by
  have hs' : (s : ℤ) < h := by exact_mod_cast hs
  have hh : (0 : ℤ) < h := by omega
  exact Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul (by positivity) (by nlinarith))

theorem sum_slice_difference_eq_one (hh : 0 < h) (t : ℤ) : ∑ s ∈ range h, |slice_intersection_dimension_bound h s t - slice_intersection_dimension_bound h s (t + 2)| = 1 := by
  have exists_square_parameter_configuration (s : ℕ) : |slice_intersection_dimension_bound h s t - slice_intersection_dimension_bound h s (t + 2)| = slice_intersection_dimension_bound h (s + 1) t - slice_intersection_dimension_bound h s t := by
    have e : slice_intersection_dimension_bound h s (t + 2) = slice_intersection_dimension_bound h (s + 1) t := by
      unfold slice_intersection_dimension_bound
      congr 1
      push_cast
      ring
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (polynomial_condition_mono_2 hh (by omega))), e]
  have hlast : slice_intersection_dimension_bound h h t = slice_intersection_dimension_bound h 0 t + 1 := by
    have := Int.add_mul_ediv_right t 1 (show (2 * h : ℤ) ≠ 0 by positivity)
    simpa [slice_intersection_dimension_bound] using this
  rw [sum_congr rfl fun s _ => exists_square_parameter_configuration s, sum_range_sub fun s => slice_intersection_dimension_bound h s t, hlast, add_sub_cancel_left]

def box (h s : ℕ) (p : ℤ × ℤ) : ℤ × ℤ := (slice_intersection_dimension_bound h s p.1, slice_intersection_dimension_bound h s p.2)

def SiegelGeneratorStep (p q : ℤ × ℤ) : Prop := q = (p.1 + 2, p.2) ∨ q = (p.1, p.2 + 2)

theorem SiegelGeneratorStep.eventually_torus_distance_sum_le (hh : 0 < h) {p q : ℤ × ℤ} (hpq : SiegelGeneratorStep p q) :
    ∑ s ∈ range h, dist (exists_alg_closed_valuation_extension (box h s p)) (exists_alg_closed_valuation_extension (box h s q)) ≤ √2 / 2 := by
  have h_loc_11894 : ∑ s ∈ range h, (|(box h s p).1 - (box h s q).1| + |(box h s p).2 - (box h s q).2|) = 1 := by
    rcases hpq with rfl | rfl <;> simpa [box] using sum_slice_difference_eq_one hh _
  refine (sum_le_sum fun s _ => dist_lattice_le_manhattan _ _).trans ?_
  rw [← mul_sum, ← Int.cast_sum, h_loc_11894, Int.cast_one, mul_one]

theorem exists_subset_shift_of_norm_le (hh : 0 < h) {W : Type} [Fintype W] (p q : W → ℤ × ℤ)
    (hpq : ∀ w, SiegelGeneratorStep (p w) (q w) ∨ SiegelGeneratorStep (q w) (p w)) (load : W → ℝ) (hl : ∀ w, 0 ≤ load w) :
    ∃ s < h, ∑ w, load w * dist (exists_alg_closed_valuation_extension (box h s (p w))) (exists_alg_closed_valuation_extension (box h s (q w))) ≤ √2 / (2 * h) * ∑ w, load w := by
  have h_loc_21451 (w : W) : ∑ s ∈ range h, dist (exists_alg_closed_valuation_extension (box h s (p w))) (exists_alg_closed_valuation_extension (box h s (q w))) ≤ √2 / 2 := by
    rcases hpq w with hw | hw
    · exact hw.eventually_torus_distance_sum_le hh
    · simpa only [dist_comm] using hw.eventually_torus_distance_sum_le hh
  have hh' : (h : ℝ) ≠ 0 := by positivity
  have hsum : ∑ s ∈ range h, ∑ w, load w * dist (exists_alg_closed_valuation_extension (box h s (p w))) (exists_alg_closed_valuation_extension (box h s (q w))) ≤
      ∑ _s ∈ range h, √2 / (2 * h) * ∑ w, load w := by
    calc _ = ∑ w, load w * ∑ s ∈ range h, dist (exists_alg_closed_valuation_extension (box h s (p w))) (exists_alg_closed_valuation_extension (box h s (q w))) := by
          rw [sum_comm]
          simp only [mul_sum]
      _ ≤ ∑ w, load w * (√2 / 2) := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_loc_21451 w) (hl w)
      _ = _ := by
          rw [← sum_mul, sum_const, card_range, nsmul_eq_mul]
          field_simp
  obtain ⟨s, hs, hle⟩ := exists_le_of_sum_le (nonempty_range_iff.2 hh.ne') hsum
  exact ⟨s, mem_range.1 hs, hle⟩

end FiniteCounting_3

end finite_index_family_2

end Ari_102
