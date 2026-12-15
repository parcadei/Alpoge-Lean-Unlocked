module
public import P.ExceptionalMono_M93893

@[expose] public section

namespace Corollaries_1.NumberFieldPolynomials_4

private def rational_transform (t : ℚ) : ℚ := (t ^ 2 - 1) / (2 * t)

private def planar_vertex (i : Fin 20) : EuclideanSpace ℝ (Fin 2) :=
  if i = 2 then !₂[0, 1] else !₂[(rational_transform ((i : ℕ) + 1) : ℝ), 0]

private theorem dist_axis_eq_abs_sub (a b : ℚ) :
    dist (!₂[(a : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[(b : ℝ), 0] = ((|a - b| : ℚ) : ℝ) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_self, Real.dist_eq, sq_abs]
  push_cast
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

private theorem dist_eq_rational_parameter {t : ℚ} (ht : 0 < t) :
    dist (!₂[(rational_transform t : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) !₂[0, 1] =
      (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (((t ^ 2 + 1) / (2 * t) : ℚ) : ℝ) := by exact_mod_cast by positivity
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, ← Real.sqrt_sq hpos]
  congr 1
  have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq, sq_abs, rational_transform]
  push_cast
  field_simp
  ring

private theorem rational_parameter_injective_on_positive {s t : ℚ} (hs : 0 < s) (ht : 0 < t)
    (h : rational_transform s = rational_transform t) : s = t := by
  rw [rational_transform, rational_transform, div_eq_div_iff (by positivity) (by positivity)] at h
  have h' : (s - t) * (s * t + 1) = 0 := by linear_combination h / 2
  rcases mul_eq_zero.1 h' with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  · nlinarith [mul_pos hs ht]

private theorem exists_rational_dist (i j : Fin 20) :
    ∃ q : ℚ, dist (planar_vertex i) (planar_vertex j) = q := by
  have hpos : ∀ k : Fin 20, (0 : ℚ) < (k : ℕ) + 1 := fun k ↦ by positivity
  unfold planar_vertex
  split_ifs
  · exact ⟨0, by simp⟩
  · exact ⟨_, by rw [dist_comm, dist_eq_rational_parameter (hpos j)]⟩
  · exact ⟨_, dist_eq_rational_parameter (hpos i)⟩
  · exact ⟨_, dist_axis_eq_abs_sub _ _⟩

private theorem rational_point_family_injective : Function.Injective planar_vertex := by
  intro i j h
  unfold planar_vertex at h
  split_ifs at h with hi hj hj
  · rw [hi, hj]
  · simpa using congrArg (· 1) h
  · simpa using congrArg (· 1) h
  · have h₀ : rational_transform ((i : ℕ) + 1) = rational_transform ((j : ℕ) + 1) := by
      exact_mod_cast by simpa using congrArg (· 0) h
    have := rational_parameter_injective_on_positive (by positivity) (by positivity) h₀
    exact Fin.ext (by exact_mod_cast add_right_cancel this)

private theorem not_collinear_three_points :
    ¬ Collinear ℝ {planar_vertex 0, planar_vertex 1, planar_vertex 2} := by
  rw [collinear_iff_of_mem (Set.mem_insert _ _)]
  rintro ⟨v, wed_100⟩
  obtain ⟨r, hr⟩ := wed_100 _ (by simp : planar_vertex 1 ∈ _)
  obtain ⟨s, hs⟩ := wed_100 _ (by simp : planar_vertex 2 ∈ _)
  have h₀ : r * v 0 = 3 / 4 := by
    have h := congrArg (· 0) hr
    norm_num [planar_vertex, rational_transform] at h
    linarith
  have h₁ : r * v 1 = 0 := by simpa [planar_vertex] using (congrArg (· 1) hr).symm
  have h₂ : s * v 1 = 1 := by simpa [planar_vertex] using (congrArg (· 1) hs).symm
  rcases mul_eq_zero.1 h₁ with h | h
  · norm_num [h] at h₀
  · norm_num [h] at h₂

theorem number_field_finset_matrix_condition : number_field_finset_condition_1 := by
  choose d hd using exists_rational_dist
  have hle : ∀ (f : Fin 20 → Fin 20 → ℕ) i j, f i j ≤ ∑ i, ∑ j, f i j := fun f i j ↦
    (Finset.single_le_sum (f := f i) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, f i j) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_univ i))
  refine ⟨∑ i, ∑ j, ((d i j).num.natAbs + (d i j).den), Set.range planar_vertex, planar_vertex,
    ?_, ⟨rational_point_family_injective, fun i ↦ ⟨i, rfl⟩, fun i j ↦ ⟨d i j, ?_, hd i j⟩⟩,
    not_collinear_three_points⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨d i j, hd i j⟩
  · have := hle (fun i j ↦ (d i j).num.natAbs + (d i j).den) i j
    exact ⟨(Nat.le_add_right _ _).trans this, (Nat.le_add_left _ _).trans this⟩

end Corollaries_1.NumberFieldPolynomials_4
