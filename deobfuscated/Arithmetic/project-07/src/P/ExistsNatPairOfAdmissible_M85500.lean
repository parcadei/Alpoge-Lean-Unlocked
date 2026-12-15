module
public import P.HomogeneousVanishingBound_M88718

@[expose] public section

namespace w_arith.Deduction_1.BinaryValues_1

namespace PolynomialInterpolation_2

theorem exists_nat_pair_of_admissible {z : ℤ × ℤ} (h : ((z.1 : ℚ), (z.2 : ℚ)) ∈ admissible_support_index) :
    ∃ x y : ℕ, z = ((x : ℤ), (y : ℤ)) := by
  have tangent_size_one_of_height_axioms : (0 : ℚ) ≤ z.1 := h.1
  have rat_norm_inv_two_le_one : (0 : ℚ) ≤ z.2 := h.2
  have h1 : 0 ≤ z.1 := by exact_mod_cast tangent_size_one_of_height_axioms
  have h2 : 0 ≤ z.2 := by exact_mod_cast rat_norm_inv_two_le_one
  exact ⟨z.1.toNat, z.2.toNat, Prod.ext (by simp [h1]) (by simp [h2])⟩

theorem nat_pair_mem_admissible (x y : ℕ) : ((((x : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ admissible_support_index := by
  simp [admissible_support_index]

end PolynomialInterpolation_2

open PolynomialInterpolation_2 in
theorem dirichlet_finite_family : polynomial_value_size_condition := by
  intro h_le_5972 h_arg_4676 h_arg_10911 h_arg_2708 h_loc_22099 h_loc_15553 f ⟨e, he⟩
  by_contra exists_weighted_homogeneous_monic_relation
  have h3 : 3 ≤ f.totalDegree := by omega
  have hinj : Set.InjOn (val f) {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ admissible_support_index} := by
    intro z hz w hw hzw
    obtain ⟨x, y, rfl⟩ := exists_nat_pair_of_admissible hz
    obtain ⟨x', y', rfl⟩ := exists_nat_pair_of_admissible hw
    rw [he, he] at hzw
    have hxy : (x, y) = (x', y') := e.injective (by exact_mod_cast hzw)
    simp only [Prod.mk.injEq] at hxy
    rw [hxy.1, hxy.2]
  have hsurj : ∀ n : ℕ, val f (((e.symm n).1 : ℤ), ((e.symm n).2 : ℤ)) = n := by
    intro n
    rw [he]
    simp
  rcases h_le_5972 f h3 with hS | hL | hT | ⟨-, hB⟩
  · obtain ⟨L, n₀, hL⟩ := h_arg_4676 f admissible_support_index (Or.inl rfl) hS fun n =>
      ⟨_, nat_pair_mem_admissible _ _, hsurj n⟩
    classical
    obtain ⟨x, y, hxy⟩ := h_arg_10911 (L ∪ (Finset.range n₀).image fun n =>
      (Polynomial.C ((e.symm n).1 : ℚ), Polynomial.C ((e.symm n).2 : ℚ)))
    by_cases hn : e (x, y) < n₀
    · refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨e (x, y), Finset.mem_range.2 hn, rfl⟩)) 0 ?_
      simp
    · obtain ⟨l, hl, z, hz, com_102, h_loc_12021⟩ := hL _ (not_lt.1 hn)
      obtain ⟨x', y', rfl⟩ := exists_nat_pair_of_admissible hz
      rw [he] at com_102
      have hxy' : (x', y') = (x, y) := e.injective (by exact_mod_cast com_102)
      simp only [Prod.mk.injEq] at hxy'
      obtain ⟨rfl, rfl⟩ := hxy'
      exact hxy l (Finset.mem_union_left _ hl) _ (by simpa using h_loc_12021)
  · exact h_arg_2708 f admissible_support_index hL hinj
  · obtain ⟨n, hn⟩ := h_loc_15553 f (h_loc_22099 f hT)
    exact hn ⟨_, hsurj n⟩
  · refine hB ⟨1, 0, one_pos, fun z hz _ _ => ?_⟩
    obtain ⟨x, y, rfl⟩ := exists_nat_pair_of_admissible hz
    rw [he]
    exact_mod_cast Nat.zero_le _

end w_arith.Deduction_1.BinaryValues_1
