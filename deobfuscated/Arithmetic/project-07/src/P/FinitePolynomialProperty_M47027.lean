module
public import P.ModelLiftingPrinciples_M50596

@[expose] public section

namespace w_arith.Deduction_1.SectorPacking_1
open w_arith.Deduction_1.BinaryValues_1

private theorem shear_mem_rational_pair_locus {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ rational_pair_locus α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

theorem finite_polynomial_property_1 : polynomial_value_condition := by
  intro h_arg_10911 h_arg_6173 h_arg_4676 f α hP
  by_contra exists_weighted_homogeneous_monic_relation
  have h3 : 3 ≤ f.totalDegree := by omega
  have hα : 0 < α := hP.1
  have hinj := hP.2.injOn
  obtain ⟨L, n₀, hL⟩ := h_arg_4676 f α hP (h_arg_6173 f α hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / α)
  have h_loc_15038 : 1 ≤ (k : ℝ) * α := (div_le_iff₀ hα).1 hk
  choose g h_mem_12 h_loc_6259 using fun m : ℕ => hP.2.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := h_arg_10911
    (L.image (fun l => (l.1 - Polynomial.C (k : ℚ) * l.2, l.2)) ∪
      (Finset.range n₀).image fun m =>
        (Polynomial.C (((g m).1 : ℚ) - k * (g m).2), Polynomial.C ((g m).2 : ℚ)))
  have h_loc_2611 : ((x : ℤ) + k * y, (y : ℤ)) ∈ {z : ℤ × ℤ | ((z.1 : ℚ), (z.2 : ℚ)) ∈ rational_pair_locus α} :=
    shear_mem_rational_pair_locus hα h_loc_15038 x y
  obtain ⟨n, hn⟩ := hP.2.mapsTo h_loc_2611
  by_cases hlt : n < n₀
  · have hg : g n = ((x : ℤ) + k * y, (y : ℤ)) :=
      hinj (h_mem_12 n) h_loc_2611 (by rw [h_loc_6259 n, hn])
    refine hxy _ (Finset.mem_union_right _ (Finset.mem_image.2
      ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0 ?_
    simp only [Polynomial.eval_C, hg]
    push_cast
    ring_nf
  · obtain ⟨l, hl, z, hz, com_102, h_loc_12021⟩ := hL n (not_lt.1 hlt)
    have h_lt_49 : z = ((x : ℤ) + k * y, (y : ℤ)) := hinj hz h_loc_2611 (by rw [com_102, hn])
    subst h_lt_49
    simp only [Prod.mk.injEq] at h_loc_12021
    refine hxy _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨l, hl, rfl⟩)) n ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, h_loc_12021.1, h_loc_12021.2]
    push_cast
    ring_nf

end w_arith.Deduction_1.SectorPacking_1
