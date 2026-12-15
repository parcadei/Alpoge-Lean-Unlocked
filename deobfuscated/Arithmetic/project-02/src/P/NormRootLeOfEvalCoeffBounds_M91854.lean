import P.ModelLiftingPrinciples_M96740

noncomputable section

open Set Filter Topology Metric Polynomial

namespace w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialTopology

variable {k d : ℕ}

private lemma eval_paired_polynomial (u : GaloisEquivariantPlaneData k d) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : PairedCoordinateIndices k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [GaloisEquivariantPlaneData.F, eval_finsetSum]

private lemma norm_root_le_of_eval_coeff_bounds (hk : 0 < k) (u : GaloisEquivariantPlaneData k d) (T Y : ℂ) (h : (u.F T).IsRoot Y) :
    ‖Y‖ ≤ max 1 (‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) := by
  rcases le_or_gt ‖Y‖ 1 with hY | hY
  · exact le_max_of_le_left hY
  refine le_max_of_le_right ?_
  have scaled_root_bound : Y ^ k = T ^ (k + 1) - ∑ p : PairedCoordinateIndices k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
    have := h.eq_zero
    rw [eval_paired_polynomial] at this
    linear_combination this
  have h1 : 1 ≤ ‖Y‖ ^ (k - 1) := one_le_pow₀ hY.le
  have hbound : ‖Y‖ ^ k ≤ (‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ)) * ‖Y‖ ^ (k - 1) := by
    calc ‖Y‖ ^ k = ‖Y ^ k‖ := (norm_pow _ _).symm
      _ ≤ ‖T ^ (k + 1)‖ + ‖∑ p : PairedCoordinateIndices k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ)‖ := by
        rw [scaled_root_bound]; exact norm_sub_le _ _
      _ ≤ ‖T‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (p.1.2 : ℕ) := by
        gcongr
        · rw [norm_pow]
        · refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp [norm_pow]
      _ ≤ ‖T‖ ^ (k + 1) * ‖Y‖ ^ (k - 1) + ∑ p : PairedCoordinateIndices k, ‖u.1 p‖ * ‖T‖ ^ (p.1.1 : ℕ) * ‖Y‖ ^ (k - 1) := by
        gcongr with p
        · exact le_mul_of_one_le_right (by positivity) h1
        · exact hY.le
        · have := (p.1.2).isLt; omega
      _ = _ := by rw [add_mul, Finset.sum_mul]
  have hk' : ‖Y‖ ^ k = ‖Y‖ * ‖Y‖ ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [hk'] at hbound
  exact le_of_mul_le_mul_right hbound (by positivity)

theorem root_projection_closed (hk : 0 < k) :
    IsClosedMap fun z : {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ // (z.1.1.F z.1.2).IsRoot z.2} => z.1.1 := by
  have hcont : Continuous fun z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ => (z.1.1.F z.1.2).eval z.2 := by
    simp only [eval_paired_polynomial]
    fun_prop
  have int_109 : IsClosed {z : (GaloisEquivariantPlaneData k d × ℂ) × ℂ | (z.1.1.F z.1.2).IsRoot z.2} :=
    isClosed_eq hcont continuous_const
  have h_loc_6245 := int_109.isClosedEmbedding_subtypeVal
  refine IsProperMap.isClosedMap (isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun K hK => ?_⟩)
  have hbc : ContinuousOn (fun w : GaloisEquivariantPlaneData k d × ℂ =>
      max 1 (‖w.2‖ ^ (k + 1) + ∑ p : PairedCoordinateIndices k, ‖w.1.1 p‖ * ‖w.2‖ ^ (p.1.1 : ℕ))) K := by
    fun_prop
  obtain ⟨B, hB⟩ := hK.bddAbove_image hbc
  refine (h_loc_6245.isCompact_preimage (hK.prod (isCompact_closedBall (0 : ℂ) B))).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop)) ?_
  rintro ⟨⟨w, Y⟩, hY⟩ hw
  refine ⟨hw, ?_⟩
  simp only [mem_closedBall, dist_zero_right]
  exact (norm_root_le_of_eval_coeff_bounds hk w.1 w.2 Y hY).trans (hB ⟨w, hw, rfl⟩)

end w_arith.PolynomialLinearAlgebra_1.BoxMeasureSpace.PolynomialTopology
