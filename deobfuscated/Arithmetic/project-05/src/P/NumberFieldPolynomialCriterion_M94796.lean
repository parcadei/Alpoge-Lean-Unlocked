module
public import P.ProjectiveImageCriterion_M11438

@[expose] public section

noncomputable section
namespace w_arith.V.ValuationIntegralityCriterion
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module System

theorem log_abs_number_field_discr_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem number_field_polynomial_criterion_2 : polynomial_complexity_condition_6 := by
  intro local_orbit_comparison exists_finsupp_finite_place_exponents frames eventually_uniform_galois_estimate euler S lead hl ε hε
  obtain ⟨k, M, hcov⟩ := local_orbit_comparison S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose ChainMatrixConditions hCf using hG
  obtain ⟨e, H, hH, h_loc_18716, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hcov G
  obtain ⟨c, hc⟩ := exists_finsupp_finite_place_exponents S lead hl
  refine ⟨e, fun d => ∑ j, |ChainMatrixConditions j d| + |c| * d, ?_⟩
  intro F _ _ x v hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_loc_18716, hx⟩
  right
  obtain ⟨j, z, h_loc_9730, h_loc_12673, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x v hyp hn hx
  obtain ⟨a, b, ha, hb, mat_106⟩ := hc F x v hyp hn
  have hfr := hCf j (finrank ℚ F) F rfl x v z hyp hn h_loc_9730 h_loc_12673 hzx a b ha hb
  have com_102 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dif_pos h
  have bounded_field_representation_one : z.val 1 = 1 := by
    rw [com_102 1 z.A.one_mem]
    exact map_one z.φ
  have hy : logHeight (fun i => z.val ((M j).P.x i)) ≤ ∑ b, fib_104 S.β x b := by
    refine eventually_uniform_galois_estimate (S.σ ⊕ S.ν) S.B F S.β x (M j).P.M _ ?_ ?_ ?_
    · simp only [(M j).P.x_zero, bounded_field_representation_one]
    · intro i
      rcases (M j).coordinate_inl_eq_ratio i with h | ⟨l, h⟩
      · left
        simp only [h, bounded_field_representation_one]
      · right
        obtain ⟨hl', hφ⟩ := hzx l
        exact ⟨l, by simp only [h, com_102 _ hl', hφ]⟩
    · intro l hxl
      by_cases hs : ∃ s, S.β (.inl s) = S.β l
      · obtain ⟨s, hs⟩ := hs
        exact ⟨.inl (lead (S.β (.inl s))), (hl s).trans hs, hn.2 s⟩
      · push_neg at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_abs_number_field_discr_nonneg_1 F
  have h1 : ChainMatrixConditions j (finrank ℚ F) ≤ ∑ i, |ChainMatrixConditions i (finrank ℚ F)| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (ChainMatrixConditions i (finrank ℚ F)))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
  have h5 := mul_nonneg h3 hL
  have abv_100 := mul_le_mul_of_nonneg_left hy hε.le
  simp only [rhs]
  nlinarith

end w_arith.V.ValuationIntegralityCriterion
