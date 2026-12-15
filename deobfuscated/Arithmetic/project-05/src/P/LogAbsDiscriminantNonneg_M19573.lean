import P.ExplicitInequalities_M68327

noncomputable section
namespace w_arith.witt_homogeneous_certificate
open NumberFieldPolynomials_2 AbcStatement_1 NumberField Height MvPolynomial Module V V.ValuationIntegralityCriterion System

private theorem log_abs_discriminant_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr F| := Int.one_le_abs (discr_ne_zero (K := F))
  exact_mod_cast h

theorem number_field_multivariate_estimate : good_specialization_for_leading_assignments := by
  intro local_orbit_comparison exists_finsupp_finite_place_exponents eventually_uniform_galois_estimate euler 𝒟 a b frames S Λ ε hε lead hl
  obtain ⟨k, M, hcov⟩ := local_orbit_comparison S lead hl
  choose G hG using fun j => frames S lead (M j) ε hε
  choose ChainMatrixConditions hCf using hG
  obtain ⟨e, H, hH, h_loc_18716, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := hcov G
  obtain ⟨c, hc⟩ := exists_finsupp_finite_place_exponents S Λ lead hl
  classical
  refine ⟨e, fun d => if hd : d ∈ 𝒟 then ∑ j, |ChainMatrixConditions j d hd| + |c| * d else 0, ?_⟩
  intro F _ _ x v exists_weighted_homogeneous_monic_relation hΛ hyp hn
  by_cases hx : aeval (x ∘ Sum.inl) H = 0
  · exact Or.inl ⟨H, hH, h_loc_18716, hx⟩
  right
  obtain ⟨j, z, h_loc_9730, h_loc_12673, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x v hyp hn hx
  obtain ⟨α, γ, hα, hγ, mat_106⟩ := hc F x v hΛ hyp hn
  have hfr := hCf j (finrank ℚ F) exists_weighted_homogeneous_monic_relation F rfl x v z hyp hn h_loc_9730 h_loc_12673 hzx α γ hα hγ
  have com_102 : ∀ (y : (M j).P.K) (h : y ∈ z.A), z.val y = z.φ ⟨y, h⟩ := fun y h => dite_eq_left h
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
      · push Not at hs
        exact absurd (euler S F x v hyp l hs) hxl
  have hL := log_abs_discriminant_nonneg F
  have hbL : 1 ≤ 1 + (b : ℝ) * Real.log |(discr F : ℝ)| := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) b) hL
    linarith
  have h1 : ChainMatrixConditions j (finrank ℚ F) exists_weighted_homogeneous_monic_relation ≤ ∑ i, |ChainMatrixConditions i (finrank ℚ F) exists_weighted_homogeneous_monic_relation| :=
    (le_abs_self _).trans (Finset.single_le_sum (fun i _ => abs_nonneg (ChainMatrixConditions i (finrank ℚ F) exists_weighted_homogeneous_monic_relation))
      (Finset.mem_univ j))
  have h2 : c * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)
  have h3 : 0 ≤ |c| * (finrank ℚ F : ℝ) := mul_nonneg (abs_nonneg c) (Nat.cast_nonneg _)
  have h4 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + b * Real.log |(discr F : ℝ)|)
  have h5 : |c| * (finrank ℚ F : ℝ) ≤ |c| * (finrank ℚ F : ℝ) * (1 + b * Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h3 hbL
  have abv_100 := mul_le_mul_of_nonneg_left hy hε.le
  beta_reduce at hfr ⊢
  rw [dite_eq_left exists_weighted_homogeneous_monic_relation]
  nlinarith

end w_arith.witt_homogeneous_certificate
