import P.ConstantNotMemMaximalIdeal_M52120
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialSubfield
open MvPolynomial IntermediateFieldIndependence_2 IsLocalRing

variable {K : Type} [Field K] [Algebra ℂ K]

theorem degree_of_var_sub_const_le_one (i j : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf j ≤ 1 := by
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp only [degreeOf_C, degreeOf_X]
  split_ifs <;> omega

theorem coeff_zero_var_sub_const (i : Fin 2) (c : ℂ) : (X i - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).coeff 0 = -c := by
  rw [coeff_sub, coeff_C, coeff_X']
  simp

theorem constant_coeff_eq_zero_of_aeval (hP : BivariateEncodingLaws) {u v : K} {D : ℕ}
    (H : ∀ y, aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0 → y (0, 0) = 0) (p : MvPolynomial (Fin 2) ℂ)
    (hp : ∀ j, p.degreeOf j ≤ D) (h0 : aeval ![u, v] p = 0) : p.coeff 0 = 0 := by
  have he := hP.exists_theta_mem_mul_with_smul_identity p D hp
  have := H _ (by rw [he]; exact h0)
  have hz : (Finsupp.equivFunOnFinite.symm ![(0, 0).1, (0, 0).2] : Fin 2 →₀ ℕ) = 0 := by
    ext k; fin_cases k <;> rfl
  simpa only [hz] using this

theorem exists_place_of_relations (hC : Bou_101) (h_loc_13041 : intermediate_field_polynomial_condition_8) (hP : BivariateEncodingLaws) [IsCurveFunctionField ℂ K] (u v : K)
    (D : ℕ) (hu : frobenius_filtration_independence_bound ℂ u < D) (wed_100 : frobenius_filtration_independence_bound ℂ v < D)
    (H : ∀ y, aeval ![u, v] (cont_diff_and_polynomial_of_linear_generators D y) = 0 → y (0, 0) = 0) : ∃ P : Place_1 ℂ K, P.finrank_le_sum_local_contributions 1 u ∧ P.finrank_le_sum_local_contributions 1 v := by
  have H' := constant_coeff_eq_zero_of_aeval hP H
  by_cases hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c
  · obtain ⟨G, hG, exists_det_difference_representation, exists_normalized_moment_derivative, has_matrix_derivative_at_ratio⟩ := exists_irreducible_relation hC h_loc_13041 hP u v hnc
    have hne_106 : G.coeff 0 = 0 := H' G (fun j => by fin_cases j <;> simp <;> omega) ((exists_det_difference_representation G).2 dvd_rfl)
    let A := (Algebra.adjoin ℂ (Set.range ![u, v])).toSubring
    have hmem : ∀ j, ![u, v] j ∈ A := fun j => Algebra.subset_adjoin (Set.mem_range_self j)
    let I : Ideal A := Ideal.span {⟨u, hmem 0⟩, ⟨v, hmem 1⟩}
    have hI : I ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ I := by rw [h]; exact Submodule.mem_top
      obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h1
      have ha : (a : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := a.2
      have hb : (b : K) ∈ Algebra.adjoin ℂ (Set.range ![u, v]) := b.2
      rw [← MvPolynomial.aeval_range] at ha hb
      obtain ⟨skew_adjoint_of_hermitian_contraction, hqa⟩ := ha
      obtain ⟨rational_matrix_bound_of_similitude, hqb⟩ := hb
      have hK := congrArg Subtype.val hab
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_one] at hK
      have hp : aeval ![u, v] (skew_adjoint_of_hermitian_contraction * X 0 + rational_matrix_bound_of_similitude * X 1 - 1) = 0 := by
        simp only [map_sub, map_add, map_mul, aeval_X, map_one]
        have e1 : aeval ![u, v] skew_adjoint_of_hermitian_contraction = a := hqa
        have e2 : aeval ![u, v] rational_matrix_bound_of_similitude = b := hqb
        rw [e1, e2]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        rw [hK, sub_self]
      obtain ⟨r, hr⟩ := (exists_det_difference_representation _).1 hp
      have := congrArg constantCoeff hr
      rw [map_mul, constantCoeff_eq G, hne_106, zero_mul] at this
      simp at this
    obtain ⟨B, hAB, hIB⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
    have hn : ∀ j, ![u, v] j ∈ B.nonunits := fun j => hIB ⟨⟨![u, v] j, hmem j⟩,
      Ideal.subset_span (by fin_cases j <;> simp), rfl⟩
    have eva_108 : B ≠ ⊤ := by
      intro hB
      obtain ⟨j, hj⟩ : ∃ j, ∀ c : ℂ, ![u, v] j ≠ algebraMap ℂ K c := by
        rcases hnc with h | h
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
      rcases (ValuationSubring.mem_nonunits_iff_or (A := B)).1 (hn j) with h | h
      · exact hj 0 (by rw [h, map_zero])
      · exact h (by rw [hB]; exact ValuationSubring.mem_top _)
    let P : Place_1 ℂ K := ⟨B, fun c => hAB (Subalgebra.algebraMap_mem _ c), eva_108⟩
    have has_independent_restrictions : ∀ j, P.finrank_le_sum_local_contributions 1 (![u, v] j) := fun j =>
      local_contribution_of_mem_maximal_ideal hC P ((ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal (A := B)).1 (hn j))
    exact ⟨P, has_independent_restrictions 0, has_independent_restrictions 1⟩
  · push Not at hnc
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hnc
    have hD : 1 ≤ D := by omega
    have hc0 : c = 0 := by
      have := H' (X 0 - MvPolynomial.C c) (fun j => (degree_of_var_sub_const_le_one 0 j c).trans hD) (by simp [hc])
      rw [coeff_zero_var_sub_const] at this; exact neg_eq_zero.1 this
    have has_matrix_derivative_at_ratio : d = 0 := by
      have := H' (X 1 - MvPolynomial.C d) (fun j => (degree_of_var_sub_const_le_one 1 j d).trans hD) (by simp [hd])
      rw [coeff_zero_var_sub_const] at this; exact neg_eq_zero.1 this
    haveI := hC.algebraic_field_condition_1 ℂ K
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place_1 ℂ K))
    refine ⟨P, Or.inl ?_, Or.inl ?_⟩
    · rw [hc, hc0, map_zero]
    · rw [hd, has_matrix_derivative_at_ratio, map_zero]

end w_arith.EffectiveForm_1.PolynomialSubfield
