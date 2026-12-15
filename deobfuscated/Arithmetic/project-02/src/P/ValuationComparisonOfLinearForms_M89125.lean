import P.Jump_M35996
import P.BombieriLangHeightConjectureHolds_M88644
import P.ScaledAevalMemAdjoin_M65572
import P.ValuationCriterionOfAdjoin_M91745
import P.AlgebraicIndependentUpdateInv_M86228
import P.InvariantSiegelFamily_M40294

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition

open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1
open MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1

namespace integral_valuation_condition_holds_2

variable {K : Type} [Field K] [CharZero K] {n : ℕ}

theorem log_jacobian_eq_det_mul_prod_inv_1 (d : Fin n → Derivation ℚ K K) (u : Fin n → K) :
    derivation_height d u = exists_section_derivative_matrix d u * ∏ k, (u k)⁻¹ := by
  unfold derivation_height exists_section_derivative_matrix
  rw [← Matrix.det_transpose (Matrix.of fun i j => d j (u i)), ← Matrix.det_diagonal,
    ← Matrix.det_mul]
  congr 1
  ext a k
  simp [Matrix.mul_diagonal, div_eq_mul_inv]

theorem aeval_mem_of_integral_coeffs {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : rationals_and_tuple_mem_valuation_subring O t)
    (p : MvPolynomial ι ℚ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_ratCast]; exact hO.1 a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO.2 j)

omit [CharZero K] in
theorem integer_aeval_mem_valuation_subring {ι : Type} (O : ValuationSubring K) (t : ι → K) (hO : ∀ j, t j ∈ O)
    (p : MvPolynomial ι ℤ) : aeval t p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem O a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p j hp => rw [map_mul, aeval_X]; exact mul_mem hp (hO j)

theorem derivation_aeval_option (D : Fin n → Derivation ℚ K K) (t : Fin n → K) (h : rational_derivation_coordinate_condition D t)
    (i : Fin n) (p : MvPolynomial (Fin n) ℚ) : D i (aeval t p) = aeval t (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, pderiv_C, map_zero]; exact (D i).map_algebraMap a
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Derivation.leibniz, hp, aeval_X, h i j, Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]

theorem exists_fraction_field_partial_derivations (q : MvPolynomial (Fin n) ℚ) (hq : Prime q) :
    ∃ i, pderiv i q ≠ 0 ∧ degreeOf i q ≠ 0 := by
  have exists_weighted_homogeneous_monic_relation : q.totalDegree ≠ 0 := by
    intro h0
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    apply hq.not_isUnit
    have hc : q.coeff 0 ≠ 0 := by
      intro hc; rw [hc, map_zero] at h0; exact hq.ne_zero h0
    rw [h0]
    exact (isUnit_iff_ne_zero.mpr hc).map C
  obtain ⟨m, hm, i, hi⟩ : ∃ m ∈ q.support, ∃ x, m x ≠ 0 := by
    by_contra eva_108
    push Not at eva_108
    exact exists_weighted_homogeneous_monic_relation ((totalDegree_eq_zero_iff _ q).mpr eva_108)
  refine ⟨i, ?_, ?_⟩
  · intro h0
    have h1 : (pderiv i q).coeff (m - Finsupp.single i 1) = 0 := by rw [h0]; simp
    rw [coeff_pderiv,
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))] at h1
    rcases mul_eq_zero.mp h1 with h | h
    · exact (mem_support_iff.mp hm) h
    · exact absurd h (by positivity)
  · rw [← mem_vars_iff_degreeOf_ne_zero, mem_vars_iff_mem_support]
    exact ⟨m, hm, Finsupp.mem_support_iff.mpr hi⟩

omit [CharZero K] in
theorem two_sided_phase_product_identity (O : ValuationSubring K) (M : Matrix (Fin n) (Fin n) K) (h : ∀ a b, M a b ∈ O) :
    M.det ∈ O := by
  rw [Matrix.det_apply']
  exact sum_mem fun σ _ => mul_mem (intCast_mem O _) (prod_mem fun k _ => h _ _)

theorem scaled_derivation_height_mem (h_loc_18930 : uniform_test_valuation_integrality_condition) (O : ValuationSubring K) (z : Fin n → K)
    (D : Fin n → Derivation ℚ K K) (i : Fin n) (hz : IsTranscendenceBasis ℚ z)
    (hD : rational_derivation_coordinate_condition D z) (ha : is_dominant_coordinate O z i) (u : Fin n → K) : z i * derivation_height D u ∈ O := by
  have hb := fun x => h_loc_18930 K O n z D i hz hD ha x
  unfold derivation_height
  set M := Matrix.of fun a k => D a (u k) / u k with hM
  have dif_105 : z i * M.det = (M.updateRow i (z i • M i)).det := by
    rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
  rw [dif_105]
  apply two_sided_phase_product_identity
  intro a k
  by_cases hai : a = i
  · subst hai
    have h1 := (hb (u k)).1.1
    rw [Derivation.smul_apply, smul_eq_mul, mul_div_assoc] at h1
    simpa [hM] using (O.valuation_le_one_iff _).mp h1
  · rw [Matrix.updateRow_ne hai]
    exact (O.valuation_le_one_iff _).mp ((hb (u k)).2 a hai).1

theorem valuation_comparison_of_linear_forms (hF : polynomial_expansion_condition_2) (D : Fin n → Derivation ℚ K K) (z : Fin n → K)
    (hj : exists_section_derivative_matrix D z ≠ 0) : AlgebraicIndependent ℚ z ∧ ∃ D' : Fin n → Derivation ℚ K K,
      rational_derivation_coordinate_condition D' z ∧ ∀ u, derivation_height D u = derivation_height D' u * exists_section_derivative_matrix D z := by
  obtain ⟨h1, D', h2, h3⟩ := (hF K n D z).2 hj
  refine ⟨h1, D', h2, fun u => ?_⟩
  rw [log_jacobian_eq_det_mul_prod_inv_1, log_jacobian_eq_det_mul_prod_inv_1, h3]
  ring

theorem transcendence_basis_over_adjoin (τ z : Fin n → K) (hB : IsTranscendenceBasis ℚ τ) (hz : AlgebraicIndependent ℚ z) :
    IsTranscendenceBasis ℚ z :=
  hz.isTranscendenceBasis_of_trdeg_le_of_finite hB.cardinalMk_eq_trdeg.ge

theorem valuation_of_polynomial_divisibility (O : ValuationSubring K) (τ : Fin n → K) (q : MvPolynomial (Fin n) ℚ)
    (i : Fin n) (h_mem_1918 : degreeOf i q ≠ 0) (hC : rationals_and_tuple_mem_valuation_subring O τ)
    (hlt : O.valuation (aeval τ q) < 1)
    (hu : ∀ c : MvPolynomial (Fin n) ℚ, ¬ q ∣ c → O.valuation (aeval τ c) = 1) :
    is_dominant_coordinate O (Function.update τ i (aeval τ q)) i := by
  set z := Function.update τ i (aeval τ q) with h_arg_1171
  have h_mem_1253 : ∀ j, z j ∈ O := by
    intro j
    by_cases hj : j = i
    · subst hj; simpa [z] using aeval_mem_of_integral_coeffs O τ hC q
    · simpa [z, hj] using hC.2 j
  have hzi : z i = aeval τ q := by simp [z]
  intro h
  refine ⟨⟨hC.1, h_mem_1253⟩, by rw [hzi]; exact hlt, fun c _ hc => ?_⟩
  set b := c.modMonomial (Finsupp.single i 1) with h_arg_12842
  set a := c.divMonomial (Finsupp.single i 1) with h_loc_17518
  have hcab : c = X i * a + b := (divMonomial_add_modMonomial_single c i).symm
  have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h0 => hc (X_dvd_iff_modMonomial_eq_zero.mpr h0)
  have pri_105 : ∀ m ∈ b.support, m i = 0 := by
    intro m hm
    by_contra hmi
    apply mem_support_iff.mp hm
    exact coeff_modMonomial_of_le c (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hmi))
  have hbz : aeval z b = aeval τ (map (algebraMap ℤ ℚ) b) := by
    rw [aeval_map_algebraMap, aeval_def, aeval_def]
    apply eval₂_congr
    intro j m hj hm
    have hji : j ≠ i := by
      rintro rfl
      exact (Finsupp.mem_support_iff.mp hj) (pri_105 m (mem_support_iff.mpr hm))
    simp [z, hji]
  have h_loc_9963 : ¬ q ∣ map (algebraMap ℤ ℚ) b := by
    rintro ⟨r, hr⟩
    have hbq : map (algebraMap ℤ ℚ) b ≠ 0 := by
      intro h0
      apply analytic_polynomial_condition_of_special_linear
      exact map_injective _ (algebraMap ℤ ℚ).injective_int (h0.trans (map_zero _).symm)
    have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hbq hr
    have tan_101 : q ≠ 0 := by rintro rfl; rw [zero_mul] at hr; exact hbq hr
    have h1 := degreeOf_mul_eq (n := i) tan_101 hr0
    rw [← hr] at h1
    have h2 : degreeOf i (map (algebraMap ℤ ℚ) b) = 0 := by
      rw [degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      exact (pri_105 m (support_map_subset _ _ hm)).le
    omega
  have hvb : O.valuation (aeval z b) = 1 := by rw [hbz]; exact hu _ h_loc_9963
  have hva : O.valuation (aeval z (X i * a)) < 1 := by
    rw [map_mul, aeval_X, map_mul]
    have harnack_imaginary_part := (O.valuation_le_one_iff _).mpr (integer_aeval_mem_valuation_subring O z h_mem_1253 a)
    calc _ ≤ O.valuation (z i) * 1 := mul_le_mul' le_rfl harnack_imaginary_part
      _ < 1 := by rw [mul_one, hzi]; exact hlt
  rw [hcab, map_add, Valuation.map_add_eq_of_lt_right _ (by rw [hvb]; exact hva)]
  exact hvb

end integral_valuation_condition_holds_2

theorem integral_valuation_condition_holds_2 : integral_valuation_condition_5 := by
  intro hAD h_loc_18930 hF d X O
  have hτ : AlgebraicIndependent ℚ X.τ := X.basis.1
  have h_loc_16134 : rational_derivation_coordinate_condition (⇑X.D) X.τ := X.dual
  constructor
  · intro q hq hC hlt hu
    obtain ⟨i, hpi, hdi⟩ := integral_valuation_condition_holds_2.exists_fraction_field_partial_derivations q hq
    set z := Function.update X.τ i (aeval X.τ q) with h_arg_1171
    have h_loc_2086 : exists_section_derivative_matrix (⇑X.D) z = aeval X.τ (pderiv i q) := by
      rw [(hF X.K X.n X.D X.τ).1 h_loc_16134 i _, integral_valuation_condition_holds_2.derivation_aeval_option _ _ h_loc_16134]
    have h_ne_zero_968 : exists_section_derivative_matrix (⇑X.D) z ≠ 0 := by
      rw [h_loc_2086]; intro h0; exact hpi (hτ (h0.trans (map_zero _).symm))
    obtain ⟨hzi, D', hD', hrel⟩ := integral_valuation_condition_holds_2.valuation_comparison_of_linear_forms hF _ z h_ne_zero_968
    have denominator_mul_height_le_prod := integral_valuation_condition_holds_2.transcendence_basis_over_adjoin X.τ z X.basis hzi
    have h_loc_23366 := integral_valuation_condition_holds_2.valuation_of_polynomial_divisibility O X.τ q i hdi hC hlt hu
    have h_loc_22856 : z i = aeval X.τ q := by simp [z]
    have h_loc_8439 : z i ≠ 0 := by
      rw [h_loc_22856]; intro h0; exact hq.ne_zero (hτ (h0.trans (map_zero _).symm))
    refine ⟨hAD X.K O X.n z i h_loc_8439 h_loc_23366, fun u => ?_⟩
    have hmem := integral_valuation_condition_holds_2.scaled_derivation_height_mem h_loc_18930 O z D' i denominator_mul_height_le_prod hD' h_loc_23366 u
    rw [hrel u, h_loc_2086, ← h_loc_22856, ← mul_assoc]
    exact mul_mem hmem (integral_valuation_condition_holds_2.aeval_mem_of_integral_coeffs O X.τ hC _)
  · intro l hl
    set z := Function.update X.τ l (X.τ l)⁻¹ with h_arg_1171
    have h_loc_16258 : X.τ l ≠ 0 := hτ.ne_zero l
    have h_le_1280 : z l = (X.τ l)⁻¹ := by simp [z]
    have h_loc_2086 : exists_section_derivative_matrix (⇑X.D) z = -(z l) ^ 2 := by
      rw [(hF X.K X.n X.D X.τ).1 h_loc_16134 l _, Derivation.leibniz_inv, h_loc_16134 l l, h_le_1280]
      simp
    have h_loc_8439 : z l ≠ 0 := by rw [h_le_1280]; exact inv_ne_zero h_loc_16258
    have h_ne_zero_968 : exists_section_derivative_matrix (⇑X.D) z ≠ 0 := by rw [h_loc_2086]; simp [h_loc_8439]
    obtain ⟨hzi, D', hD', hrel⟩ := integral_valuation_condition_holds_2.valuation_comparison_of_linear_forms hF _ z h_ne_zero_968
    have denominator_mul_height_le_prod := integral_valuation_condition_holds_2.transcendence_basis_over_adjoin X.τ z X.basis hzi
    refine ⟨hAD X.K O X.n z l h_loc_8439 hl, fun u => ?_⟩
    have hmem := integral_valuation_condition_holds_2.scaled_derivation_height_mem h_loc_18930 O z D' l denominator_mul_height_le_prod hD' hl u
    have h_mem_1253 : z l ∈ O := (hl 0).1.2 l
    rw [hrel u, h_loc_2086]
    have he : derivation_height (fun a => D' a) u * -z l ^ 2 = (z l * derivation_height D' u) * (-(z l)) := by
      ring
    rw [he]
    exact mul_mem hmem (O.neg_mem _ h_mem_1253)

end w_arith.PolynomialLinearAlgebra_1.residue_model_polynomial_vector_condition
