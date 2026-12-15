import P.FgAdjoinAndIsTranscendenceBasis_M04482
noncomputable section
namespace w_arith.EffectiveForm_1.PolynomialSubfield
open MvPolynomial IntermediateFieldIndependence_2
open scoped Classical

variable {K : Type} [Field K] [Algebra ℂ K]

theorem value_direct_sum_ge_log_card (DualDerivationBasis : Derivation ℂ K K) (x : Fin 2 → K) (p : MvPolynomial (Fin 2) ℂ) :
    DualDerivationBasis (aeval x p) = aeval x (pderiv 0 p) * DualDerivationBasis (x 0) + aeval x (pderiv 1 p) * DualDerivationBasis (x 1) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add]
    fin_cases n <;> simp <;> ring

theorem pderiv_first_coeff (D : ℕ) (y : ℕ × ℕ → ℂ) :
    cont_diff_and_polynomial_of_linear_generators D (fun m => if m.1 < D then (m.1 + 1) * y (m.1 + 1, m.2) else 0) = pderiv 0 (cont_diff_and_polynomial_of_linear_generators D y) := by
  ext s
  rw [coeff_truncated_bivariate, coeff_pderiv, coeff_truncated_bivariate]
  have h0 : (s + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 0 = s 0 + 1 := by simp
  have h1 : (s + Finsupp.single 0 1 : Fin 2 →₀ ℕ) 1 = s 1 := by simp
  rw [h0, h1]
  split_ifs <;> first | omega | (simp; done) | (push_cast; ring)

theorem pderiv_second_coordinate_expansion (D : ℕ) (y : ℕ × ℕ → ℂ) :
    cont_diff_and_polynomial_of_linear_generators D (fun m => if m.2 < D then (m.2 + 1) * y (m.1, m.2 + 1) else 0) = pderiv 1 (cont_diff_and_polynomial_of_linear_generators D y) := by
  ext s
  rw [coeff_truncated_bivariate, coeff_pderiv, coeff_truncated_bivariate]
  have h0 : (s + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 0 = s 0 := by simp
  have h1 : (s + Finsupp.single 1 1 : Fin 2 →₀ ℕ) 1 = s 1 + 1 := by simp
  rw [h0, h1]
  split_ifs <;> first | omega | (simp; done) | (push_cast; ring)

theorem aeval_pderiv_second_ne_zero (u v : K) (hu : Transcendental ℂ u) {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G)
    (exists_det_difference_representation : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) : aeval ![u, v] (pderiv 1 G) ≠ 0 := by
  have hk : 1 ≤ G.degreeOf 1 := by
    by_contra hk
    have matrix_comparison_of_local_data : G.degreeOf 1 = 0 := by omega
    have hd := degreeOf_rename_of_injective (Equiv.injective ope_100) (p := G) 1
    rw [show ope_100 1 = 0 from rfl, matrix_comparison_of_local_data, ← natDegree_finSuccEquiv] at hd
    have h0 := (exists_det_difference_representation G).2 dvd_rfl
    rw [← aeval_rename_swap, aeval_pair_eq_eval_two, Polynomial.eq_C_of_natDegree_eq_zero hd, Polynomial.eval₂_C] at h0
    have hinj := (algebraicIndependent_unique_type_iff (ι := Fin 1) (x := fun _ : Fin 1 => u)).2 hu
    have hr : (finSuccEquiv ℂ 1 (rename ope_100 G)).coeff 0 = 0 := by
      exact algebraicIndependent_iff_injective_aeval.1 hinj
        (show aeval (fun _ : Fin 1 => u) ((finSuccEquiv ℂ 1 (rename ope_100 G)).coeff 0) =
          aeval (fun _ : Fin 1 => u) 0 from h0.trans (map_zero (aeval fun _ : Fin 1 => u)).symm)
    have hz : finSuccEquiv ℂ 1 (rename ope_100 G) = 0 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd, hr, map_zero]
    have : rename ope_100 G = 0 := (finSuccEquiv ℂ 1).injective (by rw [hz, map_zero])
    exact hG.ne_zero (rename_injective _ (Equiv.injective ope_100) (by rw [this, map_zero]))
  intro h
  have hdvd := (exists_det_difference_representation _).1 h
  obtain ⟨s, hs, hsk⟩ := Finset.exists_mem_eq_sup G.support (Finset.nonempty_of_ne_empty
    (fun he => hG.ne_zero (support_eq_empty.1 he))) (fun m => m 1)
  have h_loc_9945 : s 1 = G.degreeOf 1 := by rw [degreeOf_eq_sup]; exact hsk.symm
  have hle : Finsupp.single (1 : Fin 2) 1 ≤ s := by
    intro j; fin_cases j
    · simp
    · simp <;> omega
  have eva_108 : pderiv 1 G ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin 2) ℂ => p.coeff (s - Finsupp.single 1 1)) h0
    simp only [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    rw [show (0 : MvPolynomial (Fin 2) ℂ).coeff (s - Finsupp.single 1 1) = 0 by simp] at this
    exact (mul_ne_zero (mem_support_iff.1 hs) (Nat.cast_add_one_ne_zero _)) this
  have hlt : (pderiv 1 G).degreeOf 1 ≤ G.degreeOf 1 - 1 := by
    rw [degreeOf_le_iff]
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single 1 1 ∈ G.support := mem_support_iff.2 (left_ne_zero_of_mul hm)
    have := monomial_le_degreeOf 1 hm'
    simp at this
    omega
  have := degree_of_le_of_dvd hdvd eva_108 1
  omega

end w_arith.EffectiveForm_1.PolynomialSubfield
