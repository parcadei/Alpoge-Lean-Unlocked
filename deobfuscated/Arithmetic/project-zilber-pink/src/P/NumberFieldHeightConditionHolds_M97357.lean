import P.BinaryFormShearLaws_M99866

noncomputable section
namespace w_arith.ridout_form_condition
open MvPolynomial

private lemma eval_swap_eq_specialization {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    aeval ![Polynomial.X, 1] (rename (Equiv.swap (0 : Fin 2) 1) G) = bivariate_specialization G := by
  rw [bivariate_specialization, aeval_rename]
  congr 2
  funext i
  fin_cases i <;> simp

private lemma rename_swap_involutive {K : Type} [Field K] (G : MvPolynomial (Fin 2) K) :
    rename (Equiv.swap (0 : Fin 2) 1) (rename (Equiv.swap (0 : Fin 2) 1) G) = G := by
  rw [rename_rename]
  have local_valuation_transfer_of_variable_family : ⇑(Equiv.swap (0 : Fin 2) 1) ∘ ⇑(Equiv.swap (0 : Fin 2) 1) = id := by
    funext i
    simp
  rw [local_valuation_transfer_of_variable_family, rename_id_apply]

private lemma homogenize_specialization_eq_swap {K : Type} [Field K] {q : ℕ} {G : MvPolynomial (Fin 2) K}
    (hG : G.IsHomogeneous q) :
    (bivariate_specialization G).homogenize q = rename (Equiv.swap (0 : Fin 2) 1) G :=
  Polynomial.homogenize_eq_of_isHomogeneous (hG.rename_isHomogeneous) (eval_swap_eq_specialization G)

private lemma eval_homogenize_at_infinity {K : Type} [Field K] (p : Polynomial K) (n : ℕ) :
    eval ![1, 0] (p.homogenize n) = p.coeff n := by
  rw [Polynomial.homogenize, map_sum, Finset.sum_eq_single (n, 0)]
  · simp [eval_monomial, Finsupp.prod_fintype]
  · rintro ⟨k, l⟩ exists_compatible_local_transform eva_108
    have hl : l ≠ 0 := by
      rintro rfl
      simp_all
    simp [eval_monomial, Finsupp.prod_fintype, hl]
  · simp

theorem number_field_height_condition_holds_3 : specialization_degree_and_separability := by
  intro K _ _ q G hG hsq hei_103
  have hH := homogenize_specialization_eq_swap hG
  have hc : (bivariate_specialization G).coeff q ≠ 0 := by
    rw [← eval_homogenize_at_infinity, hH]
    rw [eval_bivariate, ← rename_swap_involutive G, eval_rename] at hei_103
    convert hei_103 using 3
    funext i
    fin_cases i <;> simp
  have hne_106 : G ≠ 0 := by
    rintro rfl
    simp [eval_bivariate] at hei_103
  have hle : (bivariate_specialization G).natDegree ≤ q := by
    have h := aeval_natDegree_le (n := 1) G (hG.totalDegree hne_106).le ![1, Polynomial.X]
      (fun i => by fin_cases i <;> simp)
    simpa [bivariate_specialization] using h
  have exists_weighted_homogeneous_monic_relation : (bivariate_specialization G).natDegree = q := le_antisymm hle (Polynomial.le_natDegree_of_ne_zero hc)
  refine ⟨exists_weighted_homogeneous_monic_relation, ?_⟩
  rw [PerfectField.separable_iff_squarefree]
  rintro p ⟨g, hpg⟩
  have eq_zero_of_rat_mul_integral : bivariate_specialization G ≠ 0 := fun h => hc (by simp [h])
  have hp0 : p ≠ 0 := by
    rintro rfl
    simp_all
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp_all
  have hsum : q = p.natDegree + p.natDegree + g.natDegree := by
    rw [← exists_weighted_homogeneous_monic_relation, hpg, Polynomial.natDegree_mul (mul_ne_zero hp0 hp0) hg0, Polynomial.natDegree_mul hp0 hp0]
  have height_bound_prod : G = rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (p.homogenize p.natDegree) *
      rename (Equiv.swap (0 : Fin 2) 1) (g.homogenize g.natDegree) := by
    rw [← map_mul, ← map_mul, ← Polynomial.homogenize_mul _ _ le_rfl le_rfl,
      ← Polynomial.homogenize_mul _ _ Polynomial.natDegree_mul_le le_rfl, ← hsum, ← hpg, hH,
      rename_swap_involutive]
  have hunit := (hsq _ ⟨_, height_bound_prod⟩).map (rename (Equiv.swap (0 : Fin 2) 1))
  rw [rename_swap_involutive] at hunit
  simpa [Polynomial.aeval_homogenize_X_one _ le_rfl] using hunit.map (aeval ![Polynomial.X, (1 : Polynomial K)])

end w_arith.ridout_form_condition
