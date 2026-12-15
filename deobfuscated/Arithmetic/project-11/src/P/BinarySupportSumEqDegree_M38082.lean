import P.DegreeGrowthBound_M10391

section

noncomputable section
namespace ExplicitBounds_1.PolynomialGrowthBounds
open w_arith w_arith.Roth_1 MvPolynomial

def bivariate_specialization_1 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem dehomogenize_eval (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (bivariate_specialization_1 F).eval t = exists_partial_specialization_lift F t 1 := by
  unfold bivariate_specialization_1 exists_partial_specialization_lift
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem binary_support_sum_eq_degree {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem dehomogenize_degree_le {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (bivariate_specialization_1 F).natDegree ≤ d := by
  unfold bivariate_specialization_1
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := binary_support_sum_eq_degree hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem dehomogenize_coeff {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (bivariate_specialization_1 F).coeff (m 0) = F.coeff m := by
  unfold bivariate_specialization_1
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' eva_108
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply eva_108
      have h1 := binary_support_sum_eq_degree hF hm
      have h2 := binary_support_sum_eq_degree hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem bivariate_specialization_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : bivariate_specialization_1 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := dehomogenize_coeff hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem exists_negative_specialization_ne_zero {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : ridout_form_condition d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ exists_partial_specialization_lift F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra szp_100
  push_neg at szp_100
  apply bivariate_specialization_ne_zero hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (bivariate_specialization_1 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [dehomogenize_eval]
    have := szp_100 ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (dehomogenize_degree_le hF.1)

end ExplicitBounds_1.PolynomialGrowthBounds
