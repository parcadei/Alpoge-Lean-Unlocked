module

public import P.BoundedProjectiveMap_M62262

@[expose] public section

noncomputable section

namespace Corollaries_1.NumberFieldPolynomials_4

open MvPolynomial ProjectiveLineMap ridout_form_condition

variable {F : Type} [Field F]

private theorem nat_degree_specialization_le_total_degree_1 (P : MvPolynomial (Fin 2) F) :
    (exists_nonzero_integer_specialization P).natDegree ≤ P.totalDegree := by
  rw [specialization_eq_sum_support]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (le_trans ?_ (le_totalDegree hm))
  simp [Finsupp.sum_fintype, Fin.sum_univ_two]

private theorem coeff_specialization_eq_zero_or_coeff {n : ℕ} {P : MvPolynomial (Fin 2) F}
    (hP : P.IsHomogeneous n) (k : ℕ) :
    (exists_nonzero_integer_specialization P).coeff k = 0 ∨ ∃ m, (exists_nonzero_integer_specialization P).coeff k = P.coeff m := by
  rw [specialization_eq_sum_support, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases h : ∃ m ∈ P.support, m 0 = k
  · obtain ⟨m, hm, rfl⟩ := h
    refine Or.inr ⟨m, ?_⟩
    rw [Finset.sum_eq_single m (fun m' hm' eva_108 => ite_eq_right fun h0 => eva_108 ?_) (absurd hm),
      ite_eq_left rfl]
    have h1 := hP (mem_support_iff.mp hm)
    have h2 := hP (mem_support_iff.mp hm')
    simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] at h1 h2
    ext i
    fin_cases i <;> simp <;> omega
  · exact Or.inl (Finset.sum_eq_zero fun m hm => ite_eq_right fun h' => h ⟨m, hm, h'.symm⟩)

theorem multivariate_specialization_condition_3 : index_condition_of_homogeneous_specialization := by
  intro g n F _ _ P hP hB
  refine ⟨(nat_degree_specialization_le_total_degree_1 P).trans hB.1, fun k => ?_⟩
  rcases coeff_specialization_eq_zero_or_coeff hP k with h | ⟨m, h⟩
  · rw [h, height_zero]
    exact Nat.cast_nonneg g
  · rw [h]
    exact hB.2 m

end Corollaries_1.NumberFieldPolynomials_4
