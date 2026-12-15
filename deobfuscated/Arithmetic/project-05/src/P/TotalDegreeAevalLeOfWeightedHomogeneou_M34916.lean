import P.SpecializedRootHeightBound_M67267

noncomputable section
namespace w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
open MvPolynomial

namespace reduced_equations_degree_bound_1

theorem total_degree_aeval_le_of_weighted_homogeneous {σ ι R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (g : σ → MvPolynomial ι A) (hg : ∀ i, (g i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (hg i))

end reduced_equations_degree_bound_1

theorem reduced_equations_degree_bound : reduced_equations_degree_bound_1 := by
  intro κ τ F _ _ _ _ _ c z n S s r e hD i
  refine (reduced_equations_degree_bound_1.total_degree_aeval_le_of_weighted_homogeneous _ (fun l => ?_) _).trans
    (S.small _ ((hD (e i).1).mpr (e i).2)).2.1
  rcases l with k | t
  · simp [totalDegree_C]
  · by_cases h : t = s
    · simp [h]
    · simp [h, totalDegree_X]

end w_arith.witt_homogeneous_certificate.ideal_sheaf_locus_condition
