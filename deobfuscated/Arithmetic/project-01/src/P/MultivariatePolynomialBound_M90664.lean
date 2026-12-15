module
public import P.PolynomialFamilyHypothesis_M62118

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem multivariate_polynomial_bound_15 : polynomial_relation_condition_66 := by
  intro h_loc_20792 𝒞 p _ k _ x g w P hI hP hg eva_108 hw
  by_contra! house_zero_2
  have hpos : ∀ y, 0 < 𝒞.wt y → (x (.inr y)).coeff 0 = 0 :=
    h_loc_20792 𝒞 k (fun l => (x l).coeff 0) (fun G hG => aeval_constant_coeff_eq_zero (hI G hG)) house_zero_2
  rw [P.as_sum, map_sum] at eva_108
  obtain ⟨s, hs, hsne⟩ := Finset.exists_ne_zero_of_sum_ne_zero eva_108
  rw [ev, aeval_monomial] at hsne
  have com_102 : ∀ v ∈ s.support, (x v.1.1).coeff v.1.2 ≠ 0 := fun v wed_100 h0 => hsne <| by
    rw [Finsupp.prod, Finset.prod_eq_zero wed_100 (by rw [h0, zero_pow (Finsupp.mem_support_iff.mp wed_100)]),
      mul_zero]
  have h_loc_17619 : ∀ v ∈ s.support, 𝒞.weighted_norm_mul_le v.1.1 * p ^ v.1.2 = p * v.1.2 := by
    intro v wed_100
    rcases relation_term_cases v with ⟨m | y, rfl⟩ | ⟨m, rfl⟩
    · exact absurd (house_zero_2 m) (com_102 _ wed_100)
    · have hy : 𝒞.wt y = 0 := by
        by_contra h
        exact com_102 _ wed_100 (hpos y (Nat.pos_of_ne_zero h))
      simp [constant_degree_atlas, Cone.weighted_norm_mul_le, hy]
    · simp [cone_relation_term, Cone.weighted_norm_mul_le]
  have hw' : w = p * Finsupp.weight (fun v : RelationTerm 𝒞.depth => v.1.2) s := by
    rw [← hP (mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum,
      Finsupp.sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v wed_100 => ?_
    rw [smul_eq_mul, smul_eq_mul, h_loc_17619 v wed_100, mul_left_comm]
  have hle := (le_weightedTotalDegree _ hs).trans hg
  rcases hw with hdvd | hlt
  · exact hdvd ⟨_, hw'⟩
  · rw [hw'] at hlt
    exact absurd hlt (not_lt.mpr (Nat.mul_le_mul_left p hle))

end w_arith.AbelianHeights_1.ExplicitInequalities_1
