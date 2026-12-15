module
public import P.JacobianPowMulMemIdealOfVanishing_M51566

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

theorem multivariate_polynomial_identity_19 : polynomial_relation_condition_127 := by
  intro h_mem_816 parabolic_lie_automorphism_exp_of_nilpotent_ad exists_weighted_homogeneous_monic_relation ι _ _ V
  obtain ⟨T, p₁, hT⟩ := parabolic_lie_automorphism_exp_of_nilpotent_ad ι V.dependent V.eqn V.Δ
  obtain ⟨C, p₂, hC⟩ := exists_weighted_homogeneous_monic_relation ι V.dependent V.eqn
  refine ⟨T, C + T * V.Δ.totalDegree, max p₁ p₂, fun p _ hp K _ _ f hf => ?_⟩
  have hmem := hT p (lt_of_le_of_lt (le_max_left _ _) hp) K f (h_mem_816 ι V K f hf)
  obtain ⟨c, h_mem_1902, hc⟩ := hC p (lt_of_le_of_lt (le_max_right _ _) hp) K _ hmem
  refine ⟨c, fun i => ?_, hc⟩
  have h1 : (map (Int.castRingHom K) V.Δ ^ T * f).totalDegree ≤
      T * V.Δ.totalDegree + f.totalDegree := by
    refine (totalDegree_mul _ _).trans (Nat.add_le_add_right ?_ _)
    refine (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ ?_)
    exact Finset.sup_mono (support_map_subset _ _)
  have := h_mem_1902 i
  omega

end w_arith.AbelianHeights_1
