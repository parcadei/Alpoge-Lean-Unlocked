module
public import P.ModelLiftingPrinciples_M50596

@[expose] public section

namespace w_arith.Deduction_1.SectorPacking_1
open MvPolynomial w_arith.Deduction_1.BinaryValues_1

private lemma theta_index_total_degree (f : BinaryPolynomial_1) (hf : f ≠ 0) : NonvanishingThetaIndex f 1 f.totalDegree := by
  have hw : ∀ m : Fin 2 →₀ ℕ, wt 1 m = ((m.sum fun _ e => e : ℕ) : ℚ) := by
    intro m
    simp [wt, Finsupp.sum_fintype, Fin.sum_univ_two]
  refine ⟨fun m hm => ?_, ?_⟩
  · rw [hw]
    exact_mod_cast le_totalDegree hm
  · obtain ⟨m, hm, he⟩ := Finset.exists_mem_eq_sup f.support (support_nonempty.mpr hf)
      fun s => s.sum fun _ e => e
    exact ⟨m, hm, by rw [hw, totalDegree, he]⟩

theorem polynomial_value_estimate_holds : polynomial_value_estimate_1 := by
  intro residue_pair_value_1 hRoot h_loc_8050 hOdd formHeight_1 hEven f a exists_weighted_homogeneous_monic_relation ha hirr
  have hf : f ≠ 0 := by
    rintro rfl
    simp at exists_weighted_homogeneous_monic_relation
  have htop := theta_index_total_degree f hf
  rcases Nat.eq_zero_or_pos (encard_ge_of_short_vector f 1 f.totalDegree a) with h0 | hpos
  · exact Or.inl (residue_pair_value_1 f a exists_weighted_homogeneous_monic_relation ha h0)
  have hnr : ¬ ((1 : ℚ).num = 1 ∧ ∃ r : ℚ, a ^ (1 : ℚ).den = r) := by
    rintro ⟨-, r, hr⟩
    exact hirr ⟨r, by simpa using hr.symm⟩
  rcases hRoot f 1 f.totalDegree a htop one_pos le_rfl ha hpos hnr with
    h | ⟨h, -⟩ | ⟨-, hμ, stable_subspace_of_commuting_span⟩ | ⟨-, hμ, hk, stable_subspace_of_commuting_span⟩ | ⟨hμ, -⟩
  · exact Or.inl (h_loc_8050 f 1 f.totalDegree a htop one_pos le_rfl ha hpos h)
  · norm_num at h
  · set k := encard_ge_of_short_vector f 1 f.totalDegree a with h_arg_1200
    rw [hμ] at htop h_arg_1200
    exact Or.inl (hOdd f k a htop ha hirr stable_subspace_of_commuting_span hpos h_arg_1200.symm)
  · set k := encard_ge_of_short_vector f 1 f.totalDegree a with h_arg_1200
    rw [hμ] at htop h_arg_1200
    rcases formHeight_1 f k a htop stable_subspace_of_commuting_span hk h_arg_1200.symm with h_loc_5707 | ⟨b, hb⟩
    · exact Or.inr h_loc_5707
    · exact Or.inl (hEven f k a b hirr stable_subspace_of_commuting_span hk hb)
  · have : (f.totalDegree : ℚ) = 2 := hμ
    have : f.totalDegree = 2 := by exact_mod_cast this
    omega

end w_arith.Deduction_1.SectorPacking_1
