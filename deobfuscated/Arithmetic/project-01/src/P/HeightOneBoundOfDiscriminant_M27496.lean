import P.FiniteRelationWitnesses_M99403

set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain Module

namespace SmoothHypersurfaces_1.EffectiveForm_1

theorem height_one_bound_of_discriminant : primrec_computable_arithmetic_closure → dedekind_domain_arithmetic_condition_2 → substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → uniform_parameter_condition → shafarevich_finiteness_condition_2 := by
  intro _ block_diagonal_adjoint exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh map_tensor_action_1
  obtain ⟨c, cc, hc⟩ := map_tensor_action_1
  refine ⟨fun σ => c σ + 1, Computable.succ.comp cc, fun n d d3 K _ _ S F hF cont_diff_at_smul_fderiv_apply => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have is_compatible_lie_extension := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc (n + d) n (Nat.le_add_right _ _) d (Nat.le_add_left _ _) d3 K _ (map (algebraMap _ K) F) is_compatible_lie_extension
    (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (rel_index_eq_map_mul_ker.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (rel_index_eq_map_mul_ker.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((exists_subst_hom_preserving_constant n _ F).2.2.2.2.2.1 O _).2.2.2.2 cont_diff_at_smul_fderiv_apply⟩
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 is_compatible_lie_extension
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have scaled_corrections_mem_valuation_subring := one_le_mul_of_one_le_of_one_le exists_symplectic_action_with_shift D1
  have b := block_diagonal_adjoint (c (n + d)) 0 (finrank ℚ K) 0 0 _ 0 finrank_pos scaled_corrections_mem_valuation_subring
  refine ⟨g, fun α => ((sh K _).2.1 _ (scaled_corrections_mem_valuation_subring.trans b.1) (hg α)).trans (b.2.2.2.2.2.2.2.2.trans_eq ?_)⟩
  rw [Real.log_mul (one_pos.trans_le exists_symplectic_action_with_shift).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m), SmoothHypersurfaces_1.EffectiveForm_1.cond_1, add_assoc]

end SmoothHypersurfaces_1.EffectiveForm_1
