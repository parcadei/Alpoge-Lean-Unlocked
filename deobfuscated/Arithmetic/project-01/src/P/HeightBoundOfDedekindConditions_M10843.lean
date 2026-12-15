import P.PolynomialSizeBounds_M82975
set_option autoImplicit false

open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces_1

theorem height_bound_of_dedekind_conditions : substitution_and_coefficient_derivation_laws → polynomial_size_local_condition → polynomial_size_dedekind_prime_condition → ideal_parameter_bound → shafarevich_finiteness_condition_2 := by
  intro exists_subst_hom_preserving_constant rel_index_eq_map_mul_ker sh map_tensor_action_1 n d r d3
  obtain ⟨c, hc⟩ := map_tensor_action_1 n d r d3
  refine ⟨r * c, fun K _ _ rk S F hF cont_diff_at_smul_fderiv_apply => ?_⟩
  have n0 : ∀ v ∈ S, Ideal.absNorm v.asIdeal ≠ 0 := fun v _ h => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)
  have is_compatible_lie_extension := Finset.prod_pos fun v m => Nat.pos_of_ne_zero (n0 v m)
  obtain ⟨g, hg⟩ := hc K rk _ (map (algebraMap _ K) F) is_compatible_lie_extension (hF.map _) fun O o => by
    have m : ∀ x : (S : Set (HeightOneSpectrum (𝓞 K))).integer K, algebraMap _ K x ∈ O := fun x => by
      rcases (rel_index_eq_map_mul_ker.2 K).1 O with rfl | ⟨v, rfl⟩
      · exact ValuationSubring.mem_top _
      · exact x.2 v fun h => (rel_index_eq_map_mul_ker.2 K).2 S v h o
    exact ⟨map ((algebraMap _ K).codRestrict O m) F, map_map _ _ F, ((exists_subst_hom_preserving_constant n _ F).2.2.2.2.2.1 O _).2.2.2.2 cont_diff_at_smul_fderiv_apply⟩
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ (∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) := Nat.one_le_cast.2 is_compatible_lie_extension
  have D1 : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have scaled_corrections_mem_valuation_subring := one_le_pow₀ (n := c) (one_le_mul_of_one_le_of_one_le exists_symplectic_action_with_shift D1)
  have c1 : (0 : ℝ) < c + 1 := by positivity
  refine ⟨g, fun α => ((sh K _).2.1 ((c + 1) * _) (one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left c.cast_nonneg) scaled_corrections_mem_valuation_subring) ⟨(hg α).1, fun ι => ((hg α).2 ι).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans scaled_corrections_mem_valuation_subring))⟩).trans ?_⟩
  rw [rk, mul_assoc, Real.log_mul c1.ne' (one_pos.trans_le scaled_corrections_mem_valuation_subring).ne', Real.log_pow, Real.log_mul (one_pos.trans_le exists_symplectic_action_with_shift).ne' (one_pos.trans_le D1).ne', Nat.cast_prod,
    Real.log_prod fun v m => Nat.cast_ne_zero.2 (n0 v m)]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos c1]) r.cast_nonneg

end SmoothHypersurfaces_1
