import P.MatrixSplittingConditions_M91512
import P.PolynomialExpressionBoundMapOfMonomial_M39504
set_option autoImplicit false

namespace ProjectiveVarieties_1.F
open MvPolynomial ProjectiveVarieties_1.F.PolynomialValuation_3

theorem finite_condition_of_proper_reduction_1 : ProperReductionHypotheses → number_field_valuation_condition_189 → intermediate_field_valuation_principle := by
  intro _ polynomial_index_of_pair N n K _ _ O π I exists_monic_division_degree_bound pi cont_diff_at_smul_fderiv_apply st hom s' pr
  have h_loc_21154 : π.1 ≠ 0 := fun z => pi.ne_zero (Subtype.ext z)
  obtain ⟨l, hl⟩ : ∃ l, X l ∉ exists_nsmul_mem_lattice_span (I.comap (map O.subtype) ⊔ Ideal.span {C π}) := not_forall.1 fun h => pr.ne_top ((Ideal.eq_top_iff_one _).2 fun l =>
    (h l l).elim fun e q => ⟨e + 1, by rwa [mul_one, pow_succ]⟩)
  obtain ⟨j₀, h⟩ := polynomial_index_of_pair N n K O π I exists_monic_division_degree_bound pi cont_diff_at_smul_fderiv_apply st hom s' _ ⟨pr, fun f q m l => (q l).imp fun e p => by
      obtain ⟨j, c, a, -, b⟩ := weighted_sum_on_count_fibre hom p (e + m)
      rw [← commute_adjoin_of_commute_pow (isHomogeneous_X_pow l e), b]
      exact add_mem (Submodule.mem_sup_left a) (Submodule.mem_sup_right (Ideal.mem_span_singleton.2 ⟨c, rfl⟩)),
    fun f q l => ⟨0, by rwa [pow_zero, one_mul]⟩, ⟨l, hl⟩, 0, fun _ => 1, fun l => ⟨isHomogeneous_one _ _, by rw [pow_zero, sub_self]; exact zero_mem _,
      fun f q => by rwa [one_mul]⟩⟩ 1
  obtain ⟨P, -, p1, p2⟩ := cont_diff_at_smul_fderiv_apply.integral K (RingHom.id K)
  obtain ⟨g, g1, g2, lift_compatibility_of_intertwining⟩ := exists_integer_basis_of_coeff_bound (pow_ne_zero j₀ h_loc_21154) fun a => bound (l := l) pi hom
    (fun f q => p2 f ((p1 f).2 fun l => ⟨0, by rw [pow_zero, one_mul]; exact (congrArg (· ∈ _) (map_id f)).mp (Ideal.mem_map_of_mem _ q)⟩))
    fun f e j u v => h f _ j u v fun w => hl (pr.mem_of_pow_mem e w)
  exact ⟨g, ⟨g1, g2⟩, fun a q i => ⟨⟨_, lift_compatibility_of_intertwining _ (exists_prime_le_of_derivative_det_not_mem h_loc_21154 hom g1 g2 q) i⟩, Subtype.ext (mul_inv_cancel_left₀ h_loc_21154 _).symm⟩⟩

end ProjectiveVarieties_1.F
