module
public import P.PlaneInterpolationBound_M82382
public import P.ValuationFieldIdentity_M24245

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]

omit [IsAlgClosed k] [Mie_100 k L] in
private theorem aeval_aeval_eq_aeval_eval (x : L) (c : k[X]) (p : k[X][Y]) :
    aevalAeval x (aeval x c) p = aeval x (p.eval c) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, eval_add, map_add, hp, hq]
  | monomial n q => simp [← C_mul_X_pow_eq_monomial]

private theorem lt_exp_neg_one_of_lt_one_of_ne {v : ℤᵐ⁰} (h1 : v < 1) (h2 : v ≠ WithZero.exp (-1)) :
    v < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · exact zero_lt_iff.2 WithZero.exp_ne_zero
  rw [← WithZero.exp_log h0] at h1 h2 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [WithZero.exp_lt_exp]
  have : WithZero.log v ≠ -1 := fun e => h2 (by rw [e])
  omega

private theorem mul_exp_neg_one_lt_of_lt_one {v : ℤᵐ⁰} (h1 : v < 1) : v * WithZero.exp (-1) < WithZero.exp (-1) := by
  rcases eq_or_ne v 0 with rfl | h0
  · simp
  rw [← WithZero.exp_log h0] at h1 ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h1
  rw [← WithZero.exp_add, WithZero.exp_lt_exp]
  omega

theorem PlaneFunctionFieldPresentation.plane_valuation_separation_criterion {x y : L} {G : k[X][Y]} (h : PlaneFunctionFieldPresentation x y G)
    (P : PadicComplexValuation k L) {a b : k} (hx : P.valuation_pow_degree_le_of_total_degree_le (x - algebraMap k L a) = 1)
    (hy : P.1 (y - algebraMap k L b) < 1)
    (hsep : ∀ Q : PadicComplexValuation k L, Q.1 (x - algebraMap k L a) < 1 → Q.1 (y - algebraMap k L b) < 1 → Q = P) :
    iterated_derivative_bound x y G P := by
  have hx0 : x - algebraMap k L a ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hx
  have hxv : P.1 (x - algebraMap k L a) = WithZero.exp (-1) := by rw [P.valuation_eq_exp_neg_valuation_exponent hx0, hx]
  have h_lt_943 : P.1 (x - algebraMap k L a) < 1 := by
    rw [hxv, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have h_le_8727 : P.1 x ≤ 1 := valuation_le_one_of_close_constant P h_lt_943
  refine ⟨h_le_8727, (bivariate_evaluation_valuation_le_one P h_le_8727 (valuation_le_one_of_close_constant P hy) _).eq_of_not_lt fun hlt => ?_⟩
  have hconst : ∀ {z : L} {c : k}, P.1 z < 1 → P.1 (z - algebraMap k L c) < 1 → c = 0 :=
    fun {z c} hz bounded_integral_weighted_coeff => by
      by_contra hc
      have := P.1.map_sub_lt hz bounded_integral_weighted_coeff
      rw [sub_sub_cancel, P.2.2 c hc] at this
      exact lt_irrefl _ this
  obtain ⟨la, hla⟩ : ∃ la : k, P.1 (y - (algebraMap k L b + algebraMap k L la *
      (x - algebraMap k L a))) = WithZero.exp (-1) := by
    by_cases h1 : P.1 (y - algebraMap k L b) = WithZero.exp (-1)
    · exact ⟨0, by simpa using h1⟩
    · refine ⟨1, ?_⟩
      rw [map_one, one_mul, ← sub_sub,
        Valuation.map_sub_eq_of_lt_right _ (hxv ▸ lt_exp_neg_one_of_lt_one_of_ne hy h1), hxv]
  set c : k[X] := C b + C la * (X - C a) with hc
  have hcx : aeval x c = algebraMap k L b + algebraMap k L la * (x - algebraMap k L a) := by
    simp [hc]
  rw [← hcx] at hla
  set u := y - aeval x c with hu
  have h_loc_11950 : P.valuation_pow_degree_le_of_total_degree_le u = 1 := by simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hla]
  have hcb : P.1 (aeval x c - algebraMap k L b) < 1 := by
    rw [hcx, add_sub_cancel_left, map_mul]
    exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 P la)).trans_lt h_lt_943
  obtain ⟨r, hr⟩ := binomExpansion (G.map (C : k[X] →+* k[X][Y])) (C c) (Y - C c)
  rw [add_sub_cancel, eval_map, eval₂_C_X, derivative_map, eval_map, eval_map, eval₂_hom,
    eval₂_hom] at hr
  have e1 := congrArg (aevalAeval x y) hr
  simp only [map_add, map_mul, map_sub, map_pow, aevalAeval_C, aevalAeval_Y, h.aeval_eq_zero] at e1
  rw [← hu] at e1
  have hg' : P.1 (aeval x ((derivative G).eval c)) < 1 := by
    have := bivariate_eval_congr_mod_maximal_ideal P h_lt_943 hcb (derivative G)
    have h0 := hconst hlt (bivariate_eval_congr_mod_maximal_ideal P h_lt_943 hy (derivative G))
    rwa [h0, aeval_aeval_eq_aeval_eval, map_zero, sub_zero] at this
  have h_loc_18716 : P.1 (aeval x (G.eval c)) < WithZero.exp (-1) := by
    have : aeval x (G.eval c) = -(aeval x ((derivative G).eval c) * u + aevalAeval x y r * u ^ 2) := by
      linear_combination -e1
    rw [this, Valuation.map_neg]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, hla]
      exact mul_exp_neg_one_lt_of_lt_one hg'
    · rw [map_mul, map_pow, hla]
      refine (mul_le_of_le_one_left' (bivariate_evaluation_valuation_le_one P h_le_8727 (valuation_le_one_of_close_constant P hy) r)).trans_lt ?_
      rw [← WithZero.exp_nsmul, WithZero.exp_lt_exp]; norm_num
  have hK : k⟮x⟯ ≠ ⊥ := fun e =>
    (transcendental_iff_not_mem_range.1 h.transcendental) (IntermediateField.mem_bot.1 (adjoin_simple_eq_bot_iff.1 e))
  have : Mie_100 k k⟮x⟯ := Mie_100.fg_adjoin_and_is_transcendence_basis _ hK
  have := h.finite_dimensional_of_algebraic_subextension
  let m : DifferentialLieComparison k k⟮x⟯ k L := DifferentialLieComparison.polynomial_expression_bound_map_of_monomials k⟮x⟯.val
  have hxm : m.φ (AdjoinSimple.gen k x - algebraMap k _ a) = x - algebraMap k L a := by
    simp [m, DifferentialLieComparison.polynomial_expression_bound_map_of_monomials]
  have hQ : ∀ Q : PadicComplexValuation k L, m.exists_residue_specialization Q = m.exists_residue_specialization P → Q ≠ P → Q.valuation_pow_degree_le_of_total_degree_le u = 0 := fun Q hQP eva_108 => by
    have hQx : Q.1 (x - algebraMap k L a) < 1 := by
      rw [← hxm, valuation_map_lt_one_iff, hQP, ← valuation_map_lt_one_iff, hxm]; exact h_lt_943
    have h_ne_zero_775 : Q.1 y ≤ 1 := valuation_le_one_of_monic Q h.monic h.aeval_eq_zero (valuation_le_one_of_close_constant Q hQx)
    have h_loc_24738 : Q.1 (y - algebraMap k L b) = 1 :=
      (Q.1.map_sub_le h_ne_zero_775 (valuation_algebra_map_le_one_3 Q b)).antisymm (not_lt.1 fun hl => eva_108 (hsep Q hQx hl))
    have h_lt_971 : Q.1 (aeval x c - algebraMap k L b) < 1 := by
      rw [hcx, add_sub_cancel_left, map_mul]
      exact (mul_le_of_le_one_left' (valuation_algebra_map_le_one_3 Q la)).trans_lt hQx
    have : Q.1 u = 1 := by
      rw [hu, show y - aeval x c = (y - algebraMap k L b) - (aeval x c - algebraMap k L b) by ring,
        Valuation.map_sub_eq_of_lt_left _ (by rw [h_loc_24738]; exact h_lt_971), h_loc_24738]
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, this]
  have hsum := valuation_exponent_sum_over_extensions m (m.exists_residue_specialization P) u
  rw [Finset.sum_eq_single P (fun Q h_monic_31 eva_108 => hQ Q ((m.exists_finite_field_parameters _).mem_toFinset.1 h_monic_31) eva_108)
    (fun hP => absurd ((m.exists_finite_field_parameters _).mem_toFinset.2 rfl) hP), h_loc_11950] at hsum
  have he : m.e P = 1 := by
    have := m.subgroup_invariant_map_injective P (AdjoinSimple.gen k x - algebraMap k _ a)
    rw [hxm, hx] at this
    exact Int.eq_one_of_mul_eq_one_right (m.ramification_index_pos P).le this.symm
  have hnm : P.valuation_pow_degree_le_of_total_degree_le (m.φ (m.sum_sq_norm_inner_matrix_mul_vec_eq u)) = 1 := by rw [m.subgroup_invariant_map_injective, he, hsum, one_mul]
  have hiu : IsIntegral k⟮x⟯ u := Algebra.IsIntegral.isIntegral u
  have hu' : u = y - algebraMap k⟮x⟯ L (aeval (AdjoinSimple.gen k x) c) := by
    rw [hu, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  have com_102 : m.φ (m.sum_sq_norm_inner_matrix_mul_vec_eq u) = ((-1) ^ (minpoly k⟮x⟯ u).natDegree * aeval x (G.eval c)) ^
      finrank k⟮x⟯⟮u⟯ L := by
    have h_loc_16179 : algebraMap k⟮x⟯ L ((minpoly k⟮x⟯ u).coeff 0) = aeval x (G.eval c) := by
      rw [hu', minpoly.sub_algebraMap, coeff_zero_eq_eval_zero, eval_comp, h.monic_relation_over_simple_extension]
      simp only [eval_add, eval_X, eval_C, zero_add]
      rw [← coe_aeval_eq_eval, ← aeval_algebraMap_apply, ← aeval_algebraMap_apply,
        AdjoinSimple.algebraMap_gen, aeval_adjoin_generator, aeval_aeval_eq_aeval_eval]
    change algebraMap k⟮x⟯ L (Algebra.norm k⟮x⟯ u) = _
    rw [Algebra.norm_eq_norm_adjoin, ← adjoin.powerBasis_gen hiu,
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, adjoin.powerBasis_gen, minpoly_gen,
      adjoin.powerBasis_dim, map_pow, map_mul, map_pow, map_neg, map_one, h_loc_16179]
  have eva_108 : m.φ (m.sum_sq_norm_inner_matrix_mul_vec_eq u) ≠ 0 := fun e => by simp [e, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hnm
  have h1 := P.valuation_eq_exp_neg_valuation_exponent eva_108
  rw [hnm, com_102, map_pow, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul] at h1
  rcases Nat.eq_zero_or_pos (finrank k⟮x⟯⟮u⟯ L) with h0 | h0
  · rw [h0, pow_zero] at h1
    simpa using congrArg WithZero.log h1
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt h0
    have hv1 : P.1 (aeval x (G.eval c)) ≤ 1 := h_loc_18716.le.trans (by
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]; norm_num)
    rw [hn, zero_add, pow_succ] at h1
    exact lt_irrefl _ (h1 ▸ (mul_le_of_le_one_left' (pow_le_one' hv1 n)).trans_lt h_loc_18716)

end w_arith.scalar_extension_condition_1
