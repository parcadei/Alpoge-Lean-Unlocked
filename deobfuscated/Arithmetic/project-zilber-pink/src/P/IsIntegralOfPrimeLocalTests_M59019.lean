import P.CutOutInWeight_M59887
import P.PolynomialExpressionBoundMapOfMonomial_M36673

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
open Matrix MvPolynomial finite_scale_index.RationalBoxApproximation
open finite_scale_index.analytic_on_complex_ball (local_parameter)

theorem isi_100 : matrix_descent_of_integrality := fun lv ho nu D M κ _ θ 𝒯 _ _ bs Λ w ⟨le, group_action_of_lie_data⟩ => by
  classical
  obtain ⟨k, com_109, transform_polynomial_pair⟩ := bs.full
  have K := (nu D).2 (D.norm_kronecker_eq_mul M) fun _ v => mem_unit_bound_of_transformation lv (algebraic_adjoin_of_dimension_gap lv v)
  have := Fintype.ofFinite (D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M))
  refine ⟨w * Fintype.card (D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)), fun ι _ u h => ?_⟩
  let sl := fun i (γ : D.norm_kronecker_eq_mul M) => differential_continuity_condition.ClosedProjectiveEmbedding.mul_le_small_rpow (fun γ : D.norm_kronecker_eq_mul M => arithmeticAction_1 γ.1) (fun γ => D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D γ.1)) w (u i) γ
  have s1 : ∀ i γ δ, ∀ y ∈ D.X, sl i γ (arithmeticAction_1 δ.1 y) = D.automorphy_factor_pow_ne_zero_and_continuous (local_parameter D δ.1) y ^ w * sl i (γ * δ) y := fun i γ δ y v => by
    simp only [sl, differential_continuity_condition.ClosedProjectiveEmbedding.mul_le_small_rpow]
    rw [(K.mul γ δ y v).1, (K.mul γ δ y v).2, mul_pow, ← mul_div_assoc, mul_comm (D.automorphy_factor_pow_ne_zero_and_continuous _ y ^ _),
      mul_div_mul_right _ _ (pow_ne_zero _ (K.derivation_criterion_of_generators δ v))]
  have s0 : ∀ i (s : D.norm_kronecker_eq_mul M), s.1 ∈ Λ → ∀ y ∈ D.X, sl i s y = u i y := fun i s t y v =>
    (div_eq_iff (pow_ne_zero _ (K.derivation_criterion_of_generators s v))).2 (((h i).2 s.1 t y v).trans (mul_comm _ _))
  have s2 : ∀ i (γ : D.norm_kronecker_eq_mul M), ∀ y ∈ D.X, sl i (γ : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M)).out⁻¹ y = sl i γ⁻¹ y := fun i γ y v => by
    obtain ⟨s, e⟩ := QuotientGroup.mk_out_eq_mul (Λ.subgroupOf (D.norm_kronecker_eq_mul M)) γ
    refine mul_left_cancel₀ (pow_ne_zero w (K.derivation_criterion_of_generators γ⁻¹ v)) ?_
    rw [e, _root_.mul_inv_rev, ← s1 _ _ _ y v, s0 _ _ (Λ.inv_mem s.2) _ (K.mem _ y v), ← s0 _ 1 Λ.one_mem _ (K.mem _ y v),
      s1 _ _ _ y v, one_mul]
  have mul_vec_eq_zero_of_det_ne_zero : ∀ i γ, sl i γ ∈ dyadic_quadratic_valuation_bound D := fun i γ => by
    obtain ⟨C, n, n0, hC⟩ := K.dec
    have := mul_mem (dyadic_bound_arithmetic_pullback ho (algebraic_adjoin_of_dimension_gap lv γ.2) (h i).1) (pow_mem (dyadic_bound_of_normalized_inverse (k := 1) nu (differentiable_germ_inv ((ho D).1 _) fun y v => K.derivation_criterion_of_generators γ v)
      (derivative_bounds_iff_list.2 ⟨max 1 C, fun y v => by
        obtain ⟨p, q⟩ := K.pos _ (K.mem γ y v)
        rw [pow_one, ← K.exists_universal_support_polynomial γ y v, Pi.inv_apply, norm_inv, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (K.derivation_criterion_of_generators γ v))]
        exact (le_total _ 1).elim le_max_of_le_left fun w => le_max_of_le_right (((le_self_pow₀ w n0.ne').trans
          (le_mul_of_one_le_right (by positivity) q)).trans (hC _ (K.mem γ y v)))⟩)) w)
    rwa [inv_pow] at this
  let R : MvPolynomial ι (dyadic_quadratic_valuation_bound D) := ∏ q : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M), (∑ i, X i * C ⟨_, mul_vec_eq_zero_of_det_ne_zero i q.out⁻¹⟩) ^ k
  let ev := fun y => (Pi.evalRingHom (fun _ => ℂ) y).comp (dyadic_quadratic_valuation_bound D).subtype
  have r : ∀ y, map (ev y) R = ∏ q : _ ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M), (∑ i, X i * C (sl i q.out⁻¹ y)) ^ k := fun y => by
    simp only [R, map_prod, map_pow, map_sum, map_mul, map_X, map_C]; rfl
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun m => (transform_polynomial_pair (w * Fintype.card (D.norm_kronecker_eq_mul M ⧸ Λ.subgroupOf (D.norm_kronecker_eq_mul M))) (R.coeff m).1).1 ⟨(R.coeff m).2, fun δ t y v => by
    refine (coeff_map (ev _) R m).symm.trans (Eq.trans (congrArg (fun p : MvPolynomial ι ℂ => p.coeff m) ?_) ((coeff_C_mul ..).trans (congrArg _ (coeff_map (ev y) R m))))
    rw [r, r, mul_left_comm, pow_mul, pow_mul, map_pow, map_pow, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Fintype.prod_equiv (MulAction.toPerm (⟨δ, t⟩⁻¹ : D.norm_kronecker_eq_mul M)) _ _ fun q => ?_
    rw [← mul_pow, Finset.mul_sum, MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]
    refine congrArg (· ^ k) (Finset.sum_congr rfl fun i _ => ?_)
    rw [s2 _ _ y v, smul_eq_mul, _root_.mul_inv_rev, inv_inv, s1 _ _ ⟨δ, t⟩ y v, map_mul, mul_left_comm]
    rfl⟩
  have c : ∀ m, (∑ m ∈ R.support, monomial m (Q m)).coeff m = if m ∈ R.support then Q m else 0 := fun m => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨∑ m ∈ R.support, monomial m (Q m), fun m => ?_, fun a y v => ?_⟩
  · rw [c]; split_ifs; exacts [bracket_quadratic_form_le m, isHomogeneous_zero ..]
  rw [show map (eval (θ y)) _ = map (ev y) R from MvPolynomial.ext _ _ fun m => by
    rw [coeff_map, coeff_map, c]
    split_ifs with o
    exacts [(definable_formula_exists_arrays m y v).symm, by rw [notMem_support_iff.1 o, map_zero, map_zero]], r]
  simp only [map_prod, map_pow, map_sum, map_mul, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, pow_eq_zero_iff com_109.ne']
  have z : ∀ γ : D.norm_kronecker_eq_mul M, ∑ i, a i * sl i γ y = 0 ↔ ∑ i, a i * u i (arithmeticAction_1 γ.1 y) = 0 := fun γ => by
    simp only [sl, differential_continuity_condition.ClosedProjectiveEmbedding.mul_le_small_rpow, ← mul_div_assoc, ← Finset.sum_div, div_eq_zero_iff, pow_ne_zero w (K.derivation_criterion_of_generators γ v), or_false]
  exact ⟨fun ⟨q, e⟩ => ⟨_, q.out⁻¹.2, (z _).1 e⟩, fun ⟨γ, t, e⟩ => ⟨(⟨γ, t⟩⁻¹ : D.norm_kronecker_eq_mul M), by
    simp only [s2 _ _ y v, inv_inv]; exact (z ⟨γ, t⟩).2 e⟩⟩

end finite_scale_index.WeightedAutomorphyFactor.PolynomialElimination_1
