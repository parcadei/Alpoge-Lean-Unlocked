import P.IntegralValuationPresentation_M93984
import P.Valuation_Ideal_M63400
set_option autoImplicit false

namespace ProjectiveVarieties_1.B
open MvPolynomial
theorem ideal_algebra_of_finite_index : ArithmeticAtlasHypotheses → prime_ideal_condition_2 → local_ideal_condition_1 := fun o go N n d K R _ _ _ _ O π I x exists_monic_division_degree_bound ir dyadic_quadratic_valuation_bound cont_diff_at_smul_fderiv_apply admissible_weight_valuation_bound_1 d' I' x' V V' md' exists_bounded_lie_data_of_finite_index h_arg_14440 total_degree_aeval_le_sq gt g g' => by
  obtain ⟨n', z, D, -, -, tb, du, -⟩ := gt.2
  obtain rfl : n' = n := by simpa [total_degree_aeval_le_sq] using tb.cardinalMk_eq_trdeg
  have f : UniformBounds_1.OrthogonalTripotentDecomposition (k := K) z D := ⟨gt.1, tb, fun a b => (congrFun (congrFun du a) b).trans Matrix.one_apply⟩
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, a, b⟩ := go N n' d K R O π I x exists_monic_division_degree_bound ir dyadic_quadratic_valuation_bound cont_diff_at_smul_fderiv_apply admissible_weight_valuation_bound_1 V z D g f
  obtain ⟨ρ', lie_representation_of_not_dvd, a', b'⟩ := go N n' d' K R O π I' x' exists_monic_division_degree_bound ir md' exists_bounded_lie_data_of_finite_index h_arg_14440 V' z D g' f
  have exists_invariant_of_bounded_degree : ∀ J y W, IntegralValuationPresentation (N := N) (R := R) π J y W → ∀ c ∈ O, algebraMap K R c ∈ W := fun J y W k c m => by
    obtain ⟨-, q, -, -, -, s, -⟩ := k.2.2.2 0 W.zero_mem
    obtain ⟨l, -⟩ := not_forall.1 (show ¬ IsSaturated_1 _ q from s)
    simpa using (k.2.2.1 (C ⟨c, m⟩) 0 l (isHomogeneous_C _ _)).1
  have h : ∀ m q, UniformBounds_1.PairedRepresentationBounds D m (fun _ => 1) q → (V.valuation q ≤ V.valuation ρ ^ m ↔ V'.valuation q ≤ V'.valuation ρ' ^ m) := fun m q r =>
    ⟨fun l => (b m q r l V' (exists_invariant_of_bounded_degree _ _ _ g')).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a' u k.1) m)),
      fun l => (b' m q r l V (exists_invariant_of_bounded_degree _ _ _ g)).elim fun u k => k.2.trans ((one_mul _).trans_le (pow_le_pow_left' (a u k.1) m))⟩
  have exi_138 := fun y : R => (o.exi_138 K R gt.1 _ z D f _ ![y]).1 gt
  exact le_antisymm (multivariate_polynomial_condition_29.le lie_representation_of_not_dvd g'.1 g'.2.1 exi_138 h) (multivariate_polynomial_condition_29.le tendsto_inv_pow_at_top_zero g.1 g.2.1 exi_138 fun m q r => (h m q r).symm)
end ProjectiveVarieties_1.B
