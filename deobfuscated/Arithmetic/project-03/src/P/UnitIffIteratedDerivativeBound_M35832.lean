module
public import P.ValuationAevalEqPowNatDegree_M86706
public import P.LocalFactorCongruence_M41602
public import P.ResultantEqAlgebraNorm_M63384

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L] {A : Isr_100 k L} {s s' : Fin 3 → L}
  {G G' : k[X][Y]} {n : ℕ}

theorem SmoothPlanePresentation.unit_iff_iterated_derivative_bound (h : SmoothPlanePresentation A s G) (h' : SmoothPlanePresentation A s' G')
    (hn : G.natDegree = n) {P : PadicComplexValuation k L} (hP : P.1 (triple_invariant s) ≤ 1) :
    P.1 (eval_bivariate_triple s' G' / s 0 ^ n) = 1 ↔ iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P := by
  have hn' : G'.natDegree = n := by
    have e := h.nat_degree_eq
    have e' := h'.nat_degree_eq
    omega
  have hx : P.1 (s 0) = WithZero.exp (A P) := (h.invariant_integral_iff_regular P).1 hP
  rw [← h'.triple_derivative_iff, derivation_regular_at, hn', map_div₀, map_pow, hx,
    div_eq_one_iff_eq (pow_ne_zero _ WithZero.exp_ne_zero), ← WithZero.exp_nsmul]
  simp only [Finsupp.smul_apply, natCast_zsmul]

theorem SmoothPlanePresentation.resultant_derivative_bound (h : SmoothPlanePresentation A s G) (h' : SmoothPlanePresentation A s' G') (hn : G.natDegree = n)
    (h_cont_47 : ∀ P : PadicComplexValuation k L, (P.1 (triple_invariant s) ≤ 1 ∧ P.1 (aeval (triple_invariant s) (outer_coeff n G)) = 1) ∨
      iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P) {N : k[X][Y]} (hN : N.natDegree ≤ n)
    (com_102 : eval_bivariate_triple s' G' / s 0 ^ n * aevalAeval (triple_invariant s) (ternary_expression s) (derivative G) =
      aevalAeval (triple_invariant s) (ternary_expression s) N) {c : k[X]} (hc : c * outer_coeff n G = resultant G N n n) :
    c ≠ 0 ∧ c.natDegree = n * n ∧ IsCoprime c (outer_coeff n G) := by
  set x := triple_invariant s
  set y := ternary_expression s
  set u := eval_bivariate_triple s' G' / s 0 ^ n
  have hG := h.energy_gap_le_perturbed_norm_sq
  have hsep := h.valuation_growth_of_transcendental
  have := hG.finite_dimensional_of_algebraic_subextension
  have hn' : G'.natDegree = n := by
    have e := h.nat_degree_eq
    have e' := h'.nat_degree_eq
    omega
  have hgy : aevalAeval x y (derivative G) ≠ 0 := hG.derivative_ne_zero_iff.2 hsep
  have e1 := hG.resultant_eq_algebra_norm (derivative G) (m := n - 1)
    (by rw [← hn]; exact natDegree_derivative_le G)
  have e2 := hG.resultant_eq_algebra_norm N hN
  rw [hn] at e1 e2
  have hnorm : Algebra.norm k⟮x⟯ u = aeval (AdjoinSimple.gen k x) c := by
    have e := congrArg (Algebra.norm k⟮x⟯) com_102
    rw [map_mul, ← e2, ← hc, map_mul, outer_coeff, e1] at e
    exact (mul_right_cancel₀ (Algebra.norm_ne_zero_iff.2 hgy) e)
  have h_loc_23654 : ∀ Q : PadicComplexValuation k L, 1 < Q.1 x → Q.1 u = Q.1 x ^ n := by
    intro Q hQ
    have hlo_168 := (h_cont_47 Q).resolve_left fun hh => absurd hh.1 (not_le.2 hQ)
    have hex := (h'.triple_derivative_iff Q).2 hlo_168
    have hs0 : ¬ derivation_regular_at A (s 0) Q := fun hh => absurd ((h.invariant_integral_iff_regular Q).2 hh) (not_le.2 hQ)
    have hs1 := (h.free Q).resolve_left hs0
    have hex' : Q.1 (eval_bivariate_triple s' G') = WithZero.exp (A Q) ^ n := by
      rw [← WithZero.exp_nsmul, ← natCast_zsmul, ← hn', ← Finsupp.smul_apply]
      exact hex
    rw [derivation_regular_at] at hs1
    simp only [u, x, triple_invariant, map_div₀, map_pow, hex', hs1, div_pow]
  obtain ⟨hc0, exists_weighted_homogeneous_monic_relation⟩ := degree_eq_finrank_mul_pole_order hsep hnorm h_loc_23654
  rw [← hG.natDegree_eq, hn] at exists_weighted_homogeneous_monic_relation
  refine ⟨hc0, exists_weighted_homogeneous_monic_relation, ?_⟩
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed k k c (outer_coeff n G)).2 fun a => ?_
  simp only [coe_aeval_eq_eval]
  by_contra hcon
  push Not at hcon
  obtain ⟨hca, hda⟩ := hcon
  refine eval_ne_zero_of_unit_valuations hsep hnorm (a := a) (fun Q hQ => ?_) hca
  have hc1 : Q.1 (algebraMap k L a) ≤ 1 := by
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Q.2.2 a ha).le
  have hxQ : Q.1 x ≤ 1 := by
    rw [← sub_add_cancel x (algebraMap k L a)]
    exact (Q.1.map_add _ _).trans (max_le hQ.le hc1)
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 (hda : (outer_coeff n G).IsRoot a)
  have hq' : aeval x (outer_coeff n G) = (x - algebraMap k L a) * aeval x q := by
    simpa using congrArg (aeval x) hq
  have tangent_size_one_of_height_axioms : Q.1 (aeval x q) ≤ 1 := by
    simpa using bivariate_evaluation_valuation_le_one Q hxQ
      (valuation_le_one_of_monic Q hG.monic hG.aeval_eq_zero hxQ) (C q)
  have h_loc_1230 : Q.1 (aeval x (outer_coeff n G)) < 1 := by
    rw [hq', map_mul]
    exact (mul_le_of_le_one_right' tangent_size_one_of_height_axioms).trans_lt hQ
  have hlo_168 := (h_cont_47 Q).resolve_left fun hh => (hh.2 ▸ h_loc_1230).ne rfl
  exact (h.unit_iff_iterated_derivative_bound h' hn hxQ).2 hlo_168

end w_arith.scalar_extension_condition_1
