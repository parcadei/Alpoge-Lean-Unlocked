module
public import P.IntegralOfMonicEvalZero_M63513
public import P.LocalFactorCongruence_M41602
public import P.AevalAevalMemDivisorSpace_M53656
public import P.RatFuncDerivationReciprocal_M57812

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section Closed

variable {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] [Mie_100 k L]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem PadicComplexValuation.ord_div (P : PadicComplexValuation k L) {f g : L} (hf : f ≠ 0) (hg : g ≠ 0) : P.valuation_pow_degree_le_of_total_degree_le (f / g) = P.valuation_pow_degree_le_of_total_degree_le f - P.valuation_pow_degree_le_of_total_degree_le g := by
  rw [div_eq_mul_inv, P.valuation_exponent_mul hf (inv_ne_zero hg), ← zpow_neg_one, PadicComplexValuation.valuation_exponent_zpow_1]
  ring

omit [IsAlgClosed k] [Mie_100 k L] in
theorem PadicComplexValuation.valuation_exponent_pow (P : PadicComplexValuation k L) (f : L) (m : ℕ) : P.valuation_pow_degree_le_of_total_degree_le (f ^ m) = m * P.valuation_pow_degree_le_of_total_degree_le f := by
  rw [← zpow_natCast, PadicComplexValuation.valuation_exponent_zpow_1]

omit [IsAlgClosed k] [Mie_100 k L] in
theorem coeff_le_degree_of_nonneg {D : Isr_100 k L} (hD : 0 ≤ D) (P : PadicComplexValuation k L) : D P ≤ D.degree := by
  classical
  rw [Finsupp.degree_apply]
  by_cases hP : P ∈ D.support
  · exact Finset.single_le_sum (fun Q _ => hD Q) hP
  · rw [Finsupp.notMem_support_iff.1 hP]
    exact Finset.sum_nonneg fun Q _ => hD Q

theorem order_le_divisor_degree {D : Isr_100 k L} (hD : 0 ≤ D) {f : L} (hf : f ≠ 0) (h : f ∈ galois_double_theta_translate D) (P : PadicComplexValuation k L) :
    P.valuation_pow_degree_le_of_total_degree_le f ≤ D.degree := by
  have h0 := coeff_le_degree_of_nonneg ((mem_divisor_space_iff_1 hf).1 h) P
  rw [map_add, total_degree_pderiv_le_4, zero_add, Finsupp.add_apply, local_order_eq_valuation_exponent] at h0
  have h1 : 0 ≤ D P := by simpa using hD P
  linarith

theorem order_aeval_aeval_le_mul_finrank {x y : L} (hx : Transcendental k x) (hy : y ∈ galois_double_theta_translate (exists_monic_division_degree_bound k x)⁻) {m : ℕ} {q : k[X][Y]}
    (hq : bivariate_total_degree_le_1 m q) (h0 : aevalAeval x y q ≠ 0) (P : PadicComplexValuation k L) :
    P.valuation_pow_degree_le_of_total_degree_le (aevalAeval x y q) ≤ m * finrank k⟮x⟯ L := by
  have h := order_le_divisor_degree (smul_nonneg (Int.natCast_nonneg m) (negPart_nonneg _)) h0
    (aeval_aeval_mem_divisor_space hx.ne_zero hy hq) P
  rwa [map_zsmul, degree_eq_finrank hx, smul_eq_mul] at h

theorem valuation_bound_of_iterated_derivative {A : Isr_100 k L} {s s' : Fin 3 → L} {G G' : k[X][Y]} (h : SmoothPlanePresentation A s G)
    (h' : SmoothPlanePresentation A s' G') {P : PadicComplexValuation k L} (hP : iterated_derivative_bound (triple_invariant s) (ternary_expression s) G P)
    (hP' : iterated_derivative_bound (triple_invariant s') (ternary_expression s') G' P) :
    P.1 (aevalAeval (triple_invariant s) (ternary_expression s) (derivative G) *
      (s' 0 / s 0 * aevalAeval (triple_invariant s) (ternary_expression s) (derivative G)) ^ 2 * rat_func_derivation k (triple_invariant s) (triple_invariant s')) = 1 := by
  have e0 := (h.invariant_integral_iff_regular P).1 hP.1
  have h_loc_5979 := (h'.invariant_integral_iff_regular P).1 hP'.1
  have hr : P.1 (s' 0 / s 0) = 1 := by
    rw [map_div₀, e0, h_loc_5979]
    exact div_self WithZero.exp_ne_zero
  have hsep := h.valuation_growth_of_transcendental
  have h_loc_24606 := h'.valuation_growth_of_transcendental
  have def_101 := hP.order_at_place_eq_zero h.energy_gap_le_perturbed_norm_sq.monic h.energy_gap_le_perturbed_norm_sq.aeval_eq_zero h.energy_gap_le_perturbed_norm_sq.adjoin_eq_top_of_consecutive_orders
  have ist_100 := hP'.order_at_place_eq_zero h'.energy_gap_le_perturbed_norm_sq.monic h'.energy_gap_le_perturbed_norm_sq.aeval_eq_zero h'.energy_gap_le_perturbed_norm_sq.adjoin_eq_top_of_consecutive_orders
  have u1 := right_ne_zero_of_mul_eq_one (rat_func_derivation_reciprocal hsep P)
  have mem_subfield_of_algebraic_sequence := right_ne_zero_of_mul_eq_one (rat_func_derivation_reciprocal h_loc_24606 P)
  have hc := rat_func_derivation_chain_rule (padic_complex_valuation_bound P) hsep (triple_invariant s')
  have eva_108 : rat_func_derivation k (triple_invariant s) (triple_invariant s') ≠ 0 := fun h0 => mem_subfield_of_algebraic_sequence (by rw [hc, h0, mul_zero])
  have ho := P.valuation_exponent_mul u1 eva_108
  rw [← hc] at ho
  unfold order_at_place at def_101 ist_100
  have hd : P.1 (rat_func_derivation k (triple_invariant s) (triple_invariant s')) = 1 := by
    rw [P.valuation_eq_exp_neg_valuation_exponent eva_108, show P.valuation_pow_degree_le_of_total_degree_le (rat_func_derivation k (triple_invariant s) (triple_invariant s')) = 0 by omega, neg_zero, WithZero.exp_zero]
  rw [map_mul, map_mul, map_pow, map_mul, hP.2, hr, hd]
  simp

end Closed

section Descent

variable {F K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L] [IsAlgClosed k] [Mie_100 k L]
  [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

private theorem integral_of_monic_eval_zero {R E : Type*} [CommRing R] [Field E] [Algebra R E] {p : E[X]}
    (hp : p.Monic) (hc : ∀ i, IsIntegral R (p.coeff i)) {v : E} (wed_100 : p.eval₂ (RingHom.id E) v = 0) :
    IsIntegral R v := by
  obtain ⟨q, hq, -, map_mod_principal⟩ := lifts_and_natDegree_eq_and_monic (f := algebraMap (integralClosure R E) E)
    ((lifts_iff_coeff_lifts p).2 fun n => ⟨⟨_, hc n⟩, rfl⟩) hp
  rw [← hq, eval₂_map, RingHom.id_comp] at wed_100
  exact isIntegral_trans v ⟨q, map_mod_principal, wed_100⟩

theorem integral_over_adjoin_of_nonnegative_orders {z u : K} (hz : Transcendental F z)
    (h : ∀ P : PadicComplexValuation k L, 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L z) → 0 ≤ P.valuation_pow_degree_le_of_total_degree_le (algebraMap K L u)) :
    IsIntegral (Algebra.adjoin F {z}) u := by
  set R := Algebra.adjoin F {z}
  have hR : ∀ y ∈ Algebra.adjoin k {algebraMap K L z}, IsIntegral R y := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff.1 hy]
      exact isIntegral_algebraMap (R := R) (x := (⟨z, Algebra.self_mem_adjoin_singleton F z⟩ : R))
    | algebraMap c =>
      exact ((Algebra.IsIntegral.isIntegral (R := F) c).map (IsScalarTower.toAlgHom F k L)).tower_top
    | add _ _ _ _ h1 h2 => exact h1.add h2
    | mul _ _ _ _ h1 h2 => exact h1.mul h2
  obtain ⟨p, pm, hp⟩ := (is_integral_iff_mem_add_closure (algebra_map_condition_of_transcendental k L hz) _).2 h
  have hu : IsIntegral R (algebraMap K L u) :=
    integral_of_monic_eval_zero
      (pm.map (algebraMap (Algebra.adjoin k {algebraMap K L z}) L))
      (fun i => by rw [coeff_map]; exact hR (p.coeff i : L) (p.coeff i).2)
      (by rw [eval₂_map, RingHom.id_comp]; exact hp)
  exact (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K L) (algebraMap K L).injective).1 hu

end Descent

end w_arith.scalar_extension_condition_1
