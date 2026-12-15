import Mathlib
import P.ThetaDivisionTowerConstant_M61274

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.C

noncomputable section

namespace IntegralAdjunction

open Polynomial IntermediateField

def lift_bivariate_polynomial_1 {r : ℕ} (Ψ : Polynomial (Polynomial Alg_100)) : MvPolynomial (Fin r ⊕ Fin 2) Alg_100 :=
  Polynomial.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
    (MvPolynomial.X (Sum.inr 1)) Ψ

theorem eval_complexified_bivariate_polynomial {r : ℕ} (v : Fin r ⊕ Fin 2 → ℂ) (Ψ : Polynomial (Polynomial Alg_100)) :
    MvPolynomial.aeval v (lift_bivariate_polynomial_1 Ψ) = evalEval (v (Sum.inr 0)) (v (Sum.inr 1)) (complexify_bivariate_polynomial Alg_100 Ψ) := by
  have key : ((MvPolynomial.aeval v).toRingHom.comp
      (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
        (MvPolynomial.X (Sum.inr 1)))) =
      (Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (complexify_bivariate_polynomial Alg_100) := by
    apply Polynomial.ringHom_ext
    · intro q
      have h2 : (((MvPolynomial.aeval v).toRingHom.comp
          (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X (Sum.inr 0)))
            (MvPolynomial.X (Sum.inr 1)))).comp Polynomial.C) =
          (((Polynomial.evalEvalRingHom (v (Sum.inr 0)) (v (Sum.inr 1))).comp (complexify_bivariate_polynomial Alg_100)).comp
            Polynomial.C) := by
        apply Polynomial.ringHom_ext
        · intro c
          simp [complexify_bivariate_polynomial]
        · simp [complexify_bivariate_polynomial]
      exact RingHom.congr_fun h2 q
    · simp [complexify_bivariate_polynomial]
  have := RingHom.congr_fun key Ψ
  simpa [lift_bivariate_polynomial_1, Polynomial.coe_evalEvalRingHom] using this

theorem cm_of_minpoly_root (hne_106 : period_function_space) (h_loc_8091 : EllipticFunctionArithmetic.G.intermediate_field_bound_predicate) (blo_104 : EllipticFunctionArithmetic.J.polynomial_matrix_condition_4) (c' x : ℂ) (hc' : IsCM_1 c')
    (hint : IsIntegral ℚ c') (hx : aeval x (minpoly ℚ c') = 0) : IsCM_1 x := by
  have : FiniteDimensional ℚ ℚ⟮c'⟯ := adjoin.finiteDimensional hint
  have : Algebra.IsAlgebraic ℚ ℚ⟮c'⟯ := Algebra.IsAlgebraic.of_finite ℚ ℚ⟮c'⟯
  have scaled_root_bound : x ∈ (minpoly ℚ c').aroots ℂ := Polynomial.mem_aroots.2 ⟨minpoly.ne_zero hint, hx⟩
  let ι' : ℚ⟮c'⟯ →ₐ[ℚ] ℂ := (algHomAdjoinIntegralEquiv ℚ hint).symm ⟨x, scaled_root_bound⟩
  obtain ⟨σ, hσ⟩ := hne_106.1 ℚ ℚ⟮c'⟯ (ℚ⟮c'⟯).val ι'
  have h_cont_80 : σ c' = x := by
    have h1 : σ ((ℚ⟮c'⟯).val (AdjoinSimple.gen ℚ c')) = ι' (AdjoinSimple.gen ℚ c') := by
      exact DFunLike.congr_fun hσ (AdjoinSimple.gen ℚ c')
    have h2 : ι' (AdjoinSimple.gen ℚ c') = x :=
      algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint ⟨x, scaled_root_bound⟩
    rw [h2] at h1
    simpa using h1
  obtain ⟨N, hN, hm⟩ := (blo_104 c').1 hc'
  have h2 := h_loc_8091 (σ : ℂ →+* ℂ) N c' c' hm
  simp only [RingHom.coe_coe, h_cont_80] at h2
  exact (blo_104 x).2 ⟨N, hN, h2⟩

theorem mul_rpow_mono {c κ f M : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) (hf : 1 ≤ f) (hfM : f ≤ M) :
    c * f ^ κ ≤ c * M ^ κ :=
  mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hfM (by linarith)) (by linarith)

theorem square_rpow_eq_rpow_twice (m : ℕ) (κ : ℝ) : ((m : ℝ) ^ 2) ^ κ = (m : ℝ) ^ (2 * κ) := by
  rw [Real.rpow_mul (Nat.cast_nonneg m), Real.rpow_two]

theorem integral_of_mem_algebraic_closure (z : ℂ) (hz : z ∈ algebraicClosure ℚ ℂ) : IsIntegral ℚ z :=
  (mem_algebraicClosure_iff.1 hz).isIntegral

end IntegralAdjunction

open Polynomial IntermediateField in
theorem intermediate_field_polynomial_relation_8 : field_specialization_criterion := by
  intro weight_le matrix_geometry_identity submodule_geometry_eq hne_106 h_loc_8091 h_loc_9880 h_loc_20689 h_loc_20100 B
  obtain ⟨κ, hκ, h_loc_14464⟩ := h_loc_20689 B
  refine ⟨κ, hκ, fun A hA1 hU => ?_⟩
  obtain ⟨c, hc, hF⟩ := h_loc_14464 A hA1 hU
  refine ⟨c, hc, fun r t ht m => ⟨?_, ?_⟩⟩
  · intro x y N hxa hya hdx hdy h_loc_16230 orbit_height
    classical
    have hfin := weight_le A B hA1 hU m
    let b : Polynomial ℚ := ∏ c' ∈ hfin.toFinset, minpoly ℚ c'
    have hbx : aeval x b ≠ 0 := by
      simp only [b, map_prod]
      rw [Finset.prod_ne_zero_iff]
      intro c' hc' h0
      rw [Set.Finite.mem_toFinset] at hc'
      exact h_loc_16230 (IntegralAdjunction.cm_of_minpoly_root hne_106 h_loc_8091 h_loc_9880 c' x hc'.1 (IntegralAdjunction.integral_of_mem_algebraic_closure c' hc'.2.1) h0)
    have hN : 1 ≤ N := by
      rcases Nat.eq_zero_or_pos N with h0 | h0
      · subst h0
        exact absurd orbit_height (not_complex_relation_zero _ _)
      · exact h0
    obtain ⟨q, Ψ, hΨ⟩ := matrix_geometry_identity N hN
    have hxy := (hΨ x y).1 orbit_height
    obtain ⟨a, x', y', h_loc_9997, h_mem_663, h_mem_548, hP⟩ := submodule_geometry_eq r t ht m x y hxa hya hdx hdy b hbx
    have h_loc_19431 : complex_polynomial_relation N (x' : ℂ) (y' : ℂ) := by
      refine (hΨ (x' : ℂ) (y' : ℂ)).2 fun j => ?_
      have h1 := hP (IntegralAdjunction.lift_bivariate_polynomial_1 (Ψ j)) (by
        rw [IntegralAdjunction.eval_complexified_bivariate_polynomial]
        simpa using hxy j)
      rw [IntegralAdjunction.eval_complexified_bivariate_polynomial] at h1
      simpa using h1
    have h_loc_10350 : ¬ IsCM_1 (x' : ℂ) := by
      intro commute_adjoin_of_commute_pow
      apply h_loc_9997
      simp only [b, map_prod]
      refine Finset.prod_eq_zero (i := (x' : ℂ)) ?_ (minpoly.aeval ℚ (x' : ℂ))
      rw [Set.Finite.mem_toFinset]
      exact ⟨commute_adjoin_of_commute_pow, x'.2, h_mem_663⟩
    have hix := IntegralAdjunction.integral_of_mem_algebraic_closure (x' : ℂ) x'.2
    have h_lt_331 := IntegralAdjunction.integral_of_mem_algebraic_closure (y' : ℂ) y'.2
    have : FiniteDimensional ℚ ℚ⟮(x' : ℂ)⟯ := adjoin.finiteDimensional hix
    have : FiniteDimensional ℚ ℚ⟮(y' : ℂ)⟯ := adjoin.finiteDimensional h_lt_331
    have hfd : FiniteDimensional ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := inferInstance
    have hbound := (hF (ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) hfd).1 (x' : ℂ) (y' : ℂ) N
      ((le_sup_left : ℚ⟮(x' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (x' : ℂ)))
      ((le_sup_right : ℚ⟮(y' : ℂ)⟯ ≤ _) (mem_adjoin_simple_self ℚ (y' : ℂ))) h_loc_10350 h_loc_19431
    have hfr : Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) ≤ m * m := by
      refine (finrank_sup_le _ _).trans ?_
      rw [adjoin.finrank hix, adjoin.finrank h_lt_331]
      exact Nat.mul_le_mul h_mem_663 h_mem_548
    have hpos : 0 < Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) := Module.finrank_pos
    refine hbound.trans ?_
    rw [← IntegralAdjunction.square_rpow_eq_rpow_twice]
    refine IntegralAdjunction.mul_rpow_mono hc hκ (by exact_mod_cast hpos) ?_
    have : ((Module.finrank ℚ ↥(ℚ⟮(x' : ℂ)⟯ ⊔ ℚ⟮(y' : ℂ)⟯) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) :=
      by exact_mod_cast hfr
    simpa [sq] using this
  · intro x hxa hdx commute_adjoin_of_commute_pow
    obtain ⟨is_compatible_lie_extension, lie_103, hm0⟩ := (h_loc_9880 x).1 commute_adjoin_of_commute_pow
    have h_mem_2485 : x ∈ algebraicClosure ℚ ℂ := h_loc_20100 is_compatible_lie_extension lie_103 x hm0
    have hdi_100 := minpoly_condition_of_small_kernel submodule_geometry_eq r t ht m x h_mem_2485 hdx
    have hix := IntegralAdjunction.integral_of_mem_algebraic_closure x h_mem_2485
    have hfd : FiniteDimensional ℚ ℚ⟮x⟯ := adjoin.finiteDimensional hix
    obtain ⟨N, hN2, h_le_2509, hmN⟩ := (hF ℚ⟮x⟯ hfd).2 x (mem_adjoin_simple_self ℚ x) commute_adjoin_of_commute_pow
    refine ⟨N, hN2, h_le_2509.trans ?_, hmN⟩
    rw [adjoin.finrank hix]
    have exists_normalized_moment_derivative : 1 ≤ (minpoly ℚ x).natDegree := minpoly.natDegree_pos hix
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast exists_normalized_moment_derivative.trans hdi_100
    refine (IntegralAdjunction.mul_rpow_mono (M := (m : ℝ)) hc hκ (by exact_mod_cast exists_normalized_moment_derivative)
      (by exact_mod_cast hdi_100)).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hm1 (by linarith)) (by linarith)

end

end EllipticFunctionArithmetic.C
