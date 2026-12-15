import P.IsIntegralOfPrimeLocalTests_M50720
import P.PolynomialAnalyticConditionHolds_M20099

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.PolynomialValuation_9.GradedPolynomialFractions
open MvPolynomial SiegelGeometry.scalar_extension_condition_1.IntegralSpecialization_1 finite_scale_index.H.PolynomialValuations
open SiegelGeometry.scalar_extension_condition_1 hiding Int_100
open PolynomialMatrix_4 (E)
open PolynomialMethods.analytic_descent_1 (WeightedIrreducibilityBounds map_bilinear_expression monomial_sum_bound zero_free_polydisc_rename_2)

theorem exists_exponential_counting_parameters {B N M n : ℕ} (hB : PolynomialMatrix_4.ContainsSpecialLinear_1 B) (h1 : N ≤ B) (h2 : M ≤ B) (h3 : n ≤ B) : ∃ W integer_ring_criterion_of_saturation valuation_extension_of_approximation, PolynomialMatrix_4.ContainsSpecialLinear_1 W ∧ B + 9 ≤ W ∧
    E 1 B + N * M + 1 ≤ W ∧ n ^ n ≤ W ∧ W ≤ integer_ring_criterion_of_saturation ∧ E 1 W = integer_ring_criterion_of_saturation ∧ integer_ring_criterion_of_saturation ≤ E 9 B ∧ E 5 (E 1 B) = valuation_extension_of_approximation ∧ valuation_extension_of_approximation ≤ E 9 B := by
  have l := PolynomialMatrix_4.le_expansion 1 B
  have a1 := h1.trans l
  have a2 := h2.trans l
  have a3 := h3.trans l
  refine ⟨E 1 (E 1 B), _, _, (hB.E 1).E 1, map_bilinear_expression (hB.E 1), map_bilinear_expression (hB.E 1), map_bilinear_expression (hB.E 1), PolynomialMatrix_4.le_expansion 1 _, rfl, ?_, rfl, ?_⟩
  · rw [PolynomialMatrix_4.exp_iterate_add, PolynomialMatrix_4.exp_iterate_add]; exact PolynomialMatrix_4.exp_bound_mono (by decide) B
  · rw [PolynomialMatrix_4.exp_iterate_add]; exact PolynomialMatrix_4.exp_bound_mono (by decide) B
theorem rel {σ L : Type} [Field L] {T : σ → L} {a : L} {N B : ℕ} (hB : PolynomialMatrix_4.ContainsSpecialLinear_1 B) (is_compatible_lie_extension : 0 < N) (hN : N ≤ B) (h : WeightedIrreducibilityBounds T (N * a) B) :
    ∃ P : MvPolynomial (Option σ) ℤ, P ≠ 0 ∧ ZeroFreePolydisc P (E 1 B) ∧ aeval (fun o : Option σ => o.elim a T) P = 0 := by
  obtain ⟨p, u, z⟩ := h
  have ev : ∀ {F : Type} [Field F] (v : F) (w : σ → F), eval_int_mv_polynomial (fun o : Option σ => o.elim v w)
      (p.eval₂ (rename some : _ →ₐ[ℤ] _).toRingHom (C (N : ℤ) * X none)) = p.eval₂ (eval_int_mv_polynomial w) (N * v) := fun v w => by
    rw [Polynomial.hom_eval₂]
    congr 1
    · exact RingHom.ext fun f => aeval_rename _ _ f
    · simp [eval_int_mv_polynomial]
  refine ⟨_, fun e => (u.1.map (eval_int_mv_polynomial fun _ : σ => (0 : ℂ))).ne_zero (Polynomial.zero_of_eval_zero _ fun x => ?_), ?_, (ev a T).trans z⟩
  · rw [Polynomial.eval_map, ← mul_div_cancel₀ x (Nat.cast_ne_zero.2 is_compatible_lie_extension.ne' : (N : ℂ) ≠ 0), ← ev, e, map_zero]
  · rw [Polynomial.eval₂_eq_sum_range]
    refine closed_projective_embedding_mono (monomial_sum_bound (X := B) (Y := B + B * (B + 1)) (fun i m => closed_projective_embedding_mono (zero_free_polydisc_mul_1 (zero_free_polydisc_rename_2 some (u.2.2 i))
      (zero_free_polydisc_pow (zero_free_polydisc_mul_1 (zero_free_polydisc_nat_cast (hN.trans Nat.lt_two_pow_self.le)) (zero_free_polydisc_variable none)) i)) ?_) ?_) (map_bilinear_expression hB)
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ ((Nat.lt_succ_iff.1 (Finset.mem_range.1 m)).trans u.2.1)) _
    · rw [Finset.card_range]
      exact u.2.1.trans_lt Nat.lt_two_pow_self
theorem mat_100 {K σ : Type} [Field K] [CharZero K] {N B : ℕ} (hB : PolynomialMatrix_4.ContainsSpecialLinear_1 B) (j : K →+* ℂ) (Ψ : Finset K) {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) (m : ∀ r, t r ∈ Ψ) (c : Ψ.card ≤ B) (is_compatible_lie_extension : 0 < N) (hN : N ≤ B) (h : ∀ ψ ∈ Ψ, WeightedIrreducibilityBounds t (N * ψ) B) :
    ∃ 𝓔 : Finset (MvPolynomial Ψ ℤ), (∀ f ∈ 𝓔, ZeroFreePolydisc f (E 5 (E 1 B)) ∧ aeval Subtype.val f = 0) ∧
      ∀ (F : Type) [Field F] [CharZero F] (_ : F →+* ℂ) (x : Ψ → F), (∀ f ∈ 𝓔, aeval x f = 0) →
        ∀ f : MvPolynomial Ψ ℤ, aeval Subtype.val f = 0 → aeval x f = 0 := by
  obtain ⟨𝓔, a, b⟩ := PolynomialMatrix_4.Q.polynomial_analytic_condition_holds Ψ σ (fun ψ => j ψ) (fun r => ⟨t r, m r⟩) (E 1 B) (hB.E 1)
    ((Fintype.card_coe Ψ).trans_le (c.trans (PolynomialMatrix_4.le_expansion 1 B))) (ht.map' (f := j.toRatAlgHom) j.injective) fun ψ => by
      obtain ⟨P, p, q, r⟩ := rel hB is_compatible_lie_extension hN (h ψ ψ.2)
      refine ⟨P, p, q, Eq.trans ?_ ((map_aeval_of_commuting_algebra_maps j _ P).symm.trans (by rw [r, map_zero]))⟩
      exact congrArg (aeval · P) (funext fun o => by cases o <;> rfl)
  refine ⟨𝓔, fun f m => ⟨(a f m).1, (map_eq_zero j).1 ((map_aeval_of_commuting_algebra_maps j _ f).trans (a f m).2)⟩, fun F _ _ J x u f v =>
    (map_eq_zero J).1 ((map_aeval_of_commuting_algebra_maps J _ f).trans (b _ (fun g m => ?_) f ?_))⟩
  · rw [← map_aeval_of_commuting_algebra_maps, u g m, map_zero]
  · rw [← map_aeval_of_commuting_algebra_maps j Subtype.val, v, map_zero]

end finite_scale_index.H.PolynomialValuation_9.GradedPolynomialFractions
