module

public import P.RootTranslationCondition_M64109

@[expose] public section

namespace w_arith.AbelianHeights_1.valuation_level_condition

open MvPolynomial

private noncomputable def polynomial_line_substitution {σ T : Type} [CommRing T] (P : MvPolynomial σ T)
    (a : σ → T) : MvPolynomial Unit (MvPolynomial σ T) :=
  eval₂ (C.comp C) (fun i => C (X i) + X () * C (C (a i))) P

private lemma eval_shifted_polynomial {σ T S : Type} [CommRing T] [CommRing S] (P : MvPolynomial σ T)
    (a : σ → T) (φ : MvPolynomial Unit (MvPolynomial σ T) →+* S) :
    φ (polynomial_line_substitution P a) =
      eval₂ ((φ.comp C).comp C) (fun i => φ (C (X i)) + φ (X ()) * φ (C (C (a i)))) P := by
  rw [polynomial_line_substitution, eval₂_comp_left]
  congr 1
  funext i
  simp

theorem analytic_polynomial_reduction_holds : analytic_polynomial_reduction_1 := by
  intro h_loc_24996 k T σ _ _ _ _ P a hP S _ x t z
  have key : polynomial_line_substitution P a = C P := by
    refine h_loc_24996 k (MvPolynomial σ T) Unit _ _ fun w => ?_
    have hC : (eval fun i => algebraMap k (MvPolynomial σ T) (w i)).comp C = RingHom.id _ :=
      RingHom.ext fun _ => eval_C _
    have hw := hP (w ())
    rw [aeval_def, algebraMap_eq] at hw
    rw [eval_shifted_polynomial, eval_C, hC, RingHom.id_comp]
    simpa [Algebra.smul_def, MvPolynomial.algebraMap_apply] using hw
  have h := congrArg (eval₂Hom (eval₂Hom x t) fun _ => z) key
  rw [eval_shifted_polynomial] at h
  simpa using h

end w_arith.AbelianHeights_1.valuation_level_condition
