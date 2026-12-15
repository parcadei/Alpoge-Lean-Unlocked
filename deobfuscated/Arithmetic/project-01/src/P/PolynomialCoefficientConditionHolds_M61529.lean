module
public import P.CoefficientField_M36851

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

private def coeff_ring_equiv {ι : Type} (φ : ℂ ≃+* ℂ) :
    MvPolynomial ι ℂ ≃+* MvPolynomial ι ℂ :=
  RingEquiv.ofRingHom (MvPolynomial.map (φ : ℂ →+* ℂ)) (MvPolynomial.map (φ.symm : ℂ →+* ℂ))
    (by ext <;> simp) (by ext <;> simp)

private def quotient_equiv_of_coefficient_automorphism {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) :
    MvPolynomial ι ℂ ⧸ I ≃+* MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I :=
  Ideal.quotientEquiv I _ (coeff_ring_equiv φ) (by congr 1)

private lemma aeval_conjugate {ι : Type} (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ))
    {n : ℕ} (v : Fin n → MvPolynomial ι ℂ ⧸ I) (F : MvPolynomial (Fin n) ℂ) :
    aeval (quotient_equiv_of_coefficient_automorphism φ I ∘ v) F =
      quotient_equiv_of_coefficient_automorphism φ I (aeval v (F.map (φ.symm : ℂ →+* ℂ))) := by
  have key : (aeval (quotient_equiv_of_coefficient_automorphism φ I ∘ v)).toRingHom =
      ((quotient_equiv_of_coefficient_automorphism φ I).toRingHom.comp
        ((aeval v).toRingHom.comp (MvPolynomial.map (φ.symm : ℂ →+* ℂ)))) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp,
        Function.comp_apply, map_C, RingEquiv.toRingHom_eq_coe]
      rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ) (MvPolynomial ι ℂ ⧸ I),
        IsScalarTower.algebraMap_apply ℂ (MvPolynomial ι ℂ)
          (MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I),
        Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, quotient_equiv_of_coefficient_automorphism,
        Ideal.quotientEquiv_mk]
      simp [coeff_ring_equiv]
    · intro i
      simp
  exact congrArg (fun f => f F) key

theorem polynomial_coefficient_condition_holds_9 : polynomial_coefficient_condition_8 := by
  intro ι _ φ I n ⟨v, wed_100⟩
  refine ⟨quotient_equiv_of_coefficient_automorphism φ I ∘ v, ?_⟩
  rw [algebraicIndependent_iff]
  intro F hF
  rw [aeval_conjugate, map_eq_zero_iff _ (quotient_equiv_of_coefficient_automorphism φ I).injective] at hF
  have h0 := wed_100.eq_zero_of_aeval_eq_zero _ hF
  exact MvPolynomial.map_injective _ φ.symm.injective (by simpa using h0)

end w_arith.AbelianHeights_1
