module
public import P.SectionDivisibilityRelations_M77135

@[expose] public section

noncomputable section
namespace w_arith.V.ParametricPolynomialPresentation
open MvPolynomial

theorem integer_polynomial_hom_ext {σ A : Type} [CommRing A] {f g : MvPolynomial σ ℤ →+* A} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun r => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) r) h

def split_variables_alg_hom (γ ι : Type) : MvPolynomial (γ ⊕ ι) ℤ →ₐ[ℤ] MvPolynomial ι (MvPolynomial γ ℤ) :=
  aeval (Sum.elim (fun g => C (X g)) X)

theorem eval_eq_iterated_eval {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) :
    eval_nested_mv_polynomial c x f = (split_variables_alg_hom γ ι f).eval₂ (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x := by
  have h : eval_nested_mv_polynomial c x = (eval₂Hom (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom x).comp
      (split_variables_alg_hom γ ι).toRingHom := by
    apply integer_polynomial_hom_ext
    intro i
    cases i <;> simp [eval_nested_mv_polynomial, split_variables_alg_hom]
  exact RingHom.congr_fun h f

theorem intermediate_field_polynomial_condition_holds_10 : intermediate_field_polynomial_condition_57 := by
  unfold intermediate_field_polynomial_condition_57
  intro K _ _ κ γ ι c x hc hx S _ c' x' h_exists_135 f hf
  set F := split_variables_alg_hom γ ι f with hF
  let φ : MvPolynomial γ ℤ →ₐ[ℤ] κ := aeval fun g => ⟨c g, hc g⟩
  have hcomp : (algebraMap κ K).comp φ.toRingHom = (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K).toRingHom := by
    apply integer_polynomial_hom_ext
    intro g
    simp [φ]
  have h0 : aeval x (map φ.toRingHom F) = 0 := by
    rw [aeval_def, eval₂_map, hcomp, hF, ← eval_eq_iterated_eval]
    exact hf
  have is_unit_of_matrix_base_change : map φ.toRingHom F = 0 := algebraicIndependent_iff.mp hx _ h0
  have hcoeff : ∀ m, aeval c (F.coeff m) = 0 := by
    intro m
    have h1 : φ.toRingHom (F.coeff m) = 0 := by
      have := congrArg (fun p => p.coeff m) is_unit_of_matrix_base_change
      simpa [coeff_map] using this
    have h2 := RingHom.congr_fun hcomp (F.coeff m)
    rw [RingHom.comp_apply, h1, map_zero] at h2
    exact h2.symm
  rw [eval_eq_iterated_eval, eval₂_eq_eval_map, ← hF]
  have house_zero_2 : map (aeval c' : MvPolynomial γ ℤ →ₐ[ℤ] S).toRingHom F = 0 := by
    ext m
    rw [coeff_map]
    simpa using h_exists_135 _ (RingHom.mem_ker.mpr (hcoeff m))
  rw [house_zero_2, map_zero]

end w_arith.V.ParametricPolynomialPresentation
