import P.ExistsComplexHomOfKerEq_M11832
import P.ExistsRootOfSimpleRootMod_M26899

noncomputable section

namespace w_arith.SearchHeights_1.local_valuation_condition_2

open MvPolynomial V.SchemeSetting_1

theorem map_aeval_1 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Subsingleton (R →+* B)] (k : A →+* B) (v : σ → A)
    (p : MvPolynomial σ R) : k (aeval v p) = aeval (k ∘ v) p := by
  rw [aeval_def, aeval_def, eval₂_comp_left,
    Subsingleton.elim (k.comp (algebraMap R A)) (algebraMap R B)]

@[simp] theorem prepend_zero_index {R : Type} (a : R) (v : ℕ → R) : bound_of_adjoint_spectral_condition a v 0 = a := rfl

@[simp] theorem prepend_succ {R : Type} (a : R) (v : ℕ → R) (l : ℕ) : bound_of_adjoint_spectral_condition a v (l + 1) = v l := rfl

theorem compose_sequence_extension {R S : Type} (k : R → S) (a : R) (v : ℕ → R) :
    k ∘ bound_of_adjoint_spectral_condition a v = bound_of_adjoint_spectral_condition (k a) (k ∘ v) := by
  funext l
  cases l <;> rfl

theorem comp_select_coordinates {R S : Type} [Zero R] [Zero S] (k : R → S) (hk : k 0 = 0) (T : List ℕ)
    (v : ℕ → R) : k ∘ exists_independent_subfamily_span_eq T v = exists_independent_subfamily_span_eq T (k ∘ v) := by
  funext l
  simp only [Function.comp_apply, exists_independent_subfamily_span_eq, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases T[l]? <;> simp [hk]

theorem eval_aeval_substitution {R : Type} [CommRing R] [i₁ : Algebra ℤ R] [i₂ : Algebra ℤ (Polynomial R)]
    (a : R) (v : ℕ → R) (p : MvPolynomial ℕ ℤ) :
    (aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (v l)) p).eval a = aeval (bound_of_adjoint_spectral_condition a v) p := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  rw [← Polynomial.coe_evalRingHom, map_aeval_1, compose_sequence_extension]
  have : (Polynomial.eval a ∘ fun l => Polynomial.C (v l)) = v := by
    funext l
    simp
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_X, this]

theorem derivative_aeval_substitution {R : Type} [CommRing R] [i₂ : Algebra ℤ (Polynomial R)] (v : ℕ → R)
    (p : MvPolynomial ℕ ℤ) :
    Polynomial.derivative (aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (v l)) p) =
      aeval (bound_of_adjoint_spectral_condition Polynomial.X fun l => Polynomial.C (v l)) (pderiv 0 p) := by
  obtain rfl : i₂ = Polynomial.algebraOfAlgebra := Subsingleton.elim _ _
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp =>
    cases j with
    | zero => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring
    | succ k => simp [hp, Polynomial.derivative_mul, Derivation.leibniz, pderiv_X]; ring

theorem transfer_of_surjective_reindexing (hC : bombieri_lang_height_bound_2) {R : Type} [CommRing R] [i : Algebra ℤ R] (x : ℕ → R) (p : Sea_100) :
    p.val x = aeval x (Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) p) := by
  obtain rfl : i = Ring.toIntAlgebra R := Subsingleton.elim _ _
  exact (hC p p).2.2.2.2.2.1 R x

theorem derivation_val_eq_aeval_pderiv (hC : bombieri_lang_height_bound_2) (p : Sea_100) (l : ℕ) :
    Sea_100.val (X : ℕ → MvPolynomial ℕ ℤ) (p.derivation_complexity_bound l) = pderiv l (Sea_100.val X p) :=
  (hC p p).2.2.2.1 l

theorem eval_indexed_polynomial {R : Type} [CommRing R] [i₁ : Algebra ℤ R] (z : ℕ → R) (i : ℕ)
    (T : List ℕ) (p : MvPolynomial ℕ ℤ) :
    aeval (bound_of_adjoint_spectral_condition (z i) (exists_independent_subfamily_span_eq T z)) p = aeval z (bind₁ (bound_of_adjoint_spectral_condition (X i) (exists_independent_subfamily_span_eq T X)) p) := by
  obtain rfl : i₁ = Ring.toIntAlgebra R := Subsingleton.elim _ _
  rw [aeval_bind₁]
  have h : (fun l => aeval z (bound_of_adjoint_spectral_condition (X i) (exists_independent_subfamily_span_eq T (X : ℕ → MvPolynomial ℕ ℤ)) l)) =
      bound_of_adjoint_spectral_condition (z i) (exists_independent_subfamily_span_eq T z) := by
    funext l
    cases l with
    | zero => simp
    | succ l =>
      have := congrFun (comp_select_coordinates (aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) (map_zero _) T X) l
      simp only [Function.comp_apply] at this
      have hz : (⇑(aeval z : MvPolynomial ℕ ℤ →ₐ[ℤ] R) ∘ X) = z := by
        funext j
        simp
      rw [prepend_succ, prepend_succ, this, hz]
  rw [h]

theorem aeval_vars_eq_map {n : ℕ} (g : MvPolynomial (Fin n) ℚ) :
    aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = map (algebraMap ℚ ℂ) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp]

theorem algebraic_independent_const_add_var {n : ℕ} (y : Fin n → ℂ) :
    AlgebraicIndependent ℚ fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l :
      MvPowerSeries (Fin n) ℂ) := by
  rw [algebraicIndependent_iff]
  intro g hg
  let t' : Fin n → MvPolynomial (Fin n) ℂ := fun l => MvPolynomial.C (y l) + X l
  let s : MvPolynomial (Fin n) ℂ →+* MvPolynomial (Fin n) ℂ :=
    (aeval fun l => X l - MvPolynomial.C (y l)).toRingHom
  have h₁ : ((↑) : MvPolynomial (Fin n) ℂ → MvPowerSeries (Fin n) ℂ) (aeval t' g) = 0 := by
    have h : (⇑MvPolynomial.coeToMvPowerSeries.ringHom ∘ t') =
        fun l => (MvPowerSeries.C (y l) + MvPowerSeries.X l : MvPowerSeries (Fin n) ℂ) := by
      funext l
      simp [t']
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_aeval_1, h, hg]
  have h₂ : aeval t' g = 0 := MvPolynomial.coe_injective (Fin n) ℂ
    (by rw [h₁, MvPolynomial.coe_zero])
  have h₃ : aeval (X : Fin n → MvPolynomial (Fin n) ℂ) g = 0 := by
    have := congrArg s h₂
    have h : (⇑s ∘ t') = X := by
      funext l
      simp [s, t']
    rwa [map_aeval_1, map_zero, h] at this
  rw [aeval_vars_eq_map] at h₃
  exact map_injective _ (algebraMap ℚ ℂ).injective (by simpa using h₃)

end w_arith.SearchHeights_1.local_valuation_condition_2
