import P.ExistsGeometricBoundOfGenerators_M55803

noncomputable section

namespace w_arith.SearchHeights_1.generator_valuation_comparison_condition

open MvPolynomial V.SchemeSetting_1

@[simp] theorem prepend_zero_index {R : Type} (a : R) (x : ℕ → R) : bound_of_adjoint_spectral_condition a x 0 = a := rfl

@[simp] theorem prepend_succ {R : Type} (a : R) (x : ℕ → R) (i : ℕ) : bound_of_adjoint_spectral_condition a x (i + 1) = x i := rfl

theorem val_map_ring_hom {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (x : ℕ → R) (p : Sea_100) :
    f (p.val x) = p.val (f ∘ x) := by
  simp only [Sea_100.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  simp [map_list_prod, List.map_map, apply_ite f]

theorem aeval_aeval_int {σ τ A : Type} [CommRing A] (g : τ → A) (h : σ → MvPolynomial τ ℤ) (P : MvPolynomial σ ℤ) :
    aeval g (aeval h P) = aeval (fun i => aeval g (h i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem derivation_mv_polynomial_aeval {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)
    (x : ℕ → A) (s : Finset ℕ) (hs : ∀ i ∉ s, D (x i) = 0) (P : MvPolynomial ℕ ℤ) :
    D (aeval x P) = ∑ i ∈ s, aeval x (pderiv i P) * D (x i) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval x (pderiv i (p * X n)) =
        aeval x (pderiv i p) * x n + if n = i then aeval x p else 0 := by
      intro i
      rw [pderiv_mul, pderiv_X]
      by_cases h : n = i <;> simp [h]
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul]
    simp only [h1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mul_sum]
    by_cases hn : n ∈ s
    · simp only [hn, ↓reduceIte]
      rw [add_comm]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    · simp only [hn, ↓reduceIte, hs n hn, mul_zero, add_zero, zero_add]
      exact Finset.sum_congr rfl fun i _ => by ring

theorem derivation_val_eq_sum_of_vanish_off_finset (hL : bombieri_lang_height_bound_2) {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (D : Derivation R A A) (x : ℕ → A) (s : Finset ℕ) (hs : ∀ i ∉ s, D (x i) = 0) (p : Sea_100) :
    D (p.val x) = ∑ i ∈ s, (p.derivation_complexity_bound i).val x * D (x i) := by
  obtain ⟨-, -, -, hd, -, wed_100, -⟩ := hL p p
  rw [wed_100 A x, derivation_mv_polynomial_aeval D x s hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨-, -, -, -, -, hv', -⟩ := hL (p.derivation_complexity_bound i) p
  rw [hv' A x, hd i]

theorem is_algebraic_of_derivative_ne_zero (hL : bombieri_lang_height_bound_2) {K : Type} [Field K] [CharZero K] (S : Subalgebra ℚ K) (Q : Sea_100) (a : K)
    (y : ℕ → K) (hy : ∀ i, y i ∈ S) (h0 : Q.val (bound_of_adjoint_spectral_condition a y) = 0) (h1 : (Q.derivation_complexity_bound 0).val (bound_of_adjoint_spectral_condition a y) ≠ 0) :
    IsAlgebraic S a := by
  let w : ℕ → Polynomial S := bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C ⟨y i, hy i⟩
  have hw : ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) ∘ w = bound_of_adjoint_spectral_condition a y := by
    funext i; cases i <;> simp [w]
  refine ⟨Q.val w, fun hq => h1 ?_, ?_⟩
  · have hd := derivation_val_eq_sum_of_vanish_off_finset hL (Polynomial.derivative' (R := S)) w {0} ?_ Q
    · rw [hq, map_zero, Finset.sum_singleton] at hd
      have h2 : (Q.derivation_complexity_bound 0).val w = 0 := by simpa [w] using hd.symm
      have h3 := val_map_ring_hom ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) w (Q.derivation_complexity_bound 0)
      rw [h2, hw, map_zero] at h3
      exact h3.symm
    · intro i hi
      cases i with
      | zero => simp at hi
      | succ i => simp [w]
  · have h3 := val_map_ring_hom ((Polynomial.aeval a : Polynomial S →ₐ[S] K) : Polynomial S →+* K) w Q
    rw [hw, h0] at h3
    exact h3

theorem exists_aeval_clear_denominators (D Φ : MvPolynomial ℕ ℤ) : ∃ (k : ℕ) (Ψ : MvPolynomial ℕ ℤ),
    ∀ (E : Type) [Field E] (w : ℕ → E), aeval w D ≠ 0 →
      aeval (bound_of_adjoint_spectral_condition (aeval w D)⁻¹ w) Φ * aeval w D ^ k = aeval w Ψ := by
  let Φ' : Polynomial (MvPolynomial ℕ ℤ) := aeval (bound_of_adjoint_spectral_condition Polynomial.X fun i => Polynomial.C (X i)) Φ
  refine ⟨Φ'.natDegree, Φ'.reverse.eval D, fun E _ w hd => ?_⟩
  let f : MvPolynomial ℕ ℤ →+* E := (aeval w : MvPolynomial ℕ ℤ →ₐ[ℤ] E)
  have hΦ : ∀ z : E, aeval (bound_of_adjoint_spectral_condition z w) Φ = Φ'.eval₂ f z := by
    intro z
    induction Φ using MvPolynomial.induction_on with
    | C a =>
      simp only [Φ', algHom_C, eq_intCast, ← Polynomial.C_eq_intCast, Polynomial.eval₂_C]
      simp [f]
    | add p q hp hq => simp_all [Φ']
    | mul_X p n hp =>
      simp only [Φ', map_mul, aeval_X, Polynomial.eval₂_mul] at hp ⊢
      rw [hp]
      congr 1
      cases n <;> simp [f]
  have := invertibleOfNonzero (inv_ne_zero hd)
  have hr := Polynomial.eval₂_reverse_mul_pow f (aeval w D)⁻¹ Φ'
  rw [invOf_eq_inv, inv_inv] at hr
  rw [hΦ, ← hr, mul_assoc, ← mul_pow, inv_mul_cancel₀ hd, one_pow, mul_one]
  exact Polynomial.eval₂_at_apply f D

end w_arith.SearchHeights_1.generator_valuation_comparison_condition
