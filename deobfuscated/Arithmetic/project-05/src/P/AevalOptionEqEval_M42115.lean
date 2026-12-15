module
public import P.RationalEvalOfProjectiveValuation_M45519

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem aeval_option_eq_eval {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem option_equiv_partial_derivative {R σ : Type} [CommRing R] (P : MvPolynomial (Option σ) R) :
    optionEquivLeft R σ (pderiv none P) = Polynomial.derivative (optionEquivLeft R σ P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [optionEquivLeft_C]
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp =>
    cases o with
    | none => simp [Derivation.leibniz, hp, optionEquivLeft_X_none, Polynomial.derivative_mul, mul_comm]
    | some i =>
      simp [Derivation.leibniz, hp, optionEquivLeft_X_some, Polynomial.derivative_mul,
        pderiv_X_of_ne (Option.some_ne_none i), mul_comm]
theorem interpolation_of_card_bound {G : ℕ → ℕ} (hT : GrowthDualityHypotheses G) {K κ τ : Type} [Field K] [CharZero K]
    [Fintype κ] [Fintype τ] (y : τ → K) (hy : AlgebraicIndependent ℚ y) (M : ℕ)
    (hcard : Fintype.card κ + Fintype.card τ + 1 ≤ M) (Z : κ → K) (int_109 : ∀ j, Alg_102 M y (Z j)) (z : K)
    (hz : Alg_102 M y z) (halg : IsAlgebraic (gen Z) z) :
    ∃ R : Polynomial (MvPolynomial κ ℤ), 1 ≤ R.natDegree ∧ R.natDegree ≤ G M ∧ (∀ k, Bounded_1 (G M) (R.coeff k)) ∧
      R.eval₂ (aeval Z).toRingHom z = 0 ∧ aeval Z R.leadingCoeff ≠ 0 := by
  classical
  have derivation_mem_2 : Pol_100.integral_field_extension_condition_3 G := hT.1.2.2.2.1
  let E : FinitelyIndexedField := { K := K, τ := τ, y := y, indep := hy }
  have hc : E.Inv_100 M Z := ⟨show Fintype.card τ ≤ M by omega, by omega, int_109⟩
  have hw : E.Inv_100 M fun _ : Unit => z := ⟨show Fintype.card τ ≤ M by omega, by simp; omega, fun _ => hz⟩
  have h_linIndep_45 : ¬ AlgebraicIndependent (gen Z) fun _ : Unit => z := by
    rw [algebraicIndependent_unique_type_iff]
    exact fun h => h halg
  obtain ⟨P, hPb, hP0, i, h_loc_13041⟩ := derivation_mem_2 E M κ Unit Z (fun _ => z) hc hw h_linIndep_45
  let f : κ ⊕ Unit → Option κ := Sum.elim some fun _ => none
  have hfi : Function.Injective f := by rintro (a | a) (b | b) h <;> simp_all [f]
  let φ : MvPolynomial κ ℤ →+* K := (aeval Z).toRingHom
  have exi_115 : ∀ Q : MvPolynomial (κ ⊕ Unit) ℤ,
      aeval (Sum.elim Z fun _ => z) Q = (optionEquivLeft ℤ κ (rename f Q)).eval₂ φ z := by
    intro Q
    have h_loc_24996 : (fun o : Option κ => o.elim z Z) ∘ f = Sum.elim Z fun _ => z := by
      funext s
      cases s <;> rfl
    rw [← aeval_option_eq_eval, aeval_rename, h_loc_24996]
  set p := optionEquivLeft ℤ κ (rename f P) with hp
  have hpz : p.eval₂ φ z = 0 := (exi_115 P).symm.trans hP0
  have h_lt_573 : (Polynomial.derivative p).eval₂ φ z ≠ 0 := by
    rw [hp, ← option_equiv_partial_derivative, show (none : Option κ) = f (.inr i) from rfl, pderiv_rename hfi, ← exi_115]
    exact h_loc_13041
  set q := p.map φ with hq
  have hqc : ∀ k, q.coeff k = φ (p.coeff k) := fun k => Polynomial.coeff_map _ _
  have tan_101 : q ≠ 0 := by
    intro h
    apply h_lt_573
    rw [← Polynomial.eval_map, ← Polynomial.derivative_map, ← hq, h]
    simp
  set d := q.natDegree with hd
  let R : Polynomial (MvPolynomial κ ℤ) :=
    ∑ k ∈ Finset.range (d + 1), Polynomial.C (p.coeff k) * Polynomial.X ^ k
  have h_le_7125 : ∀ k, R.coeff k = if k ≤ d then p.coeff k else 0 := by
    intro k
    simp only [R, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
      Finset.mem_range, Nat.lt_succ_iff]
  have h_loc_14595 : R.map φ = q := by
    ext k
    rw [Polynomial.coeff_map, h_le_7125, hqc]
    split_ifs with hk
    · rfl
    · rw [map_zero, ← hqc]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have hpd : φ (p.coeff d) ≠ 0 := by
    rw [← hqc]
    exact Polynomial.leadingCoeff_ne_zero.mpr tan_101
  have h_loc_13445 : R.natDegree = d := by
    apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [h_le_7125]
      split_ifs
      · omega
      · rfl
    · simp only [h_le_7125, le_refl, ↓reduceIte]
      exact fun h => hpd (by rw [h, map_zero])
  have exists_normalized_moment_derivative : 1 ≤ d := by
    by_contra h
    have h_loc_1915 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have hz' : q.eval z = 0 := by rw [hq, Polynomial.eval_map]; exact hpz
    rw [h_loc_1915, Polynomial.eval_C] at hz'
    exact tan_101 (by rw [h_loc_1915, hz', map_zero])
  refine ⟨R, h_loc_13445 ▸ exists_normalized_moment_derivative, ?_, fun k => ?_, ?_, ?_⟩
  · rw [h_loc_13445]
    calc d ≤ p.natDegree := Polynomial.natDegree_map_le
      _ = (rename f P).degreeOf none := natDegree_optionEquivLeft ℤ _
      _ ≤ (rename f P).totalDegree := degreeOf_le_totalDegree _ _
      _ ≤ G M := (hPb.rename f).1
  · rw [h_le_7125]
    split_ifs
    · exact (hPb.rename f).option_equiv_coeff_constant k
    · exact bounded_zero_1 _
  · rw [← Polynomial.eval_map, h_loc_14595, hq, Polynomial.eval_map]
    exact hpz
  · simp only [Polynomial.leadingCoeff, h_loc_13445, h_le_7125, le_refl, ↓reduceIte]
    exact hpd

end Corollaries_1.LogCotangent_1.nonarchimedean_place_bound
