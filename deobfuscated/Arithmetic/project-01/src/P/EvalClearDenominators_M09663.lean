module
public import P.DerivationMinorTerm_M40232

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
open MvPolynomial w_arith.V.EffectiveForm_1


private def scaled_polynomial_substitution {R σ τ : Type} [CommRing R] (f : MvPolynomial σ R) (p : σ → Polynomial (MvPolynomial τ R))
    (Δ : MvPolynomial τ R) (d : ℕ) : Polynomial (MvPolynomial τ R) :=
  ∑ a ∈ f.support, Polynomial.C (C (f.coeff a)) * (∏ i ∈ a.support, p i ^ a i) *
    Polynomial.C Δ ^ (d - a.sum fun _ e => e)

private theorem eval_clear_denominators {R S σ τ : Type} [CommRing R] [CommRing S] (f : MvPolynomial σ R)
    (p : σ → Polynomial (MvPolynomial τ R)) (Δ : MvPolynomial τ R) {d : ℕ} (hd : f.totalDegree ≤ d)
    (ψ : MvPolynomial τ R →+* S) (y : S) (D : Sˣ) (hD : ψ Δ = D) :
    (scaled_polynomial_substitution f p Δ d).eval₂ ψ y = D ^ d * eval₂ (ψ.comp C) (fun i => (D⁻¹ : Sˣ).1 * (p i).eval₂ ψ y) f := by
  rw [scaled_polynomial_substitution, Polynomial.eval₂_finset_sum, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hk : (a.sum fun _ e => e) ≤ d := (le_totalDegree ha).trans hd
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hk
  have hu : ((D : S) * (D⁻¹ : Sˣ).1) ^ (a.sum fun _ e => e) = 1 := by rw [Units.mul_inv, one_pow]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_finset_prod, Polynomial.eval₂_pow, Polynomial.eval₂_C, hD,
    mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, RingHom.coe_comp, Function.comp_apply]
  rw [he, Nat.add_sub_cancel_left, pow_add]
  change _ = _ * (_ * ((D⁻¹ : Sˣ).1 ^ (a.sum fun _ e => e) * _))
  linear_combination (-(ψ (C (f.coeff a)) * (∏ i ∈ a.support, (p i).eval₂ ψ y ^ a i) * (D : S) ^ e)) * hu

public theorem valuation_polynomial_condition_23 : derivation_minor_etale_valuation_condition := by
  intro h_loc_4065 ι α β γ K _ _ _ _ s ρ n w θ u v π p _ hp G hG
  classical
  let cast : MvPolynomial (Fin (n + 2)) ℤ →+* MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) :=
    MvPolynomial.map (Int.castRingHom _)
  let AdmissibleMatrixHypotheses := π.F.map cast
  let h_loc_11903 := cast π.Δ
  let h_loc_15665 : Option ι → Polynomial (MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) := fun o => (π.num o).map cast
  let q := scaled_polynomial_substitution G h_loc_15665 h_loc_11903 G.totalDegree
  have h_ne_zero_901 : h_loc_11903 ≠ 0 := by
    intro h0
    have hc : ((π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree) : ℤ) : Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) = 0 := by
      have := congrArg (fun P : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) =>
        P.coeff (Finsupp.single 0 π.Δ.totalDegree)) h0
      simp only [h_loc_11903, cast, coeff_map, eq_intCast] at this
      exact this
    have hm := π.ne_zero.2.2.1
    have hmem : Finsupp.single 0 π.Δ.totalDegree ∈ π.Δ.support := mem_support_iff.mpr hm
    have hle : (π.Δ.coeff (Finsupp.single 0 π.Δ.totalDegree)).natAbs ≤ 2 ^ s :=
      (Finset.single_le_sum (f := fun a => (π.Δ.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hmem).trans
        π.size.2.2.1.2
    rw [CharP.intCast_eq_zero_iff (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) p] at hc
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) (Int.natCast_dvd.mp hc)
    omega
  have h_monic_23 : AdmissibleMatrixHypotheses.Monic := π.monic.1.map cast
  have hsep : Polynomial.C h_loc_11903 ∈ Ideal.span {AdmissibleMatrixHypotheses, AdmissibleMatrixHypotheses.derivative} := by
    have := Ideal.mem_map_of_mem (Polynomial.mapRingHom cast) π.separable
    rw [Ideal.map_span, Set.image_pair] at this
    simpa [AdmissibleMatrixHypotheses, h_loc_11903, Polynomial.derivative_map] using this
  have hint : ∀ (S : Type) [Field S] (i : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) →+* S)
      (O : ValuationSubring S) (f : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) (y : S),
      Function.Injective i → Prime f → f ∣ h_loc_11903 → (∀ a, i a ∈ O ∧ (O.valuation (i a) < 1 ↔ f ∣ a)) →
        AdmissibleMatrixHypotheses.eval₂ i y = 0 → q.eval₂ i y / i h_loc_11903 ^ G.totalDegree ∈ O := by
    intro S _ i O f y hi hf h_loc_19515 hO h_lt_369
    letI : Algebra (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) S := (i.comp C).toAlgebra
    let t : Fin (n + 2) → S := fun j => i (X j)
    have hk : (aeval t : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) →ₐ[Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p] S).toRingHom = i := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [aeval_C, RingHom.algebraMap_toAlgebra]
      · intro j; simp [t]
    have int_109 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = i.comp cast := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [cast]
      · intro j; simp [t, cast]
    have h_loc_7545 : aeval t π.Δ = i h_loc_11903 := congrArg (fun φ : _ →+* S => φ π.Δ) int_109
    have h_loc_24000 : auxiliary_valuation_data π O t y f := by
      refine ⟨?_, hf, h_loc_19515, fun a => ?_, ?_⟩
      · intro a b hab
        apply hi
        simpa [← hk] using hab
      · have : aeval t a = i a := congrArg (fun φ : _ →+* S => φ a) hk
        rw [this]; exact hO a
      · rw [int_109, ← Polynomial.eval₂_map]; exact h_lt_369
    have hmem := hG S O t y f h_loc_24000
    have hD : i h_loc_11903 ≠ 0 := fun h0 => h_ne_zero_901 (hi (by rw [h0, map_zero]))
    have hq := eval_clear_denominators G h_loc_15665 h_loc_11903 le_rfl i y (Units.mk0 _ hD) rfl
    have com_102 : aeval (derivation_minor_term π t y) G =
        eval₂ (i.comp C) (fun o => ((Units.mk0 _ hD)⁻¹ : Sˣ).1 * (h_loc_15665 o).eval₂ i y) G := by
      rw [aeval_def]
      congr 1
      funext o
      simp only [derivation_minor_term, Units.val_inv_eq_inv_val, Units.val_mk0, h_loc_15665, Polynomial.eval₂_map, ← int_109, h_loc_7545]
    rw [hq, ← com_102, Units.val_mk0, mul_div_cancel_left₀ _ (pow_ne_zero _ hD)]
    exact hmem
  obtain ⟨P0, hP0⟩ := h_loc_4065 (MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) AdmissibleMatrixHypotheses q h_loc_11903 G.totalDegree h_monic_23 h_ne_zero_901 hsep
    (fun S _ i O f y hi hf h_loc_19515 hO h_lt_369 => hint S i O f y hi hf h_loc_19515 hO h_lt_369)
  refine ⟨P0.eval₂ (rename (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none), ?_⟩
  intro S _ _ t y D hD h_lt_369
  let ψ := (aeval t : MvPolynomial (Fin (n + 2)) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) →ₐ[Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p] S).toRingHom
  have int_109 : (aeval t : MvPolynomial (Fin (n + 2)) ℤ →ₐ[ℤ] S).toRingHom = ψ.comp cast := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [cast, ψ]
    · intro j; simp [cast, ψ]
  have h_loc_23782 : ψ h_loc_11903 = D := by
    rw [show ψ h_loc_11903 = (ψ.comp cast) π.Δ from rfl, ← int_109]; exact hD
  have hP : aeval (fun o : Option (Fin (n + 2)) => o.elim y t)
      (P0.eval₂ (rename (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom (X none)) = P0.eval₂ ψ y := by
    have := Polynomial.hom_eval₂ P0 (rename (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom
      (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom (X none)
    have hc : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom.comp (rename (R := Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p) (some : Fin (n + 2) → Option (Fin (n + 2)))).toRingHom = ψ :=
      MvPolynomial.ringHom_ext (fun c => by simp [ψ]) (fun j => by simp [ψ])
    have hx : (aeval (fun o : Option (Fin (n + 2)) => o.elim y t)).toRingHom
        (X none : MvPolynomial (Option (Fin (n + 2))) (Ari_102.PrimeLocalAnalysis.padic_matrix_set_transform p)) = y := by simp
    rw [hc, hx] at this
    exact this
  have h_loc_16008 : AdmissibleMatrixHypotheses.eval₂ ψ y = 0 := by rw [Polynomial.eval₂_map, ← int_109]; exact h_lt_369
  have key : ψ h_loc_11903 ^ G.totalDegree * P0.eval₂ ψ y = AdmissibleMatrixHypotheses.derivative.eval₂ ψ y * q.eval₂ ψ y := by
    have h1 := congrArg (fun P => P.eval₂ ψ y) (Polynomial.modByMonic_add_div (AdmissibleMatrixHypotheses.derivative * q) AdmissibleMatrixHypotheses)
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_mul, hP0, h_loc_16008, zero_mul, add_zero, Polynomial.eval₂_pow,
      Polynomial.eval₂_C, map_pow] at h1
    exact h1
  have hq := eval_clear_denominators G h_loc_15665 h_loc_11903 le_rfl ψ y D h_loc_23782
  have has_deriv_at_radial_eval : AdmissibleMatrixHypotheses.derivative.eval₂ ψ y = π.F.derivative.eval₂ (aeval t).toRingHom y := by
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, ← int_109]
  have hG' : eval₂ (ψ.comp C) (fun o => (D⁻¹ : Sˣ).1 * (h_loc_15665 o).eval₂ ψ y) G =
      aeval (fun o => D⁻¹.1 * (π.num o).eval₂ (aeval t).toRingHom y) G := by
    rw [aeval_def]
    congr 1
    · exact RingHom.ext fun c => aeval_C _ _
    · funext o; simp only [h_loc_15665, Polynomial.eval₂_map, ← int_109]
  rw [hP]
  rw [h_loc_23782, hq, has_deriv_at_radial_eval, hG'] at key
  apply (D.isUnit.pow G.totalDegree).mul_left_cancel
  rw [key]; ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion.valuation_growth_bound
