module
public import P.IsScalarMatrix_M39924
public import P.ValuationEvalLePow_M49128
public import P.AnalyticOrderDiscriminantEvalBound_M82635
public import P.ExistsAnalyticDiscriminantFactor_M80761
public import P.ContinuousFactorizationNearPuncture_M55931
public import P.HasDerivAtModularJ_M27299

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open Polynomial UpperHalfPlane Filter

private lemma analytic_at_modular_discriminant (τ : ℍ) :
    AnalyticAt ℂ (fun z : ℂ => modular_discriminant (ofComplex z)) (τ : ℂ) :=
  (DifferentiableOn.analyticOnNhd (fun z hz =>
    (has_deriv_at_modular_j ⟨z, hz⟩).differentiableAt.differentiableWithinAt)
    isOpen_upperHalfPlaneSet) τ τ.im_pos

private lemma eval_comp_specialize_first {K : Subfield ℂ} (x₀ : K) (y : ℂ) :
    (evalRingHom y).comp ((mapRingHom K.subtype).comp
      (MvPolynomial.eval₂Hom (Polynomial.C.comp (RingHom.id K)) ![Polynomial.C x₀, Polynomial.X])) =
    (MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype) := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp
  · intro i
    fin_cases i <;> simp

private lemma map_specialize_eval {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (x₀ : K) (y : ℂ) :
    ((specialize_bivariate_coeffs_1 (RingHom.id K) Q x₀).map (mapRingHom K.subtype)).map (evalRingHom y) =
      Q.map ((MvPolynomial.eval ![(x₀ : ℂ), y]).comp (MvPolynomial.map K.subtype)) := by
  rw [specialize_bivariate_coeffs_1, Polynomial.map_map, Polynomial.map_map, RingHom.comp_assoc,
    ← eval_comp_specialize_first x₀ y]

theorem map_eval_modular_discriminant {K : Subfield ℂ} (Q : Polynomial (MvPolynomial (Fin 2) K))
    (hQ : Q.Monic) {ιF : Type} [Fintype ιF] (F : ιF → ℍ → ℍ → ℂ)
    (height_bound_prod : ∀ z₁ z₂ : ℍ, Q.map ((MvPolynomial.eval ![modular_discriminant z₁, modular_discriminant z₂]).comp
      (MvPolynomial.map K.subtype)) = ∏ k, (X - C (F k z₁ z₂)))
    (τ₀ τ₁ : ℍ) (x₀ x₁ : K) (hx₀ : (x₀ : ℂ) = modular_discriminant τ₀) (hx₁ : (x₁ : ℂ) = modular_discriminant τ₁)
    (h0 : modular_discriminant τ₁ ≠ 0) (h1728 : modular_discriminant τ₁ ≠ 1728) (e : ℕ)
    (hF : ∀ k, AnalyticAt ℂ (fun z => F k τ₀ (ofComplex z)) τ₁ ∧
      (e : ℕ∞) ≤ analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁) :
    (∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ (specialize_bivariate_coeffs_1 (RingHom.id K) Q x₀).coeff i) ∧
    ∀ (k₀ : ιF) (H : ℂ → ℂ), ContinuousAt H τ₁ →
      (∀ᶠ z in nhds (τ₁ : ℂ), F k₀ τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * H z) →
      ∀ h : H τ₁ ∈ K, (specialized_coefficient_polynomial (specialize_bivariate_coeffs_1 (RingHom.id K) Q x₀) x₁ e).IsRoot ⟨H τ₁, h⟩ := by
  classical
  set S := specialize_bivariate_coeffs_1 (RingHom.id K) Q x₀ with hS
  have h_monic_33 : S.Monic := hQ.map _
  have h_mem_2329 : S.natDegree = Q.natDegree := hQ.natDegree_map _
  have hcard : Fintype.card ιF = Q.natDegree := by
    have h := congrArg natDegree (height_bound_prod τ₀ τ₀)
    rw [hQ.natDegree_map, natDegree_prod_of_monic _ _ (fun k _ => monic_X_sub_C _)] at h
    simpa using h.symm
  have hP : ∀ w : ℍ, (S.map (mapRingHom K.subtype)).map (evalRingHom (modular_discriminant w)) =
      ∏ k, (X - C (F k τ₀ w)) := by
    intro w
    rw [hS, map_specialize_eval, hx₀]
    exact height_bound_prod τ₀ w
  have h_loc_16179 : ∀ i ≤ Q.natDegree, ∀ z : ℂ,
      ((S.coeff i).map K.subtype).eval (modular_discriminant (ofComplex z)) =
        ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) := by
    intro i hi z
    have h3 := congrArg (fun p => p.coeff i) (hP (ofComplex z))
    simp only [coeff_map, coe_mapRingHom, coe_evalRingHom] at h3
    rw [h3]
    simp_rw [sub_eq_add_neg, ← map_neg C]
    rw [Finset.prod_X_add_C_coeff _ _ (by simpa [hcard] using hi)]
    simp only [Finset.card_univ, hcard]
  have hdvd : ∀ i, (X - C x₁) ^ ((Q.natDegree - i) * e) ∣ S.coeff i := by
    intro i
    by_cases hi : i ≤ Q.natDegree
    swap
    · simp [Nat.sub_eq_zero_of_le (le_of_not_ge hi)]
    apply analytic_order_discriminant_eval_bound K.subtype _ τ₁ x₁ hx₁ h0 h1728
    rw [show (fun z : ℂ => ((S.coeff i).map K.subtype).eval (modular_discriminant (ofComplex z))) =
      fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
          ∏ k ∈ t, -F k τ₀ (ofComplex z) from funext (h_loc_16179 i hi)]
    have hg : ∀ k, ∃ g : ℂ → ℂ, AnalyticAt ℂ g τ₁ ∧
        ∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (z - τ₁) ^ e • g z :=
      fun k => (natCast_le_analyticOrderAt (hF k).1).mp (hF k).2
    choose g hga h_loc_14390 using hg
    refine (natCast_le_analyticOrderAt ?_).mpr
      ⟨fun z => ∑ t ∈ (Finset.univ : Finset ιF).powersetCard (Q.natDegree - i),
        ∏ k ∈ t, -g k z, ?_, ?_⟩
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hF k).1.neg
    · exact Finset.analyticAt_fun_sum _ fun t _ =>
        Finset.analyticAt_fun_prod _ fun k _ => (hga k).neg
    · filter_upwards [Filter.eventually_all.mpr h_loc_14390] with z hz
      rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_powersetCard] at ht
      rw [Finset.prod_congr rfl fun k _ => show -F k τ₀ (ofComplex z) =
        (z - τ₁) ^ e * -g k z by rw [hz k, smul_eq_mul]; ring]
      rw [Finset.prod_mul_distrib, Finset.prod_const, ht.2, ← pow_mul, mul_comm e]
  refine ⟨hdvd, ?_⟩
  intro k₀ H h_loc_1738 h_mem_2347 hmem
  have hq : ∀ k, ∃ WeightedPullbackData : ℂ → ℂ, AnalyticAt ℂ WeightedPullbackData τ₁ ∧
      (∀ᶠ z in nhds (τ₁ : ℂ), F k τ₀ (ofComplex z) = (modular_discriminant (ofComplex z) - modular_discriminant τ₁) ^ e * WeightedPullbackData z) ∧
      (analyticOrderAt (fun z => F k τ₀ (ofComplex z)) τ₁ = e → WeightedPullbackData τ₁ ≠ 0) :=
    fun k => exists_analytic_discriminant_factor (hF k).1 h0 h1728 e (hF k).2
  choose WeightedPullbackData h_arg_5700 h_arg_980 _ using hq
  let H' : ιF → ℂ → ℂ := fun k => if k = k₀ then H else WeightedPullbackData k
  have h_loc_2793 := analytic_at_modular_discriminant τ₁
  have h_loc_4412 : ∀ᶠ z in nhdsWithin (τ₁ : ℂ) {(τ₁ : ℂ)}ᶜ, modular_discriminant (ofComplex z) ≠ (x₁ : ℂ) := by
    rcases h_loc_2793.eventually_eq_or_eventually_ne (analyticAt_const (v := (x₁ : ℂ))) with h | h
    · exfalso
      have htop : ((2 : ℕ) : ℕ∞) ≤ analyticOrderAt
          (fun z : ℂ => ((X - C x₁).map K.subtype).eval (modular_discriminant (ofComplex z))) (τ₁ : ℂ) := by
        rw [analyticOrderAt_eq_top.mpr]
        · exact le_top
        · filter_upwards [h] with z hz
          simp [hz]
      have hd := analytic_order_discriminant_eval_bound K.subtype (X - C x₁) τ₁ x₁ hx₁ h0 h1728 2 htop
      have := natDegree_le_of_dvd hd (X_sub_C_ne_zero x₁)
      simp at this
    · exact h
  have scaled_root_bound := continuous_factorization_near_puncture (Q := S.map (mapRingHom K.subtype))
    (h_monic_33.map _) (x := (x₁ : ℂ)) (z₀ := (τ₁ : ℂ)) (e := e)
    (J := fun z => modular_discriminant (ofComplex z)) h_loc_2793.continuousAt
    (by simp only [ofComplex_apply, hx₁]) h_loc_4412
    (F := fun k z => F k τ₀ (ofComplex z)) (H := H')
    (fun k => by
      by_cases hk : k = k₀
      · simp only [H', hk, ite_true]; exact h_loc_1738
      · simp only [H', hk, ite_false]; exact (h_arg_5700 k).continuousAt)
    (by
      refine Filter.eventually_all.mpr fun k => ?_
      by_cases hk : k = k₀
      · subst hk
        filter_upwards [h_mem_2347] with z hz
        simp only [H', ite_true, hz, hx₁]
      · filter_upwards [h_arg_980 k] with z hz
        simp only [H', hk, ite_false, hz, hx₁])
    (Filter.Eventually.of_forall fun z => hP (ofComplex z))
    (by
      intro i
      rw [(h_monic_33).natDegree_map, h_mem_2329, coeff_map, coe_mapRingHom]
      simpa using Polynomial.map_dvd K.subtype (hdvd i))
    k₀
  simp only [H', ite_true] at scaled_root_bound
  rw [← isRoot_map_iff (f := K.subtype) Subtype.coe_injective, map_specialized_polynomial_1]
  exact scaled_root_bound

end Corollaries_1.SubspaceDegree
