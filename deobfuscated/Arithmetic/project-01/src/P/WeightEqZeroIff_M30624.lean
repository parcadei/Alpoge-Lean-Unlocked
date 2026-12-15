module
public import P.PolynomialFamilyHypothesis_M62118

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.ExplicitInequalities_1

open w_arith.AbelianHeights_1 MvPolynomial

private theorem weight_eq_zero_iff_2 {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h wed_100 => (h wed_100).resolve_left wed_100, fun h wed_100 => .inr (h wed_100)⟩

private theorem weight_zero_component_eq_aeval {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v wed_100 => ?_
      simp only [(weight_eq_zero_iff_2 w s).mp hs v wed_100, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, wed_100, hwv⟩ := not_forall₂.mp (mt (weight_eq_zero_iff_2 w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero wed_100 (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp wed_100)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem eval_constant_coeff_mem_ideal (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.eventually_filtration_succ_eq _ hq 0
  rw [weight_zero_component_eq_aeval, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem polynomial_ideal_condition_6 : polynomial_growth_condition_21 := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (eval_constant_coeff_mem_ideal 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end w_arith.AbelianHeights_1.ExplicitInequalities_1
