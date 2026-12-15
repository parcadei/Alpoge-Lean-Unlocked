import P.ModelLiftingPrinciples_M83199

noncomputable section

open MvPolynomial

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.absolute_value_comparison_4.UnivariateSpecialization

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

private lemma aeval_smul_of_is_homogeneous {σ R B : Type} [CommRing R] [CommRing B] [Algebra R B]
    {P : MvPolynomial σ R} {n : ℕ} (h : P.IsHomogeneous n) (c : B) (x : σ → B) :
    aeval (c • x) P = c ^ n * aeval x P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i ∈ d.support, d i = n := by
    have := h (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    exists_weighted_homogeneous_monic_relation]
  ring

private lemma value_map_of_derivation_compatibility {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    (Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ) (G : CommonFormallyEtaleHypersurfaceChart B) : value_1 Δ (map f G) = f (value_1 Δ G) := by
  simp only [value_1, coeff_map]
  rw [aeval_def, aeval_def, hom_eval₂, RingHom.ext_int (f.comp (algebraMap ℤ B)) (algebraMap ℤ C)]

private lemma aeval_smul_homogeneous_map {B C : Type} [CommRing B] [CommRing C] (f : B →+* C)
    {P : MvPolynomial (Fin 3) B} {n : ℕ} (h : P.IsHomogeneous n) (c : C) (Y : Fin 3 → B) :
    aeval (c • fun k => f (Y k)) (map f P) = c ^ n * f (eval Y P) := by
  rw [aeval_smul_of_is_homogeneous (h.map f)]
  congr 1
  rw [aeval_def, eval₂_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left]
  rfl

theorem exceptional_power_factorization (hsq : intermediate_field_valuation_extension_condition) {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : ternary_form_condition δ Δ) {A K : Type} [CommRing A] [Field K] (ι : A →+* K) {G : CommonFormallyEtaleHypersurfaceChart A}
    (hG : G.IsHomogeneous δ) {Y : Fin 3 → A} (hY : eval Y G = 0) {t : K}
    (ht : ∀ k, t * ι (eval Y (pderiv k G)) ∈ ι.range) (j : Fin 3) :
    (∃ (n : ℕ) (a : A), t ^ 2 * ι (value_1 Δ G) * ι (Y j) ^ n = ι a) ∧
      ∃ (n : ℕ) (a : A), t * ι (value_1 Δ G) * ι (Y j) ^ n = ι a := by
  by_cases h0 : ι (Y j) = 0
  · exact ⟨⟨1, 0, by simp [h0]⟩, ⟨1, 0, by simp [h0]⟩⟩
  have hu : IsUnit (ι (Y j)) := isUnit_iff_ne_zero.mpr h0
  let R := Localization.Away (Y j)
  let φ : R →+* K := IsLocalization.Away.lift (Y j) hu
  have hφ : ∀ a : A, φ (algebraMap A R a) = ι a := IsLocalization.Away.lift_eq (Y j) hu
  let u : R := IsLocalization.Away.invSelf (Y j)
  let x : Fin 3 → R := u • fun k => algebraMap A R (Y k)
  let growth_subalgebra : CommonFormallyEtaleHypersurfaceChart R := map (algebraMap A R) G
  let S : Subring K := φ.range
  have h_inj_90 : ∀ a : A, ι a ∈ S := fun a => ⟨algebraMap A R a, hφ a⟩
  have h_loc_13001 : ∀ r : R, φ r ∈ S := fun r => ⟨r, rfl⟩
  have hx : x j = 1 := by
    simp only [x, Pi.smul_apply, smul_eq_mul, u]
    rw [mul_comm]
    exact IsLocalization.Away.mul_invSelf (Y j)
  have h_loc_14348 : ∀ k, prime_factors_at_chart growth_subalgebra x k = u ^ (δ - 1) * algebraMap A R (eval Y (pderiv k G)) := by
    intro k
    simp only [prime_factors_at_chart, growth_subalgebra, x]
    rw [pderiv_map, aeval_smul_homogeneous_map (algebraMap A R) hG.pderiv u Y]
  have house_zero_2 : eval x growth_subalgebra = 0 := by
    have h := aeval_smul_homogeneous_map (algebraMap A R) hG u Y
    change (aeval x) growth_subalgebra = 0
    simp only [growth_subalgebra, x]
    rw [h, hY, map_zero, mul_zero]
  let I : Ideal R := Ideal.span (Set.range (prime_factors_at_chart growth_subalgebra x))
  have h_loc_2452 := (hsq δ Δ hδ hΔ R growth_subalgebra x j I (hG.map _) hx (fun k => Ideal.subset_span ⟨k, rfl⟩)).1 house_zero_2
  have com_102 : φ (value_1 Δ growth_subalgebra) = ι (value_1 Δ G) := by
    simp only [growth_subalgebra]
    rw [value_map_of_derivation_compatibility, hφ]
  let T : Ideal R :=
    { carrier := {z | t * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_loc_13001 c) hz }
  let adjoint_translation_formula : Ideal R :=
    { carrier := {z | t ^ 2 * φ z ∈ S}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add, mul_add] at *
        exact S.add_mem ha hb
      zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, mul_zero]; exact S.zero_mem
      smul_mem' := fun c z hz => by
        simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
        rw [mul_left_comm]
        exact S.mul_mem (h_loc_13001 c) hz }
  have h_le_1328 : I ≤ T := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    show t * φ (prime_factors_at_chart growth_subalgebra x k) ∈ S
    rw [h_loc_14348, map_mul, map_pow, hφ, mul_left_comm]
    obtain ⟨a, ha⟩ := ht k
    refine S.mul_mem (S.pow_mem (h_loc_13001 u) _) ?_
    rw [← ha]
    exact h_inj_90 a
  have h_le_5512 : I ^ 2 ≤ adjoint_translation_formula := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    show t ^ 2 * φ (a * b) ∈ S
    have h1 : t * φ a ∈ S := h_le_1328 ha
    have h2 : t * φ b ∈ S := h_le_1328 hb
    rw [map_mul, show t ^ 2 * (φ a * φ b) = (t * φ a) * (t * φ b) by ring]
    exact S.mul_mem h1 h2
  have h_mem_1612 : t * φ (value_1 Δ growth_subalgebra) ∈ S := h_le_1328 (Ideal.pow_le_self two_ne_zero h_loc_2452)
  have h_mem_378 : t ^ 2 * φ (value_1 Δ growth_subalgebra) ∈ S := h_le_5512 h_loc_2452
  rw [com_102] at h_mem_1612 h_mem_378
  have h_loc_20170 : ∀ s ∈ S, ∃ (n : ℕ) (a : A), s * ι (Y j) ^ n = ι a := by
    rintro s ⟨r, rfl⟩
    obtain ⟨⟨a, ⟨y, hy⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers (Y j)) r
    obtain ⟨n, rfl⟩ := Submonoid.mem_powers_iff _ _ |>.mp hy
    refine ⟨n, a, ?_⟩
    have := congrArg φ (IsLocalization.mk'_spec R a (⟨Y j ^ n, hy⟩ : Submonoid.powers (Y j)))
    rw [map_mul, hφ, hφ, map_pow] at this
    exact this
  exact ⟨h_loc_20170 _ h_mem_378, h_loc_20170 _ h_mem_1612⟩

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.absolute_value_comparison_4.UnivariateSpecialization
