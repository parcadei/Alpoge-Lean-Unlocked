module
public import P.ExistsHeckeRepresentative_M90154
public import P.KroneckerLocalFactorEstimate_M76744
public import P.TorsionCoeffDivIsIntegral_M88343
public import P.IntegralPolynomialCoefficientRelation_M98085

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix MvPolynomial
open scoped MatrixGroups

private def integral_bivariate_subring (σ : Type) : Subring (MvPolynomial σ ℂ) where
  carrier := {P | ∀ m, P.coeff m ∈ integralClosure ℤ ℂ}
  mul_mem' {P Q} hP hQ m := by
    classical
    rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hP _) (hQ _)
  one_mem' m := by
    classical
    rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  add_mem' {P Q} hP hQ m := by
    rw [show (P + Q).coeff m = P.coeff m + Q.coeff m by simp]
    exact Subalgebra.add_mem _ (hP m) (hQ m)
  zero_mem' m := by
    rw [show (0 : MvPolynomial σ ℂ).coeff m = 0 by simp]
    exact Subalgebra.zero_mem _
  neg_mem' {P} hP m := by
    rw [coeff_neg]
    exact Subalgebra.neg_mem _ (hP m)

private theorem integral_constant_mem {σ : Type} {c : ℂ} (hc : IsIntegral ℤ c) :
    C c ∈ integral_bivariate_subring σ := fun m => by
  classical
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact Subalgebra.zero_mem _

private theorem variable_mem_integral_polynomials {σ : Type} (i : σ) :
    (X i : MvPolynomial σ ℂ) ∈ integral_bivariate_subring σ := fun m => by
  classical
  rw [coeff_X]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

private theorem bind_mem_valuation_polynomials {σ τ : Type} {f : σ → MvPolynomial τ ℂ}
    (hf : ∀ i, f i ∈ integral_bivariate_subring τ) {P : MvPolynomial σ ℂ} (hP : P ∈ integral_bivariate_subring σ) :
    bind₁ f P ∈ integral_bivariate_subring τ := by
  rw [P.as_sum, map_sum]
  refine Subring.sum_mem _ fun d _ => ?_
  rw [bind₁_monomial]
  exact Subring.mul_mem _ (integral_constant_mem (hP d))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hf i) _)

private theorem hecke_representative_lower_left (l : ℕ) (b : Option (Fin l)) : hecke_representative l b 1 0 = 0 := by
  cases b <;> simp [hecke_representative]

private theorem hecke_translate_coe {l : ℕ} (hl : 0 < l) (b : Option (Fin l)) (τ : ℍ) :
    ((hecke_translate l b τ : ℍ) : ℂ) =
      (((hecke_representative l b 0 0 : ℤ) : ℂ) * τ + ((hecke_representative l b 0 1 : ℤ) : ℂ)) /
        ((hecke_representative l b 1 1 : ℤ) : ℂ) := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  cases b with
  | none =>
    have has_fderiv_at_im_of_has_deriv_at : 0 < ((l : ℂ) * τ).im := by simpa using mul_pos hl' τ.im_pos
    simp only [hecke_translate, hecke_representative]
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    simp
  | some k =>
    have has_fderiv_at_im_of_has_deriv_at : 0 < (((τ : ℂ) + k.val) / l).im := by simpa using div_pos τ.im_pos hl'
    simp only [hecke_translate, hecke_representative]
    rw [ofComplex_apply_of_im_pos has_fderiv_at_im_of_has_deriv_at]
    simp

private theorem smul_hecke_translate_eq_self {l : ℕ} (hl : 0 < l) {τ₀ : ℍ} {A : Matrix (Fin 2) (Fin 2) ℤ}
    {γ : SL(2, ℤ)} {b : Option (Fin l)} (h_le_5859 : A = γ.1 * hecke_representative l b) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀) :
    γ • hecke_translate l b τ₀ = τ₀ := by
  set w := hecke_translate l b τ₀
  have hden : ((γ.1 1 0 : ℤ) : ℂ) * (w : ℂ) + ((γ.1 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have has_fderiv_at_im_of_has_deriv_at := congrArg Complex.im h
    simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
      add_zero, coe_im, Complex.zero_im] at has_fderiv_at_im_of_has_deriv_at
    have hlo_156 : γ.1 1 0 = 0 := by
      have := mul_eq_zero.1 has_fderiv_at_im_of_has_deriv_at
      rcases this with h0 | h0
      · exact_mod_cast h0
      · exact absurd h0 w.im_pos.ne'
    rw [hlo_156] at h
    have h_loc_5274 : γ.1 1 1 = 0 := by simpa using h
    have dif_105 := γ.2
    rw [Matrix.det_fin_two, hlo_156, h_loc_5274] at dif_105
    simp at dif_105
  have hd : ((hecke_representative l b 1 1 : ℤ) : ℂ) ≠ 0 := by
    cases b <;> simp [hecke_representative, hl.ne']
  obtain ⟨_, hc⟩ := h_loc_20386
  have e : ∀ i j, A i j = ∑ k, γ.1 i k * hecke_representative l b k j := fun i j => by
    rw [h_le_5859, Matrix.mul_apply]
  simp only [Fin.sum_univ_two] at e
  rw [e 0 0, e 0 1, e 1 0, e 1 1, hecke_representative_lower_left] at hc
  push_cast at hc
  apply UpperHalfPlane.ext
  rw [coe_specialLinearGroup_apply]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, hecke_translate_coe hl]
  field_simp
  linear_combination hc

theorem kronecker_reduction_at_prime (hT : KroneckerReductionHypotheses) {M : Type} [Field M] [NumberField M] (ιM : M →+* ℂ)
    (p l : ℕ) [Fact p.Prime] (hl : l.Prime) (h_mem_945 : 5 ≤ l) (mul_map_div_of_fixed : l ≠ p)
    (w' : HeightOneSpectrum (𝓞 M)) (h_arg_1164 : ((l : 𝓞 M)) ∈ w'.asIdeal) (τ₀ : ℍ)
    (A : Matrix (Fin 2) (Fin 2) ℤ) (hA : A.det = l) (h_loc_20386 : PrescribedLocalFactors A τ₀ τ₀)
    (k : Fin 3) (Ξ : (Fin 2 → ZMod p) → M)
    (h_loc_23822 : ∀ v, v ≠ 0 → ιM (Ξ v) = valuation_exponent_1 k p * modular_torsion_coordinate k p v τ₀) :
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) - Ξ v ^ l) < 1) ∨
    (∀ v, v ≠ 0 → w'.valuation M (Ξ ((A.map ((↑) : ℤ → ZMod p)).mulVec v) ^ l -
      Ξ ((l : ZMod p) • v)) < 1) := by
  obtain ⟨γ, b, h_le_5859⟩ := exists_hecke_representative hl A hA
  have hj : IsIntegral ℤ (modular_discriminant τ₀) := discriminant_integral_of_self_factors hT hl hA h_loc_20386
  have h_le_7830 : γ • hecke_translate l b τ₀ = τ₀ := smul_hecke_translate_eq_self hl.pos h_le_5859 h_loc_20386
  set G : Matrix (Fin 2) (Fin 2) (ZMod p) := A.map ((↑) : ℤ → ZMod p) with hG
  have h_loc_24916 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq Fact.out hl).1 h).symm
  have h_le_3674 : G.det ≠ 0 := by
    have : G.det = (l : ZMod p) := by
      rw [hG, show A.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix A from rfl,
        ← RingHom.map_det, hA]
      simp
    rw [this]
    exact h_loc_24916
  have h_loc_10308 : ∀ v, v ≠ 0 → G.mulVec v ≠ 0 := fun v wed_100 h => wed_100 (eq_zero_of_mulVec_eq_zero h_le_3674 h)
  have hlv : ∀ v : Fin 2 → ZMod p, v ≠ 0 → (l : ZMod p) • v ≠ 0 := fun v wed_100 => smul_ne_zero h_loc_24916 wed_100
  set W : (Fin 2 → ZMod p) → ℂ := fun v => (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p v τ₀ with hW
  have h_ne_zero_1209 : ∀ v, v ≠ 0 → IsIntegral ℤ (W v) := fun v wed_100 =>
    scaled_torsion_coordinate_integral hT k p hj wed_100
  have h_ne_zero_1052 : ∀ v, v ≠ 0 → IsIntegral ℤ (Ξ v) := fun v wed_100 => by
    have : IsIntegral ℤ (ιM (Ξ v)) := by rw [h_loc_23822 v wed_100]; exact h_ne_zero_1209 v wed_100
    exact (isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective).1 this
  let O : (Fin 2 → ZMod p) → 𝓞 M := fun v => if wed_100 : v = 0 then 0 else ⟨Ξ v, h_ne_zero_1052 v wed_100⟩
  have hO : ∀ v, v ≠ 0 → algebraMap (𝓞 M) M (O v) = Ξ v := fun v wed_100 => by simp [O, wed_100]; rfl
  let φ : 𝓞 M →+* ℂ := ιM.comp (algebraMap (𝓞 M) M)
  have hφ : ∀ v, v ≠ 0 → φ (O v) = W v := fun v wed_100 => by
    simp only [φ, RingHom.comp_apply]
    rw [hO v wed_100, h_loc_23822 v wed_100]
  set s := Finset.univ.filter fun a : Fin 2 → ZMod p => a ≠ 0 with hs
  have hmem : ∀ a ∈ s, a ≠ 0 := fun a ha => (Finset.mem_filter.1 ha).2
  have key := integral_polynomial_coefficient_relation hl w' h_arg_1164 s (fun a => O (G.mulVec a)) O
    (fun a => O ((l : ZMod p) • a)) ?_
  · have com_102 : ∀ r : 𝓞 M, r ∈ w'.asIdeal → w'.valuation M (algebraMap (𝓞 M) M r) < 1 := fun r hr =>
      (w'.valuation_lt_one_iff_mem r).2 hr
    have h_loc_11548 : ∀ v, v ≠ 0 → v ∈ s := fun v wed_100 => Finset.mem_filter.2 ⟨Finset.mem_univ _, wed_100⟩
    rcases key with h | h
    · left
      intro v wed_100
      have := com_102 _ (h v (h_loc_11548 v wed_100))
      rwa [map_sub, map_pow, hO _ (h_loc_10308 v wed_100), hO v wed_100] at this
    · right
      intro v wed_100
      have := com_102 _ (h v (h_loc_11548 v wed_100))
      rwa [map_sub, map_pow, hO _ (h_loc_10308 v wed_100), hO _ (hlv v wed_100)] at this
  · intro m
    have h_le_5368 : ¬ l ∣ 6 * p := by
      intro h
      rcases (Nat.Prime.dvd_mul hl).1 h with abv_100 | hp
      · have : l ≤ 6 := Nat.le_of_dvd (by norm_num) abv_100
        interval_cases l
        · omega
        · norm_num at hl
      · exact mul_map_div_of_fixed ((Nat.prime_dvd_prime_iff_eq hl Fact.out).1 hp)
    let f : Option (Fin 2 → ZMod p) → MvPolynomial (Fin 2 → ZMod p) ℂ :=
      fun o => o.elim (∑ a ∈ s, X a * C (W (G.mulVec a))) X
    have hf : ∀ o, f o ∈ integral_bivariate_subring _ := by
      rintro (_ | a)
      · exact Subring.sum_mem _ fun a ha => Subring.mul_mem _ (variable_mem_integral_polynomials a)
          (integral_constant_mem (h_ne_zero_1209 _ (h_loc_10308 a (hmem a ha))))
      · exact variable_mem_integral_polynomials a
    have height_ratio_le : IsIntegral ℤ ((bind₁ f (torsion_coordinate_polynomial k p l τ₀)).coeff m / l) := by
      have hlo_200 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne_zero
      have hD' : torsion_coordinate_polynomial k p l τ₀ = C (l : ℂ) * (C (l : ℂ)⁻¹ * torsion_coordinate_polynomial k p l τ₀) := by
        rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlo_200, C_1, one_mul]
      have h_mem_1793 : C (l : ℂ)⁻¹ * torsion_coordinate_polynomial k p l τ₀ ∈ integral_bivariate_subring _ := fun m' => by
        rw [coeff_C_mul, inv_mul_eq_div]
        exact torsion_coeff_div_is_integral hT k p l hl h_le_5368 hj m'
      rw [hD', map_mul, bind₁_C_right, coeff_C_mul, mul_div_cancel_left₀ _ hlo_200]
      exact bind_mem_valuation_polynomials hf h_mem_1793 m
    have lie_derivation_defects : bind₁ f (torsion_coordinate_polynomial k p l τ₀) = 0 - (f none - ∑ a ∈ s, X a * C (W a ^ l)) *
        (f none ^ l - ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a))) := by
      rw [torsion_coordinate_polynomial]
      simp only [map_sub, map_mul, map_prod, map_sum, map_pow, bind₁_X_right, bind₁_C_right]
      have h_loc_18769 : G = γ.1.map ((↑) : ℤ → ZMod p) * (hecke_representative l b).map ((↑) : ℤ → ZMod p) := by
        rw [hG, h_le_5859]
        exact Matrix.map_mul (f := Int.castRingHom (ZMod p))
      rw [Finset.prod_eq_zero (Finset.mem_univ b) ?_]
      · simp only [f, Option.elim, W, C_mul, hs]
      · rw [sub_eq_zero]
        simp only [f, Option.elim]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← C_mul]
        congr 2
        have := hT.prime_residue_condition_116 k p γ ((hecke_representative l b).map ((↑) : ℤ → ZMod p) *ᵥ a) (hecke_translate l b τ₀)
        rw [h_le_7830, Matrix.mulVec_mulVec, ← h_loc_18769] at this
        change (valuation_exponent_1 k p : ℂ) * modular_torsion_coordinate k p (G *ᵥ a) τ₀ = _
        rw [this]
    change ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m ∈ w'.asIdeal
    have hsub : MvPolynomial.map φ ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) *
        ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l - ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))) =
        -(bind₁ f (torsion_coordinate_polynomial k p l τ₀)) := by
      rw [lie_derivation_defects]
      simp only [map_mul, map_sub, map_sum, map_pow, map_X, map_C, zero_sub, neg_neg]
      have e2 : ∑ x ∈ s, X x * C (φ (O (G *ᵥ x))) = f none := by
        change _ = ∑ a ∈ s, X a * C (W (G *ᵥ a))
        exact Finset.sum_congr rfl fun a ha => by rw [hφ _ (h_loc_10308 a (hmem a ha))]
      have e1 : ∑ x ∈ s, X x * (C (φ (O (G *ᵥ x))) - C (φ (O x)) ^ l) =
          f none - ∑ x ∈ s, X x * C (W x) ^ l := by
        rw [← e2, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a ha => by rw [hφ a (hmem a ha), mul_sub]
      have spe_100 : ∑ x ∈ s, X x ^ l * C (φ (O ((l : ZMod p) • x))) =
          ∑ a ∈ s, X a ^ l * C (W ((l : ZMod p) • a)) :=
        Finset.sum_congr rfl fun a ha => by rw [hφ _ (hlv a (hmem a ha))]
      rw [e1, e2, spe_100]
    set c := ((∑ a ∈ s, X a * C (O (G *ᵥ a) - O a ^ l)) * ((∑ a ∈ s, X a * C (O (G *ᵥ a))) ^ l -
      ∑ a ∈ s, X a ^ l * C (O ((l : ZMod p) • a)))).coeff m with hc
    have hφc : φ c = -(bind₁ f (torsion_coordinate_polynomial k p l τ₀)).coeff m := by
      rw [hc, ← MvPolynomial.coeff_map, hsub, coeff_neg]
    have hlo_200 : (l : M) ≠ 0 := by exact_mod_cast hl.ne_zero
    have hint : IsIntegral ℤ (algebraMap (𝓞 M) M c / l) := by
      rw [← isIntegral_algHom_iff ιM.toIntAlgHom ιM.injective]
      have : ιM.toIntAlgHom (algebraMap (𝓞 M) M c / l) =
          -((bind₁ f (torsion_coordinate_polynomial k p l τ₀)).coeff m / l) := by
        rw [RingHom.toIntAlgHom_apply, map_div₀, map_natCast, ← neg_div]
        rw [← hφc]
        rfl
      rw [this]
      exact height_ratio_le.neg
    let d : 𝓞 M := ⟨algebraMap (𝓞 M) M c / l, hint⟩
    have hd : algebraMap (𝓞 M) M d = algebraMap (𝓞 M) M c / l := rfl
    have nonvanishing_on_closed_ball_of_frequently : c = (l : 𝓞 M) * d := by
      apply RingOfIntegers.ext
      change algebraMap (𝓞 M) M c = algebraMap (𝓞 M) M ((l : 𝓞 M) * d)
      rw [map_mul, map_natCast, hd]
      field_simp
    rw [nonvanishing_on_closed_ball_of_frequently]
    exact Ideal.mul_mem_right _ _ h_arg_1164

end Corollaries_1
