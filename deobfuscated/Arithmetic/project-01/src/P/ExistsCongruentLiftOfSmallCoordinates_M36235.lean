import P.RadicalModuleHypotheses_M20782

set_option autoImplicit false
noncomputable section
open MvPolynomial NumberField

namespace ProjectiveVarieties_1.E.NumberFieldValuations

theorem exists_congruent_lift_of_small_coordinates {N : ℕ} {A B J : Type} [CommRing A] [CommRing B] (ψ : A →+* B) (G : J → is_polynomial_map N A) :
    gen (eval_eq_zero_of_aeval_eq_zero_of_indep ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl

theorem map_polynomial_family_comp {N : ℕ} {A B B' J : Type} [CommRing A] [CommRing B] [CommRing B'] (f : A →+* B) (g : B →+* B')
    (G : J → is_polynomial_map N A) : eval_eq_zero_of_aeval_eq_zero_of_indep g (eval_eq_zero_of_aeval_eq_zero_of_indep f G) = eval_eq_zero_of_aeval_eq_zero_of_indep (g.comp f) G := _root_.funext fun j => map_map f g (G j)

theorem sum_vanishes_iff_on_uniqueness_sets (k : arithmetic_valuation_hypothesis) {s N d : ℕ} {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : matrix_coordinate_polynomial s N A) :
    eval_eq_zero_of_aeval_eq_zero_of_indep f (exists_ratio_generators d F) = exists_ratio_generators d (map f F) := by
  obtain ⟨e, -, he⟩ := (k s N d).1
  funext β
  refine MvPolynomial.ext _ _ fun α => ?_
  unfold eval_eq_zero_of_aeval_eq_zero_of_indep
  rw [coeff_map, he, he, coeff_map]

theorem ext {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ) :
    ∃ ψ : L →+* ℂ, ∀ x, ψ (algebraMap K L x) = φ x := by
  let _ : Algebra K ℂ := φ.toAlgebra
  exact ⟨(IsAlgClosed.lift : L →ₐ[K] ℂ), (IsAlgClosed.lift : L →ₐ[K] ℂ).commutes⟩

theorem pow_mul_mem_of_span_mul_le {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) {x : K} (h : IsIntegral ℤ x) :
    f x ∈ O := by
  have h1 : IsIntegral O (f x) := h.map_of_comp_eq (Int.castRingHom O) f (Subsingleton.elim _ _)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral h1
  exact hy ▸ y.2

theorem exists_primitive_residue_multiple {s N : ℕ} {K L : Type} [Field K] [Field L] (f : K →+* L) (O : ValuationSubring L) (F : matrix_coordinate_polynomial s N K) (D : ℕ)
    (h : ∀ α, IsIntegral ℤ (F.coeff α)) (h' : ∃ α, F.coeff α ≠ 0 ∧ IsIntegral ℤ (D / F.coeff α))
    (hD : O.valuation (D : L) = 1) : satisfies_hypersurface_equations O (map f F) := by
  obtain ⟨α, h0, h1⟩ := h'
  refine ⟨fun β => by rw [coeff_map]; exact pow_mul_mem_of_span_mul_le f O (h β), α, ?_⟩
  rw [coeff_map]
  refine le_antisymm ((O.valuation_le_one_iff _).2 (pow_mul_mem_of_span_mul_le f O (h α))) ?_
  rw [← hD, ValuationSubring.valuation_le_iff]
  refine ⟨⟨_, pow_mul_mem_of_span_mul_le f O h1⟩, ?_⟩
  show f _ * f _ = _
  rw [← map_mul, div_mul_cancel₀ _ h0, map_natCast]

theorem ring {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] (φ : K →+* ℂ)
    (O : ValuationSubring L) (D : ℕ) (hD : O.valuation (D : L) = 1) : ∃ (j : 𝓞 K →+* O) (ι : O →+* ℂ),
      Function.Injective ι ∧ ι.comp j = φ.comp (algebraMap (𝓞 K) K) ∧
      O.subtype.comp j = (algebraMap K L).comp (algebraMap (𝓞 K) K) ∧
        ∀ t : ℂ, (∃ x : 𝓞 K, φ x = D * t) → t ∈ Set.range ι := by
  obtain ⟨ψ, hψ⟩ := ext (L := L) φ
  have h0 : (D : L) ≠ 0 := fun h => by simp [h] at hD
  have h1 : (D : L)⁻¹ ∈ O := by rw [← O.valuation_le_one_iff, map_inv₀, hD, inv_one]
  refine ⟨((algebraMap K L).comp (algebraMap (𝓞 K) K)).codRestrict O fun x => pow_mul_mem_of_span_mul_le _ O x.isIntegral_coe,
    ψ.comp O.subtype, ψ.injective.comp Subtype.val_injective, RingHom.ext fun x => hψ _, RingHom.ext fun _ => rfl, ?_⟩
  rintro t ⟨x, hx⟩
  refine ⟨⟨(D : L)⁻¹ * algebraMap K L x, mul_mem h1 (pow_mul_mem_of_span_mul_le _ O x.isIntegral_coe)⟩, ?_⟩
  show ψ (_ * _) = t
  rw [map_mul, hψ, hx, map_inv₀, map_natCast, inv_mul_cancel_left₀]
  exact_mod_cast h0

theorem coordinate_polynomial_base_change (k : arithmetic_valuation_hypothesis) {s N d : ℕ} {A K L J : Type} [CommRing A] [Field K] [Field L] (O : ValuationSubring L)
    (i : A →+* K) (f : K →+* L) (j : A →+* O) (h : O.subtype.comp j = f.comp i) (G : J → is_polynomial_map N A) (F : matrix_coordinate_polynomial s N K)
    (hG : gen (eval_eq_zero_of_aeval_eq_zero_of_indep i G) = gen (exists_ratio_generators d F)) : exists_nsmul_mem_lattice_span ((gen (eval_eq_zero_of_aeval_eq_zero_of_indep j G)).map (map O.subtype)) = eval_eq_zero_of_mapped_theta_vanishing d (map f F) := by
  rw [← exists_congruent_lift_of_small_coordinates, map_polynomial_family_comp, h, ← map_polynomial_family_comp, exists_congruent_lift_of_small_coordinates, hG, ← exists_congruent_lift_of_small_coordinates, sum_vanishes_iff_on_uniqueness_sets k]
  rfl

end ProjectiveVarieties_1.E.NumberFieldValuations
