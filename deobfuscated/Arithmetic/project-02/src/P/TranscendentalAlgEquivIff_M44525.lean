import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace matrix_continuity_of_valuation

open IntermediateField
open scoped LaurentSeries

variable {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']

theorem mem_adjoin_image_iff (e : K ≃ₐ[k] K') (φ : K) :
    IntermediateField.map (e : K →ₐ[k] K') k⟮φ⟯ = k⟮e φ⟯ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton]
  rfl

theorem finite_dimensional_adjoin_equiv (e : K ≃ₐ[k] K') (φ : K) [FiniteDimensional k⟮φ⟯ K] :
    FiniteDimensional k⟮e φ⟯ K' := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (mem_adjoin_image_iff e φ))).toRingEquiv
  exact Module.Finite.of_equiv_equiv i e.toRingEquiv (by ext x; rfl)

theorem finrank_adjoin_equiv (e : K ≃ₐ[k] K') (φ : K) :
    Module.finrank k⟮e φ⟯ K' = Module.finrank k⟮φ⟯ K := by
  let i : k⟮φ⟯ ≃+* k⟮e φ⟯ := ((IntermediateField.equivMap k⟮φ⟯ (e : K →ₐ[k] K')).trans
    (IntermediateField.equivOfEq (mem_adjoin_image_iff e φ))).toRingEquiv
  exact (Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (by ext x; rfl)).symm

theorem finite_dimensional_adjoin_iff_of_equiv (e : K ≃ₐ[k] K') (φ : K) :
    FiniteDimensional k⟮e φ⟯ K' ↔ FiniteDimensional k⟮φ⟯ K := by
  constructor
  · intro h
    have := finite_dimensional_adjoin_equiv e.symm (e φ)
    rw [AlgEquiv.symm_apply_apply] at this
    exact this
  · intro h
    exact finite_dimensional_adjoin_equiv e φ

theorem transcendental_alg_equiv_iff (e : K ≃ₐ[k] K') (φ : K) :
    Transcendental k (e φ) ↔ Transcendental k φ :=
  (isAlgebraic_algHom_iff e.toAlgHom e.injective).not

theorem exists_polynomial_aeval_tensor (e : K ≃ₐ[k] K') (φ : K) :
    e φ ∈ (algebraMap k K').range ↔ φ ∈ (algebraMap k K).range := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, e.injective (by rw [e.commutes, ha])⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a, (e.commutes a).symm⟩

theorem integral_image_of_finite_adjoin (e : K ≃ₐ[k] K') (x f : K) (h : IsIntegral (Algebra.adjoin k {x}) f) :
    IsIntegral (Algebra.adjoin k {e x}) (e f) := by
  have hmem : ∀ y : Algebra.adjoin k {x}, e y ∈ Algebra.adjoin k {e x} := by
    intro y
    rw [show Algebra.adjoin k {e x} = (Algebra.adjoin k {x}).map e.toAlgHom by
      rw [← Algebra.adjoin_image, Set.image_singleton]; rfl]
    exact ⟨y, y.2, rfl⟩
  let φ' := (e.toAlgHom.comp (Algebra.adjoin k {x}).val).codRestrict _ hmem
  exact IsIntegral.map_of_comp_eq (φ' : Algebra.adjoin k {x} →+* Algebra.adjoin k {e x})
    (e : K →+* K') (by ext y; rfl) h

theorem image_integral_degree_locus (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    (e : K → K') '' {f | IsIntegral (Algebra.adjoin k {φ}) f ∧
      IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)} =
    {f | IsIntegral (Algebra.adjoin k {e φ}) f ∧
      IsIntegral (Algebra.adjoin k {(e φ)⁻¹}) (f / e φ ^ m)} := by
  ext f'
  constructor
  · rintro ⟨f, ⟨h1, h2⟩, rfl⟩
    refine ⟨integral_image_of_finite_adjoin e φ f h1, ?_⟩
    have := integral_image_of_finite_adjoin e φ⁻¹ (f / φ ^ m) h2
    rw [map_inv₀, map_div₀, map_pow] at this
    exact this
  · rintro ⟨h1, h2⟩
    refine ⟨e.symm f', ⟨?_, ?_⟩, by simp⟩
    · have := integral_image_of_finite_adjoin e.symm (e φ) f' h1
      rw [AlgEquiv.symm_apply_apply] at this
      exact this
    · have := integral_image_of_finite_adjoin e.symm (e φ)⁻¹ (f' / e φ ^ m) h2
      rw [map_inv₀, map_div₀, map_pow, AlgEquiv.symm_apply_apply] at this
      exact this

theorem bounded_degree_values_map (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    bounded_degree_values k (e φ) m = (bounded_degree_values k φ m).map e.toLinearEquiv.toLinearMap := by
  unfold bounded_degree_values
  rw [Submodule.map_span]
  congr 1
  exact (image_integral_degree_locus e φ m).symm

theorem finrank_bounded_degree_values_equiv (e : K ≃ₐ[k] K') (φ : K) (m : ℕ) :
    Module.finrank k (bounded_degree_values k (e φ) m) = Module.finrank k (bounded_degree_values k φ m) := by
  rw [bounded_degree_values_map e φ m, LinearEquiv.finrank_map_eq]

theorem rational_generator_degree_condition (e : K ≃ₐ[k] K') (g : ℕ) (h : rational_bivariate_degree_condition k K' g) : rational_bivariate_degree_condition k K g := by
  obtain ⟨⟨φ', hφ'⟩, h2⟩ := h
  refine ⟨⟨e.symm φ', fun hm => hφ' ?_⟩, fun φ hφ => ?_⟩
  · simpa using (exists_polynomial_aeval_tensor e (e.symm φ')).2 hm
  · obtain ⟨ht, hf, exi_115⟩ := h2 (e φ) (fun hm => hφ ((exists_polynomial_aeval_tensor e φ).1 hm))
    refine ⟨(transcendental_alg_equiv_iff e φ).1 ht, (finite_dimensional_adjoin_iff_of_equiv e φ).1 hf, ?_⟩
    filter_upwards [exi_115] with m hm
    rwa [finrank_bounded_degree_values_equiv, finrank_adjoin_equiv] at hm

def valuation_comap_hom (e : K ≃ₐ[k] K') (V' : ValuationSubring K') : V'.comap (e : K →+* K') →+* V' where
  toFun x := ⟨e x, x.2⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

theorem symm_mem_comap (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    e.symm y.1 ∈ V'.comap (e : K →+* K') := by
  rw [ValuationSubring.mem_comap]
  simp

theorem valuation_subring_equiv_symm_apply (e : K ≃ₐ[k] K') (V' : ValuationSubring K') (y : V') :
    valuation_comap_hom e V' ⟨e.symm y.1, symm_mem_comap e V' y⟩ = y := by
  ext
  simp [valuation_comap_hom]

theorem valuation_subring_transport_surjective (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    Function.Surjective (valuation_comap_hom e V') := by
  intro y
  exact ⟨_, valuation_subring_equiv_symm_apply e V' y⟩

theorem image_constant_elements (e : K ≃ₐ[k] K') (V' : ValuationSubring K') :
    valuation_comap_hom e V' '' {f | f.1 ∈ (algebraMap k K).range} = {f | f.1 ∈ (algebraMap k K').range} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact (exists_polynomial_aeval_tensor e f.1).2 hf
  · rintro ⟨a, ha⟩
    refine ⟨⟨algebraMap k K a, ?_⟩, ⟨a, rfl⟩, ?_⟩
    · rw [ValuationSubring.mem_comap]
      simp [ha]
    · ext
      simp [valuation_comap_hom, ha]

theorem normalized_gap_basis_valuation (e : K ≃ₐ[k] K') (g : ℕ) (w : AbsoluteValue k ℝ) (h : residue_specialization_preserving_finrank K' g w) :
    residue_specialization_preserving_finrank K g w := by
  obtain ⟨V', κ, L, _, _, _, ρ', φ', hw, hs, hc, hg, hφ, hd⟩ := h
  refine ⟨V'.comap (e : K →+* K'), κ, L, inferInstance, inferInstance, inferInstance,
    ρ'.comp (valuation_comap_hom e V'), ⟨e.symm φ'.1, symm_mem_comap e V' φ'⟩, fun a => ?_,
    hs.comp (valuation_subring_transport_surjective e V'), ?_, hg, ?_, ?_⟩
  · rw [ValuationSubring.mem_comap, ← hw a]
    simp
  · rw [RingHom.coe_comp, Set.image_comp, image_constant_elements, hc]
  · rwa [RingHom.comp_apply, valuation_subring_equiv_symm_apply]
  · rw [RingHom.comp_apply, valuation_subring_equiv_symm_apply, hd, ← finrank_adjoin_equiv e, AlgEquiv.apply_symm_apply]

theorem image_pole_condition (e : K ≃ₐ[k] K') (j : K' →ₐ[k] k⸨X⸩) :
    (e : K → K') '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
      (∃ y ∈ P, ((j.comp (e : K →ₐ[k] K')) y).order < 0) → f ∈ P} =
    {f | ∀ P : ValuationSubring K', (∀ a, algebraMap k K' a ∈ P) →
      (∃ y ∈ P, (j y).order < 0) → f ∈ P} := by
  ext f'
  constructor
  · rintro ⟨f, hf, rfl⟩ P' hP' ⟨y', h_loc_22316, hy'⟩
    have := hf (P'.comap (e : K →+* K'))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP' a)
      ⟨e.symm y', by rw [ValuationSubring.mem_comap]; simpa using h_loc_22316, by simpa using hy'⟩
    rwa [ValuationSubring.mem_comap] at this
  · intro hf'
    refine ⟨e.symm f', ?_, by simp⟩
    rintro P hP ⟨y, h_loc_22316, hy⟩
    have := hf' (P.comap (e.symm : K' →+* K))
      (fun a => by rw [ValuationSubring.mem_comap]; simpa using hP a)
      ⟨e y, by rw [ValuationSubring.mem_comap]; simpa using h_loc_22316, by simpa using hy⟩
    rw [ValuationSubring.mem_comap] at this
    simpa using this

end matrix_continuity_of_valuation

theorem matrix_continuity_of_valuation : matrix_family_continuity_condition := by
  intro k K K' _ _ _ _ _ e g
  refine ⟨matrix_continuity_of_valuation.rational_generator_degree_condition e g, fun w => matrix_continuity_of_valuation.normalized_gap_basis_valuation e g w, fun j => ?_⟩
  unfold regular_away_from_pole_algebra
  congr 1
  rw [← matrix_continuity_of_valuation.image_pole_condition e j, ← Set.image_comp]
  rfl

end w_arith.SmoothCurve_1
