module
public import P.PrimeFieldCondition_M26103

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

namespace is_invertible_mod_prime

variable {k E : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k}

theorem exists_projective_image_polynomials (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T) (η : E → Fin 𝒮.dim → M.polynomial_ring_eq) : ∃ P₀ P, frame_coordinate_compatibility M p η P₀ P := by
  obtain ⟨_, δ, h_arg_4253, ϖ, hδ, hϖ, -⟩ := prime_polynomial_statement_1 polynomial_filtration_hypothesis_holds prime_finite_type_condition polynomial_factorization_condition_1 p k 𝒮 T M
  exact ⟨fun l f e => filtered_coordinate_map_1 M p l (η e) (h_arg_4253 f), fun l f e i => filtered_coordinate_map_1 M p l (η e) (ϖ f i), δ, h_arg_4253, ϖ, hδ, hϖ,
    fun _ _ _ => ⟨rfl, fun _ => rfl⟩⟩

theorem frobenius_derivation_of_unit_jacobian (p : ℕ) [Fact p.Prime] [CharP k p] {T : Type} [CommRing T] [Nontrivial T]
    [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T) (f : 𝒮.Frame) (blo_104 : IsUnit (M.coord (𝒮.red (𝒮.jacobian f)))) (c₀ : T)
    (c : 𝒮.Coord → T) (h : ∀ δ ϖ, FrobeniusDerivation p M.approximate_translations_of_small_range.base 1 δ → M.approximate_translations_of_small_range.lift_compatibility p 1 δ ϖ →
      c₀ + ∑ i, c i * δ (algebraMap _ _ (𝒮.frame f i)) = 0) : c₀ = 0 ∧ ∀ i, c i = 0 := by
  have : CharP T p := charP_of_injective_algebraMap' k p
  have : CharP M.Total p := charP_of_injective_algebraMap M.approximate_translations_of_small_range.injective p
  obtain ⟨_, δ, -, -, hδ, -, -⟩ := prime_polynomial_statement_1 polynomial_filtration_hypothesis_holds prime_finite_type_condition polynomial_factorization_condition_1 p k 𝒮 T M
  obtain ⟨hb, shear_error_le_max, hbf, hpf, -⟩ := prime_finite_type_condition p M.polynomial_ring_eq T 𝒮.Coord
    (fun i => algebraMap 𝒮.Base M.polynomial_ring_eq (𝒮.frame f i)) _ (M.univariate_coordinate_grading f) M.approximate_translations_of_small_range.base δ hδ
  obtain ⟨J, hJ'⟩ := blo_104
  set ι : T := (↑J⁻¹ : T) ^ p
  have hι : ι * M.approximate_translations_of_small_range.base (algebraMap 𝒮.Base M.polynomial_ring_eq (𝒮.jacobian f)) ^ p = 1 := by
    rw [M.base_eq_coord_red, ← hJ', ← mul_pow, Units.inv_mul, one_pow]
  have h_loc_4007 := hb.expansion_const_mul ι
  rw [hι] at h_loc_4007
  obtain ⟨h_arg_4253, h_arg_476⟩ := polynomial_factorization_condition_1 p _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range 1 _ h_loc_4007
  have h₀ := h _ h_arg_4253 h_loc_4007 h_arg_476
  simp only [hbf, mul_zero, Finset.sum_const_zero, add_zero] at h₀
  refine ⟨h₀, fun j => ?_⟩
  have h_loc_14253 := (hb.add (shear_error_le_max j)).expansion_const_mul ι
  rw [add_zero, hι] at h_loc_14253
  obtain ⟨ϖ, hϖ⟩ := polynomial_factorization_condition_1 p _ _ _ _ _ _ _ _ M.approximate_translations_of_small_range 1 _ h_loc_14253
  have hj := h _ ϖ h_loc_14253 hϖ
  simpa [hbf, hpf, h₀, mul_ite, hι] using hj

end is_invertible_mod_prime

open is_invertible_mod_prime in
public theorem invertible_mod_prime : is_invertible_mod_prime := by
  intro wed_100 p _ k E Θ _ _ _ _ _ _ 𝒮 𝒜 Λ η _
  show ∃ P₀ P, frame_reduction_condition η p P₀ P
  have : CharP 𝒜.Gen p := charP_of_injective_algebraMap' k p
  obtain ⟨h_arg_10554, witt_coordinate_bound_2, hg⟩ := exists_projective_image_polynomials p 𝒜.gen η.gen.η
  have hloc : ∀ a, ∃ h_arg_770 has_bounded_polynomial_representation, frame_coordinate_compatibility (𝒜.loc a) p (η.loc a).η h_arg_770 has_bounded_polynomial_representation := fun a =>
    have : Nontrivial (𝒜.Loc a) := (𝒜.res a).map_additive_coeffs.domain_nontrivial
    exists_projective_image_polynomials p (𝒜.loc a) (η.loc a).η
  choose h_arg_770 has_bounded_polynomial_representation ha using hloc
  have hcmp : ∀ a l f e, (𝒜.res a).map_additive_coeffs (h_arg_770 a l f e) = h_arg_10554 l f e ∧
      ∀ i, (𝒜.res a).map_additive_coeffs (has_bounded_polynomial_representation a l f e i) = witt_coordinate_bound_2 l f e i := by
    intro a l f e
    have hbase : 𝒜.gen.approximate_translations_of_small_range.base.comp (𝒜.res a).onBase = (𝒜.res a).map_additive_coeffs.comp (𝒜.loc a).approximate_translations_of_small_range.base :=
      RingHom.ext (𝒜.res a).toRootTranslationMorphism.root_translation_base
    have hc := frobenius_derivation_of_unit_jacobian p 𝒜.gen f (𝒜.jacobian_coord_is_unit f)
      ((𝒜.res a).map_additive_coeffs (h_arg_770 a l f e) - h_arg_10554 l f e) (fun i => (𝒜.res a).map_additive_coeffs (has_bounded_polynomial_representation a l f e i) - witt_coordinate_bound_2 l f e i)
      fun δ h_loc_19683 hδ h_irred => by
        have h₁ := wed_100 p k E (𝒜.Loc a) 𝒜.Gen 𝒮 (𝒜.loc a) 𝒜.gen (𝒜.res a).toRootTranslationMorphism_1 (η.loc a).η η.gen.η 1 1 1
          (h_arg_770 a) (has_bounded_polynomial_representation a) (fun b => δ ((𝒜.res a).onBase b)) h_loc_19683 (ha a) (𝒜.res a).compatible
          (fun e => by simpa only [one_mul] using η.res a e) (hbase ▸ hδ.comp (𝒜.res a).onBase)
          (h_irred.exi_108 (𝒜.res a).toRootTranslationMorphism) l f e
        have h₂ := wed_100 p k E 𝒜.Gen 𝒜.Gen 𝒮 𝒜.gen 𝒜.gen (ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix _) η.gen.η η.gen.η 1 1 1 h_arg_10554 witt_coordinate_bound_2 δ h_loc_19683 hg
          ⟨fun j => by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix], fun l ω => by rw [ApproximateRootTranslations.RootTranslationMorphism_1.push_eq_self]; simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix]⟩
          (fun e => by simp [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix]) hδ h_irred.exists_root_reflection_matrix l f e
        simp only [(𝒜.res a).on_base_algebra_map, (𝒜.res a).map_coord, one_pow, one_mul] at h₁
        simp only [ApproximateRootTranslations.RootTranslationMorphism_1.exists_root_reflection_matrix, RingHom.id_apply, one_pow, one_mul] at h₂
        simp only [sub_mul, Finset.sum_sub_distrib]
        linear_combination h₁ - h₂
    exact ⟨sub_eq_zero.1 hc.1, fun i => sub_eq_zero.1 (hc.2 i)⟩
  choose Q₀ h_monic_37 using fun l f e => 𝒜.exists_ltwo_coordinate (h_arg_10554 l f e) fun a => ⟨_, (hcmp a l f e).1⟩
  choose Q hQ using fun l f e i => 𝒜.exists_ltwo_coordinate (witt_coordinate_bound_2 l f e i) fun a => ⟨_, (hcmp a l f e).2 i⟩
  refine ⟨Q₀, Q, ?_, fun a => ?_⟩
  · simp only [h_monic_37, hQ]
    exact hg
  · have h₀ : ∀ l f e, (𝒜.loc a).coord (Q₀ l f e) = h_arg_770 a l f e := fun l f e =>
      (𝒜.res a).injective_1 (by rw [(𝒜.res a).map_coord, h_monic_37, (hcmp a l f e).1])
    have h₁ : ∀ l f e i, (𝒜.loc a).coord (Q l f e i) = has_bounded_polynomial_representation a l f e i := fun l f e i =>
      (𝒜.res a).injective_1 (by rw [(𝒜.res a).map_coord, hQ, (hcmp a l f e).2 i])
    simp only [h₀, h₁]
    exact ha a

end w_arith.AbelianHeights_1.GradedOperatorExpansion
