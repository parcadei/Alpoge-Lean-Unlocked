import P.BihomogeneousAtlasHypotheses_M32477
import P.ExistsIntermediateFieldWithIndepGenera_M16555
import P.ExistsEtaleAlgebraOfPolynomials_M51114
import P.FiniteFieldOfAnalyticPolynomial_M75913
set_option autoImplicit false

namespace ProjectiveVarieties_1.D
open MvPolynomial ProjectiveVarieties_1.B

theorem assemble_complex_blocks.factorial_mem_prime_of_log_norm_bound {A Q Z : Type} [CommRing A] [CommRing Q] [CommRing Z] (α : A →+* Q) (β : A →+* Z) (hk : ∀ g, α g = 0 → β g = 0) :
    ∃ (B : Subring Q) (s : B →+* Z), ∀ g, ∃ h : α g ∈ B, s ⟨_, h⟩ = β g :=
  ⟨α.range, α.rangeRestrict.liftOfSurjective α.rangeRestrict_surjective ⟨β, fun g m => hk g (congrArg Subtype.val m)⟩, fun g => ⟨⟨g, rfl⟩,
    α.rangeRestrict.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv α.rangeRestrict_surjective) _ g⟩⟩

theorem assemble_complex_blocks.exists_column_choice_for_det_product {E ι : Type} [Field E] [CharZero E] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤) {T : Set E}
    (rational_box_approximation_of_coordinates : T.Finite) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (y' : ι → K), WeightFiltrationSplitting y y' → aeval y' u ≠ 0 →
      ∃ (A : Subring E) (φ : A →+* K), T ⊆ A ∧ ∀ P : MvPolynomial ι ℚ, ∃ h : aeval y P ∈ A, φ ⟨_, h⟩ = aeval y' P := by
  have := rational_box_approximation_of_coordinates.fintype
  obtain ⟨u, a, u0, ha⟩ := polynomial_map_differential_condition.den top (Subtype.val : T → E)
  refine ⟨u, u0, fun K _ _ y' s n => ?_⟩
  obtain ⟨Y, pol_105, rfl⟩ : ∃ Y : Option ι → E, aeval y u * Y none = 1 ∧ Y ∘ some = y :=
    ⟨fun o => o.elim (aeval y u)⁻¹ y, mul_inv_cancel₀ u0, rfl⟩
  obtain ⟨Y', AnalyticPolynomials_1, rfl⟩ : ∃ Y : Option ι → K, aeval y' u * Y none = 1 ∧ Y ∘ some = y' :=
    ⟨fun o => o.elim (aeval y' u)⁻¹ y', mul_inv_cancel₀ n, rfl⟩
  obtain ⟨A, φ, h⟩ := assemble_complex_blocks.factorial_mem_prime_of_log_norm_bound (aeval Y : _ →ₐ[ℚ] E).toRingHom (aeval Y' : _ →ₐ[ℚ] K).toRingHom (polynomial_map_differential_condition.exists_column_choice_for_det_product u s pol_105 AnalyticPolynomials_1)
  refine ⟨A, φ, fun z m => ?_, fun P => ?_⟩
  · have : aeval Y (rename some (a ⟨z, m⟩) * X none) ∈ A := (h _).1
    rwa [map_mul, aeval_rename, aeval_X, ← ha, mul_assoc, pol_105, mul_one] at this
  · rw [← aeval_rename, ← aeval_rename]
    exact h _

theorem assemble_complex_blocks.eventually_mem_span_over_subring {E ι κ : Type} [Field E] [CharZero E] [Finite κ] {y : ι → E} (top : IntermediateField.adjoin ℚ (Set.range y) = ⊤)
    (z : κ → AlgebraicClosure E) : ∃ u : MvPolynomial ι ℚ, aeval y u ≠ 0 ∧ ∀ (K L : Type) [Field K] [CharZero K] [Field L] [IsAlgClosed L]
      (f : K →+* L) (y' : ι → K), WeightFiltrationSplitting y y' → aeval y' u ≠ 0 → ∃ (A : Subring (AlgebraicClosure E)) (ψ : A →+* L), (∀ i, z i ∈ A) ∧
        ∀ P : MvPolynomial ι ℚ, ∃ h : algebraMap E (AlgebraicClosure E) (aeval y P) ∈ A, ψ ⟨_, h⟩ = f (aeval y' P) := by
  obtain ⟨T, rational_box_approximation_of_coordinates, hT⟩ := IntegralExtensionMaps.spec z
  obtain ⟨u, u0, h⟩ := assemble_complex_blocks.exists_column_choice_for_det_product top rational_box_approximation_of_coordinates
  refine ⟨u, u0, fun K L _ _ _ _ f y' s n => ?_⟩
  obtain ⟨A, φ, a, b⟩ := h K y' s n
  obtain ⟨w, hw⟩ := hT A A.subtype A.subtype_injective (fun t m => ⟨⟨t, a m⟩, rfl⟩) L (f.comp φ)
  obtain ⟨B, ψ, c⟩ := assemble_complex_blocks.factorial_mem_prime_of_log_norm_bound (eval₂Hom ((algebraMap E (AlgebraicClosure E)).comp A.subtype) z) (eval₂Hom (f.comp φ) w) hw
  refine ⟨B, ψ, fun i => ?_, fun P => ?_⟩
  · have := (c (X i)).1
    rwa [eval₂Hom_X'] at this
  · obtain ⟨m, e⟩ := b P
    have := c (C ⟨_, m⟩)
    rw [eval₂Hom_C, eval₂Hom_C] at this
    exact this.imp fun _ t => t.trans (congrArg f e)

theorem assemble_complex_blocks.power_series_map_of_derivations {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] (f : K →+* L) (v : ι → K) :
    (aeval fun a => f (v a) : MvPolynomial ι ℚ →ₐ[ℚ] L).toRingHom = f.comp (aeval v : MvPolynomial ι ℚ →ₐ[ℚ] K).toRingHom :=
  ringHom_ext' (Subsingleton.elim _ _) fun a => by simp

theorem polynomial_bound_of_dedekind_valuations : DedekindValuationHypotheses → ideal_polynomial_relation_specialization := by
  intro o N n d E J ι _ _ _ _ y G top hom p τ u₀ w R' _ _ x hw exists_uniform_factorial_threshold tr transfer_definable_iff_from_distinguished_model
  obtain ⟨t, χ, t1, t2, matrix_submodule_bound_combined⟩ := o.exists_quotient_derivation_det n p _ R' _ tr transfer_definable_iff_from_distinguished_model
  obtain ⟨T, rational_box_approximation_of_coordinates, hT⟩ := o.core_spec N n d _ R' J _ x t _ (fun j => ((hom j).map _).map _) exists_uniform_factorial_threshold t1 matrix_submodule_bound_combined
  obtain ⟨β, hβ⟩ := ne_zero_iff.1 t2
  have := rational_box_approximation_of_coordinates.to_subtype
  obtain ⟨v, wed_100⟩ := (IsUnit.mk0 _ hβ).exists_right_inv
  obtain ⟨u, u0, h⟩ := assemble_complex_blocks.eventually_mem_span_over_subring (κ := Fin p ⊕ Option T) top (Sum.elim (fun a => algebraMap E _ (τ a)) fun a => a.elim v Subtype.val)
  refine ⟨u, χ, u0, fun F _ _ y' hy' n0 ⟨_, R, _, _, x₁, g1, symmetric_shear_conjugation, g2, _⟩ => ?_⟩
  rw [map_mul] at n0
  obtain ⟨A, ψ, affine_combination_mem_target, hP⟩ := h F (AlgebraicClosure F) (algebraMap F _) y' hy' (left_ne_zero_of_mul n0)
  obtain ⟨μ, ν, e1, e2, spe_100, finite_prime_condition_of_max_valuation_diff⟩ := elliptic_derivative_bound.polynomial_specialization_compatibility_1 (algebraMap E (AlgebraicClosure E)) (algebraMap F (AlgebraicClosure F)) ψ hw
    (right_ne_zero_of_mul n0) (fun a => affine_combination_mem_target (.inl a)) hP
  obtain ⟨⟨R₂, _, _, j, euler_derivation_extension⟩, up⟩ := (o.finite_field_condition_10 N d F R J _ x₁ (fun j => (hom j).map _) g1).2.2.2 _ (algebraMap F (AlgebraicClosure F))
  have lift_compatibility_of_intertwining := (up R₂ j g2 euler_derivation_extension).1
  have integral_polynomial_hypothesis_of_aux_conditions : eval_eq_zero_of_aeval_eq_zero_of_indep ψ (eval_eq_zero_of_aeval_eq_zero_of_indep μ G) = eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap F (AlgebraicClosure F)) (exi_113 G y') := _root_.funext fun i =>
    (map_map μ ψ _).trans ((congrArg (map · (G i)) e2).trans (map_map _ _ _).symm)
  have eval_zero_combination_eq_sq : map A.subtype (map ν χ) = _ := (map_map ν A.subtype χ).trans (congrArg (map · χ) spe_100)
  obtain ⟨t', evr_100, blm_100⟩ := hT A (eval_eq_zero_of_aeval_eq_zero_of_indep μ G) (map ν χ) _ R₂ ψ _ (fun z m => affine_combination_mem_target (.inr (some ⟨z, m⟩))) (_root_.funext fun i =>
    (map_map μ A.subtype _).trans ((congrArg (map · (G i)) e1).trans (map_map _ _ _).symm)) eval_zero_combination_eq_sq (integral_polynomial_hypothesis_of_aux_conditions.symm ▸ lift_compatibility_of_intertwining)
  have def_100 : map ψ (map ν χ) ≠ 0 := ne_zero_iff.2 ⟨β, by
    rw [← eval_zero_combination_eq_sq, coeff_map] at wed_100
    rw [coeff_map]
    exact left_ne_zero_of_mul_eq_one ((map_mul ψ _ ⟨v, affine_combination_mem_target (.inr none)⟩).symm.trans ((congrArg ψ (Subtype.ext wed_100)).trans (map_one ψ)))⟩
  rw [map_map, finite_prime_condition_of_max_valuation_diff.trans (assemble_complex_blocks.power_series_map_of_derivations _ _), ← map_map] at blm_100 def_100
  have admissible_weight_valuation_bound_1 : BirationalCase_1.IsFunctionField_1 (exists_nsmul_mem_lattice_span (gen (eval_eq_zero_of_aeval_eq_zero_of_indep (algebraMap F (AlgebraicClosure F)) (exi_113 G y')))) (j ∘ x₁) := ⟨lift_compatibility_of_intertwining.1.2, lift_compatibility_of_intertwining.2⟩
  rw [((o.gen N F _ (exi_113 G y')).2.2.2 _ _).1, (o.field N F _ _).2.1] at admissible_weight_valuation_bound_1
  exact ⟨fun z => def_100 ((congrArg _ z).trans (map_zero _)), R₂, inferInstance, inferInstance, _, t', admissible_weight_valuation_bound_1, euler_derivation_extension.2.2.trans symmetric_shear_conjugation, evr_100, blm_100⟩

end ProjectiveVarieties_1.D
