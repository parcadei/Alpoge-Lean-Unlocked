module
public import P.ModelCoordinate_M85616

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity

open MvPolynomial valuation_level_condition Matrix w_arith.number_field_valuation_condition_1 PolynomialAlgebra_1

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {k : Type} [Field k] {ρ : F.ResidueFieldSpecialization k}

theorem prime_coefficient_product_relation [CharZero K] [Fintype (prime_polynomial_index ρ)] (h₁ : polynomial_bound_substitution_condition)
    (h₂ : graded_scaling_extends_to_fraction_field) (h₃ : exists_root_translation_lifting_scaling) (h₄ : root_translation_derivation_and_det_condition) (h₅ : multivariate_polynomial_condition_4)
    (h₆ : divisor_space_polynomial_system_condition) (hg : 0 < g)
    (G : LocalizedReductionModel ρ (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient) (FractionRing ρ.Red))
    (h0 : ∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient ≠ 0) : ∃ Γ : G.lifted_constraint_subspace.approximate_translations_of_small_range.CompatibleDegreeFamilies,
      (letI := G.algebra; degree_family_compatible (𝒟 := G.approximate_translations_of_small_range) Γ) ∧
      (∀ f i, algebraMap R (localization_relation_of_weighted_sum_eq_zero K _) (F.frame f i) ∈ Γ.graded_pieces 1) ∧
        ∀ t, Nonempty (G.lifted_constraint_subspace.GradedScalingLift Γ t) := by
  obtain ⟨e, he⟩ : ∃ e : ℕ, F.scale (algebraMap R K (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient)) =
      2 ^ e * algebraMap R K (∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient) := by
    refine Finset.prod_induction _ (fun r => ∃ e : ℕ,
      F.scale (algebraMap R K r) = 2 ^ e * algebraMap R K r) ?_ ⟨0, by simp⟩ fun a _ => ?_
    · rintro a b ⟨d, hd⟩ ⟨e, he⟩
      exact ⟨d + e, by rw [map_mul, map_mul, hd, he]; ring⟩
    · obtain ⟨d, hd⟩ := F.exists_power_bound a.1.1
      refine ⟨d + (F.zero_value + g * F.unit_value_1), ?_⟩
      rw [prime_polynomial_index.prime_polynomial_index_coefficient, map_mul, map_mul, hd, (h₆ R K g F _ G.patch).1]
      ring
  let := G.algebra
  have := (h₁ R K F.injective _ h0).1
  obtain ⟨Γ, hΓ⟩ := h₅ R K g F _ _ G.patch G.approximate_translations_of_small_range _ e he G.standard
  exact ⟨Γ, hΓ, fun f i => (hΓ.1 1 _).2 (by rw [zpow_one]; exact F.componentwise_identity f i),
    degree_compatibility_of_char_zero h₁ h₂ h₃ h₄ hg G h0 Γ hΓ⟩

theorem polynomial_system_comparison (h₁ : polynomial_bound_substitution_condition) (h₂ : exists_specialization_data_of_is_unit) (h₃ : exists_compatible_root_translation_morphism_1)
    (h₄ : derivation_compatible_of_root_translation) (h₅ : polynomial_translation_property) (h₆ : graded_scaling_extends_to_fraction_field)
    (h₇ : exists_root_translation_lifting_scaling) (h₈ : root_translation_derivation_and_det_condition) (h₉ : chart_den_pow_mem_span_minors) (h₁₀ : polynomial_degree_growth)
    (h₁₁ : adjoint_spectral_condition_of_filtration) (h₁₂ : exists_independent_specialized_translates) (h₁₃ : multivariate_polynomial_condition_4) (h_arg_672 : divisor_space_polynomial_system_condition)
    (c₁ : polynomial_evaluation_condition_29) (c₂ : polynomial_degree_condition_78) (c₃ : polynomial_ideal_condition_12) :
    GradedOperatorExpansion.projective_chart_coordinate_regularity := by
  intro R K E Θ _ _ _ _ _ _ g hg F ι Λ k _ ρ ⟨i₀⟩ h_arg_11916
  classical
  obtain ⟨E₀, h_loc_16118⟩ := independent_evaluation_criterion h₉ ρ.red i₀ (ρ.den_reduction_ne_zero i₀)
  let H : R := ∏ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient
  have hH : ρ.red H ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun a _ => a.reduced_indexed_coefficient_ne_zero
  have h_ne_zero_173 : H ≠ 0 := fun h => hH (by rw [h, map_zero])
  have hunit : ∀ w : ρ.Red, w ≠ 0 → IsUnit (algebraMap ρ.Red (FractionRing ρ.Red) w) :=
    fun w hw => IsUnit.mk0 _ (by simpa using hw)
  have hdvd : ∀ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient ∣ H :=
    fun a => Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
  obtain ⟨G⟩ := h₂ R K g F k ρ i₀ E₀ H (FractionRing ρ.Red) (AlgHom.id _ _) Function.injective_id
    (hdvd ⟨(i₀, E₀), h_loc_16118⟩) (hunit _ hH)
  obtain ⟨Loc, _, _, _, _, _⟩ : ∃ (Loc : prime_polynomial_index ρ → Type) (_ : ∀ a, CommRing (Loc a))
      (_ : ∀ a, Algebra ρ.Red (Loc a)) (_ : ∀ a, Algebra k (Loc a))
      (_ : ∀ a, IsScalarTower k ρ.Red (Loc a)),
      ∀ a, IsLocalization.Away (ρ.red a.prime_polynomial_index_coefficient) (Loc a) :=
    ⟨fun a => Localization.Away (ρ.red a.prime_polynomial_index_coefficient), inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance⟩
  let j : ∀ a : prime_polynomial_index ρ, Loc a →ₐ[ρ.Red] FractionRing ρ.Red :=
    fun a => ⟨IsLocalization.Away.lift (ρ.red a.prime_polynomial_index_coefficient) (hunit _ a.reduced_indexed_coefficient_ne_zero),
      IsLocalization.Away.lift_eq _ _⟩
  have hj : ∀ a, Function.Injective (j a) := fun a =>
    (IsLocalization.lift_injective_iff _).2 fun x y => by
      rw [(IsFractionRing.injective ρ.Red (FractionRing ρ.Red)).eq_iff,
        (IsLocalization.injective (Loc a)
          (powers_le_nonZeroDivisors_of_noZeroDivisors a.reduced_indexed_coefficient_ne_zero)).eq_iff]
  have hP := fun a : prime_polynomial_index ρ => h₂ R K g F k ρ a.1.1 a.1.2 a.prime_polynomial_index_coefficient _ (j a) (hj a) dvd_rfl
    (IsLocalization.Away.algebraMap_isUnit (ρ.red a.prime_polynomial_index_coefficient))
  have P := fun a => (hP a).some
  choose res hres using fun a => polynomial_reduction_of_ring_conditions h₁ h₃ h₄ h₅ hg (P a) G (j a) (hj a) h_ne_zero_173
    (hdvd a)
  obtain ⟨Γ, h_arg_10492, hΓ, hs⟩ := prime_coefficient_product_relation h₁ h₆ h₇ h₈ h₁₃ h_arg_672 hg G h_ne_zero_173
  have h_exists_70 : ∃ o, F.den o ∣ H := ⟨i₀, (dvd_mul_right _ _).trans (hdvd ⟨(i₀, E₀), h_loc_16118⟩)⟩
  have h_loc_5106 : ∀ a : prime_polynomial_index ρ, ∃ o, F.den o ∣ a.prime_polynomial_index_coefficient := fun a => ⟨a.1.1, dvd_mul_right _ _⟩
  have h_loc_2861 : ∀ a : prime_polynomial_index ρ, a.prime_polynomial_index_coefficient ≠ 0 := fun a h => a.reduced_indexed_coefficient_ne_zero (by rw [h, map_zero])
  obtain ⟨cG, combine_polynomial_atlases⟩ := c₁ R K E Θ g F ι Λ k ρ H _ G hg h_ne_zero_173 h_exists_70 h_arg_11916
  choose coordinate_field_const h_loc_21733 using fun a => c₁ R K E Θ g F ι Λ k ρ a.prime_polynomial_index_coefficient _ (P a) hg (h_loc_2861 a) (h_loc_5106 a) h_arg_11916
  have hex : ∀ z : FractionRing ρ.Red, (∀ a, ∃ w, (res a).map_additive_coeffs w = z) →
      ∃ w, G.lifted_constraint_subspace.coord w = z := fun z hz => h₁₀ R K g F k ρ _ z fun i E hE => by
    obtain ⟨w, rfl⟩ := hz ⟨(i, E), hE⟩
    obtain ⟨n, v, wed_100⟩ := IsLocalization.Away.surj (ρ.red (prime_polynomial_index.prime_polynomial_index_coefficient ⟨(i, E), hE⟩)) w
    refine ⟨n, v, ?_⟩
    have := congrArg (j ⟨(i, E), hE⟩) wed_100
    rw [map_mul, map_pow, AlgHom.commutes, AlgHom.commutes, mul_comm] at this
    rw [hres]
    exact this
  let 𝒜 : PolynomialReconstructionConditions (F.nonzero_of_avoids_subgroup ρ) := {
    Gen := FractionRing ρ.Red
    Index := prime_polynomial_index ρ
    Loc := Loc
    gen := G.lifted_constraint_subspace
    loc := fun a => (P a).lifted_constraint_subspace
    res := res
    generator_indices_eq := IsFractionRing.injective ρ.Red _
    exists_ltwo_coordinate := hex
    jacobian_coord_is_unit := fun f => hunit _ (ρ.jacobian_reduction_ne_zero f)
    split := fun a => (P a).split h₁₁
    augmented_atlas_filtration := Γ
    map_frame_mem_one := hΓ
    unit_action := fun t => (hs t).some }
  have hcov : ReconstructionMatrixData 𝒜 Λ := {
    gen := cG
    loc := coordinate_field_const
    res := fun a e => by
      change (res a).matrix *ᵥ _ = _
      rw [combine_polynomial_atlases, h_loc_21733 a]
      exact c₂ R K E g F ι k ρ _ _ _ _ (P a) G (res a) e
    unit_action := fun t e => by
      change ((hs t).some).matrix *ᵥ _ = _
      rw [combine_polynomial_atlases]
      exact c₃ R K E g F ι k ρ H G Γ h_arg_10492 h_arg_11916.1 t (hs t).some e }
  refine ⟨𝒜, ⟨hcov⟩, ?_, ?_⟩
  · intro A _ x i E hx hE
    refine ⟨Set.univ, Ideal.span_univ, fun c _ => ?_⟩
    let a : prime_polynomial_index ρ := ⟨(i, E), hE⟩
    have ha : IsUnit (x (ρ.red a.prime_polynomial_index_coefficient)) := hx
    obtain ⟨y, hy⟩ := exists_localization_lift (Loc a) ((algebraMap A (Localization.Away c)).comp x)
      (ρ.red a.prime_polynomial_index_coefficient) (by rw [RingHom.comp_apply]; exact ha.map _)
    exact ⟨a, y, hy⟩
  · intro A _ x i hx
    obtain ⟨E, hE⟩ := independent_evaluation_criterion h₉ (x.comp ρ.red) i hx
    let a : prime_polynomial_index ρ := ⟨(i, E), fun h => hE (by rw [RingHom.comp_apply, h, map_zero])⟩
    have ha : IsUnit (x (ρ.red a.prime_polynomial_index_coefficient)) := IsUnit.mk0 _ (by
      rw [prime_polynomial_index.prime_polynomial_index_coefficient, map_mul, map_mul]
      exact mul_ne_zero hx hE)
    obtain ⟨y, hy⟩ := exists_localization_lift (Loc a) x _ ha
    exact ⟨a, y, hy, (P a).exists_lift_of_reduction h₁₂ y⟩

end w_arith.AbelianHeights_1.GradedOperatorExpansion.projective_chart_coordinate_regularity
