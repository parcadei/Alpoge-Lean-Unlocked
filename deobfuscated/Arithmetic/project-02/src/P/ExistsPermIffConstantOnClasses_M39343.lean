import P.ExistsFieldExtensionOfIntegral_M16617

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open NumberField Height Module Polynomial

namespace abs_value_of_extension

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem laurent_aeval_eq_zero_iff {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (x : K) : aeval x f = 0 ↔ ∃ j, x = β j := by
  rw [aeval_def, eval₂_eq_eval_map, h, eval_prod, Finset.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem exists_perm_iff_constant_on_classes {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i))) (σ : K ≃ₐ[F] K) (i : Fin d) :
    ∃ j, σ (β i) = β j := by
  rw [← laurent_aeval_eq_zero_iff h, aeval_algHom_apply, (laurent_aeval_eq_zero_iff h _).2 ⟨i, rfl⟩, map_zero]

theorem finrank_span_le_of_generic_relations [FiniteDimensional F K] [IsGalois F K] {d : ℕ} {f : F[X]} {β : Fin d → K}
    (h : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) : finrank F K ≤ d ^ d := by
  classical
  rw [← IsGalois.card_aut_eq_finrank]
  let φ : (K ≃ₐ[F] K) → (Fin d → Fin d) := fun σ i => (exists_perm_iff_constant_on_classes h σ i).choose
  have hφ : ∀ σ i, σ (β i) = β (φ σ i) := fun σ i => (exists_perm_iff_constant_on_classes h σ i).choose_spec
  have hadj : Algebra.adjoin F (Set.range β) = ⊤ := by
    rw [← IntermediateField.adjoin_toSubalgebra, htop, IntermediateField.top_toSubalgebra]
  have hinj : Function.Injective φ := by
    intro σ τ hστ
    apply AlgEquiv.coe_toAlgHom_injective
    apply AlgHom.ext_of_adjoin_eq_top hadj
    rintro _ ⟨i, rfl⟩
    change σ (β i) = τ (β i)
    rw [hφ, hφ, hστ]
  calc Nat.card (K ≃ₐ[F] K) ≤ Nat.card (Fin d → Fin d) := Nat.card_le_card_of_injective φ hinj
    _ = d ^ d := by simp


section
variable [NumberField F] [NumberField K]

theorem exceptional_places_subset_extension (sums_1 : number_field_absolute_value_condition_12) (good : absolute_value_estimate_condition_1) {d : ℕ} {f : F[X]} {β : Fin d → K}
    (eva_108 : f ≠ 0) (hIs : is_root_family f β) (hinj : Function.Injective β) :
    exceptional_places β ⊆ exists_field_extension_of_integral K {w : FinitePlace F | ¬ iterated_derivative_bound f w} := by
  intro v wed_100
  obtain ⟨i, j, a, b, hij, hlt⟩ := wed_100
  by_contra h_mem_1658
  have hvu : v ∈ exists_field_extension_of_integral K (Set.univ : Set (FinitePlace F)) := by
    rw [(sums_1.2.2.1 F K).1]; trivial
  obtain ⟨w, -, hw⟩ := hvu
  have h_loc_7995 : iterated_derivative_bound f w := by
    by_contra hg
    exact h_mem_1658 ⟨w, hg, hw⟩
  obtain ⟨c, e, hc, hce⟩ := (good F K d f β eva_108 hIs hinj).2 w h_loc_7995
  have hv' : v ∈ exists_field_extension_of_integral K {w} := ⟨w, rfl, hw⟩
  have hc' : algebraMap F K c ≠ 0 := (_root_.map_ne_zero _).2 hc
  have key : ∀ k l, k ≠ l → v (β k - β l) = v (algebraMap F K c) := by
    intro k l exists_compatible_local_transform
    have h1 := (hce v hv' k).2 l exists_compatible_local_transform
    rw [← div_mul_cancel₀ (β k - β l) hc', map_mul, h1, one_mul]
  by_cases hab : a = b
  · subst hab
    simp only [sub_self, map_zero] at hlt
    exact absurd hlt (not_lt.2 (apply_nonneg v _))
  · rw [key i j hij, key a b hab] at hlt
    exact lt_irrefl _ hlt

theorem aeval_unramified_of_derivations_eq_zero (good : absolute_value_estimate_condition_1) (integral_series_of_derivative_unit : unramified_of_unit_pairwise_differences) [IsGalois F K] {d : ℕ}
    {f : F[X]} {β : Fin d → K} (eva_108 : f ≠ 0) (hIs : is_root_family f β) (hinj : Function.Injective β)
    (is_unit_of_matrix_base_change : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) (w : FinitePlace F)
    (hw : w ∉ {w : FinitePlace F | ¬ iterated_derivative_bound f w}) :
    Algebra.IsUnramifiedIn (𝓞 K) w.maximalIdeal.asIdeal := by
  have h_loc_7995 : iterated_derivative_bound f w := not_not.mp hw
  obtain ⟨a, b, ha, hab⟩ := (good F K d f β eva_108 hIs hinj).2 w h_loc_7995
  have ha' : algebraMap F K a ≠ 0 := (_root_.map_ne_zero _).2 ha
  let γ : Fin d → K := fun i => (β i - algebraMap F K b) / algebraMap F K a
  have hβ : ∀ i, β i = algebraMap F K a * γ i + algebraMap F K b := by
    intro i
    simp only [γ]
    rw [mul_div_cancel₀ _ ha', sub_add_cancel]
  apply integral_series_of_derivative_unit F K d γ w
  · rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    rw [hβ i]
    exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin F _ ⟨i, rfl⟩)) (IntermediateField.algebraMap_mem _ _)
  · intro σ i
    obtain ⟨j, hj⟩ := exists_perm_iff_constant_on_classes is_unit_of_matrix_base_change σ i
    exact ⟨j, by simp only [γ, map_div₀, map_sub, AlgEquiv.commutes, hj]⟩
  · intro v wed_100 i
    refine ⟨(hab v wed_100 i).1, fun j hij => ?_⟩
    have := (hab v wed_100 i).2 j hij
    rwa [show γ i - γ j = (β i - β j) / algebraMap F K a by simp only [γ]; ring]

end

theorem uniform_bound_of_degree_control (sums_1 : number_field_absolute_value_condition_12) (height_bound_of_log_estimate : extension_discriminant_place_bound) (good : absolute_value_estimate_condition_1)
    (integral_series_of_derivative_unit : unramified_of_unit_pairwise_differences) {d r : ℕ} {ε B' : ℝ} (hε : 0 < ε)
    (hB' : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ r * d ^ d →
      ∀ y : Fin d → L, Function.Injective y →
        vector_height y ≤ (1 + ε) * (finite_place_set_weight (exceptional_places y) + Real.log |(NumberField.discr L : ℝ)|) + B')
    [NumberField F] [NumberField K] [IsGalois F K] (hF : finrank ℚ F ≤ r) (f : F[X])
    (β : Fin d → K) (hinj : Function.Injective β)
    (is_unit_of_matrix_base_change : f.map (algebraMap F K) = ∏ i, (X - C (β i)))
    (htop : IntermediateField.adjoin F (Set.range β) = ⊤) :
    vector_height β / finrank F K ≤ (1 + ε) * (finite_place_set_weight {w : FinitePlace F | ¬ iterated_derivative_bound f w} +
      Real.log |(NumberField.discr F : ℝ)|) + ((1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|) := by
  have : FiniteDimensional F K := Module.Finite.of_restrictScalars_finite ℚ F K
  have h_monic_17 : f.Monic := by
    rw [← monic_map_iff (f := algebraMap F K), is_unit_of_matrix_base_change]
    exact monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have eva_108 : f ≠ 0 := h_monic_17.ne_zero
  have hIs : is_root_family f β := by
    unfold is_root_family
    rw [h_monic_17.leadingCoeff, map_one, C_1, one_mul, is_unit_of_matrix_base_change]
  obtain ⟨hfin, -⟩ := good F K d f β eva_108 hIs hinj
  have exists_weighted_homogeneous_monic_relation := finrank_span_le_of_generic_relations is_unit_of_matrix_base_change htop
  have h_loc_3154 : finrank ℚ K = finrank ℚ F * finrank F K := (Module.finrank_mul_finrank ℚ F K).symm
  have h1 := hB' K (by rw [h_loc_3154]; exact Nat.mul_le_mul hF exists_weighted_homogeneous_monic_relation) β hinj
  have h2 : finite_place_set_weight (exceptional_places β) ≤ finite_place_set_weight (exists_field_extension_of_integral K {w : FinitePlace F | ¬ iterated_derivative_bound f w}) :=
    (sums_1.1 K _ _).2 ((sums_1.2.2.1 F K).2.1 _ hfin) (exceptional_places_subset_extension sums_1 good eva_108 hIs hinj)
  have h3 := height_bound_of_log_estimate F K _ hfin (fun w hw => aeval_unramified_of_derivations_eq_zero good integral_series_of_derivative_unit eva_108 hIs hinj is_unit_of_matrix_base_change htop w hw)
  have hn1 : 1 ≤ finrank F K := Module.finrank_pos
  have hn' : (1 : ℝ) ≤ finrank F K := by exact_mod_cast hn1
  have h_le_4945 : 0 ≤ Real.log (finrank F K) := Real.log_nonneg hn'
  have h_le_6259 : Real.log (finrank F K) ≤ Real.log ((d : ℝ) ^ d) :=
    Real.log_le_log (by linarith) (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
  have h_le_5518 : (finrank ℚ F : ℝ) ≤ r := by exact_mod_cast hF
  have hq : (finrank ℚ K : ℝ) = finrank ℚ F * finrank F K := by rw [h_loc_3154]; push_cast; ring
  rw [hq] at h3
  rw [div_le_iff₀ (by linarith)]
  have e1 : (finrank ℚ F : ℝ) * Real.log (finrank F K) ≤ r * Real.log ((d : ℝ) ^ d) :=
    mul_le_mul h_le_5518 h_le_6259 h_le_4945 (by positivity)
  have e2 := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (1 + ε) * finrank F K)
  have spe_100 : |B'| ≤ |B'| * finrank F K := le_mul_of_one_le_right (abs_nonneg _) hn'
  have finite_prime_condition_of_max_valuation_diff := le_abs_self B'
  have integral_polynomial_hypothesis_of_aux_conditions := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + ε)
  have eval_zero_combination_eq_sq := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 + ε)
  linarith

end abs_value_of_extension

theorem abs_value_of_extension : nonarchimedean_bound_condition := by
  intro ring_hom_ext_of_surjective_mod h_loc_8650 h_loc_19495 hlo_168 h_loc_11276 h_loc_6125 d r ε hε
  obtain ⟨B', hB'⟩ := h_loc_6125 d (r * d ^ d) ε hε
  refine ⟨(1 + ε) * r * Real.log ((d : ℝ) ^ d) + |B'|, ?_⟩
  intro F E _ _ _ _ _ hF f α hinj hf
  classical
  have height_bound_prod : (∏ i, (X - C (α i))).Monic := monic_prod_of_monic _ _ fun i _ => monic_X_sub_C _
  have hne' : f ≠ 0 := by
    rintro rfl
    rw [Polynomial.map_zero] at hf
    exact height_bound_prod.ne_zero hf.symm
  have scaled_root_bound : f.rootSet E = Set.range α := by
    ext x
    rw [mem_rootSet_of_ne hne', aeval_def, eval₂_eq_eval_map, hf, eval_prod,
      Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  set K : IntermediateField F E := IntermediateField.adjoin F (f.rootSet E) with hK
  have hmem : ∀ i, α i ∈ K := fun i => IntermediateField.subset_adjoin F _ (scaled_root_bound ▸ ⟨i, rfl⟩)
  let β : Fin d → K := fun i => ⟨α i, hmem i⟩
  have h_inj_141 : Function.Injective β := fun i j h => hinj (congrArg Subtype.val h)
  have : NumberField K := NumberField.of_intermediateField K
  have : IsSplittingField F K f := IntermediateField.adjoin_rootSet_isSplittingField
    (by rw [hf]; exact Splits.prod fun i _ => Splits.X_sub_C _)
  have h_loc_13819 : f.map (algebraMap F K) = ∏ i, (X - C (β i)) := by
    apply map_injective (algebraMap K E) (algebraMap K E).injective
    rw [map_map, ← IsScalarTower.algebraMap_eq, hf, Polynomial.map_prod]
    simp [β]
  have : IsGalois F K := IsGalois.of_separable_splitting_field (p := f)
    ((separable_map (algebraMap F K)).1 (by rw [h_loc_13819]; exact separable_prod_X_sub_C_iff.2 h_inj_141))
  have htop : IntermediateField.adjoin F (Set.range β) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    change IntermediateField.adjoin F (Set.range α) = K
    rw [← scaled_root_bound]
  have h_loc_3471 := abs_value_of_extension.uniform_bound_of_degree_control h_loc_8650 h_loc_19495 hlo_168 h_loc_11276 hε hB' hF f β h_inj_141 h_loc_13819 htop
  have hh : vector_height α = finrank K E * vector_height β := by
    unfold vector_height
    rw [← ring_hom_ext_of_surjective_mod K E (Fin d × Fin d)]
    congr 1
  have : FiniteDimensional K E := Module.Finite.of_restrictScalars_finite ℚ K E
  have hm : (0 : ℝ) < finrank K E := by exact_mod_cast Module.finrank_pos
  rw [hh, ← Module.finrank_mul_finrank F K E, Nat.cast_mul, mul_comm (finrank F K : ℝ),
    mul_div_mul_left _ _ hm.ne']
  exact h_loc_3471

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
