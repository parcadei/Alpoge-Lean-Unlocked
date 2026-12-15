import P.OrderConditionIffDivUniformizer_M03566
noncomputable section
namespace w_arith.EffectiveForm_1.FiniteGenerators
open IntermediateFieldIndependence_2 Module
set_option linter.unusedSectionVars false

section
variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveFunctionField ℂ K]

theorem derivative_uniformizer_ne_zero (L : Bou_101) (X : Frame ℂ K) (P : Place_1 ℂ K) {u : K} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 1) :
    X.D u ≠ 0 := by
  intro h0
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq ℂ K u (valuation_section_criterion L P hu)
  have e := L.field_algebra_condition_10 ℂ K D X.D u hD
  have h1 := X.hD
  rw [e, h0, zero_smul] at h1
  simp at h1

theorem frame_fraction_regularity_iff (L : Bou_101) (X : Frame ℂ K) (P : Place_1 ℂ K) {u t : K} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 1)
    (ht : P.valuation_pow_degree_le_of_total_degree_le t = 1) (w : ℕ) (φ : K) : P.finrank_le_sum_local_contributions 0 (φ / X.D u ^ w) ↔ P.finrank_le_sum_local_contributions 0 (φ / X.D t ^ w) := by
  by_cases base_change_morphism : φ = 0
  · simp [base_change_morphism, Place_1.finrank_le_sum_local_contributions]
  · have du := pow_ne_zero w (derivative_uniformizer_ne_zero L X P hu)
    have dt := pow_ne_zero w (derivative_uniformizer_ne_zero L X P ht)
    have e : P.valuation_pow_degree_le_of_total_degree_le (X.D u) = P.valuation_pow_degree_le_of_total_degree_le (X.D t) := by
      have := L.field_extension_condition_11 ℂ K X P u hu
      have := L.field_extension_condition_11 ℂ K X P t ht
      omega
    rw [domain_condition_iff_valuation_le P (div_ne_zero base_change_morphism du), domain_condition_iff_valuation_le P (div_ne_zero base_change_morphism dt), ord_div L P base_change_morphism du,
      ord_div L P base_change_morphism dt, valuation_exponent_pow L P (derivative_uniformizer_ne_zero L X P hu), valuation_exponent_pow L P (derivative_uniformizer_ne_zero L X P ht), e]

theorem exists_profile_system (L : Bou_101) (fd : submodule_model_field_polynomial_condition) : ∃ X : Frame ℂ K, frobenius_filtration_independence_bound ℂ X.x ≤ 2 * prime_matrix_condition_of_siegel_geometry ℂ K + 1 := by
  have := L.algebraic_field_condition_1 ℂ K
  obtain ⟨P⟩ : Nonempty (Place_1 ℂ K) := inferInstance
  obtain ⟨t, htd, ht⟩ := (fd ℂ K).param P
  obtain ⟨D, hD⟩ := L.continuous_polynomial_eq ℂ K t (valuation_section_criterion L P ht)
  exact ⟨⟨t, D, hD⟩, htd⟩

theorem exists_basis_of_genus (L : Bou_101) (fd : submodule_model_field_polynomial_condition) (X : Frame ℂ K) {g : ℕ} (hg : prime_matrix_condition_of_siegel_geometry ℂ K = g) :
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧
      Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  rw [Nat.cast_one]
  have : FiniteDimensional ℂ (X.R 1 0) := L.field_algebra_condition_18 ℂ K _
  have hr : finrank ℂ (X.R 1 0) = g := ((fd ℂ K).rank X).trans hg
  refine ⟨fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K),
    (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).linearIndependent.map' (X.R 1 0).subtype
      (Submodule.ker_subtype _), ?_⟩
  have e : Set.range (fun i => (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr i : K)) =
      (X.R 1 0).subtype '' Set.range (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr) := by
    rw [← Set.range_comp]
    rfl
  rw [e, Submodule.span_image, (Module.finBasisOfFinrankEq ℂ (X.R 1 0) hr).span_eq, Submodule.map_top,
    Submodule.range_subtype]

theorem genus_eq_iff_exists_differential_basis (L : Bou_101) (fd : submodule_model_field_polynomial_condition) (g : ℕ) : prime_matrix_condition_of_siegel_geometry ℂ K = g ↔ ∃ X : Frame ℂ K,
    ∃ φ : Fin g → K, LinearIndependent ℂ φ ∧ Submodule.span ℂ (Set.range φ) = X.R ((1 : ℕ) : ℤ) 0 := by
  constructor
  · intro hg
    obtain ⟨X, -⟩ := exists_profile_system L fd (K := K)
    exact ⟨X, exists_basis_of_genus L fd X hg⟩
  · rintro ⟨X, φ, hi, hs⟩
    rw [Nat.cast_one] at hs
    rw [← (fd ℂ K).rank X, ← hs, finrank_span_eq_card hi, Fintype.card_fin]

end

theorem span_range_eq_iff {K : Type} [Field K] [Algebra ℂ K] {J : Type} (v : J → K) (M : Submodule ℂ K) :
    Submodule.span ℂ (Set.range v) = M ↔
      (∀ j, v j ∈ M) ∧ ∀ f, f ∈ M → f ∈ Submodule.span ℂ (Set.range v) := by
  constructor
  · intro h
    refine ⟨fun j => ?_, fun f hf => ?_⟩
    · rw [← h]
      exact Submodule.subset_span ⟨j, rfl⟩
    · rw [h]
      exact hf
  · rintro ⟨h1, h2⟩
    exact le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 h1)) fun f hf => h2 f hf

variable {Γ : AnalyticLocalSection} {C : ∀ π, Γ.X π → ComplexFieldWithCoordinates} {φ : ∀ π x, (C π x).K}

theorem bounded_section_compatibility (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules)
    {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ} (hc : TranscendentalParameter Γ C)
    (hX : compatible_field_section Γ C fun π x => (X π x).x) (exists_ring_maps_with_nilpotent_images : SublatticeShiftAndTailConditions w) (hφ : compatible_field_section Γ C φ) :
    matrix_abs_value Γ fun π x => φ π x ∈ (X π x).R (w π) 0 := by
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => (fd ℂ _).mem (X π x) (w π) (φ π x)
  refine matrix_bound_of_family_compatible dl pb hc fun Γ' ρ P hP => ?_
  have hc' := hc.pull ρ
  refine kl.exists_polynomial_witness (fun π => 2 * g (ρ.par π) + 1) hc' ((bounded_sum_twice_add_one tg).comp ρ.inertia_action_of_finite_order) ?_ fun Γ'' ρ' u hu =>
    dl.and (matrix_bound_of_value_one L dl fd kl pb (hc'.pull ρ') (hP.pull ρ') hu)
      (matrix_order_nonneg L dl kl pb (hc'.pull ρ') (hP.pull ρ') (kl.div (hc'.pull ρ') ((hφ.pull ρ).pull ρ')
        (kl.pow (hc'.pull ρ') (kl.aev_100 (hc'.pull ρ') ((hX.pull ρ).pull ρ') hu)
          ((exists_ring_maps_with_nilpotent_images.comp ρ.inertia_action_of_finite_order).comp ρ'.inertia_action_of_finite_order))))
  rintro π x u ⟨hu, h⟩
  obtain ⟨t, htd, ht⟩ := (fd ℂ _).param (P π x)
  have hg' : prime_matrix_condition_of_siegel_geometry ℂ (ρ.transcendental_second_coordinate C π x).K ≤ g (ρ.par π) := hg (ρ.par π) (ρ.pt x)
  exact ⟨t, htd.trans (by omega), ht, (frame_fraction_regularity_iff L _ _ hu ht _ _).1 h⟩

theorem bounded_frame_interpolation (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules)
    {J : Γ.P → Type} {φ' : ∀ π x, J π → (C π x).K} {X : ∀ π x, Frame ℂ (C π x).K} {w : Γ.P → ℕ}
    (hc : TranscendentalParameter Γ C) (hX : compatible_field_section Γ C fun π x => (X π x).x) (exists_ring_maps_with_nilpotent_images : SublatticeShiftAndTailConditions w) (blo_104 : subgroup_growth_condition J)
    (hφ : coordinate_family_compatible Γ C J φ') :
    matrix_abs_value Γ fun π x => Submodule.span ℂ (Set.range (φ' π x)) = (X π x).R (w π) 0 := by
  obtain ⟨ex, exists_unique_local_conjugate, hex⟩ := hX.1
  obtain ⟨g, tg, hg⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => span_range_eq_iff (φ' π x) ((X π x).R (w π) 0)
  refine dl.and (dl.hom_bound blo_104 fun Γ' ρ j =>
    bounded_section_compatibility L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (exists_ring_maps_with_nilpotent_images.comp ρ.inertia_action_of_finite_order) (hφ.pullback_of_parameter_condition ρ j)) ?_
  refine kl.polynomial_bound_eq_2 (fun π => w π * (2 * g π + 2 * ex π)) hc
    (exists_ring_maps_with_nilpotent_images.mul (((SublatticeShiftAndTailConditions.const 2).mul tg).add ((SublatticeShiftAndTailConditions.const 2).mul exists_unique_local_conjugate))) ?_ fun Γ' ρ f hf =>
      dl.imp (bounded_section_compatibility L dl fd kl pb (hc.pull ρ) (hX.pull ρ) (exists_ring_maps_with_nilpotent_images.comp ρ.inertia_action_of_finite_order) hf)
        (kl.span (hc.pull ρ) (blo_104.comp ρ.inertia_action_of_finite_order) (hφ.pull ρ) hf)
  intro π x h f hf
  exact h f (((fd ℂ _).form (X π x) (w π) f hf).trans
    (Nat.mul_le_mul_left _ (by have := hg π x; have : frobenius_filtration_independence_bound ℂ (X π x).x ≤ ex π := hex π x; omega))) hf

theorem minpoly_invariant_eq_genus (L : Bou_101) (dl : PredicateClosureAxioms) (fd : submodule_model_field_polynomial_condition) (kl : TranscendentalParameterRules) (pb : PlacePredicateRules)
    {g : Γ.P → ℕ} (hc : TranscendentalParameter Γ C) (h_arg_11348 : SublatticeShiftAndTailConditions g) : matrix_abs_value Γ fun π x => prime_matrix_condition_of_siegel_geometry ℂ (C π x).K = g π := by
  obtain ⟨gb, h_arg_1156, hgb⟩ := kl.transcendental_place_condition hc
  refine matrix_abs_value.congr ?_ fun π x => genus_eq_iff_exists_differential_basis L fd (g π)
  refine kl.polynomial_matrix_witness (fun π => 2 * gb π + 1) hc (bounded_sum_twice_add_one h_arg_1156) ?_ fun Γ' ρ X hX => ?_
  · rintro π x X ⟨φ, hi, hs⟩
    have hgen := (genus_eq_iff_exists_differential_basis L fd (g π)).2 ⟨X, φ, hi, hs⟩
    obtain ⟨X', hX'⟩ := exists_profile_system L fd (K := (C π x).K)
    exact ⟨X', hX'.trans (by have := hgb π x; omega), exists_basis_of_genus L fd X' hgen⟩
  · obtain ⟨ex, exists_unique_local_conjugate, hex⟩ := hX.1
    have hc' := hc.pull ρ
    refine kl.ex (W := fun π => Fin (g (ρ.par π))) (fun π => 2 * gb (ρ.par π) + 2 * ex π) hc'
      ((((SublatticeShiftAndTailConditions.const 2).mul h_arg_1156).comp ρ.inertia_action_of_finite_order).add ((SublatticeShiftAndTailConditions.const 2).mul exists_unique_local_conjugate)) ?_ fun Γ'' ρ' φ hφ =>
        dl.and (kl.indep (hc'.pull ρ') (subgroup_growth_condition.fin ((h_arg_11348.comp ρ.inertia_action_of_finite_order).comp ρ'.inertia_action_of_finite_order)) hφ)
          (bounded_frame_interpolation L dl fd kl pb (w := fun _ => 1) (hc'.pull ρ') (hX.pull ρ') (.const 1)
            (subgroup_growth_condition.fin ((h_arg_11348.comp ρ.inertia_action_of_finite_order).comp ρ'.inertia_action_of_finite_order)) hφ)
    rintro π x φ ⟨hi, hs⟩
    refine ⟨φ, fun j => ?_, hi, hs⟩
    have hj : φ j ∈ (X π x).R ((1 : ℕ) : ℤ) 0 := by
      rw [← hs]
      exact Submodule.subset_span ⟨j, rfl⟩
    have := (fd ℂ _).form (X π x) 1 (φ j) hj
    have : prime_matrix_condition_of_siegel_geometry ℂ (ρ.transcendental_second_coordinate C π x).K ≤ gb (ρ.par π) := hgb (ρ.par π) (ρ.pt x)
    have : frobenius_filtration_independence_bound ℂ (X π x).x ≤ ex π := hex π x
    omega

end w_arith.EffectiveForm_1.FiniteGenerators
