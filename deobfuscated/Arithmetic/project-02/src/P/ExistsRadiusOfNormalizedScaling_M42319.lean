module
public import P.WittCoefficientProductBound_M16255
public import P.FramePoleRelation_M52815
public import P.FramePoleRelation_M68148
public import P.SectionEvaluationFamily_M31654
public import P.Value_M26443

@[expose] public section

noncomputable section

open NumberField Module
open w_arith.translated_modular_norm (number_field_log_bound)

namespace w_arith.scalar_extension_condition_1

variable {Ω : Type} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {J : Ω → ℝ} {d : ℕ} {s : WeightedBasisData}
  {ψ φ : Type} [Finite ψ] [Finite φ]

theorem WeightedThetaTable.exists_radius_of_normalized_scaling (h_loc_22416 : padic_number_field_polynomial_condition) (hd : ∀ o, finrank ℚ (F o) = d) (blo_104 : ∀ o, 1 ≤ J o)
    (c : PivotLineSystem s φ) (t : WeightedThetaTable s φ (compatible_sections_subring F J))
    (ht : ∀ o, (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).IsNormalizedClassScaling c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → φ) (b : FinitePlace (F o) → φ), number_field_log_bound (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).relation_generator_set c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).relation_generator_set c (a v), v z ≤ Real.exp (ρ * J o)) →
      place_selection_height ((t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).encard_ge_of_short_vector c) a b < δ * J o := by
  obtain ⟨Z, int_109, hlift⟩ := t.exists_finite_descent_data
  obtain ⟨t', h_loc_3433⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finite_type_of_finite_integral_closure int_109
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (compatible_sections_subring.value_1 o).comp (Subring.closure Z).subtype
  have hlo_102 : ∀ o, t.map_abelian_variety_points (compatible_sections_subring.value_1 o) = t'.map_abelian_variety_points (T o) := fun o => by
    rw [← h_loc_3433, WeightedThetaTable.map_points_comp]
  have h_loc_16015 : t'.IsNormalizedClassScaling c :=
    WeightedThetaTable.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds (compatible_sections_subring.section_evaluation_family.ring_hom_family_restrict _) fun o => by
      rw [← hlo_102]
      exact ht o
  obtain ⟨ρ, hρ, h_loc_17569⟩ := finite_witt_interpolation h_loc_22416 (t'.finite_place_relation_bound c) h_loc_16015.is_unit_normalized_scaling
    h_loc_16015.frame_pole_relation hd T (fun a => compatible_sections_subring.valuation_base_change_of_order_one.1 a.1.2) blo_104 hδ
  refine ⟨ρ, hρ, fun o a b h_le_8600 hb ha => ?_⟩
  rw [hlo_102] at hb ha ⊢
  have hm : (t'.map_abelian_variety_points (T o)).encard_ge_of_short_vector c = fun f => T o (t'.encard_ge_of_short_vector c f) := funext (t'.map_point_coordinate c (T o))
  rw [hm]
  refine h_loc_17569 o a b h_le_8600 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [WeightedThetaTable.map_relation_generator_set]
    exact ⟨z, hz, rfl⟩
  · rw [WeightedThetaTable.map_relation_generator_set]
    exact ⟨z, hz, rfl⟩

theorem WeightedBranchData.exists_radius_of_normalized_scaling (h_loc_22416 : padic_number_field_polynomial_condition) (hT : FramePoleHypotheses) (hd : ∀ o, finrank ℚ (F o) = d)
    (blo_104 : ∀ o, 1 ≤ J o) (c : PivotPairData s ψ φ) (t : WeightedBranchData s ψ φ (compatible_sections_subring F J))
    (ht : ∀ o, (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).IsNormalizedClassScaling c) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ > (0 : ℝ), ∀ (o : Ω) (a : InfinitePlace (F o) → ψ ⊕ φ) (b : FinitePlace (F o) → ψ ⊕ φ),
      number_field_log_bound (F o) ≤ ρ * J o →
      (∀ w, ∀ z ∈ (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).relation_generator_set c (b w), w z ≤ 1) →
      (∀ v, ∀ z ∈ (t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).relation_generator_set c (a v), v z ≤ Real.exp (ρ * J o)) →
      place_selection_height ((t.map_abelian_variety_points (compatible_sections_subring.value_1 o)).encard_ge_of_short_vector c) a b < δ * J o := by
  obtain ⟨Z, int_109, hlift⟩ := t.exists_finite_descent_data
  obtain ⟨t', h_loc_3433⟩ := hlift (Subring.closure Z) Subring.subset_closure
  have : Algebra.FiniteType ℤ (Subring.closure Z) := finite_type_of_finite_integral_closure int_109
  let T : ∀ o, Subring.closure Z →+* F o := fun o => (compatible_sections_subring.value_1 o).comp (Subring.closure Z).subtype
  have hlo_102 : ∀ o, t.map_abelian_variety_points (compatible_sections_subring.value_1 o) = t'.map_abelian_variety_points (T o) := fun o => by
    rw [← h_loc_3433, WeightedBranchData.map_points_comp]
  have h_loc_16015 : t'.IsNormalizedClassScaling c :=
    WeightedBranchData.IsNormalizedClassScaling.monic_relation_from_pointwise_bounds (compatible_sections_subring.section_evaluation_family.ring_hom_family_restrict _) fun o => by
      rw [← hlo_102]
      exact ht o
  obtain ⟨ρ, hρ, h_loc_17569⟩ := finite_witt_interpolation h_loc_22416 (t'.finite_place_relation_bound c) h_loc_16015.is_unit_normalized_scaling
    (h_loc_16015.frame_pole_relation hT) hd T (fun a => compatible_sections_subring.valuation_base_change_of_order_one.1 a.1.2) blo_104 hδ
  refine ⟨ρ, hρ, fun o a b h_le_8600 hb ha => ?_⟩
  rw [hlo_102] at hb ha ⊢
  have hm : (t'.map_abelian_variety_points (T o)).encard_ge_of_short_vector c = fun f => T o (t'.encard_ge_of_short_vector c f) := funext (t'.map_point_coordinate c (T o))
  rw [hm]
  refine h_loc_17569 o a b h_le_8600 (fun w z hz => hb w _ ?_) (fun v z hz => ha v _ ?_)
  · rw [WeightedBranchData.map_relation_generator_set]
    exact ⟨z, hz, rfl⟩
  · rw [WeightedBranchData.map_relation_generator_set]
    exact ⟨z, hz, rfl⟩

end w_arith.scalar_extension_condition_1
