module
public import P.ChartDenPowMemSpanMinors_M19866

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialAlgebra_1

open MvPolynomial w_arith.number_field_valuation_condition_1 TensorProduct valuation_level_condition

variable {R K : Type} [CommRing R] [Field K] [Algebra R K] {g : ℕ} {F : ProjectiveChartData R K g}
  {B T : Type} [CommRing B] [Algebra R B] [Algebra B K] [CommRing T] [Algebra B T]
  {π : CompatibleCoordinateModel F B} {𝒟 : approximate_root_translation_type F B T}

private theorem mem_ratios_iff_mem_range (hT : filtration_condition F B T) (h_loc_11149 : π.LargeParameterHypotheses 𝒟) {m : ℕ}
    (hm : F.order ≤ m) (z : T ⊗[B] witt_transform_of_linear_independent B F.coord) :
    z ∈ 𝒟.exists_polynomial_of_independent_ratios m ↔ z ∈ LinearMap.range (base_change_coordinate_map F B T m) := by
  obtain ⟨-, -, -, h_loc_84, h_loc_23654, -⟩ := h_loc_11149
  change (∀ c, 𝒟.pole c ^ m * z ∈ 𝒟.exists_chart_for_parameter_fiber c) ↔ _
  simp only [h_loc_84, h_loc_23654]
  exact (hT.2.2.2.2 m hm).2 z

private def local_tensor_equiv (hT : filtration_condition F B T) (h_loc_11149 : π.LargeParameterHypotheses 𝒟) {m : ℕ}
    (hm : F.order ≤ m) : T ⊗[B] local_sq_error_cutoff_estimate B F.coord m ≃ₗ[T] 𝒟.exists_polynomial_of_independent_ratios m :=
  (LinearEquiv.ofInjective _ (hT.2.2.2.2 m hm).1).trans
    (LinearEquiv.ofEq _ _ (SetLike.ext fun z => (mem_ratios_iff_mem_range hT h_loc_11149 hm z).symm))

private theorem prod_coordinates_mem_filtered_piece (hT : filtration_condition F B T) (h_loc_11149 : π.LargeParameterHypotheses 𝒟)
    (β : Fin F.order → F.index_type) :
    ∏ i, (tensor_coordinate_unit F B T (β i) : T ⊗[B] witt_transform_of_linear_independent B F.coord) ∈ 𝒟.exists_polynomial_of_independent_ratios F.order := by
  refine (mem_ratios_iff_mem_range hT h_loc_11149 le_rfl _).2
    ⟨1 ⊗ₜ ⟨relation_term_combination F.coord β, monomial_mem_span_1 _ _ _⟩, ?_⟩
  rw [LinearMap.baseChange_tmul]
  simp only [tensor_coordinate_unit, tensor_coordinate_unit_1, Units.coe_map, ← map_prod]
  congr 1
  ext
  simp [coordinate_estimate_map, relation_term_combination, coordinate_ratio_unit, Finset.prod_div_distrib]

variable (π 𝒟) in
private def filtered_coordinate_map (E : Fin g → F.rank_condition_eq) (j : Fin g) :
    𝒟.filtered_piece_le_homogeneous_image →ₗ[T] 𝒟.exists_polynomial_of_independent_ratios (F.order + 2) :=
  LinearMap.codRestrict _ ((↑(π.polynomial_compatibility_7.map (algebraMap B T)).unit⁻¹ : T) •
    ∑ i, algebraMap B T (π.exists_nonzero_coeff_expansion E j i) • (LinearMap.proj i ∘ₗ 𝒟.filtered_piece_le_homogeneous_image.subtype)) fun ω => by
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, Submodule.subtype_apply]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (ω.2 i (Set.mem_univ i)))

theorem polynomial_ring_condition_3 : admissible_index_measure_of_large_parameters := by
  intro R K _ _ _ g F B T _ _ _ _ _ π 𝒟 hT h_loc_11149
  let e := local_tensor_equiv hT h_loc_11149 (Nat.le_add_right F.order 2)
  refine ⟨⟨fun β => ⟨_, prod_coordinates_mem_filtered_piece hT h_loc_11149 β⟩, fun q =>
    base_change_functional B T (π.form q.2.2) ∘ₗ e.symm.toLinearMap ∘ₗ filtered_coordinate_map π 𝒟 q.1 q.2.1⟩,
    fun β => rfl, fun E j l ω t ht => ?_⟩
  change base_change_functional B T (π.form l) (e.symm (filtered_coordinate_map π 𝒟 E j ω)) = _
  congr 1
  rw [LinearEquiv.symm_apply_eq]
  ext
  change _ = base_change_coordinate_map F B T _ t
  simp only [filtered_coordinate_map, LinearMap.codRestrict_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Submodule.subtype_apply]
  rw [← ht, smul_smul, IsUnit.val_inv_mul, one_smul]

end w_arith.AbelianHeights_1.PolynomialAlgebra_1
