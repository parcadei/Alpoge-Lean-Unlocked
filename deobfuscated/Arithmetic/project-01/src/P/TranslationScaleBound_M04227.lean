module
public import P.SliceIntersectionDimensionBound_M19729

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.GradedOperatorExpansion
open valuation_level_condition Matrix

variable {k : Type} [Field k] {𝒮 : SmoothHomogeneousPresentation k} {T : Type} [CommRing T] [Algebra k T] (M : ProjectiveImageCriterion 𝒮 T)

theorem translation_scale_bound (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) :
    slice_intersection_dimension_bound M l ω = (updateCol (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.binary_polynomial_map_1.form (l.2 i) (j.elim 0 fun b => M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func (l.1 b)))) none
      fun i => M.binary_polynomial_map_1.form (l.2 i) ω).det := by
  unfold slice_intersection_dimension_bound
  congr 1
  ext i j
  cases j <;> simp [updateCol_apply]

theorem slice_bound_add (l : DiscreteScaleBounds 𝒮) (ω ω' : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : slice_intersection_dimension_bound M l (ω + ω') = slice_intersection_dimension_bound M l ω + slice_intersection_dimension_bound M l ω' := by
  have h : (fun i => M.binary_polynomial_map_1.form (l.2 i) (ω + ω')) =
      (fun i => M.binary_polynomial_map_1.form (l.2 i) ω) + fun i => M.binary_polynomial_map_1.form (l.2 i) ω' :=
    funext fun i => map_add _ _ _
  rw [translation_scale_bound, translation_scale_bound, translation_scale_bound M l ω', h, det_updateCol_add]

theorem slice_bound_smul (l : DiscreteScaleBounds 𝒮) (t : T) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : slice_intersection_dimension_bound M l (t • ω) = t * slice_intersection_dimension_bound M l ω := by
  have h : (fun i => M.binary_polynomial_map_1.form (l.2 i) (t • ω)) = t • fun i => M.binary_polynomial_map_1.form (l.2 i) ω :=
    funext fun i => map_smul _ _ _
  rw [translation_scale_bound, translation_scale_bound, h, det_updateCol_smul]

def filtered_piece_functional_1 (l : DiscreteScaleBounds 𝒮) : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image →ₗ[T] T where
  toFun := slice_intersection_dimension_bound M l
  map_add' := slice_bound_add M l
  map_smul' := slice_bound_smul M l

@[simp] theorem slice_dimension_eq (l : DiscreteScaleBounds 𝒮) (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : filtered_piece_functional_1 M l ω = slice_intersection_dimension_bound M l ω := rfl

theorem slice_bound_translation (l : DiscreteScaleBounds 𝒮) (z : M.approximate_translations_of_small_range.exists_polynomial_of_independent_ratios 𝒮.order) :
    slice_intersection_dimension_bound M l (M.approximate_translations_of_small_range.translation_linear_map z) = 0 := by
  have h := M.one_condition_of_char_two (fun j => Option.elim (finSuccEquiv 𝒮.rank j) z fun b => M.binary_polynomial_map_1.func (l.1 b))
    fun i => l.2 (finSuccEquiv 𝒮.rank i)
  rw [slice_intersection_dimension_bound, ← det_submatrix_equiv_self (finSuccEquiv 𝒮.rank)]
  convert h using 2
  ext i j
  simp only [submatrix_apply, of_apply]
  cases finSuccEquiv 𝒮.rank j <;> rfl

theorem map_additive_coeffs_slice {T' : Type} [CommRing T'] [Algebra k T'] {M' : ProjectiveImageCriterion 𝒮 T'}
    {φ : M.approximate_translations_of_small_range.RootTranslationMorphism_1 M'.approximate_translations_of_small_range} {u v : T'} (hc : M.binary_polynomial_map_1.derivation_compatible_at M'.binary_polynomial_map_1 φ u v) (l : DiscreteScaleBounds 𝒮)
    (ω : M.approximate_translations_of_small_range.filtered_piece_le_homogeneous_image) : φ.map_additive_coeffs (slice_intersection_dimension_bound M l ω) = u ^ 𝒮.rank * v ^ (𝒮.rank + 1) * slice_intersection_dimension_bound M' l (φ.push ω) := by
  have hdiff : ∀ γ j, φ.map_additive_coeffs (M.binary_polynomial_map_1.form γ (M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func j))) =
      v * u * M'.binary_polynomial_map_1.form γ (M'.approximate_translations_of_small_range.translation_linear_map (M'.binary_polynomial_map_1.func j)) := by
    intro γ j
    have hz : (⟨φ.onFun (M.binary_polynomial_map_1.func j), φ.map_preserves_ratio_space (M.binary_polynomial_map_1.func j).2⟩ :
        M'.approximate_translations_of_small_range.exists_polynomial_of_independent_ratios 𝒮.order) = u • M'.binary_polynomial_map_1.func j := Subtype.ext (hc.1 j)
    rw [hc.2, φ.map_translation_linear_map, hz, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hM : φ.map_additive_coeffs.mapMatrix (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
      M.binary_polynomial_map_1.form (l.2 i) (j.elim ω fun b => M.approximate_translations_of_small_range.translation_linear_map (M.binary_polynomial_map_1.func (l.1 b)))) =
      Matrix.of fun i j => (Option.elim j v fun _ => v * u) *
        (Matrix.of fun i j : Option (Fin 𝒮.rank) =>
          M'.binary_polynomial_map_1.form (l.2 i) (j.elim (φ.push ω) fun b => M'.approximate_translations_of_small_range.translation_linear_map (M'.binary_polynomial_map_1.func (l.1 b)))) i j := by
    ext i (_ | b)
    · simp [hc.2]
    · simp [hdiff]
  rw [slice_intersection_dimension_bound, RingHom.map_det, hM, det_mul_row, Fintype.prod_option]
  simp only [Option.elim, Finset.prod_const, Finset.card_univ, Fintype.card_fin, slice_intersection_dimension_bound]
  ring

end w_arith.AbelianHeights_1.GradedOperatorExpansion
