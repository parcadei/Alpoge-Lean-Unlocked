import P.LinearSystemSolutionQuotSizeBound_M25056

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
open NumberFieldPolynomials_7.dedekind_domain_field_condition_2

namespace coordinate_data_map_compatibility
variable {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')

theorem lead_map {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin (n + 1)) :
    lead (M.map f) τ i = f (lead M τ i) := by
  unfold lead
  rw [RingHom.map_det]
  rfl

theorem map_derivation_coefficient_det {ι : Type} {n : ℕ} (M : Matrix ι (Fin n) S) (τ : Fin n → ι) (i : Fin n) (l : ι) :
    row_100 (M.map f) τ i l = f (row_100 M τ i l) :=
  lead_map f M _ _

variable {σ : Type} [Fintype σ] [DecidableEq σ] {s s' r r' : ℕ} (κ : AnalyticLocalSection σ s s' r)
  (z : IndexedCoordinateData (σ ⊕ Fin r) s s' r' S)

omit [Fintype σ] in
theorem derivative_product_mem_filtered_ring : κ.filtered_piece_le_homogeneous_image (z.map f) = (κ.filtered_piece_le_homogeneous_image z).map f := by
  ext l c
  refine Fin.addCases (fun c => ?_) (fun c => ?_) c <;>
    simp only [AnalyticLocalSection.filtered_piece_le_homogeneous_image, IndexedCoordinateData.map, Matrix.map_apply, Fin.append_left, Fin.append_right] <;>
    split_ifs <;> simp

omit [Fintype σ] in
theorem subset_coordinate_map (i : Fin (s + r + 1)) : κ.subset_coordinate_polynomial (z.map f) i = f (κ.subset_coordinate_polynomial z i) := by
  unfold AnalyticLocalSection.subset_coordinate_polynomial
  rw [derivative_product_mem_filtered_ring, lead_map]

omit [Fintype σ] [DecidableEq σ] in
theorem exists_base_change_morphism : κ.exists_valuation_adapted_coordinates (z.map f) = f (κ.exists_valuation_adapted_coordinates z) := by
  unfold AnalyticLocalSection.exists_valuation_adapted_coordinates
  rw [RingHom.map_det]
  rfl

omit [Fintype σ] [DecidableEq σ] in
theorem map_matrix_generator (l : σ ⊕ Fin r) : (z.map f).x l = f (z.x l) := rfl

omit [Fintype σ] [DecidableEq σ] in
theorem snoc_matrix_entry (a : Fin r') : (Matrix.of fun l' =>
    Fin.snoc (α := fun _ => S') ((z.map f).A l') ((z.map f).ν l' a)) =
        (Matrix.of fun l' => Fin.snoc (α := fun _ => S) (z.A l') (z.ν l' a)).map f := by
  ext l c
  refine Fin.lastCases ?_ (fun c => ?_) c <;> simp [IndexedCoordinateData.map]

end coordinate_data_map_compatibility

open coordinate_data_map_compatibility in
theorem polynomial_specialization_condition_holds : coordinate_data_map_compatibility := by
  intro σ _ _ s s' r r' D W l' κ S S' _ _ f z
  refine ⟨subset_coordinate_map f κ z, exists_base_change_morphism f κ z, ?_, ?_⟩
  · rintro ((((_ | l) | l) | ⟨(_ | l), (a | j)⟩) | (_ | j)) <;>
      simp [AnalyticLocalSection.eval2_pderiv_sum_smul_map, map_matrix_generator, subset_coordinate_map, exists_base_change_morphism, derivative_product_mem_filtered_ring, map_derivation_coefficient_det, snoc_matrix_entry, lead_map,
          apply_ite f, map_ofNat]
  · simp [AnalyticLocalSection.local_exponent_sum_sub_correction, map_matrix_generator, subset_coordinate_map, map_prod]

end ExplicitBounds_1.NumberFieldPolynomials_7.FiniteIndexData
