import P.EmbeddingMapCompatibility_M17685

open scoped BigOperators ENNReal
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 NumberField Module translated_modular_norm

namespace SubobjectReindexing
variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {T T' : Closed_1} (h : SubobjectReindexing T T' (Fin (finrank ℚ 𝔽)))
  (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def matrix_image (t : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) : T'.Sub κ := (h.e κ).symm ((h.e ι X).map (exists_lift_of_reduction ω t))

theorem matrix_image_int_cast (t : Matrix κ ι ℤ) (X : T'.Sub ι) : h.matrix_image ω (cast_int_matrix (𝓞 𝔽) t) X = X.map t := by
  have hc : cast_int_matrix ℤ (matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t) = matrix_tensor_identity (Fin (finrank ℚ 𝔽)) t := by
    ext k i
    simp
  rw [matrix_image, cast_tensor_identity, hc, ← h.map, OrderIso.symm_apply_apply]

theorem matrix_image_mul (t : Matrix μ κ (𝓞 𝔽)) (s : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_image ω (t * s) X = h.matrix_image ω t (h.matrix_image ω s X) := by
  rw [matrix_image, matrix_image, matrix_image, OrderIso.apply_symm_apply, int_102.Sub.ring_map_comp_compatible, exists_lift_of_reduction_mul]

theorem matrix_image_sup (t : Matrix κ ι (𝓞 𝔽)) (X X' : T'.Sub ι) :
    h.matrix_image ω t (X ⊔ X') = h.matrix_image ω t X ⊔ h.matrix_image ω t X' := by
  rw [matrix_image, matrix_image, matrix_image, (h.e ι).map_sup, int_102.Sub.subspace_correspondence_map_sup, (h.e κ).symm.map_sup]

theorem matrix_image_add_le (t t' : Matrix κ ι (𝓞 𝔽)) (X : T'.Sub ι) :
    h.matrix_image ω (t + t') X ≤ h.matrix_image ω t X ⊔ h.matrix_image ω t' X := by
  rw [matrix_image, matrix_image, matrix_image, ← (h.e κ).symm.map_sup, (h.e κ).symm.le_iff_le, lift_of_reduction_add]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := int_102.Sub.variable_pow_eq_sum_iff_map.1 hy
  let _ : Module ℤ T.W := T.mod
  rw [witt_action_add]
  exact add_mem (int_102.Sub.le_iff_pointwise.1 le_sup_left (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))
    (int_102.Sub.le_iff_pointwise.1 le_sup_right (int_102.Sub.variable_pow_eq_sum_iff_map.2 ⟨x, hx, rfl⟩))

end SubobjectReindexing

namespace NumberFieldScalarExtension
variable {A : DenseRationalPlaceSystem} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : NumberFieldScalarExtension A.toNormalizedMeasureAction 𝔽 ω) (ℓ : Nat.Primes) {T' : Closed_1}
  (h : SubobjectReindexing (A.pl ℓ).T T' (Fin (finrank ℚ 𝔽))) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem matrix_image_subobject_map_le (t : Matrix κ ι (𝓞 𝔽)) (S : E.B.M.Sub ι) :
    h.matrix_image ω t (E.subobject_order_map ℓ h ι S) ≤ E.subobject_order_map ℓ h κ (S.map (integer_matrix_to_field t)) := by
  change (h.e κ).symm ((h.e ι (E.subobject_order_map ℓ h ι S)).map (exists_lift_of_reduction ω t)) ≤
    (h.e κ).symm (A.disjoint_average_norm_dist_bounds ℓ (E.st.e κ (S.map (integer_matrix_to_field t))))
  rw [embedding_map_compatibility, (h.e κ).symm.le_iff_le, E.st.map, lift_integer_matrix_eq_cast E.b_eq]
  exact A.local_subspace_map ℓ _ _

end NumberFieldScalarExtension
end w_arith.AllDegreesForm_1
