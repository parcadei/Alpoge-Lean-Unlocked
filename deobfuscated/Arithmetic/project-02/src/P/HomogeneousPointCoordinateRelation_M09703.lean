module
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_bound_8

theorem homogeneous_point_coordinate_relation (S : SmoothHomogeneousPresentation) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    {A : Subalgebra S.E Ω} (φ : A →ₐ[S.E] S.E) (hunit : ∀ a : A, φ a ≠ 0 → IsUnit a)
    {auxiliary_coefficient_polynomial : S.G.FieldValuedPoint Ω} {ξ : Fin (S.r + 1) → Ω} (h_mem_2277 : ∀ l, ξ l ∈ A) (h_loc_19122 : auxiliary_coefficient_polynomial.BaseChangeCompatibility ξ) {P : S.G.FieldValuedPoint S.E}
    (hP : P.BaseChangeCompatibility fun l => φ ⟨ξ l, h_mem_2277 l⟩) (R : ℕ) {o' : Fin (S.r + 1)} {coordinate_values : Fin (S.r + 1) → Ω}
    (h_loc_11991 : (R • auxiliary_coefficient_polynomial).BaseChangeCompatibility coordinate_values) (ho' : coordinate_values o' = 1)
    (h_loc_3318 : ∀ (a : A) (l : Fin (S.r + 1)), (a : Ω) * coordinate_values l = 1 → φ a ≠ 0) :
    ∃ h_arg_9733 : ∀ l, coordinate_values l ∈ A, (R • P).BaseChangeCompatibility fun l => φ ⟨coordinate_values l, h_arg_9733 l⟩ := by
  classical
  obtain ⟨J, blo_104, -⟩ := S.exists_joint_measure_of_steps A.val Subtype.val_injective φ
  have hmem : (auxiliary_coefficient_polynomial, P) ∈ J := (blo_104 auxiliary_coefficient_polynomial P).2 ⟨fun l => ⟨ξ l, h_mem_2277 l⟩, h_loc_19122, hP⟩
  have h_mem_1190 : (R • auxiliary_coefficient_polynomial, R • P) ∈ J := by simpa using J.nsmul_mem hmem R
  obtain ⟨z, h_mem_2367, h_loc_3506⟩ := (blo_104 _ _).1 h_mem_1190
  obtain ⟨u, -, hu⟩ := h_mem_2367.exists_nonzero_smul_of_common_image h_loc_11991
  have h_loc_25149 : ∀ l, coordinate_values l = u * (z l : Ω) := fun l => by simp [hu]
  obtain ⟨h_loc_1047, height_one_of_maximal_1⟩ : ∃ h_loc_1047, φ (z h_loc_1047) ≠ 0 := by
    by_contra h
    push Not at h
    exact h_loc_3506.local_factor_congruence (funext h)
  obtain ⟨v, wed_100⟩ := hunit _ height_one_of_maximal_1
  have h_ne_208 : φ (z o') ≠ 0 := by
    have h1 : ((z o' * ↑v⁻¹ : A) : Ω) * coordinate_values h_loc_1047 = 1 := by
      have h_loc_23247 : ((v : A) : Ω) * ((↑v⁻¹ : A) : Ω) = 1 := by
        rw [← Subalgebra.coe_mul, Units.mul_inv, Subalgebra.coe_one]
      rw [h_loc_25149, Subalgebra.coe_mul, ← wed_100]
      calc (z o' : Ω) * ((↑v⁻¹ : A) : Ω) * (u * ((v : A) : Ω)) = u * (z o' : Ω) * (((v : A) : Ω) * ((↑v⁻¹ : A) : Ω)) := by ring
        _ = 1 := by rw [h_loc_23247, mul_one, ← h_loc_25149, ho']
    have h2 := h_loc_3318 _ h_loc_1047 h1
    rw [map_mul] at h2
    exact left_ne_zero_of_mul h2
  obtain ⟨w, hw⟩ := hunit _ h_ne_208
  have hwu : (((w⁻¹ : Aˣ) : A) : Ω) = u := by
    have h1 : u * (z o' : Ω) = 1 := by rw [← h_loc_25149, ho']
    have h2 : (((w⁻¹ : Aˣ) : A) : Ω) * (z o' : Ω) = 1 := by
      rw [← hw, ← Subalgebra.coe_mul, Units.inv_mul, Subalgebra.coe_one]
    have h_loc_8439 : (z o' : Ω) ≠ 0 := right_ne_zero_of_mul_eq_one h1
    exact mul_right_cancel₀ h_loc_8439 (h2.trans h1.symm)
  have h_iff_13 : ∀ l, coordinate_values l ∈ A := fun l => by
    rw [h_loc_25149, ← hwu]
    exact A.mul_mem (SetLike.coe_mem _) (SetLike.coe_mem _)
  refine ⟨h_iff_13, ?_⟩
  have h_loc_24996 : (fun l => φ ⟨coordinate_values l, h_iff_13 l⟩) = φ ((w⁻¹ : Aˣ) : A) • fun l => φ (z l) := by
    funext l
    have : (⟨coordinate_values l, h_iff_13 l⟩ : A) = ((w⁻¹ : Aˣ) : A) * z l := Subtype.ext (by simp [h_loc_25149, hwu])
    simp [this, map_mul]
  rw [h_loc_24996]
  refine h_loc_3506.smul ?_
  exact ((w⁻¹).isUnit.map φ).ne_zero

end Corollaries_1.LogCotangent_1.number_field_valuation_bound_8
