module

public import P.PartialAddInterchange_M65867
public import P.FinsetSumCharacterCongr_M94857

@[expose] public section

open scoped NNReal
noncomputable section
namespace Ari_102.MetricCone
variable {X : Type} [MetricSpace X] [MetricCone X] [Had_100 X] {n n' x y z : X} {𝒦 : Set X}

theorem HomogeneousEliminationData.combine_common_summands (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hy : HomogeneousEliminationData n n' y) (a b : ℝ≥0) :
    (x ⊞₂ a • n) ⊞₂ (y ⊞₂ b • n) = (x ⊞₂ y) ⊞₂ (a + b) • n := by
  rw [HomogeneousEliminationData.partial_add_interchange (compatible_pair_smul_1 h a) (compatible_pair_smul_1 h b) (hx.bilinear_rat_smul_left a) (hy.bilinear_rat_smul_left a)
    (hx.bilinear_rat_smul_left b) (hy.bilinear_rat_smul_left b) (((elimination_data_of_sum_eq_zero h).smul a).bilinear_rat_smul_left b), smul_add_smul_same]

theorem HomogeneousEliminationData.bilinear_add_smul_right (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) :
    matrix_family_bilinear_form z (x ⊞₂ a • n) = matrix_family_bilinear_form z x + a * matrix_family_bilinear_form z n := by
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h a) (hx.bilinear_rat_smul_left a) (hz.bilinear_rat_smul_left a), matrix_family_bilinear_form_smul_right]

theorem AdditivePairingCone.shift (flat : AdditivePairingCone 𝒦) (h : n ⊞₂ n' = 0) (local_derivation_defect_le : ∀ x ∈ 𝒦, HomogeneousEliminationData n n' x) :
    AdditivePairingCone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} := by
  have exists_factorial_unit_bound := elimination_data_of_sum_eq_zero h
  have key : ∀ t s, HomogeneousEliminationData n n' t → HomogeneousEliminationData n n' s → ∀ a : ℝ≥0, matrix_family_bilinear_form t (s ⊞₂ a • n) = matrix_family_bilinear_form t s + a * matrix_family_bilinear_form t n :=
    fun t s ht hs a => HomogeneousEliminationData.bilinear_add_smul_right h hs ht a
  refine ⟨⟨0, flat.zero, 0, by simp⟩, ?_, ?_, ?_⟩
  · rintro c _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_metric_cone_box, mul_smul]⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, HomogeneousEliminationData.combine_common_summands h (local_derivation_defect_le x hx) (local_derivation_defect_le y hy) a b⟩
  · rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have base_bound_of_witness := local_derivation_defect_le x hx
    have filtered_coefficient_height_estimate := local_derivation_defect_le y hy
    have dependent_pair_germ_bound := local_derivation_defect_le z hz
    have h_loc_3067 := HomogeneousEliminationData.box h base_bound_of_witness filtered_coefficient_height_estimate
    have exists_uniform_valuation_bound_of_is_algebraic : HomogeneousEliminationData n n' (z ⊞₂ c • n) := HomogeneousEliminationData.box h dependent_pair_germ_bound (exists_factorial_unit_bound.smul c)
    have e1 : matrix_family_bilinear_form (z ⊞₂ c • n) (x ⊞₂ y) = matrix_family_bilinear_form z x + matrix_family_bilinear_form z y + c * (matrix_family_bilinear_form n x + matrix_family_bilinear_form n y) := by
      rw [matrix_family_pairing_comm, key _ _ h_loc_3067 dependent_pair_germ_bound, matrix_family_pairing_comm (x ⊞₂ y) z, flat.add x hx y hy z hz,
        matrix_family_pairing_comm (x ⊞₂ y) n, HomogeneousEliminationData.pairing_add_of_complementary h base_bound_of_witness filtered_coefficient_height_estimate]
    have e2 : ∀ t, HomogeneousEliminationData n n' t → matrix_family_bilinear_form (z ⊞₂ c • n) t = matrix_family_bilinear_form z t + c * matrix_family_bilinear_form n t := by
      intro t pt
      rw [matrix_family_pairing_comm, key _ _ pt dependent_pair_germ_bound, matrix_family_pairing_comm t z, matrix_family_pairing_comm t n]
    rw [HomogeneousEliminationData.combine_common_summands h base_bound_of_witness filtered_coefficient_height_estimate, key _ _ exists_uniform_valuation_bound_of_is_algebraic h_loc_3067, key _ _ exists_uniform_valuation_bound_of_is_algebraic base_bound_of_witness, key _ _ exists_uniform_valuation_bound_of_is_algebraic filtered_coefficient_height_estimate, e1, e2 x base_bound_of_witness, e2 y filtered_coefficient_height_estimate,
      e2 n exists_factorial_unit_bound]
    push_cast
    ring

end Ari_102.MetricCone
