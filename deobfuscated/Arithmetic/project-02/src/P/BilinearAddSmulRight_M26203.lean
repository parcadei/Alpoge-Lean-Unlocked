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
  rw [HomogeneousEliminationData.partial_add_interchange (compatible_pair_smul_1 h a) (compatible_pair_smul_1 h b) (hx.bilinear_rat_smul_left a) (hy.bilinear_rat_smul_left a) (hx.bilinear_rat_smul_left b)
    (hy.bilinear_rat_smul_left b) (((elimination_data_of_sum_eq_zero h).smul a).bilinear_rat_smul_left b), smul_add_smul_same]

theorem HomogeneousEliminationData.bilinear_add_smul_right (h : n ⊞₂ n' = 0) (hx : HomogeneousEliminationData n n' x) (hz : HomogeneousEliminationData n n' z) (a : ℝ≥0) :
    matrix_family_bilinear_form z (x ⊞₂ a • n) = matrix_family_bilinear_form z x + a * matrix_family_bilinear_form z n := by
  rw [HomogeneousEliminationData.pairing_box_add_of_opposite (compatible_pair_smul_1 h a) (hx.bilinear_rat_smul_left a) (hz.bilinear_rat_smul_left a), matrix_family_bilinear_form_smul_right]

theorem AdditivePairingCone.shift (flat : AdditivePairingCone 𝒦) (h : n ⊞₂ n' = 0) (local_derivation_defect_le : ∀ x ∈ 𝒦, HomogeneousEliminationData n n' x) :
    AdditivePairingCone {y | ∃ x ∈ 𝒦, ∃ a : ℝ≥0, y = x ⊞₂ a • n} where
  zero := ⟨0, flat.zero, 0, by simp⟩
  smul c := by
    rintro _ ⟨x, hx, a, rfl⟩
    exact ⟨c • x, flat.smul c x hx, c * a, by rw [smul_metric_cone_box, smul_smul]⟩
  box := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩
    exact ⟨x ⊞₂ y, flat.box x hx y hy, a + b, HomogeneousEliminationData.combine_common_summands h (local_derivation_defect_le x hx) (local_derivation_defect_le y hy) a b⟩
  add := by
    rintro _ ⟨x, hx, a, rfl⟩ _ ⟨y, hy, b, rfl⟩ _ ⟨z, hz, c, rfl⟩
    have hxy := flat.box x hx y hy
    have exists_unimodular_congr_lower_bound_of_diag : HomogeneousEliminationData n n' (z ⊞₂ c • n) := HomogeneousEliminationData.box h (local_derivation_defect_le z hz) ((elimination_data_of_sum_eq_zero h).smul c)
    have inner : ∀ u ∈ 𝒦, matrix_family_bilinear_form (z ⊞₂ c • n) u = matrix_family_bilinear_form z u + c * matrix_family_bilinear_form n u := fun u hu => by
      rw [matrix_family_pairing_comm, HomogeneousEliminationData.bilinear_add_smul_right h (local_derivation_defect_le z hz) (local_derivation_defect_le u hu), matrix_family_pairing_comm u, matrix_family_pairing_comm u]
    rw [HomogeneousEliminationData.combine_common_summands h (local_derivation_defect_le x hx) (local_derivation_defect_le y hy), HomogeneousEliminationData.bilinear_add_smul_right h (local_derivation_defect_le _ hxy) exists_unimodular_congr_lower_bound_of_diag, HomogeneousEliminationData.bilinear_add_smul_right h (local_derivation_defect_le x hx) exists_unimodular_congr_lower_bound_of_diag,
      HomogeneousEliminationData.bilinear_add_smul_right h (local_derivation_defect_le y hy) exists_unimodular_congr_lower_bound_of_diag, inner _ hxy, inner x hx, inner y hy, flat.add x hx y hy z hz,
      HomogeneousEliminationData.pairing_add_of_complementary h (local_derivation_defect_le x hx) (local_derivation_defect_le y hy), NNReal.coe_add]
    ring

end Ari_102.MetricCone
