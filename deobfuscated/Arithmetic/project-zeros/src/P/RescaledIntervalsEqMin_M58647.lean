module

public import P.UltrascaleParameterBounds_M71440
public import P.AffineRelationSystem_M78906

@[expose] public section

open scoped NNReal

noncomputable section

namespace ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates

theorem rescaled_intervals_eq_min (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (rescale_root_certificate P θ).concatenate_intervals h η = fun j μ => min (P.concatenate_intervals h η j μ) θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, rescale_root_certificate]
  split_ifs <;> simp

theorem concatenate_intervals_scale (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (root_certificate_sub_const P θ).concatenate_intervals h η = fun j μ => P.concatenate_intervals h η j μ - θ := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, root_certificate_sub_const]
  split_ifs <;> simp

theorem concatenate_intervals_smul (c : ℝ≥0) (P : RootEnumerationCertificate) (h η : ℝ) : (scale_root_enumeration_certificate c P).concatenate_intervals h η = c • P.concatenate_intervals h η := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_enumeration_certificate, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem concatenate_intervals_add_min (P P' : RootEnumerationCertificate) (h η : ℝ) :
    (scale_root_enumeration_certificate (1 / 2) (P + P')).concatenate_intervals h η = (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + P'.concatenate_intervals h η) := by
  funext j μ
  simp only [RootEnumerationCertificate.concatenate_intervals, scale_root_enumeration_certificate, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  split_ifs <;> simp

theorem concatenate_half_add_min (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (scale_root_enumeration_certificate (1 / 2) (P + rescale_root_certificate P θ)).concatenate_intervals h η =
      (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + fun j μ => min (P.concatenate_intervals h η j μ) θ) := by
  rw [concatenate_intervals_add_min, rescaled_intervals_eq_min]

theorem concatenate_half_add_sub (P : RootEnumerationCertificate) (θ : ℝ≥0) (h η : ℝ) :
    (scale_root_enumeration_certificate (1 / 2) (P + root_certificate_sub_const P θ)).concatenate_intervals h η =
      (1 / 2 : ℝ≥0) • (P.concatenate_intervals h η + fun j μ => P.concatenate_intervals h η j μ - θ) := by
  rw [concatenate_intervals_add_min, concatenate_intervals_scale]

variable {P P' : RootEnumerationCertificate} {m : ℕ} {k₀ k₁ : ℤ}

theorem rescale_affine_relations (hP : P.AffineRelationSystem m k₀ k₁) (θ : ℝ≥0) : (rescale_root_certificate P θ).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [rescale_root_certificate]
    exact min_le_min (h1 k hjj') le_rfl
  · exact (min_le_left _ _).trans (h2 j k)
  · simp [rescale_root_certificate, h3 j k hj]
  · refine h4 j k fun h0 => eva_108 ?_
    simp [rescale_root_certificate, h0]

theorem affine_relation_system_scale (hP : P.AffineRelationSystem m k₀ k₁) (θ : ℝ≥0) : (root_certificate_sub_const P θ).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [root_certificate_sub_const]
    exact tsub_le_tsub_right (h1 k hjj') θ
  · exact tsub_le_self.trans (h2 j k)
  · simp [root_certificate_sub_const, h3 j k hj]
  · refine h4 j k fun h0 => eva_108 ?_
    simp [root_certificate_sub_const, h0]

theorem affine_relations_scale_1 (hP : P.AffineRelationSystem m k₀ k₁) {c : ℝ≥0} (hc : c ≤ 1) : (scale_root_enumeration_certificate c P).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [scale_root_enumeration_certificate]
    exact mul_le_mul' le_rfl (h1 k hjj')
  · simp only [scale_root_enumeration_certificate]
    calc c * P j k ≤ 1 * 1 := mul_le_mul' hc (h2 j k)
      _ = 1 := one_mul 1
  · simp [scale_root_enumeration_certificate, h3 j k hj]
  · refine h4 j k fun h0 => eva_108 ?_
    simp [scale_root_enumeration_certificate, h0]

theorem affine_relations_average (hP : P.AffineRelationSystem m k₀ k₁) (hP' : P'.AffineRelationSystem m k₀ k₁) : (scale_root_enumeration_certificate (1 / 2) (P + P')).AffineRelationSystem m k₀ k₁ := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  obtain ⟨h_loc_21736, h2', h_loc_24669, h_loc_2751⟩ := hP'
  refine ⟨fun k j j' hjj' => ?_, fun j k => ?_, fun j k hj => ?_, fun j k eva_108 => ?_⟩
  · simp only [scale_root_enumeration_certificate, Pi.add_apply]
    exact mul_le_mul' le_rfl (add_le_add (h1 k hjj') (h_loc_21736 k hjj'))
  · have a1 := h2 j k
    have a2 := h2' j k
    simp only [scale_root_enumeration_certificate, Pi.add_apply]
    rw [← NNReal.coe_le_coe] at a1 a2 ⊢
    push_cast at a1 a2 ⊢
    linarith
  · simp [scale_root_enumeration_certificate, h3 j k hj, h_loc_24669 j k hj]
  · by_cases h0 : P j k = 0
    · refine h_loc_2751 j k fun h_loc_23187 => eva_108 ?_
      simp [scale_root_enumeration_certificate, h0, h_loc_23187]
    · exact h4 j k h0

end ExtendedRiemannHypothesis_1.matrix_family_prime_weight_condition.ResidueWeights_2.NonnegativeEstimates
