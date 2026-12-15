import P.WeightedIrreducibilityBounds_M10298
import P.ExistsResidueSpecialization_M55267
import P.PrimeSpecializationOfUniformizer_M98016
import P.RankedValueSpaceOfPolynomialRelations_M49435
set_option autoImplicit false

open Module
theorem CanonicalHeights_1.P.sum_normalized_prime_contributions (he : CanonicalHeights_1.weighted_polynomial_atlas_transform) (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) : CanonicalHeights_1.prime_splitting_condition := by
  intro F r D A fd hD h0 hA
  have : NumberField F := ⟨⟩
  choose y hy c c0 hc using hA
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin r) (Fin r) F, ∀ i, y i = algebraMap F CanonicalHeights_1.Q ∘ B i := ⟨fun i j => ⟨y i j, hy i j⟩, fun _ => rfl⟩
  have e : A = Matrix.diagonal c * B.map (algebraMap F CanonicalHeights_1.Q) := by
    ext i j
    rw [Matrix.diagonal_mul, hc i, hB i]
    rfl
  have exi_122 : B.det ≠ 0 := fun z => h0 (by
    rw [e, Matrix.det_mul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero, mul_zero])
  have d : ∀ v, CanonicalHeights_1.HasBoundedRelationComplexity v A = CanonicalHeights_1.P.DedekindArithmetic_8.transfer_definable_iff_from_distinguished_model v (B.map (algebraMap F CanonicalHeights_1.Q)) := fun v => by
    rw [← CanonicalHeights_1.P.DedekindArithmetic_8.matrix_relation_diagonal_invariant v (e ▸ h0), ← e]
    rfl
  have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have l : ∑ i, Height.logHeight (B i) + finrank ℚ F * (r * Real.log r) ≤ D * (∑ i, CanonicalHeights_1.ht (A i) + r * Real.log r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (add_nonneg
      (Finset.sum_nonneg fun i _ => (hk _ _ (A i) (A i)).1) (mul_nonneg r.cast_nonneg (Real.log_natCast_nonneg r))))
    rw [mul_add, Finset.mul_sum]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_)
    rw [(hk _ _ (A i) (A i)).2.1 (y i) ⟨c i, c0 i, hc i⟩, hB i, he (Fin r) F _ (B i), mul_div_cancel₀ _ n0.ne']
  have k := CanonicalHeights_1.P.DedekindArithmetic_8.sum_normalized_prime_contributions (algebraMap F CanonicalHeights_1.Q) (fun _ n _ h => CanonicalHeights_1.P.Pad_200.abs_le_one_of_is_integral n h) (fun _ _ h => ValuedFieldExtensions_6.log_height_place_expansion h) exi_122
  simp only [d]
  exact ⟨fun P v wed_100 => (k.1 P v wed_100).trans l, fun φ v wed_100 => (k.2 φ v wed_100).trans l⟩
