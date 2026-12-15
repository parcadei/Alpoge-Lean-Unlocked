import P.ResidueMatrixCondition_M90018

set_option autoImplicit false
noncomputable section
namespace TorsionPoints_1.P.ModularMatrix_1
open Matrix
open SiegelGeometry.finite_place_chordal_distance_properties (Equ_100)
open Fintype (card)

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem local_parameter_nsmul {R : Type} [Ring R] (δ : ℕ) : local_parameter R (δ • (1 : Matrix ι ι ℤ)) = (δ : R) • 1 := by
  ext i j; simp only [local_parameter, map_apply, Matrix.smul_apply, one_apply]; split_ifs <;> simp

theorem presentation_support_restriction (int_matrix_to_rat : multivariate_polynomial_condition_3) {m n : Type} {δ : ℕ} (hδ : 0 < δ) {A B : Matrix m n compatible_residues}
    (h : (δ : compatible_residues) • A = (δ : compatible_residues) • B) : A = B := by
  refine Matrix.ext fun i j => ?_
  have h1 : (δ : compatible_residues) * A i j = δ * B i j := congrFun (congrFun h i) j
  refine sub_eq_zero.1 (int_matrix_to_rat.2.1 δ _ (by exact_mod_cast hδ.ne') ?_)
  rw [zsmul_eq_mul, Int.cast_natCast, mul_sub, h1, sub_self]

theorem commute_local_parameter_pow {δ : ℕ} (hc : card κ = card ι) (hδ : 0 < δ) {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ}
    (h : T' * T = δ • 1) : T * T' = δ • 1 := by
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hq : ((δ : ℚ)⁻¹ • local_parameter ℚ T') * local_parameter ℚ T = 1 := by
    rw [Matrix.smul_mul, ← local_parameter_mul, h, local_parameter_nsmul, smul_smul, inv_mul_cancel₀ h0, one_smul]
  have h2 := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq hc.symm)).2 hq
  rw [Matrix.mul_smul, ← local_parameter_mul] at h2
  apply Matrix.map_injective (f := (Int.cast : ℤ → ℚ)) Int.cast_injective
  change local_parameter ℚ (T * T') = local_parameter ℚ (δ • 1)
  rw [local_parameter_nsmul]
  calc local_parameter ℚ (T * T') = (δ : ℚ) • ((δ : ℚ)⁻¹ • local_parameter ℚ (T * T')) := by
        rw [smul_smul, mul_inv_cancel₀ h0, one_smul]
    _ = (δ : ℚ) • 1 := by rw [h2]

theorem move {R : Type} [CommRing R] {δ : ℕ} {T : Matrix ι κ ℤ} {T' : Matrix κ ι ℤ} (h1 : T' * T = δ • 1)
    (h2 : T * T' = δ • 1) {A : Matrix ι ι R} {B : Matrix κ κ R} (h : local_parameter R T * B = A * local_parameter R T) :
    (δ : R) • (B * local_parameter R T') = (δ : R) • (local_parameter R T' * A) := by
  calc (δ : R) • (B * local_parameter R T') = local_parameter R (T' * T) * B * local_parameter R T' := by
        rw [h1, local_parameter_nsmul]; simp only [Matrix.smul_mul, Matrix.one_mul]
    _ = local_parameter R T' * A * local_parameter R (T * T') := by
        rw [local_parameter_mul, local_parameter_mul, Matrix.mul_assoc (local_parameter R T'), h]; simp only [Matrix.mul_assoc]
    _ = (δ : R) • (local_parameter R T' * A) := by rw [h2, local_parameter_nsmul, Matrix.mul_smul, Matrix.mul_one]

theorem compatible_level_correspondences_transfer (int_matrix_to_rat : multivariate_polynomial_condition_3) (k : Equ_100) (L : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) ι) (L' : DerivationEmbeddingInvariance (ThetaLevelHypotheses k) κ) (hi : bounded_trace_orthogonal_approximation L' L) (hm : CompatibleLevelCorrespondences k L) :
    CompatibleLevelCorrespondences k L' := by
  obtain ⟨hc, T, hT, δ, hδ, T', hT'⟩ := hi
  have polynomial_relation_iff : local_parameter ℝ T * L'.j = L.j * local_parameter ℝ T ∧
      ∀ s ∈ (⊤ : Subgroup (ThetaLevelHypotheses k)), local_parameter compatible_residues T * L'.ρ s = L.ρ s * local_parameter compatible_residues T := hT
  have h_loc_10516 := commute_local_parameter_pow hc hδ hT'
  have hj' : local_parameter ℝ T' * L.j = L'.j * local_parameter ℝ T' :=
    ((smul_right_injective _ (by exact_mod_cast hδ.ne' : (δ : ℝ) ≠ 0)) (move hT' h_loc_10516 polynomial_relation_iff.1)).symm
  have h_loc_17569 : ∀ s, local_parameter compatible_residues T' * L.ρ s = L'.ρ s * local_parameter compatible_residues T' := fun s =>
    (presentation_support_restriction int_matrix_to_rat hδ (move hT' h_loc_10516 (polynomial_relation_iff.2 s (Subgroup.mem_top s)))).symm
  obtain ⟨h, τ, E, φ, hh, hs, hE, blo_104, hj, hρ⟩ := hm
  have h0 : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ.ne'
  have e2 : local_parameter ℚ T * local_parameter ℚ T' = (δ : ℚ) • 1 := by rw [← local_parameter_mul, h_loc_10516, local_parameter_nsmul]
  refine ⟨h, τ, ((δ : ℚ) ^ 2)⁻¹ • ((local_parameter ℚ T)ᵀ * E * local_parameter ℚ T), fun i => T' * φ i,
    hh.trans (by rw [hc]), hs, ?_, ?_, ?_, ?_⟩
  · rw [transpose_smul, transpose_mul, transpose_mul, transpose_transpose, hE]
    simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, smul_neg]
  · rw [← blo_104]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only
    rw [local_parameter_mul, transpose_mul]
    calc (local_parameter ℚ (φ i))ᵀ * (local_parameter ℚ T')ᵀ * (((δ : ℚ) ^ 2)⁻¹ • ((local_parameter ℚ T)ᵀ * E * local_parameter ℚ T)) * (local_parameter ℚ T' * local_parameter ℚ (φ i))
        = ((δ : ℚ) ^ 2)⁻¹ • ((local_parameter ℚ (φ i))ᵀ * (local_parameter ℚ T * local_parameter ℚ T')ᵀ * E * (local_parameter ℚ T * local_parameter ℚ T') * local_parameter ℚ (φ i)) := by
          simp only [transpose_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = _ := by
          rw [e2, transpose_smul, transpose_one]
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, smul_smul]
          rw [show ((δ : ℚ) ^ 2)⁻¹ * ((δ : ℚ) * (δ : ℚ)) = 1 by
            rw [← sq, inv_mul_cancel₀ (pow_ne_zero 2 h0)], one_smul]
  · intro i; dsimp only; rw [local_parameter_mul, Matrix.mul_assoc, hj i, ← Matrix.mul_assoc, hj', Matrix.mul_assoc]
  · intro σ
    obtain ⟨u, hu, hu2⟩ := hρ σ
    exact ⟨u, hu, fun i => by dsimp only; rw [local_parameter_mul, Matrix.mul_assoc, hu2 i, ← Matrix.mul_assoc, h_loc_17569, Matrix.mul_assoc]⟩

end TorsionPoints_1.P.ModularMatrix_1
