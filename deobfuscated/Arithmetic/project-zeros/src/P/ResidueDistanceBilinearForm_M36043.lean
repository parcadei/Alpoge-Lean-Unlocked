module

public import P.ResidueAlgebraMapMul_M37888
public import P.MatrixFamilyPairingComm_M10674
public import P.BinarySumComm_M19347

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit
open Ari_102 MetricCone Had_100 PrimeLocalAnalysis com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : MaskedCoefficientBounds L} {c : LocallyPermutationInducedMap h.toExt} {p : PadicComplexValuation L}

theorem residue_distance_bilinear_form (S : EquivariantResidueModel h c p) (x y : h.W.M.F) : matrix_family_bilinear_form x y ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error y) := by
  have hd := ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.residue_distance_le S x y
  have h0 : 0 ≤ dist (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error y) := dist_nonneg
  have hsq : dist (S.dist_le_of_rare_residue_error x) (S.dist_le_of_rare_residue_error y) ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ h0 hd 2
  simp only [matrix_family_bilinear_form, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value S x, ExtendedRiemannHypothesis_1.EquivariantResidueModel.NumberFieldGalois_8.tendsto_normalized_residue_value S y]
  linarith

theorem residue_error_pairing_add (S : EquivariantResidueModel h c p) (u v : h.W.M.F) :
    isi_100 u ^ 2 + matrix_family_bilinear_form u v ≤ matrix_family_bilinear_form (S.dist_le_of_rare_residue_error (u ⊞₂ v)) (S.dist_le_of_rare_residue_error u) := by
  have h1 := residue_distance_bilinear_form S (u ⊞₂ v) u
  rw [Ari_102.MetricCone.matrix_family_pairing_comm (u ⊞₂ v) u, Ari_102.MetricCone.ContinuousWeights.pairing_add_self] at h1
  exact h1

end ExtendedRiemannHypothesis_1.BlowupSequenceOpenCover.ArithmeticOrbit

end
