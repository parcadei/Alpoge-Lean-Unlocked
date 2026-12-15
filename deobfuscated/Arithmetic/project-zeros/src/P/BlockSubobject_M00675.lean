module

public import P.DegreeBoundOfCoordinatesMem_M44989
public import P.ExistsBoundedIndexSpanningFamily_M22145
public import P.ImageTopEqPower_M50779
public import P.CompactChartDensityGluing_M69642

@[expose] public section

noncomputable section

namespace ExtendedRiemannHypothesis_1.AdicLiftingConditions

open Ari_102 Ari_102.DenseRationalPlaceSystem Ari_102.weighted_atlas_transform Matrix

variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) {ι κ : Type} [Fintype ι] [Fintype κ]

def tor (S : A.M.Sub ι) (t : Matrix κ ι ℚ) : ℝ :=
  d.rational_matrix_weight_1 S t - d.deg S + d.deg (S ⊓ int_102.Sub.exi_108 t ⊥) + d.deg (S.map t : A.M.Sub κ)

variable [DecidableEq κ]

def block_subobject {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : ℕ) : A.M.Sub (Fin m × κ) :=
  G ⊓ int_102.Sub.exi_108 (Matrix.of fun p q : Fin m × κ => if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) ⊥

def block_projection_matrix_1 {m : ℕ} (j : Fin m) : Matrix κ (Fin m × κ) ℚ :=
  Matrix.of fun k q => if q = (j, k) then 1 else 0

def subspace_measure {m : ℕ} (G : A.M.Sub (Fin m × κ)) : ℝ :=
  ∑ j : Fin m, d.rational_matrix_weight_1 (block_subobject G j) (block_projection_matrix_1 (κ := κ) j)

end ExtendedRiemannHypothesis_1.AdicLiftingConditions
