module
public import P.TorsionCoordEqImpEqOrNeg_M88093
public import P.ExistsLatticeHomothety_M13299
public import P.FrameDetNeZero_M22491

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem torsion_matrix_cocycle_up_to_sign (f : Frame W p L) (hj : jInv_1 W ≠ 0) (hj' : jInv_1 W ≠ 1728) (hp : 1000 ≤ p)
    (s t : L ≃ₐ[ℚ] L) (a : F →+* L) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ f.S (s * t) a = ε • (f.S s ((t : L →+* L).comp a) * f.S t a) := by
  have hcomp : ((s * t : L ≃ₐ[ℚ] L) : L →+* L).comp a = (s : L →+* L).comp ((t : L →+* L).comp a) :=
    RingHom.ext fun x => rfl
  obtain ⟨hj0, hj1⟩ := frame_j_nonexceptional f hj hj' ((s : L →+* L).comp ((t : L →+* L).comp a))
  have dif_105 : (f.S s ((t : L →+* L).comp a) * f.S t a).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero (frame_det_ne_zero f _ _) (frame_det_ne_zero f _ _)
  refine exists_scalar_of_torsion_coordinate_eq (by omega) hj0 hj1 (frame_det_ne_zero f _ _) dif_105 fun v _ => ?_
  have h1 := f.rep_apply_of_differential_action (s * t) a 0 v
  rw [AlgEquiv.mul_apply, f.rep_apply_of_differential_action t a 0 v, f.rep_apply_of_differential_action s _ 0, Matrix.mulVec_mulVec, hcomp] at h1
  have h2 := congrArg f.ι h1
  rw [f.map_torsion_coordinate_2, f.map_torsion_coordinate_2] at h2
  exact h2.symm

end Corollaries_1.SubspaceDegree
