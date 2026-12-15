module
public import P.MatrixFourierTransformS_M06902

@[expose] public section

namespace Corollaries_1

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma det_map_int_cast_real (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
  have h := (Int.castRingHom (ZMod p)).map_det g.1
  rw [g.2] at h
  simpa [RingHom.mapMatrix_apply] using h.symm

private lemma reduction_mul_adjugate_eq_one (g : SL(2, ℤ)) :
    g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate = 1 := by
  rw [mul_adjugate, det_map_int_cast_real, one_smul]

private lemma adjugate_mul_reduction_eq_one (g : SL(2, ℤ)) :
    (g.1.map ((↑) : ℤ → ZMod p)).adjugate * g.1.map ((↑) : ℤ → ZMod p) = 1 := by
  rw [adjugate_mul, det_map_int_cast_real, one_smul]

private def modular_reduction_1 (g : SL(2, ℤ)) : GL (Fin 2) (ZMod p) :=
  ⟨g.1.map ((↑) : ℤ → ZMod p), (g.1.map ((↑) : ℤ → ZMod p)).adjugate,
    reduction_mul_adjugate_eq_one g, adjugate_mul_reduction_eq_one g⟩

private lemma modular_torsion_coordinate_smul (hW : modular_torsion_coordinate_invariance) (i : Fin 3) (g : SL(2, ℤ)) (u : Fin 2 → ZMod p)
    (τ : ℍ) :
    modular_torsion_coordinate i p u (g • τ) =
      modular_torsion_coordinate i p ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ := by
  have h := hW i p g ((g.1.map ((↑) : ℤ → ZMod p)).adjugate.mulVec u) τ
  rwa [mulVec_mulVec, reduction_mul_adjugate_eq_one, one_mulVec] at h

private lemma modular_polynomial_eval_smul (hW : modular_torsion_coordinate_invariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (g : SL(2, ℤ)) (Y : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    modular_polynomial_eval f Y₀ k Y (g • τ) = modular_polynomial_eval f Y₀ k (Y * g.1.map ((↑) : ℤ → ZMod p)) τ := by
  unfold modular_polynomial_eval
  refine Fintype.sum_equiv (Equiv.mulRight (modular_reduction_1 g)) _ _ fun h => ?_
  have com_102 : ((Equiv.mulRight (modular_reduction_1 g) h : GL (Fin 2) (ZMod p)) : Matrix (Fin 2) (Fin 2) (ZMod p)) =
      (h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p) := rfl
  rw [com_102]
  have hiff : Y * g.1.map ((↑) : ℤ → ZMod p) = Y₀ * ((h : Matrix (Fin 2) (Fin 2) (ZMod p)) * g.1.map ((↑) : ℤ → ZMod p)) ↔ Y = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
    refine ⟨fun e => ?_, fun e => by rw [e, Matrix.mul_assoc]⟩
    calc Y = Y * g.1.map ((↑) : ℤ → ZMod p) * (g.1.map ((↑) : ℤ → ZMod p)).adjugate := by
          rw [Matrix.mul_assoc, reduction_mul_adjugate_eq_one, Matrix.mul_one]
      _ = Y₀ * (h : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, reduction_mul_adjugate_eq_one, Matrix.mul_one]
  simp only [hiff, det_mul, det_map_int_cast_real, mul_one]
  split_ifs
  · congr 1
    refine congrArg (fun φ => MvPolynomial.aeval φ f) (funext fun exists_uniform_adjoint_residual_bound => ?_)
    rw [modular_torsion_coordinate_smul hW, adjugate_mul_distrib, mulVec_mulVec]
  · rfl

theorem modular_polynomial_value_s (hW : modular_torsion_coordinate_invariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    modular_polynomial_value f Y₀ k X (ModularGroup.S • τ) =
      matrix_transform (fun Y => modular_polynomial_value f Y₀ k Y τ) X :=
  matrix_fourier_transform_s (fun Y τ => modular_polynomial_eval f Y₀ k Y τ)
    (fun Y τ => modular_polynomial_eval_smul hW f Y₀ k ModularGroup.S Y τ) X τ

theorem modular_polynomial_value_t (hW : modular_torsion_coordinate_invariance)
    (f : MvPolynomial (Fin 3 × {v : Fin 2 → ZMod p // v ≠ 0}) ℚ) (Y₀ : Matrix (Fin 2) (Fin 2) (ZMod p)) (k : ZMod p)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    modular_polynomial_value f Y₀ k X (ModularGroup.T • τ) =
      ZMod.stdAddChar (-X.det) * modular_polynomial_value f Y₀ k X τ :=
  matrix_fourier_transform_t (fun Y τ => modular_polynomial_eval f Y₀ k Y τ)
    (fun Y τ => modular_polynomial_eval_smul hW f Y₀ k ModularGroup.T Y τ) X τ

end Corollaries_1
