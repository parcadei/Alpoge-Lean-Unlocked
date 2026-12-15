module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {p : ℕ} [Fact p.Prime]

theorem torsion_trace_obstruction {τ₁ τ₂ : ℍ} {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    {φ : Matrix (Fin 2) (Fin 2) (ZMod p)} (h_le_5730 : ∀ X, PrescribedLocalFactors X τ₁ τ₂ → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) (trace_bound_of_entry_bounds : φ.trace ≠ 0) (hφ : ¬ is_scalar_matrix φ) :
    residue_matrix_period_condition (X₀.map ((↑) : ℤ → ZMod p) * φ) τ₁ τ₂ := by
  intro X hX hM
  obtain ⟨k, rfl⟩ := h_le_5730 X hX
  set Y := X₀.map ((↑) : ℤ → ZMod p) with h_loc_21456
  have is_unit_of_matrix_base_change : (k • X₀).map ((↑) : ℤ → ZMod p) = (k : ZMod p) • Y := by
    ext i j
    simp only [Y, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
  unfold ideal_relation_condition at hM
  rw [is_unit_of_matrix_base_change] at hM ⊢
  suffices hk : (k : ZMod p) = 0 by simp [hk]
  rcases hM with h | ⟨c, hc⟩
  · have htrace : ((k : ZMod p) • Y * (Y * φ).adjugate).trace = (k : ZMod p) * Y.det * φ.trace := by
      rw [Matrix.trace_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, adjugate_fin_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [htrace] at h
    rcases mul_eq_zero.mp h with h | h
    · exact (mul_eq_zero.mp h).resolve_right hY
    · exact absurd h trace_bound_of_entry_bounds
  · have hadj := congrArg (fun M => Y.adjugate * M) hc
    simp only [Matrix.mul_smul, ← Matrix.mul_assoc, adjugate_mul, smul_smul] at hadj
    rw [smul_mul_assoc, Matrix.one_mul, smul_smul] at hadj
    by_cases hc0 : c = 0
    · rw [hc0, zero_mul, zero_smul] at hadj
      have h1 := congrArg (fun M => M 0 0) hadj
      simp at h1
      exact h1.resolve_right hY
    · exfalso
      apply hφ
      refine ⟨(k : ZMod p) / c, ?_⟩
      have eva_108 : c * Y.det ≠ 0 := mul_ne_zero hc0 hY
      calc φ = ((c * Y.det)⁻¹ * (c * Y.det)) • φ := by rw [inv_mul_cancel₀ eva_108, one_smul]
        _ = (c * Y.det)⁻¹ • ((k : ZMod p) * Y.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) := by
          rw [← smul_smul, ← hadj]
        _ = ((k : ZMod p) / c) • 1 := by
          rw [smul_smul]
          congr 1
          field_simp

theorem matrix_condition_of_no_local_factors {τ₁ τ₂ : ℍ} (ψ : Matrix (Fin 2) (Fin 2) (ZMod p))
    (h : ∀ X, ¬ PrescribedLocalFactors X τ₁ τ₂) : residue_matrix_period_condition ψ τ₁ τ₂ := by
  intro X hX
  exact absurd hX (h X)

end Corollaries_1.SubspaceDegree
