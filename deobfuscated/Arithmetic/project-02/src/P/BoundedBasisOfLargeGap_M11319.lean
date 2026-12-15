module
public import P.LocalHeightFamilyBound_M70316
public import P.ExpLeLambdaOfPivot_M92048

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module AbcStatement_1 Polynomial IntermediateField has_bounded_polynomial_representation.V IntermediateFieldArithmetic
open w_arith.V.EffectiveForm_1
open scoped Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

variable {Γ : ℕ → ℕ} {hT : FramePoleHypotheses} {s : WeightedBasisData} {d b : ℕ}

theorem LocalHeightFamily.UniformBasisBound.bounded_basis_of_large_gap (hΓ : polynomial_system_local_height_estimate Γ) (hs : s.SeparatedBasisData) (hb : s.UniformBasisBound b) (hd : d ≤ b)
    {V : LocalHeightFamily hT s d Unit} (hV : V.UniformBasisBound b) {m : ℕ} (hm : 0 < m) (hmb : m ≤ b)
    (blo_104 : (jump_1^[8] Γ b : ℕ) * (V.X ()).size ≤ V.J ()) (a : Fin (two_mul_sub_one_mul_pred s.σ.g 4)) :
    V.lam () ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a⟩ ≤ Real.exp ((m : ℝ)⁻¹ * V.J ()) := by
  have hG : Num_100 Γ := hΓ.1
  have h_mem_1670 : b ≤ jump_1^[7] Γ b := hG.le_iterate_jump 7 le_rfl
  by_contra hlt
  rw [not_le] at hlt
  have := Nonempty.intro a
  obtain ⟨pivot, hmax⟩ :=
    Finite.exists_max fun a' : Fin (two_mul_sub_one_mul_pred s.σ.g 4) => V.lam () ⟨ValuationUnitChart.exists_admissible_scale_index s.σ.g s.σ.two_le, a'⟩
  obtain ⟨A, c, hA, hc, hch⟩ := hV.exp_le_lambda_of_pivot hG hb hd hm hmb
  obtain ⟨h⟩ := hch () pivot hmax (hlt.le.trans (hmax a))
  have eval_weighted_homogeneous_smul_1 := h.local_height_family_bound hΓ hs (hb.mono h_mem_1670) (hd.trans h_mem_1670) (hV.mono h_mem_1670) hm (hmb.trans h_mem_1670)
    (hG.le_jump_iterate_of_le hA (by norm_num)) (by exact_mod_cast hG.le_jump_iterate_of_le hc (by norm_num))
  have hle : (jump_1^[7] Γ)^[100] (jump_1^[7] Γ b) ≤ jump_1^[8] Γ b :=
    hG.le_jump_succ_of_le_iterate (n := 101) (by norm_num) (Function.iterate_succ_apply _ _ _).ge
  have hsize : (0 : ℝ) ≤ (V.X ()).size := zero_le_one.trans (V.X ()).one_le_prod_max_abs_1
  have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hle) hsize
  linarith

end w_arith.scalar_extension_condition_1
