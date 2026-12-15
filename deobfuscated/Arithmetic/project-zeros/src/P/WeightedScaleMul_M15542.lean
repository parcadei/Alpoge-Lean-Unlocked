module

public import P.ExistsUniformTraceBound_M92157

@[expose] public section

noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixRepresentation

variable {C R A B : Type}

theorem tag_dual_dual (a : Tag C) : a.exi_106.exi_106 = a := Tag.ext rfl (neg_neg a.h)

theorem transpose_transpose_norm (r : FinitelyGeneratedRelAlgClosedBase C R) {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) : r.flat_condition_transpose.flat_condition_transpose.N b a m = r.N b a m := by
  simp only [FilteredMatrixGauge.dual_norm_eq_transpose, Function.comp_def, tag_dual_dual, Matrix.transpose_transpose]

theorem regular_pair_transpose_1 {r : FinitelyGeneratedRelAlgClosedBase C R} {τ t₀ : R} (h : r.regular_parameter_condition τ t₀) : r.flat_condition_transpose.regular_function_pair_condition τ t₀ := by
  intro ι κ _ _ b a m x
  have e (u : R) : Tag.exi_106 ∘ (fun o : Option ι => o.elim ⟨u, x⟩ a) =
      fun o => o.elim ⟨u, -x⟩ (Tag.exi_106 ∘ a) := by
    funext o; cases o <;> rfl
  rw [FilteredMatrixGauge.dual_norm_eq_transpose, FilteredMatrixGauge.dual_norm_eq_transpose, e, e]
  exact h _ _ _ _

theorem transpose_up_1 (e : Moc_101 A) (c : ℝ) : (e.up c).flat_condition_transpose = e.flat_condition_transpose.up c := rfl

theorem weighted_scale_up (e : Moc_101 A) (c t : ℝ) : (e.up c).eval_weighted_homogeneous_scale t = (e.eval_weighted_homogeneous_scale t).up (t * c) := by
  simp only [Moc_101.up, Moc_101.eval_weighted_homogeneous_scale, mul_add]; rfl

theorem weighted_scale_mul_1 (e : Moc_101 A) (s t : ℝ) : (e.eval_weighted_homogeneous_scale s).eval_weighted_homogeneous_scale t = e.eval_weighted_homogeneous_scale (t * s) := by
  simp only [Moc_101.eval_weighted_homogeneous_scale, smul_smul, mul_assoc]

theorem weighted_scale_mul (e : Moc_101 A) (f : Moc_101 B) (t : ℝ) :
    (e.mul f).eval_weighted_homogeneous_scale t = (e.eval_weighted_homogeneous_scale t).mul (f.eval_weighted_homogeneous_scale t) := by
  simp only [Moc_101.eval_weighted_homogeneous_scale, Moc_101.mul, mul_add]
  congr 1 <;> funext l <;> cases l <;> rfl

theorem up_mul_up (e : Moc_101 A) (f : Moc_101 B) (c d : ℝ) :
    (e.up c).mul (f.up d) = (e.mul f).up (c + d) := by
  simp only [Moc_101.up, Moc_101.mul, add_add_add_comm]; rfl

end Ari_102.FiniteConfigurations.MatrixRepresentation
