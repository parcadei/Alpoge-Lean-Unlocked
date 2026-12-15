import P.GradedFractionGenerators_M58596
import P.LieNormBound_M15518
import P.PairingRadicalEqZero_M95035

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.MatrixNorm_1
open Matrix finite_scale_index.L
open NormedSpace (exp)
section
variable {n n' : ℕ} {V : Submodule ℝ (complex_coordinate_condition n ℝ)} {A : transform_compatible n ℝ} {y : complex_coordinate_condition n ℝ}
open scoped Matrix.Norms.Operator in
theorem ex_sum_le_sum (A : transform_compatible n ℝ) (y : complex_coordinate_condition n ℝ) :
    HasSum (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ • A ^ k *ᵥ A *ᵥ y) (exp A *ᵥ y - y) := by
  have := (hasSum_nat_add_iff' 1).2 ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (mulVec.addMonoidHomLeft y)
    (continuous_id.matrix_mulVec continuous_const))
  simp [pow_succ, smul_mulVec, mulVec.addMonoidHomLeft] at this ⊢
  exact this
variable (h : ∀ v ∈ V, A *ᵥ v ∈ V) (e : A *ᵥ y ∈ V)
include h e
theorem iterate_mem_ratio_closure (k : ℕ) : A ^ k *ᵥ A *ᵥ y ∈ V := by
  induction k with
  | zero => rwa [pow_zero, one_mulVec]
  | succ k i => rw [pow_succ', ← mulVec_mulVec]; exact h _ i
theorem exp_div_mem_ball : exp A *ᵥ y - y ∈ V := V.closed_of_finiteDimensional.mem_of_tendsto (ex_sum_le_sum A y).tendsto_sum_nat
  (.of_forall fun _ => sum_mem fun k _ => V.smul_mem _ (iterate_mem_ratio_closure h e k))
theorem map_exp_sub_of_intertwines {α : Matrix (Fin n') (Fin n) ℝ} {A' : transform_compatible n' ℝ} {y' : complex_coordinate_condition n' ℝ} (a : ∀ v ∈ V, α *ᵥ A *ᵥ v = A' *ᵥ α *ᵥ v)
    (b : α *ᵥ A *ᵥ y = A' *ᵥ y') : α *ᵥ (exp A *ᵥ y - y) = exp A' *ᵥ y' - y' := by
  have k : ∀ k : ℕ, α *ᵥ A ^ k *ᵥ A *ᵥ y = A' ^ k *ᵥ A' *ᵥ y' := fun k => by
    induction k with
    | zero => rwa [pow_zero, pow_zero, one_mulVec, one_mulVec]
    | succ k i => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← mulVec_mulVec, a _ (iterate_mem_ratio_closure h e k), i]
  refine ((ex_sum_le_sum A y).map α.mulVecLin (continuous_const.matrix_mulVec continuous_id)).unique ?_
  simpa only [Function.comp_def, mulVecLin_apply, mulVec_smul, k] using ex_sum_le_sum A' y'
end
variable {D : IsHypersurfacePresentation} {x y Y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n}
theorem exists_adjoint_exponential {V : Submodule ℝ (complex_coordinate_condition D.n ℝ)} (h : y ∈ D.X) (s : Lie.Sub D.L V) (hV : ∀ x ∈ V, ad D.L ℝ y *ᵥ x ∈ V)
    (a : x ∈ D.X) (m : x - y ∈ V) : ∃ Y ∈ V, subset_polynomial D.L y Y ∧ x = exp (ad D.L ℝ Y) *ᵥ y := by
  have hp := mem_homogeneous_system_1 h
  rw [← orbit_eq_of_mem h, (map_mem_valuation_subring_iff hp).1] at a
  obtain ⟨b, combine_algebra_blocks, rfl⟩ := a
  replace m := (normalized_sub_mem_iff hp combine_algebra_blocks s hV).1 m
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint (fiber_matrix_pos_def hp) (combine_algebra_blocks.1.sym hp)
  obtain ⟨t, t1, o, k⟩ := spec hp combine_algebra_blocks.1 c
  replace k : b = finite_place_sum D.L y (fun a : t => c.E a *ᵥ y) Subtype.val := k
  have := o.addition_formula_derivatives hp Subtype.val (fun a => Real.log ((1 + a.1) / (1 - a.1))) fun a => by
    have := eigenvalue_pos_of_pos_def (fiber_matrix_pos_def hp) combine_algebra_blocks.2 (a := 1 - a.1) (by
      rw [sub_mulVec, one_mulVec, c.mul_vec_projection_eq_smul, sub_smul, one_smul]) (t1 _ a.2).2
    rw [Real.exp_log (div_pos (add_pos one_pos (t1 _ a.2).1) this), mul_div_cancel₀ _ this.ne']
  rw [← k] at this
  refine ⟨_, sum_mem fun a _ => V.smul_mem _ ?_, finite_place_sum_mem hp _, ((cayley_transform_eq_iff combine_algebra_blocks).2 this).symm⟩
  have cm : c.E a * ad D.L ℝ b = ad D.L ℝ b * c.E a := by
    have := (Commute.all (fun x => by classical exact if x = a.1 then (1 : ℝ) else 0) id).map c.F
    rwa [c.id] at this
  have e1 : c.E a *ᵥ y ∈ V := by
    rw [← V.smul_mem_iff (t1 _ a.2).1.ne', ← c.mul_vec_projection_eq_smul, mulVec_mulVec, ← cm, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap]
    exact c.trace_span_of_paired_scalars (s b m) _ _ (neg_mem (hV b m))
  refine V.smul_mem _ (s _ e1 _ ?_)
  rw [affine_map_intertwines, add_mulVec, one_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec]
  exact add_mem e1 (V.smul_mem _ (hV _ (hV _ e1)))
theorem ad_mem_residue_set (h : D.lie_subspace_compatible U y) (m : Y ∈ derivation_residue_set U) : ad D.L ℝ Y *ᵥ y ∈ derivation_residue_set U := by
  rw [ad_mul_vec_eq_neg_swap]; exact neg_mem (ad_mem_of_mem_derivation_residue h.2.2 Y m)
theorem exp_ad_mul_vec_mem_orbit (h : D.lie_subspace_compatible U y) (m : Y ∈ derivation_residue_set U) : exp (ad D.L ℝ Y) *ᵥ y ∈ D.analytic_sequence_of_auxiliary_hypotheses U y :=
  ⟨exp_ad_mem Y h.1, exp_div_mem_ball (lie_sub_of_sub h.2.1 Y m) (ad_mem_residue_set h m)⟩
theorem symplectic_matrix_identity : adjoint_exp_orbit_criterion := fun _ _ _ h _ => ⟨fun m => let ⟨Y, a, _, b⟩ := exists_adjoint_exponential h.1 (lie_sub_of_sub h.2.1) (ad_mem_of_mem_derivation_residue h.2.2) m.1 m.2; ⟨Y, a, b⟩,
  fun ⟨_, a, b⟩ => b ▸ exp_ad_mul_vec_mem_orbit h a⟩
theorem mul_vec_eq_on_residue {n n' : ℕ} {U : RootCorootAxioms n} {A B : Matrix (Fin n') (Fin n) ℝ} (h : ∀ x ∈ U, A *ᵥ cartier_operator_of_perfect_field x = B *ᵥ cartier_operator_of_perfect_field x) :
    ∀ x ∈ derivation_residue_set U, A *ᵥ x = B *ᵥ x := (mul_vec_mem_of_generators (W := LinearMap.eqLocus A.mulVecLin B.mulVecLin)).2 h
theorem analytic_polynomial_bound_condition_holds : analytic_polynomial_bound_condition_1 := by
  intro D D' U α y y₁ ⟨h, h₁, r⟩ x m
  obtain ⟨Y, a, rfl⟩ := (symplectic_matrix_identity D U y h.1 x).1 m
  rw [map_exp_sub_of_intertwines (A' := ad D'.L ℝ (exists_positive_trace_ratio α *ᵥ Y)) (y' := y₁) (lie_sub_of_sub h.1.2.1 Y a) (ad_mem_residue_set h.1 a) (fun v c => ?_) ?_, add_sub_cancel]
  · exact exp_ad_mem _ h₁
  · rw [ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (exists_positive_trace_ratio α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (mul_vec_eq_on_residue (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, lifted_matrix_mul_vec, (r w d).2]
  · rw [mulVec_mulVec, mulVec_mulVec]
    refine mul_vec_eq_on_residue (fun z c => ?_) v c
    rw [← mulVec_mulVec, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap, ad_mul_vec_eq_neg_swap (exists_positive_trace_ratio α *ᵥ Y), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
    refine congrArg _ (mul_vec_eq_on_residue (fun w d => ?_) Y a)
    rw [← mulVec_mulVec, ← mulVec_mulVec, real_ad_rat, lifted_matrix_mul_vec, lifted_matrix_mul_vec, lifted_matrix_mul_vec, real_ad_rat, (r z c).1 w d]

end finite_scale_index.fib_100.MatrixNorm_1
