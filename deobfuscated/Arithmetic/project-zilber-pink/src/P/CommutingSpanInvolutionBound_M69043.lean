import P.ExistsIntermediateFieldDescent_M98294

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Metric Polynomial finite_scale_index.L
open finite_scale_index.multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le polynomial_ideal_point_set_condition)
open finite_scale_index.polynomial_differentiation_condition_1 (com_124)
variable {D : IsHypersurfacePresentation} {V : RootCorootAxioms D.n} {y : complex_coordinate_condition D.n ℝ}

def commuting_span_involution_bound {n : ℕ} (G : transform_compatible n ℤ[X]) (q : ℤ[X]) (s : ℂ) : transform_compatible n ℂ := (aeval s q)⁻¹ • G.map (aeval s)
variable (V y) in
def ThetaAdditionLaw (N : ℝ) (M : transform_compatible D.n ℂ) : Prop := ∃ (α : transform_compatible D.n ℚ) (N' : ℕ), (N' : ℝ) ≤ N ∧ RationalAutomorphismLevel D N' α ∧ com_124 α = M ∧ ∀ x, x - y ∈ derivation_residue_set V → exists_positive_trace_ratio α *ᵥ x - y ∈ derivation_residue_set V
section
variable {a : complex_coordinate_condition D.n ℤ} {Y μ : ℕ} {G : transform_compatible D.n ℤ[X]} {q : ℤ[X]} {T : ℝ} (h : BoundedPolynomialMatrixData D a Y G q μ) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem exists_paired_siegel_actions_and_conjugation_sum {m : ℕ} (l : Fin m) : Inv_100 (4 * T)⁻¹ (2 * T) (fun z : Fin m → ℂ => commuting_span_involution_bound G q (z l)) 1
    fun w => (w l * μ) • ad D.L ℂ fun i => (a i : ℂ) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  have hG := fun i j => h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)
  have lo := fun (z : Fin m → ℂ) (hz : z ∈ ball (0 : Fin m → ℂ) (4 * T)⁻¹) =>
    norm_aeval_ge_half_near_zero hq hT h.sz.2.1 ((norm_le_pi_norm z l).trans_lt (mem_ball_zero_iff.1 hz))
  have e : ∀ s i j, commuting_span_involution_bound G q s i j = (aeval s q)⁻¹ * aeval s (G i j) := fun _ _ _ => rfl
  have q0 : (q.coeff 0 : ℂ) ≠ 0 := Int.cast_ne_zero.2 ((coeff_zero_eq_eval_zero q).trans_ne h.sz.2.1)
  have o : ∀ i j, (((1 : transform_compatible D.n ℤ) i j : ℤ) : ℂ) = (1 : transform_compatible D.n ℂ) i j := fun i j => by simp [one_apply]
  have eventually_eq_of_equal_invariants : ∀ i j, ((G i j).coeff 0 : ℂ) = q.coeff 0 * (1 : transform_compatible D.n ℂ) i j := fun i j => by
    rw [← o, ← Int.cast_mul]; exact congrArg _ (congrFun₂ h.exists_glued_residue_data.1 i j)
  have derivation_coordinate_eq_sum : ∀ i j, ((G i j).coeff 1 : ℂ) = q.coeff 1 * (1 : transform_compatible D.n ℂ) i j + μ * q.coeff 0 * (ad D.L ℤ a i j : ℂ) := fun i j => by
    rw [← o]; exact_mod_cast (congrFun₂ h.exists_glued_residue_data.2 i j : (G i j).coeff 1 = q.coeff 1 * (1 : transform_compatible D.n ℤ) i j + μ * q.coeff 0 * ad D.L ℤ a i j)
  have adjoint_relation_of_local_coordinates : 0 ≤ T := (sq_nonneg _).trans hT
  refine ⟨fun i j z hz => ?_, ⟨by positivity, fun z hz i j => ?_⟩, Matrix.ext fun i j => ?_, fun w i j => ?_⟩
  · have d : DifferentiableAt ℂ (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (z l) :=
      (((q.hasDerivAt_aeval (z l)).fun_inv (norm_pos_iff.1 (one_half_pos.trans_le (lo z hz).2))).fun_mul
        ((G i j).hasDerivAt_aeval (z l))).differentiableAt
    exact (DifferentiableAt.comp (f := fun z : Fin m → ℂ => z l) z d (differentiableAt_pi.1 differentiableAt_id l)).differentiableWithinAt
  · rw [e, norm_mul, norm_inv]
    exact mul_le_mul ((inv_anti₀ one_half_pos (lo z hz).2).trans_eq (by norm_num)) (bound_mono_index (hG i j) hT (lo z hz).1) (norm_nonneg _) zero_le_two
  · rw [e, Pi.zero_apply, exists_polynomial_circuit_coefficients, exists_polynomial_circuit_coefficients, eventually_eq_of_equal_invariants, inv_mul_cancel_left₀ q0]
  have d : HasDerivAt (fun s : ℂ => (aeval s q)⁻¹ * aeval s (G i j)) (μ * (ad D.L ℤ a i j : ℂ)) 0 :=
    (((determinant_equations_of_local_bounds q).fun_inv ((exists_polynomial_circuit_coefficients q).trans_ne q0)).fun_mul (determinant_equations_of_local_bounds (G i j))).congr_deriv (by
      simp only [exists_polynomial_circuit_coefficients, eventually_eq_of_equal_invariants, derivation_coordinate_eq_sum]
      field_simp
      ring)
  refine (d.comp_of_eq 0 (hasDerivAt_mul_const (w l)) (zero_mul _).symm).congr_deriv ?_
  rw [analytic_on_complex_ball.Y.ad_int_cast_2]
  show _ = w l * μ * (ad D.L ℤ a i j : ℂ)
  ring
theorem addition_law_at_rescaled_level (o : D.lie_subspace_compatible V y) (ha : prime_dvd_of_deriv_eq_zero_of_residue_eq_zero a ∈ V) (ν : ℕ) {Q : ℕ} (entry_condition : 0 < Q) (hz : ‖(ν : ℂ) / Q‖ < (4 * T)⁻¹) :
    ThetaAdditionLaw V y ((Q ^ Y * T) ^ 2) (commuting_span_involution_bound G q (ν / Q)) := by
  have hq := h.sz.2.2 q (Set.mem_insert _ _)
  obtain ⟨map_zeta_ratio_inv_action, lo⟩ := norm_aeval_ge_half_near_zero hq hT h.sz.2.1 hz
  have up := bound_mono_index hq hT map_zeta_ratio_inv_action
  have c : (ν : ℂ) / Q = (((ν : ℚ) / Q : ℚ) : ℂ) := by simp
  rw [c, ← cast_rational_aeval] at lo up
  have n0 : aeval ((ν : ℚ) / Q) q ≠ 0 := fun z => by rw [z, Rat.cast_zero, norm_zero] at lo; exact lo.not_gt one_half_pos
  obtain ⟨iso, ad, fx⟩ := h.aut _ n0
  obtain ⟨k, hk⟩ := exists_bounded_integer_scaled_eval hq.1 ν entry_condition
  choose A hA using fun i j => exists_bounded_integer_scaled_eval (h.sz.2.2 (G i j) (Set.mem_insert_of_mem _ ⟨(i, j), rfl⟩)).1 ν entry_condition
  have com_109 : k ≠ 0 := Int.cast_ne_zero.1 (hk.trans_ne (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 entry_condition.ne')) n0))
  refine ⟨_, k.natAbs ^ 2, ?_, ⟨iso.2.2, ?_, pow_pos (Int.natAbs_pos.2 com_109) 2, of fun i j => k * A i j, Matrix.ext fun i j => ?_⟩,
    Matrix.ext fun i j => ?_, fun x hx => completion_limit_of_lie_relations o ha ad fx hx⟩
  · rw [Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
    rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← Rat.cast_intCast, hk, Rat.cast_mul, norm_mul, Rat.cast_pow, norm_pow,
      Rat.cast_natCast, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left up (by positivity)
  · refine ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2 ?_))).ne_zero
    exact (Fintype.card_fin _).trans (iso.1.symm.trans (rank_eq_finrank_span_cols _))
  · show ((k * A i j : ℤ) : ℚ) = ((k.natAbs ^ 2 : ℕ) : ℚ) * ((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j))
    rw [Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, Int.cast_mul, hA, hk]
    field_simp
  · show (((aeval ((ν : ℚ) / Q) q)⁻¹ * aeval ((ν : ℚ) / Q) (G i j) : ℚ) : ℂ) = _
    rw [Rat.cast_mul, Rat.cast_inv, cast_rational_aeval, cast_rational_aeval, ← c]
    rfl
end
theorem exists_invariant_siegel_sum {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {δ K : ℝ} {F A : ι → E → transform_compatible D.n ℂ} (h : ∀ l, Inv_100 δ K (F l) 1 (A l))
    (s : Finset ι) : ∃ H, Inv_100 δ ((D.n * K) ^ s.card) H 1 (fun w => ∑ l ∈ s, A l w) ∧
      ∀ z N, (∀ l, ThetaAdditionLaw V y N (F l z)) → ThetaAdditionLaw V y (N ^ s.card) (H z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => 1, .const (by simp) fun i j => by rw [one_apply]; split_ifs <;> simp, fun _ _ _ => ⟨1, 1, by simp,
      ⟨⟨fun x => by rw [one_mul, one_mulVec, mul_one], fun y hy => ?_⟩, det_one.trans_ne one_ne_zero, one_pos, 1, ?_⟩,
        Matrix.map_one _ Rat.cast_zero Rat.cast_one, fun x hx => by rwa [trace_ratio_one, one_mulVec]⟩⟩
    · show exists_positive_trace_ratio 1 *ᵥ y ∈ D.X
      rwa [trace_ratio_one, one_mulVec]
    · rw [Nat.cast_one, one_smul]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  | insert l s n ih =>
    obtain ⟨H, a, b⟩ := ih
    refine ⟨fun z => F l z * H z, ?_, fun z N r => ?_⟩
    · simpa only [mul_one, one_mul, Finset.sum_insert n, Finset.card_insert_of_notMem n, pow_succ'] using (h l).mul a
    obtain ⟨α, N₁, a1, a2, a3, le_one_sub_inv_mul⟩ := r l
    obtain ⟨β, N₂, evr_100, blm_100, def_100, par_102⟩ := b z N r
    refine ⟨α * β, N₁ * N₂, ?_, a2.mul blm_100, by rw [of_real_matrix_mul_1, a3, def_100], fun x hx => by rw [matrix_transform_mul_1, ← mulVec_mulVec]; exact le_one_sub_inv_mul _ (par_102 x hx)⟩
    rw [Finset.card_insert_of_notMem n, pow_succ', Nat.cast_mul]
    exact mul_le_mul a1 evr_100 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans a1)

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
