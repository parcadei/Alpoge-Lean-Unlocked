import Mathlib
import P.TrdegOfIndependentCoordinatePolynomial_M17387
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
open Matrix Complex Filter Topology Metric SiegelGeometry SiegelGeometry.holds_for_admissible_forms
variable {G g r : ℕ}

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {l m n : Type} {x : E}
def matrix_analytic_at (f : E → Matrix m n ℂ) (x : E) : Prop := ∀ i j, AnalyticAt ℝ (fun y => f y i j) x
theorem matrix_analytic_at.mul [Fintype m] {f : E → Matrix l m ℂ} {k : E → Matrix m n ℂ} (h : matrix_analytic_at f x) (h' : matrix_analytic_at k x) :
    matrix_analytic_at (fun y => f y * k y) x := fun i j => by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun a _ => (h i a).mul (h' a j)
variable [Fintype n] [DecidableEq n] {f : E → Matrix n n ℂ}
theorem matrix_analytic_at.det (h : matrix_analytic_at f x) : AnalyticAt ℝ (fun y => (f y).det) x := by
  simp only [det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)
theorem matrix_analytic_at.exi_104 (h : matrix_analytic_at f x) (h0 : (f x).det ≠ 0) : matrix_analytic_at (fun y => (f y)⁻¹) x := fun i j => by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply, smul_eq_mul]
  refine (h.det.inv h0).mul (matrix_analytic_at.det (f := fun y => (f y).updateRow j (Pi.single i 1)) fun a b => ?_)
  simp only [updateRow_apply]
  split_ifs
  exacts [analyticAt_const, h a b]
theorem matrix_analytic_at.polynomial_expression_bound_map_of_monomials (h : matrix_analytic_at f x) (φ : Matrix n n ℂ →ₗ[ℂ] ℂ) (c : Matrix n n ℂ) : AnalyticAt ℝ (fun y => φ (f y - c)) x :=
  (((LinearMap.toContinuousLinearMap (φ ∘ₗ (Matrix.ofLinearEquiv ℂ).toLinearMap)).restrictScalars ℝ).analyticAt _).comp
    (AnalyticAt.pi fun i => AnalyticAt.pi fun j => (h i j).sub (analyticAt_const (v := c i j)))
end

theorem analytic_at_stacked_period_matrix (x : invariant_forms_submodule G) : matrix_analytic_at (fun y => stacked_period_matrix (sym y)) x := by
  rintro (i | i) j
  · simp only [stacked_period_matrix, fromRows_apply_inl, sym_apply]
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : right_index_finset G => ℂ) _).analyticAt x
  · exact analyticAt_const (v := (1 : WittCoordinateLift G) i j)
theorem analytic_at_symmetric_transform (number_field_polynomial_data_2 : upper_half_plane_action_laws) {x : invariant_forms_submodule (g + r)} (hx : sym x ∈ theta_coordinate_value_pow_four_transform g r) : matrix_analytic_at (fun y => transfer_invariant_valuation_predicate (sym y)) x := by
  have h : matrix_analytic_at (fun y : invariant_forms_submodule (g + r) => exists_homogeneous_of_bounded_polynomial (sym y)) x := by
    rintro i (j | j)
    · exact analytic_at_stacked_period_matrix x i j
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
        simp only [exists_homogeneous_of_bounded_polynomial, fromCols_apply_inr, of_apply, Fin.addCases_left, Fin.addCases_right]
      · exact AnalyticAt.comp (g := conjCLE) (conjCLE.analyticAt _) (analytic_at_stacked_period_matrix x i (Fin.castAdd r j))
      · exact analyticAt_const
  have h' : matrix_analytic_at (fun _ : invariant_forms_submodule (g + r) => (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ)) x := fun _ _ => analyticAt_const
  unfold transfer_invariant_valuation_predicate
  exact matrix_analytic_at.mul (matrix_analytic_at.mul h h') (matrix_analytic_at.exi_104 h (number_field_polynomial_data_2 g r _ hx).1)

theorem analytic_extension_1 : lie_extension_condition := by
  intro _ c2 number_field_polynomial_data_2 _ g r 𝔩 T
  have k := Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (is_admissible_matrix.exists_uniform_bound_of_small_sq_integral 𝔩)
  refine ⟨fun d e _ _ h S Γ H ⟨wei_121, σ, h1, h2⟩ q hq => ⟨H.mem q hq, (k _).1 fun φ hφ => ?_⟩,
    fun α Δ h1 h2 h3 u hu h4 t ht => ⟨h3 t ht, (k _).1 fun φ hφ => ?_⟩⟩
  · exact c2 _ d e h S Γ H.local_orbit_comparison H.conn.2 (fun p => φ (transfer_invariant_valuation_predicate (sym p.2.1) - transfer_invariant_valuation_predicate T)) (fun p hp =>
      AnalyticAt.comp (f := fun p : conjugate_point_condition (g + r) d e => p.2.1) ((analytic_at_symmetric_transform number_field_polynomial_data_2 (H.mem p hp)).polynomial_expression_bound_map_of_monomials φ _)
        (analyticAt_fst.comp analyticAt_snd)) ⟨wei_121, σ, h1, h2.mono fun w hw => ⟨hw.1, (k _).2 hw.2.2 φ hφ⟩⟩ q hq
  · exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (𝕜 := ℝ) (f := fun t => φ (transfer_invariant_valuation_predicate (sym (α t)) - transfer_invariant_valuation_predicate T))
      (fun s hs => ((analytic_at_symmetric_transform number_field_polynomial_data_2 (h3 s hs)).polynomial_expression_bound_map_of_monomials φ _).comp (h2 s hs).restrictScalars) h1 hu
      (h4.mono fun s hs => (k _).2 hs.2 φ hφ) ht

theorem exists_integral_adjoint_separator (T T' : WittCoordinateLift G) : derivation_to_triples T * stacked_period_matrix T' = T' - T := by
  rw [derivation_to_triples, stacked_period_matrix, fromCols_mul_fromRows, Matrix.one_mul, Matrix.mul_one, sub_eq_add_neg]
theorem valuation_operator_eq_neg_imaginary_smul {T : WittCoordinateLift (g + r)} (h : (exists_homogeneous_of_bounded_polynomial T).det ≠ 0) : derivation_to_triples T * transfer_invariant_valuation_predicate T = -I • derivation_to_triples T := by
  have e : derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T * (fromBlocks (I • 1) 0 0 (-I • 1) : upper_half_plane_relation (g + r) ℂ) = -I • (derivation_to_triples T * exists_homogeneous_of_bounded_polynomial T) := by
    rw [exists_homogeneous_of_bounded_polynomial, mul_fromCols, exists_integral_adjoint_separator, sub_self, fromCols_mul_fromBlocks]
    ext i (j | j) <;> simp
  rw [transfer_invariant_valuation_predicate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.smul_mul, mul_nonsing_inv_cancel_right _ _ h.isUnit]

theorem analytic_continuity_18 : period_domain_condition := by
  intro _ number_field_polynomial_data_2 _ g r 𝔩 α hα h
  have h0 := h.self_of_nhds.1
  have hs : Continuous (sym : invariant_forms_submodule (g + r) → _) := continuous_matrix fun i j => by
    simp only [sym_apply]; exact continuous_apply _
  have t1 := (hs.tendsto _).comp (hasDerivAt_iff_tendsto_slope_zero.1 hα.differentiableAt.hasDerivAt)
  have t2 : Tendsto (fun t => transfer_invariant_valuation_predicate (sym (α t))) (𝓝[≠] 0) (𝓝 (transfer_invariant_valuation_predicate (sym (α 0)))) :=
    tendsto_nhdsWithin_of_tendsto_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
      (analytic_at_symmetric_transform number_field_polynomial_data_2 h0 i j).continuousAt.tendsto.comp hα.continuousAt)
  have hc : Continuous fun p : upper_half_plane_relation (g + r) ℂ × WittCoordinateLift (g + r) => (2 * I) • p.2 -
      derivation_to_triples (sym (α 0)) * (p.1 - transfer_invariant_valuation_predicate (sym (α 0))) * (fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)) * p.2) := by
    have c1 : Continuous fun p : upper_half_plane_relation (g + r) ℂ × WittCoordinateLift (g + r) => (2 * I) • p.2 := continuous_snd.const_smul (2 * I)
    have c2 : Continuous fun p : upper_half_plane_relation (g + r) ℂ × WittCoordinateLift (g + r) => p.1 - transfer_invariant_valuation_predicate (sym (α 0)) := continuous_fst.sub continuous_const
    exact c1.sub (((continuous_const (y := derivation_to_triples (sym (α 0)))).matrix_mul c2).matrix_mul
      ((continuous_const (y := fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)))).matrix_mul continuous_snd))
  have := (eval_eq_sum_of_degree_cover 𝔩 (sym (α 0))).closed_of_finiteDimensional.mem_of_tendsto ((hc.tendsto _).comp (t2.prodMk_nhds t1)) (by
    filter_upwards [nhdsWithin_le_nhds h] with t ht
    have a1 : derivation_to_triples (sym (α 0)) * (transfer_invariant_valuation_predicate (sym (α t)) - transfer_invariant_valuation_predicate (sym (α 0))) * stacked_period_matrix (sym (α 0)) ∈ eval_eq_sum_of_degree_cover 𝔩 (sym (α 0)) := by
      refine Submodule.span_induction (p := fun A _ => derivation_to_triples (sym (α 0)) * A * stacked_period_matrix (sym (α 0)) ∈ eval_eq_sum_of_degree_cover 𝔩 (sym (α 0)))
        ?_ (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) ht.2
      · rintro _ ⟨A, hA, rfl⟩; exact Submodule.subset_span ⟨A, hA, rfl⟩
      · rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem ha hb
      · rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c ha
    have a2 : transfer_invariant_valuation_predicate (sym (α t)) * stacked_period_matrix (sym (α t)) = I • stacked_period_matrix (sym (α t)) := (((number_field_polynomial_data_2 g r _ ht.1).2.1 _).2 rfl).1
    have a3 : sym (t⁻¹ • (α (0 + t) - α 0)) = t⁻¹ • (sym (α t) - sym (α 0)) := by ext i j; simp [sym_apply]
    have le_one_sub_inv_mul : fromRows (1 : WittCoordinateLift (g + r)) (0 : WittCoordinateLift (g + r)) * (sym (α t) - sym (α 0)) = stacked_period_matrix (sym (α t)) - stacked_period_matrix (sym (α 0)) := by
      rw [fromRows_mul]; ext (i | i) j <;> simp [stacked_period_matrix]
    have iterate_two_pow_le_ack : derivation_to_triples (sym (α 0)) * (transfer_invariant_valuation_predicate (sym (α t)) - transfer_invariant_valuation_predicate (sym (α 0))) * stacked_period_matrix (sym (α t)) = (2 * I) • (sym (α t) - sym (α 0)) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a2, valuation_operator_eq_neg_imaginary_smul (number_field_polynomial_data_2 g r _ h0).1, Matrix.mul_smul, Matrix.smul_mul, exists_integral_adjoint_separator]
      module
    simp only [Function.comp_apply]
    rw [a3, Matrix.mul_smul, Matrix.mul_smul, le_one_sub_inv_mul, Matrix.mul_sub _ (stacked_period_matrix _), iterate_two_pow_le_ack, smul_comm (2 * I), ← smul_sub, sub_sub_cancel]
    exact Submodule.smul_mem _ _ a1)
  simp only [sub_self, Matrix.mul_zero, Matrix.zero_mul, sub_zero] at this
  exact (Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)).1 this

end is_admissible_matrix.holds_for_admissible_forms.ThetaOrbitSeparation
