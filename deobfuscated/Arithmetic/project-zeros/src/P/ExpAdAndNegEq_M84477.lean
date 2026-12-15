module

public import P.ProductTransferLeft_M99404

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteMatrixBounds

variable {A : Type} [Fintype A] (F : Flat)

omit [Fintype A] in
theorem weighted_scale_mul_1 (e : Moc_101 A) (a b : ℝ) : (e.eval_weighted_homogeneous_scale a).eval_weighted_homogeneous_scale b = e.eval_weighted_homogeneous_scale (b * a) := by
  simp only [Moc_101.eval_weighted_homogeneous_scale, smul_smul, mul_assoc]

omit [Fintype A] in
theorem up_zero (e : Moc_101 A) : e.up 0 = e := by
  simp only [Moc_101.up, add_zero]

omit [Fintype A] in
theorem scale_shift_eq_shift_scale (e : Moc_101 A) (c t : ℝ) : (e.up c).eval_weighted_homogeneous_scale t = (e.eval_weighted_homogeneous_scale t).up (t * c) := by
  simp only [Moc_101.eval_weighted_homogeneous_scale, Moc_101.up, mul_add]
  rfl

theorem constant_family_scale (t : ℝ) : (Moc_101.finite_family_of_curried_bounds A).eval_weighted_homogeneous_scale t = Moc_101.finite_family_of_curried_bounds A := by
  simp only [Moc_101.finite_family_of_curried_bounds, Moc_101.eval_weighted_homogeneous_scale, smul_zero, mul_zero]

theorem finite_family_cover_eq_zero : (Moc_101.finite_family_of_curried_bounds A).inv_product_pos_and_le_inv_mul_pow = 0 := by
  simp only [Moc_101.inv_product_pos_and_le_inv_mul_pow, Moc_101.finite_family_of_curried_bounds, norm_zero, ciSup_const]

theorem transfer_sum_up {P : Type} [Fintype P] {B : P → Type} (e : ∀ p, Moc_101 (B p)) (c : P → ℝ) :
    (Moc_101.wei_100 fun p => (e p).up (c p)) = (Moc_101.wei_100 e).up (∑ p, c p) := by
  simp only [Moc_101.wei_100, Moc_101.up, sum_add_distrib]
  rfl

theorem exists_nonzero_transfer_value [Nonempty A] : ∃ ω, (Moc_101.finite_family_of_curried_bounds A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, fun h => one_ne_zero (α := ℚ) <| by
    have := congrFun h fun _ => Classical.arbitrary A
    simp only [Moc_101.finite_family_of_curried_bounds, ite_true] at this
    exact this⟩

theorem trace_parameter_ne_zero (s : ℝ) {u : Moc_101 A} (hu : ∃ ω, u.T ω ≠ 0) :
    (exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  intro h0
  have := congrFun h0 (Sum.rec (fun _ => ω) x)
  simp only [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.finite_family_of_curried_bounds] at this
  classical
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, mem_univ, ite_true] at this
  exact hx this

theorem trace_bound_scale_eval (s t : ℝ) (τ u : Moc_101 A) :
    exi_114 (t * s) (τ.eval_weighted_homogeneous_scale t) (u.eval_weighted_homogeneous_scale t) = (exi_114 s τ u).eval_weighted_homogeneous_scale t := by
  unfold exi_114 matrix_relation_of_modular_compatibility FiniteVariableFamily.up FiniteVariableFamily.eval_weighted_homogeneous_scale FiniteVariableFamily.reweight_variable_family Moc_101.eval_weighted_homogeneous_scale
  congr 1
  · funext v
    rcases v with l | l
    · ext i
      fin_cases i <;> simp
    · rfl
  · funext v
    rcases v <;> rfl
  · dsimp only
    ring

theorem trace_bound_smul (hF : F.finsupp_integer_weight_compatibility) (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (τ u : Moc_101 A) :
    (exi_114 (t * s) (τ.eval_weighted_homogeneous_scale t) (u.eval_weighted_homogeneous_scale t)).is_analytic_over_of_involution_preserving F = t * (exi_114 s τ u).is_analytic_over_of_involution_preserving F := by
  rw [trace_bound_scale_eval, FiniteVariableFamily.weight_scaled_family F hF _ ht]

theorem trace_bound_translate (s c : ℝ) (τ u : Moc_101 A) :
    (exi_114 s (τ.up c) u).is_analytic_over_of_involution_preserving F = (exi_114 s τ u).is_analytic_over_of_involution_preserving F + c := by
  rw [← FiniteVariableFamily.linear_forms_up]
  congr 1
  unfold exi_114 matrix_relation_of_modular_compatibility FiniteVariableFamily.up Moc_101.up
  congr 1
  dsimp only
  ring

theorem lower_bound_scale (hF : F.finsupp_integer_weight_compatibility) {t : ℝ} (ht : 0 ≤ t) (τ : Moc_101 A) :
    (τ.eval_weighted_homogeneous_scale t).local_exponent_sum_sub_correction F = t * τ.local_exponent_sum_sub_correction F := by
  simpa only [Moc_101.local_exponent_sum_sub_correction, mul_zero, constant_family_scale] using trace_bound_smul F hF 0 ht τ (Moc_101.finite_family_of_curried_bounds A)

theorem lower_bound_shift (c : ℝ) (τ : Moc_101 A) : (τ.up c).local_exponent_sum_sub_correction F = τ.local_exponent_sum_sub_correction F + c :=
  trace_bound_translate F 0 c τ (Moc_101.finite_family_of_curried_bounds A)

theorem exp_ad_and_neg_eq {a : FiniteVariableFamily} (h : a.T ≠ 0) (G : ℝ) : a.ex F G = Real.exp (a.is_analytic_over_of_involution_preserving F / G) :=
  FiniteVariableFamily.ex_eq_exp_of_ne_zero F G h

theorem linear_form_value_zero [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (exi_114 s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F = 0 := by
  have h := uniform_trace_estimate_1 (A := A) F hs 1
  rwa [exp_ad_and_neg_eq F (trace_parameter_ne_zero s (exists_nonzero_transfer_value (A := A))), Real.exp_eq_one_iff, div_one] at h

theorem trace_bound_degree_add (s : ℝ) {τ u : Moc_101 A} (h : (exi_114 s τ u).T ≠ 0) (hu : ∃ ω, u.T ω ≠ 0)
    (hτ : (exi_114 0 τ (Moc_101.finite_family_of_curried_bounds A)).T ≠ 0) :
    (exi_114 s τ u).is_analytic_over_of_involution_preserving F ≤ (exi_114 s (Moc_101.finite_family_of_curried_bounds A) u).is_analytic_over_of_involution_preserving F + τ.local_exponent_sum_sub_correction F := by
  refine (FiniteVariableFamily.labelled_configuration_relation.linear_forms_le_twice_bound F (trace_shift_relation s τ u) h).trans_eq ?_
  rw [FiniteVariableFamily.degree_mul_of_ne_zero F (b := (exi_114 0 τ _).shift !₂[0, s]) (trace_parameter_ne_zero s hu) hτ,
    FiniteVariableFamily.shift_preserves_linear_forms F _ hτ]
  rfl

private theorem linear_forms_convex_bound (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (y y' : a.V → double_block_equiv) (w w' : ∀ v, a.X v → ℝ)
    (c c' : ℝ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.reweight_variable_family (s • y + t • y') (s • w + t • w') (s * c + t * c')).is_analytic_over_of_involution_preserving F ≤
      s * (a.reweight_variable_family y w c).is_analytic_over_of_involution_preserving F + t * (a.reweight_variable_family y' w' c').is_analytic_over_of_involution_preserving F := by
  have := (convex_on_weighted_tensor_size F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at this
  show (canonical_tensor_functional F.toMonotoneTensorFunctional (s • y + t • y')).weighted_tensor_size a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T w + c) + t * ((canonical_tensor_functional F.toMonotoneTensorFunctional y').weighted_tensor_size a.T w' + c')
  linarith

private theorem etale_solution_congr_1 (a : FiniteVariableFamily) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.reweight_variable_family y w c = a.reweight_variable_family y' w' c' := by
  subst hy hw hc
  rfl

theorem trace_bound_convex {τ u : Moc_101 A} (h : (exi_114 0 τ u).T ≠ 0) (s s' a a' : ℝ) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (exi_114 ((1 - θ) * s + θ * s') τ (u.eval_weighted_homogeneous_scale ((1 - θ) * a + θ * a'))).is_analytic_over_of_involution_preserving F ≤
      (1 - θ) * (exi_114 s τ (u.eval_weighted_homogeneous_scale a)).is_analytic_over_of_involution_preserving F + θ * (exi_114 s' τ (u.eval_weighted_homogeneous_scale a')).is_analytic_over_of_involution_preserving F := by
  refine (congrArg (FiniteVariableFamily.is_analytic_over_of_involution_preserving F) ?_).trans_le <| linear_forms_convex_bound F (exi_114 0 τ u) h
    (exi_114 s τ (u.eval_weighted_homogeneous_scale a)).y (exi_114 s' τ (u.eval_weighted_homogeneous_scale a')).y (exi_114 s τ (u.eval_weighted_homogeneous_scale a)).wt
    (exi_114 s' τ (u.eval_weighted_homogeneous_scale a')).wt (exi_114 s τ (u.eval_weighted_homogeneous_scale a)).wei_121 (exi_114 s' τ (u.eval_weighted_homogeneous_scale a')).wei_121
    (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ)
  refine etale_solution_congr_1 (exi_114 0 τ u) ?_ ?_ ?_
  · funext v
    rcases v with l | l
    · change τ.d l + !₂[0, (1 - θ) * s + θ * s'] =
        (1 - θ) • (τ.d l + !₂[0, s]) + θ • (τ.d l + !₂[0, s'])
      ext i
      fin_cases i <;> simp <;> ring
    · change ((1 - θ) * a + θ * a') • u.d l = (1 - θ) • (a • u.d l) + θ • (a' • u.d l)
      rw [smul_smul, smul_smul, add_smul]
  · funext v x
    rcases v with l | l
    · change τ.wt l x = (1 - θ) * τ.wt l x + θ * τ.wt l x
      ring
    · change ((1 - θ) * a + θ * a') * u.wt l x = (1 - θ) * (a * u.wt l x) + θ * (a' * u.wt l x)
      ring
  · dsimp only [exi_114, matrix_relation_of_modular_compatibility, FiniteVariableFamily.up, Moc_101.eval_weighted_homogeneous_scale]
    ring

end Ari_102.FiniteConfigurations.FiniteMatrixBounds
