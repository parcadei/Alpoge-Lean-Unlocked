module

public import P.ExistsBoundAfterMatrixMap_M03255
public import P.HomogeneousTestFactorization_M50156
public import P.EvalEqHalfSupportIntegral_M03774

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.FiniteEnumeration_1
open Flat (half_support_integral)

variable (F : Flat) {A : Type} [Fintype A]

theorem transfer_of_fiberwise_map {a b : FiniteVariableFamily} (ψ : (∀ v, a.X v) → ∀ v, b.X v)
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v') (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card (ψ x)) : a.labelled_configuration_relation b := by
  refine (FiniteVariableFamily.siegel_step_of_norm_le (K := fun x x' => exists_bounded_eliminant_of_invariant_family (x' = ψ x)) (block_kernel_compatible_forall b.y (fun v x x' => x' v = ψ x v)
    (fun v _ _ _ _ h h' => by simp only [hψ v _ _ h, h' v rfl]) fun _ _ => funext_iff) (fun x => ?_)
    fun x x' h h' => ?_).prime_degree_bounds_map_cast_int_matrix
  · rw [sum_indicator_eq, hT]
  · obtain rfl : x' = ψ x := indicator_ne_zero_iff.1 h'
    exact hw x (hT x ▸ h)

theorem linear_form_le_add_dist (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → double_block_equiv) (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.reweight_variable_family y a.wt a.wei_121).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have h := weighted_tensor_size_le_add_log F.toMonotoneTensorFunctional h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [F.distance_eq_dist, card_univ, ← Function.eq_update_iff.2 ⟨rfl, hy⟩] at h
  change (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T a.wt + a.wei_121 ≤ (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size a.T a.wt + a.wei_121 + _
  linarith

private theorem log_bound_of_exp_le {a b : FiniteVariableFamily} (ha : a.T ≠ 0) (hb : b.T ≠ 0) {s : ℝ}
    (h : a.ex F 1 ≤ b.ex F 1 * Real.exp (s / 1)) : a.is_analytic_over_of_involution_preserving F ≤ b.is_analytic_over_of_involution_preserving F + s := by
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F 1 ha, FiniteVariableFamily.ex_eq_exp_of_ne_zero F 1 hb, ← Real.exp_add, Real.exp_le_exp] at h
  simpa only [div_one] using h

theorem extension_linear_form_bound {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (v₀ : a.V)
    (c : a.X v₀ → M) (q : Q → double_block_equiv) {R : ℝ} (hR : 0 ≤ R) (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.variable_condition_extend v₀ c q).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F + Real.pi * R * Real.log (Fintype.card M) :=
  log_bound_of_exp_le F ((FiniteVariableFamily.labelled_relation_extend a v₀ c q).local_factor_congruence h0) h0 (FiniteVariableFamily.extension_exponential_bound F a v₀ c q hR hq one_pos)

theorem degree_convex_combination_le (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (y y' : a.V → double_block_equiv) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.reweight_variable_family (s • y + t • y') (s • w + t • w') (s * c + t * c')).is_analytic_over_of_involution_preserving F ≤
      s * (a.reweight_variable_family y w c).is_analytic_over_of_involution_preserving F + t * (a.reweight_variable_family y' w' c').is_analytic_over_of_involution_preserving F := by
  have h := (convex_on_weighted_tensor_size F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  change (canonical_tensor_functional F.toMonotoneTensorFunctional (s • y + t • y')).weighted_tensor_size a.T (s • w + t • w') ≤
    s * (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T w + t * (canonical_tensor_functional F.toMonotoneTensorFunctional y').weighted_tensor_size a.T w' at h
  change (canonical_tensor_functional F.toMonotoneTensorFunctional (s • y + t • y')).weighted_tensor_size a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T w + c) + t * ((canonical_tensor_functional F.toMonotoneTensorFunctional y').weighted_tensor_size a.T w' + c')
  linarith

theorem etale_solution_congr_1 (a : FiniteVariableFamily) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.reweight_variable_family y w c = a.reweight_variable_family y' w' c' := by rw [hy, hw, hc]

theorem second_block_add (s t : ℝ) : (!₂[0, s] : double_block_equiv) + !₂[0, t] = !₂[0, s + t] := by
  ext i
  fin_cases i <;> simp

theorem smul_double_block (s t : ℝ) : s • (!₂[0, t] : double_block_equiv) = !₂[0, s * t] := by
  ext i
  fin_cases i <;> simp

theorem double_block_eq_zero_of_eq_zero : (!₂[0, 0] : double_block_equiv) = 0 := by
  ext i
  fin_cases i <;> simp

theorem norm_vertical_pair {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : double_block_equiv)‖ = s := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq hs]

def modular_coefficient (s : ℝ) (t u : Moc_101 A) : FiniteVariableFamily := matrix_relation_of_modular_compatibility s t u fun β α => exists_bounded_eliminant_of_invariant_family (β = α)

theorem weight_add_log_eq_modular (s : ℝ) (t u : Moc_101 A) :
    (exi_114 s t u).is_analytic_over_of_involution_preserving F + s * Real.log (Fintype.card A) = (modular_coefficient s t u).is_analytic_over_of_involution_preserving F :=
  (congrArg (· + _) (FiniteVariableFamily.linear_forms_up F (modular_coefficient s t u) _)).trans (neg_add_cancel_right ..)

theorem modular_coefficient_apply (s : ℝ) (t u : Moc_101 A) (z) :
    (modular_coefficient s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) :=
  sum_congr rfl fun β _ => (sum_congr rfl fun _ _ => mul_assoc ..).trans (sum_indicator_mul_eq β _)

theorem transfer_kernel_eq_indicator (ω : A) (z) : (Moc_101.finite_family_of_curried_bounds A).T ω z = exists_bounded_eliminant_of_invariant_family (z () = ω) := (ite_eq_indicator_mul 1).trans (mul_one _)

theorem family_transfer_norm_eq_zero (z) : (Moc_101.finite_family_of_curried_bounds A).norm_sum_le_homogeneous_card z = 0 := (add_zero _).trans sum_const_zero

theorem exists_nonzero_transfer_value [Nonempty A] : ∃ ω, (Moc_101.finite_family_of_curried_bounds A).T ω ≠ 0 :=
  ⟨Classical.arbitrary A, Function.ne_iff.2
    ⟨fun _ => Classical.arbitrary A, (transfer_kernel_eq_indicator ..).trans_ne (indicator_ne_zero_iff.2 rfl)⟩⟩

def transfer_coordinates (s : ℝ) (u : Moc_101 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).X v := Sum.rec (fun _ => ω) x

theorem transfer_coordinates_apply (s : ℝ) (u : Moc_101 A) (ω x) : (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T (transfer_coordinates s u ω x) = u.T ω x :=
  (modular_coefficient_apply ..).trans ((sum_congr rfl fun _ _ => congrArg (· * _) (transfer_kernel_eq_indicator ..)).trans (sum_indicator_mul_eq _ _))

theorem transfer_coordinates_preserve_norm (s : ℝ) (u : Moc_101 A) (ω x) : (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).norm_sum_le_homogeneous_card (transfer_coordinates s u ω x) = u.norm_sum_le_homogeneous_card x :=
  (sum_transfer_norm_eq_add ..).trans ((congrArg (· + _) (family_transfer_norm_eq_zero _)).trans (zero_add _))

theorem modular_coefficient_ne_zero (s : ℝ) {u : Moc_101 A} (hu : ∃ ω, u.T ω ≠ 0) : (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨transfer_coordinates s u ω x, (transfer_coordinates_apply ..).trans_ne hx⟩

section marked_label_weight_1
variable (s : ℝ) (u : Moc_101 A) (m : ℕ)

def marked_label_weight_1 : FiniteVariableFamily := FiniteFamilies_4.wei_100 fun _ : Fin m => modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u

variable {m} in
def marked_product_point (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (marked_label_weight_1 s u m).X v :=
  fun p => transfer_coordinates s u (ω p.1) (x p.1) p.2

theorem marked_label_eval_eq_prod (ω x) : (marked_label_weight_1 s u m).T (marked_product_point s u ω x) = ∏ p, u.T (ω p) (x p) :=
  Fintype.prod_congr (fun p => (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T (transfer_coordinates s u (ω p) (x p))) _ fun p => transfer_coordinates_apply s u (ω p) (x p)

theorem marked_label_norm_eq_sum (ω x) : (marked_label_weight_1 s u m).norm_sum_le_homogeneous_card (marked_product_point s u ω x) = ∑ p, u.norm_sum_le_homogeneous_card (x p) :=
  (FiniteFamilies_4.product_norm_sum ..).trans (sum_congr rfl fun p _ => transfer_coordinates_preserve_norm s u (ω p) (x p))

variable {u}
theorem marked_label_tensor_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (marked_label_weight_1 s u m).T ≠ 0 := FiniteFamilies_4.product_coordinate_ne_zero fun _ => modular_coefficient_ne_zero s hu

theorem modular_coefficient_linear_forms_mem (hu : ∃ ω, u.T ω ≠ 0) : (marked_label_weight_1 s u m).is_analytic_over_of_involution_preserving F = m * (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).is_analytic_over_of_involution_preserving F := by
  rw [marked_label_weight_1, FiniteFamilies_4.linear_forms_sum F _ fun _ => modular_coefficient_ne_zero s hu, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
end marked_label_weight_1

theorem constant_linear_forms_eq_log_card [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F = s * Real.log (Fintype.card A) := by
  have h := uniform_trace_estimate_1 (A := A) F hs 1
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F 1 (a := exi_114 s _ _) (modular_coefficient_ne_zero s exists_nonzero_transfer_value), div_one, Real.exp_eq_one_iff] at h
  rw [← weight_add_log_eq_modular, h, zero_add]

end Ari_102.FiniteConfigurations.FiniteEnumeration_1
