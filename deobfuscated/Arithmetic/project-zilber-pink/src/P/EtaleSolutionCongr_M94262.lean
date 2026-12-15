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
    (hψ : ∀ v' x₁ x₂, (∀ v, a.y v = b.y v' → x₁ v = x₂ v) → ψ x₁ v' = ψ x₂ v')
    (hT : ∀ x, a.T x = b.T (ψ x))
    (hw : ∀ x, a.T x ≠ 0 → a.norm_sum_le_homogeneous_card x ≤ b.norm_sum_le_homogeneous_card (ψ x)) : a.labelled_configuration_relation b := by
  refine (FiniteVariableFamily.siegel_step_of_norm_le (K := fun x x' => exists_bounded_eliminant_of_invariant_family (x' = ψ x)) ?_ (fun x => ?_) ?_).prime_degree_bounds_map_cast_int_matrix
  · refine block_kernel_compatible_forall b.y (fun j x x' => x' j = ψ x j) (fun j x₁ x₂ x₁' x₂' h h' => ?_)
      fun _ _ => funext_iff
    show (x₁' j = ψ x₁ j) = (x₂' j = ψ x₂ j)
    rw [h' j rfl, hψ j x₁ x₂ h]
  · rw [hT, sum_indicator_eq]
  · intro x x' hb hK
    obtain rfl := indicator_ne_zero_iff.1 hK
    exact hw x (hT x ▸ hb)

theorem linear_form_le_add_dist (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (v : a.V) (y : a.V → double_block_equiv)
    (hy : ∀ u, u ≠ v → y u = a.y u) :
    (a.reweight_variable_family y a.wt a.wei_121).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F + dist (a.y v) (y v) * Real.log (Fintype.card (a.X v)) := by
  have hu : y = Function.update a.y v (y v) := Function.eq_update_iff.2 ⟨rfl, hy⟩
  have := weighted_tensor_size_le_add_log F.toMonotoneTensorFunctional h0 a.y a.wt v (y v) univ fun _ _ => mem_univ _
  rw [card_univ, F.distance_eq_dist, ← hu, mul_comm] at this
  change (canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T a.wt + a.wei_121 ≤ (canonical_tensor_functional F.toMonotoneTensorFunctional a.y).weighted_tensor_size a.T a.wt + a.wei_121 + _
  linarith

theorem extension_linear_form_bound {M Q : Type} [Fintype M] [Fintype Q] [DecidableEq Q] (a : FiniteVariableFamily)
    (h0 : a.T ≠ 0) (v₀ : a.V) (c : a.X v₀ → M) (q : Q → double_block_equiv) {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ p, dist (q p) (a.y v₀) ≤ R) :
    (a.variable_condition_extend v₀ c q).is_analytic_over_of_involution_preserving F ≤ a.is_analytic_over_of_involution_preserving F + Real.pi * R * Real.log (Fintype.card M) := by
  have h := FiniteVariableFamily.extension_exponential_bound F a v₀ c q hR hq one_pos
  rw [FiniteVariableFamily.ex_eq_exp_of_ne_zero F 1 ((a.labelled_relation_extend v₀ c q).local_factor_congruence h0), FiniteVariableFamily.ex_eq_exp_of_ne_zero F 1 h0,
    ← Real.exp_add, Real.exp_le_exp] at h
  simpa using h

theorem degree_convex_combination_le (a : FiniteVariableFamily) (h0 : a.T ≠ 0) (y y' : a.V → double_block_equiv) (w w' : ∀ v, a.X v → ℝ) (c c' : ℝ)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) :
    (a.reweight_variable_family (s • y + t • y') (s • w + t • w') (s * c + t * c')).is_analytic_over_of_involution_preserving F ≤
      s * (a.reweight_variable_family y w c).is_analytic_over_of_involution_preserving F + t * (a.reweight_variable_family y' w' c').is_analytic_over_of_involution_preserving F := by
  have h := (convex_on_weighted_tensor_size F h0).2 (Set.mem_univ (y, w)) (Set.mem_univ (y', w')) hs ht hst
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  change (canonical_tensor_functional F.toMonotoneTensorFunctional (s • y + t • y')).weighted_tensor_size a.T (s • w + t • w') + (s * c + t * c') ≤
    s * ((canonical_tensor_functional F.toMonotoneTensorFunctional y).weighted_tensor_size a.T w + c) + t * ((canonical_tensor_functional F.toMonotoneTensorFunctional y').weighted_tensor_size a.T w' + c')
  linarith

theorem etale_solution_congr_1 (a : FiniteVariableFamily) {y y' w w' c c'} (hy : y = y') (hw : w = w') (hc : c = c') :
    a.reweight_variable_family y w c = a.reweight_variable_family y' w' c' := by
  subst hy hw hc; rfl

theorem second_block_add (s t : ℝ) : (!₂[0, s] : double_block_equiv) + !₂[0, t] = !₂[0, s + t] := by
  ext i; fin_cases i <;> simp

theorem smul_double_block (s t : ℝ) : s • (!₂[0, t] : double_block_equiv) = !₂[0, s * t] := by
  ext i; fin_cases i <;> simp

theorem double_block_eq_zero_of_eq_zero : (!₂[0, 0] : double_block_equiv) = 0 := by
  ext i; fin_cases i <;> simp

theorem norm_vertical_pair {s : ℝ} (hs : 0 ≤ s) : ‖(!₂[0, s] : double_block_equiv)‖ = s := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_sq hs]

def modular_coefficient (s : ℝ) (t u : Moc_101 A) : FiniteVariableFamily := matrix_relation_of_modular_compatibility s t u fun β α => exists_bounded_eliminant_of_invariant_family (β = α)

theorem weight_add_log_eq_modular (s : ℝ) (t u : Moc_101 A) :
    (exi_114 s t u).is_analytic_over_of_involution_preserving F + s * Real.log (Fintype.card A) = (modular_coefficient s t u).is_analytic_over_of_involution_preserving F := by
  simp only [exi_114, FiniteVariableFamily.linear_forms_up, neg_add_cancel_right]; rfl

theorem modular_coefficient_apply (s : ℝ) (t u : Moc_101 A) (z) :
    (modular_coefficient s t u).T z = ∑ ω, t.T ω (fun l => z (.inl l)) * u.T ω fun l => z (.inr l) := by
  simp only [modular_coefficient, matrix_relation_of_modular_compatibility, mul_assoc]
  exact sum_congr rfl fun β _ => sum_indicator_mul_eq β fun α => t.T β _ * u.T α _

theorem transfer_kernel_eq_indicator (ω : A) (z) : (Moc_101.finite_family_of_curried_bounds A).T ω z = exists_bounded_eliminant_of_invariant_family (z () = ω) := by
  rfl

theorem family_transfer_norm_eq_zero (z) : (Moc_101.finite_family_of_curried_bounds A).norm_sum_le_homogeneous_card z = 0 := by
  simp [Moc_101.norm_sum_le_homogeneous_card, Moc_101.finite_family_of_curried_bounds]

theorem exists_nonzero_transfer_value [Nonempty A] : ∃ ω, (Moc_101.finite_family_of_curried_bounds A).T ω ≠ 0 := by
  obtain ⟨ω⟩ := ‹Nonempty A›
  exact ⟨ω, Function.ne_iff.2 ⟨fun _ => ω, show exists_bounded_eliminant_of_invariant_family (ω = ω) ≠ 0 by simp [exists_bounded_eliminant_of_invariant_family]⟩⟩

def transfer_coordinates (s : ℝ) (u : Moc_101 A) (ω : A) (x : ∀ v, u.X v) : ∀ v, (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).X v :=
  Sum.rec (fun _ => ω) x

theorem transfer_coordinates_apply (s : ℝ) (u : Moc_101 A) (ω x) : (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T (transfer_coordinates s u ω x) = u.T ω x := by
  rw [modular_coefficient_apply]
  simp only [transfer_coordinates]
  exact sum_indicator_mul_eq ω fun ω' => u.T ω' x

theorem transfer_coordinates_preserve_norm (s : ℝ) (u : Moc_101 A) (ω x) :
    (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).norm_sum_le_homogeneous_card (transfer_coordinates s u ω x) = u.norm_sum_le_homogeneous_card x := by
  exact (sum_transfer_norm_eq_add s _ u _ (transfer_coordinates s u ω x)).trans
    ((congrArg (· + _) (family_transfer_norm_eq_zero _)).trans (zero_add _))

theorem modular_coefficient_ne_zero (s : ℝ) {u : Moc_101 A} (hu : ∃ ω, u.T ω ≠ 0) : (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T ≠ 0 := by
  obtain ⟨ω, hω⟩ := hu
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hω
  exact Function.ne_iff.2 ⟨transfer_coordinates s u ω x, by rwa [transfer_coordinates_apply]⟩

section marked_label_weight_1
variable (s : ℝ) (u : Moc_101 A) (m : ℕ)

def marked_label_weight_1 : FiniteVariableFamily := FiniteFamilies_4.wei_100 fun _ : Fin m => modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u

variable {m} in
def marked_product_point (ω : Fin m → A) (x : Fin m → ∀ v, u.X v) : ∀ v, (marked_label_weight_1 s u m).X v :=
  fun p => transfer_coordinates s u (ω p.1) (x p.1) p.2

theorem marked_label_eval_eq_prod (ω x) : (marked_label_weight_1 s u m).T (marked_product_point s u ω x) = ∏ p, u.T (ω p) (x p) := by
  show ∏ p, (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).T (transfer_coordinates s u (ω p) (x p)) = _
  exact prod_congr rfl fun p _ => transfer_coordinates_apply s u (ω p) (x p)

theorem marked_label_norm_eq_sum (ω x) : (marked_label_weight_1 s u m).norm_sum_le_homogeneous_card (marked_product_point s u ω x) = ∑ p, u.norm_sum_le_homogeneous_card (x p) := by
  exact (FiniteFamilies_4.product_norm_sum _ (marked_product_point s u ω x)).trans
    (sum_congr rfl fun p _ => transfer_coordinates_preserve_norm s u (ω p) (x p))

variable {u}
theorem marked_label_tensor_ne_zero (hu : ∃ ω, u.T ω ≠ 0) : (marked_label_weight_1 s u m).T ≠ 0 := by
  exact FiniteFamilies_4.product_coordinate_ne_zero fun _ => modular_coefficient_ne_zero s hu

theorem modular_coefficient_linear_forms_mem (hu : ∃ ω, u.T ω ≠ 0) : (marked_label_weight_1 s u m).is_analytic_over_of_involution_preserving F = m * (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) u).is_analytic_over_of_involution_preserving F := by
  unfold marked_label_weight_1
  rw [FiniteFamilies_4.linear_forms_sum F _ fun _ => modular_coefficient_ne_zero s hu, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
end marked_label_weight_1

theorem constant_linear_forms_eq_log_card [Nonempty A] {s : ℝ} (hs : 0 ≤ s) :
    (modular_coefficient s (Moc_101.finite_family_of_curried_bounds A) (Moc_101.finite_family_of_curried_bounds A)).is_analytic_over_of_involution_preserving F = s * Real.log (Fintype.card A) := by
  have h := uniform_trace_estimate_1 F (A := A) hs 1
  unfold FiniteVariableFamily.ex at h
  split_ifs at h with hT
  · norm_num at h
  rw [div_one, Real.exp_eq_one_iff] at h
  rw [← weight_add_log_eq_modular, h, zero_add]

end Ari_102.FiniteConfigurations.FiniteEnumeration_1
