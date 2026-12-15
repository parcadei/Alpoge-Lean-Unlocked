import P.ExistsUniformValuationBoundOfIsAlgebra_M42191

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace PolynomialMethods.Z.AnalyticMatrixFunctions
open finite_scale_index finite_scale_index.Z finite_scale_index.Z.canonical_transform Matrix Filter Topology Metric

def SiegelAnalyticHypotheses (i N c : ℕ) : Prop := ∀ s (A : BoundedProjectionData s → Fin s → BoundedProjectionData s) p (z : BoundedProjectionData s → BoundedProjectionData N) (r B x : ℝ), AnalyticAt ℂ A p →
  AnalyticAt ℂ z p → 0 < r → r ≤ 1 → 1 ≤ B → 1 ≤ x →
  (∀ F : BoundedProjectionData N → ℂ, AnalyticOnNhd ℂ F (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖F v‖ ≤ B) →
    (∀ j, projection_growth_bound A i (fun w => z w j - z p j) p x) → projection_growth_bound A i (fun w => F (z w)) p ((2 * B * x / r) ^ c)) ∧
  ∀ U : BoundedProjectionData N → BoundedProjectionData N, AnalyticOnNhd ℂ U (ball (z p) r) → (∀ v ∈ ball (z p) r, ‖U v‖ ≤ B) → r ≤ ‖(fderiv ℂ U (z p)).det‖ →
    (∀ j, projection_growth_bound A i (fun w => U (z w) j) p x) → ∀ j, projection_growth_bound A i (fun w => z w j - z p j) p ((2 * B * x / r) ^ c)
theorem analytic_bound_of_sum (i N : ℕ) : SiegelAnalyticHypotheses i N (box_divisibility_of_separation N i 1 + is_term_grouped_coefficients N 1 i) := fun s A p z r B x hA hz tendsto_inv_pow_at_top_zero r1 vector_submodule_of_matrix x1 => by
  have e : r * (2 * B * x / r) ^ 1 = 2 * B * x := by rw [pow_one, mul_div_cancel₀ _ tendsto_inv_pow_at_top_zero.ne']
  have l : 2 * B * x ≤ (2 * B * x / r) ^ 1 := (le_div_self (by positivity) tendsto_inv_pow_at_top_zero r1).trans_eq (pow_one _).symm
  have hK : 2 ≤ 2 * B * x / r := le_trans (by nlinarith) (l.trans_eq (pow_one _))
  have a1 := e.ge.trans' (show 1 ≤ _ by nlinarith)
  have a2 := l.trans' (show B ≤ _ by nlinarith)
  have a3 := l.trans' (show x ≤ _ by nlinarith)
  exact ⟨fun F a b c => ((analytic_composition_bound hK hA hz tendsto_inv_pow_at_top_zero a1 a (fun v m => (b v m).trans a2) fun j => ⟨(analyticAt_pi_iff.1 hz j).sub
    analyticAt_const, fun l e => (c j l e).trans a3⟩).mono hK (Nat.le_add_right _ _)).2, fun U a b c d j =>
      ((ana_101 hK hA hz tendsto_inv_pow_at_top_zero a1 a (fun v m => (b v m).trans a2) c (fun j => ⟨analyticAt_pi_iff.1 ((a _ (mem_ball_self tendsto_inv_pow_at_top_zero)).comp hz) j,
        fun l e => (d j l e).trans a3⟩) j).mono hK (Nat.le_add_left _ _)).2⟩
theorem valuation_det_le_of_span {p : ℕ → ℕ} (h : ∀ w, 6 * w + 4 ≤ p w) (h' : ∀ w, w.factorial + w * (w + w) + 1 ≤ p w) {i N y : ℕ} (a : N ≤ y) (b : i < y) :
    box_divisibility_of_separation N i 1 + is_term_grouped_coefficients N 1 i ≤ p^[y * (3 * y + 4) + 1] y := by
  have analytic_at_of_local_condition : id ≤ p := fun w => by have := h w; simp only [id]; omega
  have l : ∀ k w, w ≤ p^[k] w := Function.id_le_iterate_of_id_le analytic_at_of_local_condition
  have shifted_commutator_sandwich_eq_zero : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → box_divisibility_of_separation N i x ≤ p^[2 * i] y := fun i => by
    induction i with
    | zero => exact fun _ _ _ _ => id
    | succ i ih =>
      intro x y a b c
      have := h y
      have := ih (2 * x + 2) (p y) (by omega) (by omega) (by omega)
      have := l (2 * i) (p y)
      have := h (p^[2 * i] (p y))
      rw [Nat.mul_succ, Function.iterate_succ_apply', Function.iterate_succ_apply, box_divisibility_of_separation]; omega
  have mul_106 : ∀ i x y, i ≤ y → x ≤ y → exists_bounded_integer_scaling i x ≤ p^[i] y := fun i x y => by
    induction i with
    | zero => exact fun _ => id
    | succ i ih =>
      intro b c
      have := ih (by omega) c
      have := l i y
      have := h (p^[i] y)
      rw [Function.iterate_succ_apply', exists_bounded_integer_scaling]; omega
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : ∀ i x y, N ≤ y → i ≤ y → x ≤ y → canonical_transform.smooth_transition_chain_rule N i x + 1 ≤ p y := fun i x y a b c =>
    le_trans (Nat.succ_le_succ (Nat.add_le_add (Nat.factorial_le a) (Nat.mul_le_mul a (Nat.add_le_add b c)))) (h' y)
  have scaled_product_le_scaled_sq : ∀ i ≤ y, is_term_grouped_coefficients N 1 i ≤ p^[i * (3 * y + 4)] y := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro b
      have u := ih (by omega)
      have u0 := l (i * (3 * y + 4)) y
      rw [Nat.succ_mul, add_comm (i * _), Function.iterate_add_apply, is_term_grouped_coefficients]
      generalize p^[i * (3 * y + 4)] y = w at *
      refine le_trans ?_ (Function.monotone_iterate_of_id_le analytic_at_of_local_condition (show 1 + (i + (2 + (2 * i + 1))) ≤ 3 * y + 4 by omega) w)
      simp only [Function.iterate_add_apply, Function.iterate_succ_apply, Function.iterate_zero_apply]
      have := h w
      have u1 := shifted_commutator_sandwich_eq_zero i (2 * 1 + 2 + is_term_grouped_coefficients N 1 i) (p w) (by omega) (by omega) (by omega)
      have := l (2 * i) (p w)
      generalize p^[2 * i] (p w) = v, box_divisibility_of_separation N i (2 * 1 + 2 + is_term_grouped_coefficients N 1 i) = d at *
      have := h v
      have := h (p v)
      have := ad_mul_vec_eq_inclusion_mul_ad_mul_projection i (d + 1) (p v) (by omega) (by omega) (by omega)
      have := mul_106 i _ _ (by omega) (ad_mul_vec_eq_inclusion_mul_ad_mul_projection i d (p v) (by omega) (by omega) (by omega))
      have := l i (p (p v))
      have := h (p^[i] (p (p v)))
      omega
  have : _ ≤ p^[y * (3 * y + 4)] y := (shifted_commutator_sandwich_eq_zero i 1 y a b.le (by omega)).trans
    (Function.monotone_iterate_of_id_le analytic_at_of_local_condition (show 2 * i ≤ y * (3 * y + 4) by nlinarith) y)
  have : _ ≤ p^[y * (3 * y + 4)] y := (scaled_product_le_scaled_sq i b.le).trans (Function.monotone_iterate_of_id_le analytic_at_of_local_condition (Nat.mul_le_mul_right _ b.le) y)
  have := h (p^[y * (3 * y + 4)] y)
  rw [Function.iterate_succ_apply']; omega
end PolynomialMethods.Z.AnalyticMatrixFunctions
