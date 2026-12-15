import Mathlib
import P.AnalyticLocalSection_M21610

set_option autoImplicit false
noncomputable section
open Matrix Complex

namespace SiegelGeometry.MatrixDerivative
variable {g : ℕ}

private theorem differentiable_at_det_of_entries {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) :
    DifferentiableAt ℂ (fun w => (f w).det) z := by
  simp only [Matrix.det_apply']
  fun_prop

private theorem differentiable_at_inverse_entry_1 {n : Type} [Fintype n] [DecidableEq n] {f : ℂ → Matrix n n ℂ} {z : ℂ}
    (hf : ∀ i j, DifferentiableAt ℂ (fun w => f w i j) z) (hz : (f z).det ≠ 0) (i j : n) :
    DifferentiableAt ℂ (fun w => (f w)⁻¹ i j) z := by
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
    Matrix.adjugate_apply]
  refine (DifferentiableAt.inv (differentiable_at_det_of_entries hf) hz).mul (differentiable_at_det_of_entries fun a b => ?_)
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hf a b

private theorem differentiable_den_entry (γ : upper_half_plane_relation g ℤ) (σ S : WittCoordinateLift g) (z : ℂ) (i j : Fin g) :
    DifferentiableAt ℂ (fun w : ℂ => den γ (σ + w • S) i j) z := by
  simp only [den, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

theorem differentiable_den_det (γ : upper_half_plane_relation g ℤ) (σ S : WittCoordinateLift g) (z : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => (den γ (σ + w • S)).det) z :=
  differentiable_at_det_of_entries (differentiable_den_entry γ σ S z)

private theorem differentiable_at_arithmetic_action (γ : upper_half_plane_relation g ℤ) (σ S : WittCoordinateLift g) {z : ℂ} (hz : (den γ (σ + z • S)).det ≠ 0)
    (i j : Fin g) : DifferentiableAt ℂ (fun w : ℂ => arithmeticAction_1 γ (σ + w • S) i j) z := by
  have hinv := differentiable_at_inverse_entry_1 (differentiable_den_entry γ σ S z) hz
  simp only [arithmeticAction_1, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  refine DifferentiableAt.fun_sum fun k _ => DifferentiableAt.mul ?_ (hinv k j)
  fun_prop

theorem differentiable_at_action_affine_line (hL2 : nondegenerate_matrix_conditions) (γ : GermExpressionBound g) (σ S : WittCoordinateLift g) {u : WittCoordinateLift g → ℂ}
    (hu : witt_function_condition u) {z : ℂ} (hz : ∀ᶠ w in nhds z, σ + w • S ∈ exi_130 g) :
    DifferentiableAt ℂ (fun w : ℂ => u (arithmeticAction_1 γ.1 (σ + w • S))) z := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hQ⟩ := hL2 g
  have hmem : ∀ τ ∈ exi_130 g, arithmeticAction_1 γ.1 τ ∈ exi_130 g := fun τ hτ => by
    rw [hact]; exact ((hQ _ (commuting_matrix_polynomial_relation γ).1).2 τ hτ).1
  have h_loc_8439 : σ + z • S ∈ exi_130 g := hz.self_of_nhds
  have dif_105 : (den γ.1 (σ + z • S)).det ≠ 0 := ((commuting_matrix_polynomial_relation γ).2 _ h_loc_8439).1
  have hh : DifferentiableAt ℂ (fun w : ℂ => fun i j => arithmeticAction_1 γ.1 (σ + w • S) i j) z :=
    differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => differentiable_at_arithmetic_action γ.1 σ S dif_105 i j
  have hmaps : Set.MapsTo (fun w : ℂ => fun i j => arithmeticAction_1 γ.1 (σ + w • S) i j)
      {w | σ + w • S ∈ exi_130 g} {τ | Matrix.of τ ∈ exi_130 g} := fun w hw => hmem _ hw
  have h_loc_12752 := (hu _ (hmaps h_loc_8439)).comp z hh.differentiableWithinAt hmaps
  exact h_loc_12752.differentiableAt hz

theorem witt_condition_eliminant {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (FiniteRelationWitnesses g M))} (hB : Base g M c 𝒯)
    (T : Finset (FiniteRelationWitnesses g M)) : witt_function_condition (exists_bounded_eliminant_of_invariant_family M T) := by
  intro τ hτ
  show DifferentiableWithinAt ℂ (fun τ => ∏ i ∈ T, number_field_evaluation_estimate M (Matrix.of τ) i) _ τ
  induction T using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableWithinAt_const _
  | insert a T ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hB.integral_of_derivation_valuation_bounds a τ hτ).mul ih

theorem witt_function_mul {u v : WittCoordinateLift g → ℂ} (hu : witt_function_condition u) (wed_100 : witt_function_condition v) : witt_function_condition (fun τ => u τ * v τ) :=
  fun τ hτ => (hu τ hτ).mul (wed_100 τ hτ)

theorem witt_condition_pow {u : WittCoordinateLift g → ℂ} (hu : witt_function_condition u) (n : ℕ) : witt_function_condition (fun τ => u τ ^ n) :=
  fun τ hτ => (hu τ hτ).pow n

end SiegelGeometry.MatrixDerivative
