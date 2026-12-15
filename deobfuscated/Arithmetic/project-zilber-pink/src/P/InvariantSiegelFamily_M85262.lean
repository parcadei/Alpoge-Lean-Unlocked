import P.ExistsBoundedAnnihilatorOfAeval_M37478
import P.VanishingOfHomogeneousSaturation_M01923
import P.ExistsComplementaryRankMinor_M82331

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
open Matrix Metric Polynomial
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {δ K K' : ℝ} {H H' A A' : E → transform_compatible n ℂ} {H₀ h_loc_10383 : transform_compatible n ℂ}
structure Inv_100 (δ K : ℝ) (H : E → transform_compatible n ℂ) (H₀ : transform_compatible n ℂ) (A : E → transform_compatible n ℂ) : Prop where
  abs_val_form_le : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) (ball 0 δ)
  norm_sq_mul_pow_le_sum_of_squares : 0 ≤ K ∧ ∀ z ∈ ball (0 : E) δ, ∀ i j, ‖H z i j‖ ≤ K
  zero : H 0 = H₀
  aev_100 : ∀ w i j, HasDerivAt (fun s : ℂ => H (s • w) i j) (A w i j) 0
theorem Inv_100.const (K0 : 0 ≤ K) (h : ∀ i j, ‖H₀ i j‖ ≤ K) : Inv_100 δ K (fun _ : E => H₀) H₀ fun _ => 0 :=
  ⟨fun _ _ => differentiableOn_const _, ⟨K0, fun _ _ => h⟩, rfl, fun _ _ _ => hasDerivAt_const _ _⟩
theorem Inv_100.mul (h : Inv_100 δ K H H₀ A) (h' : Inv_100 δ K' H' h_loc_10383 A') :
    Inv_100 δ (n * K * K') (fun z => H z * H' z) (H₀ * h_loc_10383) fun w => A w * h_loc_10383 + H₀ * A' w := by
  have K0 := h.norm_sq_mul_pow_le_sum_of_squares.1
  have K1 := h'.norm_sq_mul_pow_le_sum_of_squares.1
  refine ⟨fun i j => ?_, ⟨by positivity, fun z hz i j => ?_⟩, by rw [h.zero, h'.zero], fun w i j => ?_⟩
  · simp only [mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (h.abs_val_form_le i k).mul (h'.abs_val_form_le k j)
  · have := (norm_le_pi_norm _ i).trans (norm_mul_vec_le_card_mul K0 (h.norm_sq_mul_pow_le_sum_of_squares.2 z hz) fun k => H' z k j)
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg K1).2 fun k => h'.norm_sq_mul_pow_le_sum_of_squares.2 z hz k j) (by positivity))
  · simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun k _ => ((h.aev_100 w i k).mul (h'.aev_100 w k j)).congr_deriv ?_
    simp only [zero_smul, h.zero, h'.zero]
theorem Inv_100.mono (h : Inv_100 δ K H H₀ A) (l : K ≤ K') : Inv_100 δ K' H H₀ A :=
  ⟨h.abs_val_form_le, ⟨h.norm_sq_mul_pow_le_sum_of_squares.1.trans l, fun z hz i j => (h.norm_sq_mul_pow_le_sum_of_squares.2 z hz i j).trans l⟩, h.zero, h.aev_100⟩
def fif_100 (M : transform_compatible n ℂ) : Fin n → Fin n → ℂ := fun i j => M i j
theorem Inv_100.fderiv_block_component (h : Inv_100 δ K H H₀ A) (δ0 : 0 < δ) : DifferentiableOn ℂ (fun z => fif_100 (H z)) (ball 0 δ) ∧
    (∀ z ∈ ball (0 : E) δ, ‖fif_100 (H z) - fif_100 H₀‖ ≤ 2 * K / δ * ‖z‖) ∧ ∀ w, fderiv ℂ (fun z => fif_100 (H z)) 0 w = fif_100 (A w) := by
  have d : DifferentiableOn ℂ (fun z => fif_100 (H z)) (ball 0 δ) := differentiableOn_pi.2 fun i => differentiableOn_pi.2 (h.abs_val_form_le i)
  refine ⟨d, fun z hz => ?_, fun w => ?_⟩
  · have := filtered_section_of_local_factorization δ0 d (fun z hz => (pi_norm_le_iff_of_nonneg h.norm_sq_mul_pow_le_sum_of_squares.1).2 fun i => (pi_norm_le_iff_of_nonneg h.norm_sq_mul_pow_le_sum_of_squares.1).2 (h.norm_sq_mul_pow_le_sum_of_squares.2 z hz i)) hz
    rwa [h.zero, sub_zero] at this
  have d1 : HasDerivAt (fun s : ℂ => s • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  exact ((d.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (zero_smul ℂ w).symm).unique
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (h.aev_100 w i))
end

variable {p : ℤ[X]} {Y : ℕ} {T : ℝ}
theorem exists_polynomial_circuit_coefficients (p : ℤ[X]) : aeval (0 : ℂ) p = (p.coeff 0 : ℂ) := (coeff_zero_eq_aeval_zero' p).symm
theorem determinant_equations_of_local_bounds (p : ℤ[X]) : HasDerivAt (fun s : ℂ => aeval s p) (p.coeff 1 : ℂ) 0 :=
  (p.hasDerivAt_aeval 0).congr_deriv (by rw [exists_polynomial_circuit_coefficients, coeff_derivative]; simp)
theorem cast_rational_aeval (p : ℤ[X]) (z : ℚ) : ((aeval z p : ℚ) : ℂ) = aeval (z : ℂ) p := (aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom z p).symm
theorem exists_bounded_integer_scaled_eval (d : p.natDegree ≤ Y) (ν : ℕ) {Q : ℕ} (entry_condition : 0 < Q) : ∃ k : ℤ, (k : ℚ) = Q ^ Y * aeval ((ν : ℚ) / Q) p := by
  refine ⟨∑ i ∈ Finset.range (Y + 1), p.coeff i * (ν ^ i * Q ^ (Y - i)), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 entry_condition.ne'
  rw [Nat.add_sub_cancel_left, zsmul_eq_mul, pow_add, div_pow]
  push_cast
  field_simp
variable (h : p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem bound_mono_index {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖aeval z p‖ ≤ T := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h.1)]
  have := Finset.sum_le_card_nsmul (Finset.range (Y + 1)) (fun i => ‖p.coeff i • z ^ i‖) (Y + 1) fun i _ => by
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (by exact_mod_cast (h.2 i).trans (le_add_of_nonneg_right zero_le_one))
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, ← sq] at this
  exact (norm_sum_le _ _).trans (this.trans hT)
theorem norm_aeval_ge_half_near_zero (p0 : p.eval 0 ≠ 0) {z : ℂ} (hz : ‖z‖ < (4 * T)⁻¹) : ‖z‖ ≤ 1 ∧ 1 / 2 ≤ ‖aeval z p‖ := by
  have T1 : 1 ≤ T := (one_le_pow₀ (le_add_of_nonneg_left Y.cast_nonneg)).trans hT
  have map_zeta_ratio_inv_action : ‖z‖ < 1 := hz.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have k := filtered_section_of_local_factorization (Ψ := fun s : ℂ => aeval s p) one_pos (p.differentiable_aeval).differentiableOn
    (fun z hz => bound_mono_index h hT (mem_ball_zero_iff.1 hz).le) (mem_ball_zero_iff.2 map_zeta_ratio_inv_action)
  have shifted_commutator_sandwich_eq_zero : 1 ≤ ‖aeval (0 : ℂ) p‖ := by
    rw [exists_polynomial_circuit_coefficients, Complex.norm_intCast, coeff_zero_eq_eval_zero]; exact_mod_cast Int.one_le_abs p0
  have mul_106 := norm_sub_norm_le (aeval (0 : ℂ) p) (aeval z p)
  rw [← mul_one (4 * T)⁻¹, lt_inv_mul_iff₀ (by linarith)] at hz
  rw [sub_zero, div_one, norm_sub_rev] at k
  exact ⟨map_zeta_ratio_inv_action.le, by linarith⟩

end finite_scale_index.indexed_polynomial_row.GeometricallyPrimeLinearPresentation
