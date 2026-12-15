import Mathlib
import P.NumberFieldCoordinateConditions_M11339
import P.AuxiliaryPolynomialBoundsMono_M16718
import P.WeierstrassDerivativeIndependence_M78620
import P.EllipticDifferentialIndependence_M61465
import P.OneLeSignature_M11891

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace EllipticFunctionArithmetic.A.FiniteCombinatorics

open Metric

theorem finite_family_approximation {ι : Type} [Fintype ι] {J : ι → Type} [∀ a, Fintype (J a)]
    (c : ∀ a, ℂ → J a → ℂ) (P : ∀ a, J a → Prop) (μ : ℕ) (κ ρ r η h : ℝ) (h_loc_1633 ζ : ℂ)
    (number_field_extension_condition_17 : Finset ℂ) (mab_100 : ℂ → ℂ) (U : Set ℂ) (hρ : 0 < ρ) (hθ : 0 < exists_aeval_compatible_specialization μ κ)
    (h_loc_5398 : exists_aeval_compatible_specialization μ κ ≤ 1 / 16) (hr : 0 < r) (h_loc_20398 : r ≤ 1 / 4) (hη : 0 < η) (hh : 0 < h)
    (h_mem_499 : ∀ a α, P a α → ∀ z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ), complex_function_growth_condition μ κ ρ (fun z => c a z α) z)
    (house_zero_2 : ∀ a α, ¬ P a α → ∀ z ∈ ball h_loc_1633 (3 * ρ), c a z α = 0)
    (h_exists_1 : ∀ a, ∃ α, P a α)
    (h_arg_12290 : ∀ a α z, P a α → z ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ) → c a z α = 0 → z ∈ number_field_extension_condition_17)
    (h_arg_12886 : ∀ u, ∀ z ∈ number_field_extension_condition_17, ‖u - mab_100 u‖ ≤ ‖u - z‖)
    (hU : ∀ u ∈ U, u ∈ ball h_loc_1633 (exists_aeval_compatible_specialization μ κ * ρ / 2) ∧ mab_100 u = ζ ∧ h ≤ ‖u - ζ‖ ∧
      ‖u - ζ‖ < 2 * h ∧ ‖u - ζ‖ < exists_aeval_compatible_specialization μ κ * ρ / 2) :
    AuxiliaryPolynomialBounds c r η U (100 / sig μ ^ 2 * r⁻¹ ^ 2) := by
  have h_le_6533 := one_le_signature μ
  have hσ2 := sig_le_half μ
  set θ := exists_aeval_compatible_specialization μ κ with h_arg_9025
  have matrix_submodule_law := elliptic_differential_independence_1 ι J c c U ζ h (sig μ) r η hh h_le_6533 hr hη.le ?_ ?_ ?_
  · refine auxiliary_polynomial_bounds_mono_1 c r η matrix_submodule_law le_rfl ?_
    have h_le_7128 : r * sig μ ≤ 1 := by nlinarith
    have h_lt_251 : 0 < r * sig μ := mul_pos hr h_le_6533
    have h1 : 8 / (r * sig μ) + 2 ≤ 10 / (r * sig μ) := by
      have : 2 ≤ 2 / (r * sig μ) := by
        rw [le_div_iff₀ h_lt_251]
        linarith
      have e : 10 / (r * sig μ) = 8 / (r * sig μ) + 2 / (r * sig μ) := by ring
      linarith
    calc (8 / (r * sig μ) + 2) ^ 2 ≤ (10 / (r * sig μ)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
      _ = 100 / sig μ ^ 2 * r⁻¹ ^ 2 := by
          field_simp
          ring
  · intro u hu
    obtain ⟨-, h_loc_6260, -, h2, -⟩ := hU u hu
    rw [mem_ball, dist_eq_norm]
    exact h2
  · intro u0 hu0 a
    obtain ⟨hB, h_loc_6260, log_height_linear_family, -, hd⟩ := hU u0 hu0
    have h_le_7544 : sig μ * h ≤ h := by nlinarith
    have h_subset_19 : ball u0 h ⊆ ball h_loc_1633 (θ * ρ) := by
      intro z hz
      rw [mem_ball] at hz hB ⊢
      have := dist_triangle z u0 h_loc_1633
      linarith
    have h_subset_88 : ball h_loc_1633 (θ * ρ) ⊆ ball h_loc_1633 (3 * ρ) := ball_subset_ball (by nlinarith)
    have h_mem_1410 : u0 ∈ ball h_loc_1633 (θ * ρ) := ball_subset_ball (by nlinarith) hB
    have h_ne_zero_195 : ∀ α, P a α → ∀ z ∈ ball u0 h, c a z α ≠ 0 := by
      intro α hP z hz h0
      have h_loc_568 := h_arg_12290 a α z hP (h_subset_19 hz) h0
      have h1 := h_arg_12886 u0 z h_loc_568
      rw [h_loc_6260] at h1
      rw [mem_ball, dist_comm, dist_eq_norm] at hz
      linarith
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_pi.2 fun α => ?_
      by_cases hP : P a α
      · exact (h_mem_499 a α hP u0 h_mem_1410).2.1.mono (ball_subset_ball (by nlinarith))
      · refine (differentiableOn_const (0 : ℂ)).congr fun z hz => ?_
        exact house_zero_2 a α hP z (h_subset_88 (h_subset_19 (ball_subset_ball h_le_7544 hz)))
    · obtain ⟨α, hP⟩ := h_exists_1 a
      exact fun h0 => h_ne_zero_195 α hP u0 (mem_ball_self hh) (congrFun h0 α)
    · intro z hz
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun α => ?_
      by_cases hP : P a α
      · refine (weierstrass_derivative_independence μ κ ρ (fun z => c a z α) u0 h hρ (h_mem_499 a α hP u0 h_mem_1410) hh
          (by nlinarith) (h_ne_zero_195 α hP) z hz).trans ?_
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (c a u0) α) (by norm_num)
      · rw [house_zero_2 a α hP z (h_subset_88 (h_subset_19 (ball_subset_ball h_le_7544 hz))), norm_zero]
        positivity
  · intro u _ u0 _ a
    exact ⟨1, by simpa using mul_nonneg hη.le (norm_nonneg (c a u0))⟩

end EllipticFunctionArithmetic.A.FiniteCombinatorics
