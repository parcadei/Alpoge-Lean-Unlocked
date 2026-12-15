module
public import P.DetMemSubfield_M99264
public import P.NormWeightedDegreeLe_M13715

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

private theorem period_domain_norm_bound {c C C' : ℝ} {D D' : ℕ} {F : polynomial_index_space_1 g}
    (h : ∀ x : complex_coordinate_domain g, period_matrix_bound_1 c (matrix_of_coordinates x.1) → ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D)
    (hC : C ≤ C') (hC' : 0 ≤ C') (hD : D ≤ D') :
    ∀ x : complex_coordinate_domain g, period_matrix_bound_1 c (matrix_of_coordinates x.1) → ‖F.1 x‖ ≤ C' * (1 + ‖x.1 none‖) ^ D' := by
  intro x hx
  have h1 : (1 : ℝ) ≤ 1 + ‖x.1 none‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hp : (0 : ℝ) ≤ (1 + ‖x.1 none‖) ^ D := by positivity
  calc ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := h x hx
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D := mul_le_mul_of_nonneg_right hC hp
    _ ≤ C' * (1 + ‖x.1 none‖) ^ D' := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hD) hC'

private theorem algebra_map_rat_apply (r : ℚ) (x : complex_coordinate_domain g) :
    (algebraMap ℚ (polynomial_index_space_1 g) r).1 x = (r : ℂ) := by
  have h : algebraMap ℚ (polynomial_index_space_1 g) = (algebraMap ℂ (polynomial_index_space_1 g)).comp (algebraMap ℚ ℂ) :=
    RingHom.ext_rat _ _
  rw [h]
  rfl

private theorem period_coordinates_of_residues (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (x : complex_coordinate_domain g) :
    (polynomial_index_of_multiset s M c).1 x = theta_multiderivative_term s (matrix_of_coordinates x.1) (fun j => ((c.1 j : ℕ) : ℝ) / M)
      fun j => ((((c.2 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  show theta_partial_derivative s M (matrix_of_coordinates x.1) 0 c = _
  unfold theta_partial_derivative
  congr 1
  funext j
  push_cast
  simp

theorem norm_le_polynomial_on_period_domain {M : ℕ} {F : polynomial_index_space_1 g} (hF : F ∈ level_polynomial_algebra g M) {c : ℝ}
    (hc : 0 < c) : ∃ (C : ℝ) (D : ℕ), ∀ x : complex_coordinate_domain g, period_matrix_bound_1 c (matrix_of_coordinates x.1) →
      ‖F.1 x‖ ≤ C * (1 + ‖x.1 none‖) ^ D := by
  unfold level_polynomial_algebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · refine ⟨‖residue_character_component M‖, 0, fun x _ => ?_⟩
      have h : (algebraMap ℂ (polynomial_index_space_1 g) (residue_character_component M)).1 x = residue_character_component M := rfl
      rw [h, pow_zero, mul_one]
    · refine ⟨1, 1, fun x _ => ?_⟩
      have h : (distinguished_polynomial_index g).1 x = x.1 none := rfl
      rw [h, pow_one, one_mul]
      linarith
    · obtain ⟨C, hC⟩ := theta_multiderivative_term_norm_bound p.1 hc
      refine ⟨C, 0, fun x hx => ?_⟩
      rw [period_coordinates_of_residues, pow_zero, mul_one]
      exact hC _ hx _ _
  | algebraMap r =>
    refine ⟨‖(r : ℂ)‖, 0, fun x _ => ?_⟩
    rw [algebra_map_rat_apply, pow_zero, mul_one]
  | add F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    have h₁' := period_domain_norm_bound h₁ (le_max_left C₁ 0) (le_max_right C₁ 0) (le_max_left D₁ D₂)
    have h₂' := period_domain_norm_bound h₂ (le_max_left C₂ 0) (le_max_right C₂ 0) (le_max_right D₁ D₂)
    refine ⟨max C₁ 0 + max C₂ 0, max D₁ D₂, fun x hx => ?_⟩
    have h : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [h, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁' x hx) (h₂' x hx))
  | mul F G _ _ hF hG =>
    obtain ⟨C₁, D₁, h₁⟩ := hF
    obtain ⟨C₂, D₂, h₂⟩ := hG
    refine ⟨C₁ * C₂, D₁ + D₂, fun x hx => ?_⟩
    have h : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [h, norm_mul, pow_add]
    calc ‖F.1 x‖ * ‖G.1 x‖ ≤ (C₁ * (1 + ‖x.1 none‖) ^ D₁) * (C₂ * (1 + ‖x.1 none‖) ^ D₂) :=
          mul_le_mul (h₁ x hx) (h₂ x hx) (norm_nonneg _) ((norm_nonneg _).trans (h₁ x hx))
      _ = C₁ * C₂ * ((1 + ‖x.1 none‖) ^ D₁ * (1 + ‖x.1 none‖) ^ D₂) := by ring

end w_arith.AbelianHeights_1
