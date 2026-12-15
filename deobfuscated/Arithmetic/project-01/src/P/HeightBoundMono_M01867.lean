module
public import P.ProductCoordinateBound_M66674
public import Mathlib.Computability.Ackermann

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RealPolynomialCoordinates

open NumberField Module

theorem height_bound_mono_1 {C C' : ℕ → ℕ → ℕ → ℕ} (h : uniform_log_discriminant_norm_bound C)
    (hC : ∀ g n d, C g n d ≤ C' g n d) : uniform_log_discriminant_norm_bound C' := by
  intro g n d K _ A hd hg mem_adjoint_orbit_approximation_1 S hS m hm
  refine (h g n d K A hd hg mem_adjoint_orbit_approximation_1 S hS m hm).trans (EReal.coe_le_coe_iff.mpr ?_)
  have : (C g n d : ℝ) ≤ C' g n d := by exact_mod_cast hC g n d
  linarith

def ack_add_five (r x : ℕ) : ℕ := ack r (x + 5)

def ackermann_growth_condition_1 : Prop :=
  ∀ (r : ℕ) (M₁ : ℕ → ℕ → ℕ) (C₁ : ℕ → ℕ → ℕ → ℕ → ℕ) (L₁ L₂ R : ℕ → ℕ) (N δ : ℕ → ℕ → ℕ)
    (b : ℕ → ℕ → ℝ), r ≤ 26 → (∀ g n, M₁ g n ≤ ack_add_five r (g + n)) →
    (∀ g n M d, C₁ g n M d ≤ ack_add_five r (g + n + M + d)) → (∀ g, L₁ g ≤ ack_add_five r g) →
    (∀ g, L₂ g ≤ ack_add_five r g) → (∀ g, R g ≤ ack_add_five r g) →
    (∀ g M, N g M ≤ ack_add_five r (g + M)) → (∀ g M, δ g M ≤ ack_add_five r (g + M)) →
    (∀ g M, 1 ≤ b g M * ack_add_five r (g + M)) → ∀ g n d,
      dedekind_degree_bound_of_functions (fun g n => M₁ g n * ((L₁ g * L₂ g * R g) * (L₁ g * L₂ g * R g)))
        (fun g n M d => C₁ g n M d + ⌈auxiliary_size_bound_1 N δ b g M d⌉₊) auxiliary_number_field_degree_bound
        arithmetic_degree_constant g n d ≤ ack 40 (g + n + d + 5)

theorem real_bound_of_positive_radius (hA : ackermann_growth_condition_1) {r : ℕ} {M₁ : ℕ → ℕ → ℕ}
    {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ} {L₁ L₂ R : ℕ → ℕ} {N δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (hθ : uniform_polynomial_bounds_1 M₁ C₁) (hP : scale_growth_condition_1 L₁ N) (hT : real_growth_condition L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → uniform_degree_condition_1 g M hM)
    (hD : dedekind_field_degree_bound) (hb : period_point_number_field_extension_condition) (hgen : intermediate_field_condition_98)
    (h_loc_4235 : period_point_open_set_condition) (hr : r ≤ 26) (h_arg_14422 : ∀ g n, M₁ g n ≤ ack_add_five r (g + n))
    (h_arg_1216 : ∀ g n M d, C₁ g n M d ≤ ack_add_five r (g + n + M + d))
    (h_arg_8410 : ∀ g, L₁ g ≤ ack_add_five r g) (h_arg_11396 : ∀ g, L₂ g ≤ ack_add_five r g)
    (h_loc_15100 : ∀ g, R g ≤ ack_add_five r g) (bN : ∀ g M, N g M ≤ ack_add_five r (g + M))
    (valuation_log_deriv_le_one : ∀ g M, δ g M ≤ ack_add_five r (g + M)) (map_polynomial_family_comp : ∀ g M, 1 ≤ b g M * ack_add_five r (g + M)) :
    uniform_log_discriminant_norm_bound fun g n d => ack 40 (g + n + d + 5) :=
  height_bound_mono_1 (arithmetic_parameter_bound_transfer hθ hP hT hR hC hD hb hgen h_loc_4235)
    (hA r M₁ C₁ L₁ L₂ R N δ b hr h_arg_14422 h_arg_1216 h_arg_8410 h_arg_11396 h_loc_15100 bN valuation_log_deriv_le_one map_polynomial_family_comp)

end w_arith.AbelianHeights_1.RealPolynomialCoordinates
