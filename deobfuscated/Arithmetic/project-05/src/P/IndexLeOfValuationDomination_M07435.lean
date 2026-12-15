module
public import P.PolynomialSystemVanishingCondition_M40234

@[expose] public section

noncomputable section
namespace w_arith.ridout_form_condition.ValuationOperatorBounds
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

namespace polynomial_generator_condition_2

theorem index_le_of_valuation_domination {m : ℕ} {x : ℝ} (hx : x ≤ 2 * (2 * (m : ℝ))) :
    2 * ((m : ℝ) + 1) * x ≤ 8 * ((m : ℝ) + 1) ^ 2 := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2 * ((m : ℝ) + 1))
  nlinarith

end polynomial_generator_condition_2

theorem generator_condition_of_univariate_reduction : ∀ (_ : has_univariate_reduction) (_ : polynomial_system_vanishing_condition), polynomial_generator_condition_2 := by
  intro hD hI q s m l κ hm hκ p _ K _ _ _ θ r _ hr hp
  obtain ⟨P, hP0, hP⟩ := hm p K θ r (8 * (m + 1) ^ 2) hr (by nlinarith)
  obtain ⟨P₁, γ, h0, h1, hγ⟩ := hI p K m q θ r _ _ _ P hP hP0
  have h_le_479 : γ ≤ (2 * (8 * (m + 1) ^ 2 * (l + s)) : ℕ) := by
    obtain ⟨a, ha⟩ := support_nonempty.2 h0
    have := mem_iff_support_weight_le.1 (Submodule.mem_inf.1 h1).1 a ha
    rw [mem_weighted_polynomial_subspace_iff.1 hγ a ha] at this
    push_cast at this ⊢
    exact this
  obtain ⟨h, δ, log_height_linear_family, hh, hδ, h_loc_1519⟩ := hκ p hp K (Fin 2) (exponent_vector 2 (m + 1)) P₁ γ (fun _ => Nat.succ_pos m)
    (by simp) h0 hγ h_le_479
  refine ⟨h, δ, log_height_linear_family, hh, hδ, ?_⟩
  refine Submodule.span_mono ?_ (exists_filtered_derivative_representation hγ (homogeneous_transform_mem (fun _ => Nat.succ_pos m) hh) h_loc_1519)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine ⟨_, ?_, A, hA, rfl⟩
  have h_loc_11879 := hD p K m q θ r _ _ _ P₁ I h1 (by
    push_cast at hIc ⊢
    exact polynomial_generator_condition_2.index_le_of_valuation_domination hIc)
  simpa using h_loc_11879

end w_arith.ridout_form_condition.ValuationOperatorBounds
