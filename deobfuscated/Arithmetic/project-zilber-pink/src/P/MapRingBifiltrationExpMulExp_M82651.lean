import P.GradedFractionGenerators_M58596
import P.ScaledMulMemFiltration_M32929

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace finite_scale_index.fib_100
open Matrix Module finite_scale_index.L

theorem map_ring_bifiltration_exp_mul_exp : binary_cubic_value_1 := fun A _ B ρ s p i h => by
  have nn : ∀ x, 0 ≤ B x x := fun x => by
    by_cases e : x = 0
    · simp [e]
    · exact (p x e).le
  have k : ∀ (n : ℕ) x, B x x < n → ρ x = x := fun n => by
    induction n with
    | zero => exact fun x a => absurd (nn x) (by simpa using a)
    | succ n ih =>
      intro x a
      obtain ⟨y, e⟩ := h x
      by_cases z : y = 0
      · rwa [z, smul_zero, sub_eq_zero] at e
      have e1 := congrArg (fun t => B t t) e
      have e2 := nn (ρ x + x)
      have spe_100 := congrArg (fun t => B t y) e
      have finite_prime_condition_of_max_valuation_diff := i x x
      have integral_polynomial_hypothesis_of_aux_conditions := p y z
      have eval_zero_combination_eq_sq := s x (ρ x)
      simp only [map_sub, map_add, map_nsmul, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply,
        nsmul_eq_mul, Nat.cast_ofNat, Nat.cast_succ] at e1 e2 spe_100 a
      have h_loc_14860 := i x y
      rw [ih y (by omega)] at h_loc_14860
      omega
  exact fun x => k ((B x x).toNat + 1) x (by have := nn x; omega)

end finite_scale_index.fib_100
