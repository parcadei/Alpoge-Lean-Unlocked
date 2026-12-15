import Mathlib
import P.IntegralDifferentialTensorLattice_M98769
import P.BlockMatrixModel_M18300
import P.FiniteMiddleOfExact_M68975

namespace Deduction_1

namespace two_operator_vanishing_principle

namespace FiniteGroupCounting_1

variable {A : Type*} [AddCommGroup A]

private lemma differential_tensor_level_bound {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B) (h_loc_16842 : AddMonoid.End C) (n : ℕ)
    (hA : endomorphism_level_condition σA n) (hB : endomorphism_level_condition h_loc_21290 n) (hC : endomorphism_level_condition h_loc_16842 n)
    (f₀ : integral_differential_tensor_lattice σA n →+ integral_differential_tensor_lattice h_loc_21290 n) (f₁ : integral_differential_tensor_lattice h_loc_21290 n →+ integral_differential_tensor_lattice h_loc_16842 n) (f₂ : integral_differential_tensor_lattice h_loc_16842 n →+ iterate_fixed_points σA n)
    (f₃ : iterate_fixed_points σA n →+ iterate_fixed_points h_loc_21290 n) (f₄ : iterate_fixed_points h_loc_21290 n →+ iterate_fixed_points h_loc_16842 n) (f₅ : iterate_fixed_points h_loc_16842 n →+ integral_differential_tensor_lattice σA n)
    (e₀ : Function.Exact f₀ f₁) (e₁ : Function.Exact f₁ f₂) (e₂ : Function.Exact f₂ f₃)
    (e₃ : Function.Exact f₃ f₄) (e₄ : Function.Exact f₄ f₅) (e₅ : Function.Exact f₅ f₀) :
    endomorphism_coefficient h_loc_21290 n = endomorphism_coefficient σA n * endomorphism_coefficient h_loc_16842 n := by
  have := hA.1; have := hA.2; have := hB.1; have := hB.2; have := hC.1; have := hC.2
  have key := finite_additive_group_comparison f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅
  have p1 : (0 : ℚ) < Nat.card (iterate_fixed_points σA n) := by exact_mod_cast Nat.card_pos
  have p2 : (0 : ℚ) < Nat.card (iterate_fixed_points h_loc_21290 n) := by exact_mod_cast Nat.card_pos
  have projection_eq_of_bracket_eq_zero : (0 : ℚ) < Nat.card (iterate_fixed_points h_loc_16842 n) := by exact_mod_cast Nat.card_pos
  have h_loc_7304 : (Nat.card (integral_differential_tensor_lattice σA n) : ℚ) * Nat.card (integral_differential_tensor_lattice h_loc_16842 n) * Nat.card (iterate_fixed_points h_loc_21290 n) =
      (Nat.card (integral_differential_tensor_lattice h_loc_21290 n) : ℚ) * Nat.card (iterate_fixed_points σA n) * Nat.card (iterate_fixed_points h_loc_16842 n) := by
    exact_mod_cast key
  unfold endomorphism_coefficient
  rw [div_mul_div_comm, div_eq_div_iff p2.ne' (mul_pos p1 projection_eq_of_bracket_eq_zero).ne']
  linear_combination -h_loc_7304

theorem add_hom_exact_sequence_bound {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (σA : AddMonoid.End A) (h_loc_21290 : AddMonoid.End B) (h_loc_16842 : AddMonoid.End C) (n : ℕ)
    (f : A →+ B) (g : B →+ C) (hf : Function.Injective f) (hg : Function.Surjective g)
    (hfg : Function.Exact f g) (hfσ : ∀ a, f (σA a) = h_loc_21290 (f a)) (h_loc_12568 : ∀ b, g (h_loc_21290 b) = h_loc_16842 (g b))
    (hA : σA ^ n = 1) (hB : h_loc_21290 ^ n = 1) (hC : h_loc_16842 ^ n = 1) :
    (endomorphism_level_condition σA n → endomorphism_level_condition h_loc_16842 n → endomorphism_level_condition h_loc_21290 n ∧ endomorphism_coefficient h_loc_21290 n = endomorphism_coefficient σA n * endomorphism_coefficient h_loc_16842 n) ∧
    (endomorphism_level_condition σA n → endomorphism_level_condition h_loc_21290 n → endomorphism_level_condition h_loc_16842 n ∧ endomorphism_coefficient h_loc_21290 n = endomorphism_coefficient σA n * endomorphism_coefficient h_loc_16842 n) ∧
    (endomorphism_level_condition h_loc_21290 n → endomorphism_level_condition h_loc_16842 n → endomorphism_level_condition σA n ∧ endomorphism_coefficient h_loc_21290 n = endomorphism_coefficient σA n * endomorphism_coefficient h_loc_16842 n) := by
  obtain ⟨f₀, f₁, f₂, f₃, f₄, f₅, e₀, e₁, e₂, e₃, e₄, e₅⟩ :=
    exact_sequence_endomorphism_pow σA h_loc_21290 h_loc_16842 n f g hf hg hfg hfσ h_loc_12568 hA hB hC
  refine ⟨fun a c => ?_, fun a b => ?_, fun b c => ?_⟩
  · have := a.1; have := a.2; have := c.1; have := c.2
    have hb : endomorphism_level_condition h_loc_21290 n := ⟨finite_middle_of_exact f₀ f₁ e₀, finite_middle_of_exact f₃ f₄ e₃⟩
    exact ⟨hb, differential_tensor_level_bound σA h_loc_21290 h_loc_16842 n a hb c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := a.1; have := a.2; have := b.1; have := b.2
    have hc : endomorphism_level_condition h_loc_16842 n := ⟨finite_middle_of_exact f₁ f₂ e₁, finite_middle_of_exact f₄ f₅ e₄⟩
    exact ⟨hc, differential_tensor_level_bound σA h_loc_21290 h_loc_16842 n a b hc f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩
  · have := b.1; have := b.2; have := c.1; have := c.2
    have ha : endomorphism_level_condition σA n := ⟨finite_middle_of_exact f₅ f₀ e₅, finite_middle_of_exact f₂ f₃ e₂⟩
    exact ⟨ha, differential_tensor_level_bound σA h_loc_21290 h_loc_16842 n ha b c f₀ f₁ f₂ f₃ f₄ f₅ e₀ e₁ e₂ e₃ e₄ e₅⟩

end FiniteGroupCounting_1

end two_operator_vanishing_principle

end Deduction_1
