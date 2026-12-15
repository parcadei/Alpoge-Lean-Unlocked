module
public import P.SubgroupFunctionTransform_M03204

@[expose] public section

namespace Corollaries_1

open Real UpperHalfPlane

def modular_residue_near_orthogonality : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ), weierstrass_degree_bound_1 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im →
      (∀ c : ZMod 48, 0 < ∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) ∧
      ∀ c c' : ZMod 48, c ≠ c' →
        ‖∑ x : ZMod p, modular_residue_value c τ x * (starRingEnd ℂ) (modular_residue_value c' τ x)‖ ≤
          (p : ℝ)⁻¹ * √(∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖modular_residue_value c' τ x‖ ^ 2)

def modular_residue_correlation_bound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (τ : ℍ) (a : ZMod p), weierstrass_degree_bound_1 ≤ p → τ ∈ ModularGroup.fd →
    log p ^ 20 ≤ τ.im → a ≠ 1 → a ≠ -1 → (∃ n ∈ Finset.Icc 1 5, a ^ n = 1 ∨ a ^ n = -1) →
      ∀ c c' : ZMod 48, c ≠ 0 →
        ∑ x : ZMod p, ‖modular_residue_value c τ (a * x)‖ * ‖modular_residue_value c' τ x‖ ≤
          (log p)⁻¹ * √(∑ x : ZMod p, ‖modular_residue_value c τ x‖ ^ 2) *
            √(∑ x : ZMod p, ‖modular_residue_value c' τ x‖ ^ 2)

def modular_prime_condition_3 : Prop :=
  weierstrass_reduction_condition → modular_residue_near_orthogonality → modular_residue_correlation_bound → local_weierstrass_condition

end Corollaries_1
