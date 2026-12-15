module
public import P.WeierstrassSpecializationCondition_M72964
public import P.TorsionValue_M53530

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

def weierstrass_local_bound_4 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p n s k : ℕ) [Fact p.Prime]
    (κ : (Fin 3 → ℤ) → ℤ) (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ) (e : (Fin 2 → ZMod p) →+ weierstrass_representation_space W)
    (f : (Fin 3 → ZMod p) → AlgebraicClosure F) (ζ : AlgebraicClosure F)
    (H : Subgroup SL(2, ZMod p)) (x : Fin 3 → ZMod p),
    W.Δ ≠ 0 → weierstrass_degree_bound_1 ≤ p → torsion_bound_condition_1 p n s k → modular_weight_condition_1 n κ → representation_condition ρ →
    vojta_estimate_condition (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ → torsion_basis_condition_1 W p e →
    (∀ x, ι (f x) = μ ^ k * torsion_coordinate_value κ s τ x) → ι ζ = ZMod.stdAddChar (1 : ZMod p) →
    (∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
      (∀ a, galois_action_on_points W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1)) ∧
      ∀ x, ι (σ (f x)) = tensor_action_1 ρ g (fun y => ι (f y)) x) →
    (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (g : SL(2, ZMod p)),
      (∀ a, galois_action_on_points W σ (e a) = e (a ᵥ* g.1)) → g ∈ H) →
    subgroup_function_transform ρ H (period_coordinate_value κ τ) x ≠ 0 → elliptic_prime_power_condition W p k

def weierstrass_arithmetic_condition_5 : Prop :=
  weierstrass_character_condition_1 → valuation_point_condition → modular_form_conjugation_condition → weierstrass_reduction_hypothesis_3 → weierstrass_local_bound_4

def arithmetic_curve_condition : Prop := local_weierstrass_condition_3 → weierstrass_local_bound_4 → elliptic_torsion_condition_3

end Corollaries_1
