module
public import P.IsScalarMatrix_M39924

@[expose] public section

namespace Corollaries_1.SubspaceDegree

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

def weierstrass_component {K : Type} [Field K] (k : Fin 3) (c₄ c₆ b₂ x : K) : K :=
  match k with
  | 0 => c₄ * c₆ * (x + b₂ / 12) / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 1 => c₄ ^ 2 * (x + b₂ / 12) ^ 2 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)
  | 2 => c₆ * (x + b₂ / 12) ^ 3 / ((c₄ ^ 3 - c₆ ^ 2) / 1728)

theorem map_invariant_coordinate {K K' : Type} [Field K] [Field K'] (f : K →+* K') (k : Fin 3) (c₄ c₆ b₂ x : K) :
    f (weierstrass_component k c₄ c₆ b₂ x) = weierstrass_component k (f c₄) (f c₆) (f b₂) (f x) := by
  fin_cases k <;> simp [weierstrass_component, map_div₀, map_ofNat]

variable {p : ℕ} [Fact p.Prime]

theorem modular_torsion_coordinate_zero_1 (k : Fin 3) (τ : ℍ) : modular_torsion_coordinate k p 0 τ = 0 := by
  fin_cases k <;> simp [modular_torsion_coordinate, modular_torsion_value, scaled_period_vector, PeriodPair.weierstrassP_zero]

def modular_galois_compatibility (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ k v, σ (modular_torsion_coordinate k p v τ₁) = modular_torsion_coordinate k p (S.mulVec v) τ₂

def compatible_period_conjugation (σ : ℂ ≃+* ℂ) (τ₁ τ₂ : ℍ) (S : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  σ (prime_complex_parameter p) = prime_complex_parameter p ^ S.det.val ∧ modular_galois_compatibility σ τ₁ τ₂ S

structure WeierstrassPeriodData {F : Type} [Field F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (L : Type)
    [Field L] [NumberField L] where
  ι : L →+* ℂ
  ζ : L
  τ : (F →+* L) → ℍ
  ξ : (F →+* L) → Fin 3 → (Fin 2 → ZMod p) → L
  S : (L ≃ₐ[ℚ] L) → (F →+* L) → Matrix (Fin 2) (Fin 2) (ZMod p)
  exists_galois_extension_of_solution : IsGalois ℚ L
  embeds : Nonempty (F →+* L)
  root : ι ζ = prime_complex_parameter p
  invariant : ∀ a, ι (a (W.c₄ ^ 3 / W.Δ)) = modular_discriminant (τ a)
  map_torsion_coordinate_2 : ∀ a k v, ι (ξ a k v) = modular_torsion_coordinate k p v (τ a)
  basis : ∀ a, ∃ e : (Fin 2 → ZMod p) →+ (W.map (ι.comp a)).toAffine.Point, Function.Injective e ∧
    (∀ T, p • T = 0 → T ∈ e.range) ∧ ∀ k v, v ≠ 0 →
      modular_torsion_coordinate k p v (τ a) = weierstrass_component k (ι (a W.c₄)) (ι (a W.c₆)) (ι (a W.b₂)) ((e v).xRep 0)
  conj : ∀ (s : L ≃ₐ[ℚ] L) a, ∃ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι (s x)) ∧
    compatible_period_conjugation σ (τ a) (τ ((s : L →+* L).comp a)) (S s a)

end Corollaries_1.SubspaceDegree
