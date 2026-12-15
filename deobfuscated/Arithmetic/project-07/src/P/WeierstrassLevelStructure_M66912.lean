module
public import P.NumberFieldBoundParameters_M94702

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

section MarkedSubalgebraFamily

variable {F : Type} [Field F] [NumberField F]

def exceptional_finite_places (M p : ℕ) (j : F) : Set (HeightOneSpectrum (𝓞 F)) :=
  {v | finite_place_order v (6 * p : F) = 0 ∧
    ((0 < -finite_place_order v j ∧ -finite_place_order v j < M) ∨ (0 < finite_place_order v j ∧ ¬ (3 : ℤ) ∣ finite_place_order v j) ∨
      (0 < finite_place_order v (j - 1728) ∧ ¬ (2 : ℤ) ∣ finite_place_order v (j - 1728)))}

variable {L : Type} [Field L] [NumberField L] [Algebra F L]

def prime_lies_over (w : HeightOneSpectrum (𝓞 L)) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  w.asIdeal.comap (algebraMap (𝓞 F) (𝓞 L)) = v.asIdeal

noncomputable def prime_ideal_index_1 (w : HeightOneSpectrum (𝓞 L)) : ℕ :=
  w.asIdeal.ramificationIdx (𝓞 F)

def IsInertiaAt_1 (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[F] L) : Prop :=
  ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (σ x - x) < 1

end MarkedSubalgebraFamily

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

open Classical in
def torsion_action_compatible {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) (σ : L ≃ₐ[F] L)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ∀ v, WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) (e v) = e (M.mulVec v)

open Classical in
def torsion_representation_subgroup {W : WeierstrassCurve F} {p : ℕ}
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    Subgroup (GL (Fin 2) (ZMod p)) :=
  Subgroup.closure {g | ∃ σ : L ≃ₐ[F] L, torsion_action_compatible e σ (g : Matrix (Fin 2) (Fin 2) (ZMod p))}

end Torsion

open Classical in
structure WeierstrassLevelStructure (F L : Type) [Field F] [Field L] [Algebra F L] (W : WeierstrassCurve F) (p : ℕ)
    (ι : L →+* ℂ) (ζ : L) where
  e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point
  emi_100 : Function.Injective e
  condition_at_zero : ∀ T, p • T = 0 → T ∈ e.range
  τ : ℍ
  lattice : ∃ Λ : PeriodPair, is_period_pair (W.map (ι.comp (algebraMap F L))) Λ ∧
    (τ : ℂ) = Λ.ω₁ / Λ.ω₂ ∧ ∀ v, v ≠ 0 → ι ((e v).xRep 0) =
      Λ.weierstrassP (((v 0).val * Λ.ω₂ - (v 1).val * Λ.ω₁) / p) - ι (algebraMap F L W.b₂) / 12
  cyclotomic : ∀ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)),
    torsion_action_compatible e σ M → σ ζ = ζ ^ M.det.val

def matrix_pair_compatible {p : ℕ} (ψ M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)) : Prop :=
  ψ * M₁ = M₂ * ψ ∨ (M₁ = M₂ ∧ ∃ c : ZMod p,
    M₁ * ((2 : ZMod p) • ψ - ψ.trace • 1) = c • (((2 : ZMod p) • ψ - ψ.trace • 1) * M₁))

def exceptional_places_1 {F : Type} [Field F] [NumberField F] (M p : ℕ) (j₁ j₂ : F) :
    Set (HeightOneSpectrum (𝓞 F)) :=
  {v | finite_place_order v (6 * p : F) = 0 ∧ -(M : ℤ) < finite_place_order v j₁ ∧ -(M : ℤ) < finite_place_order v j₂ ∧
    (local_invariant_condition_1 v j₁ ∨ local_invariant_condition_1 v j₂)}

noncomputable def prime_height_constant (p : ℕ) : ℝ := ⌊(p : ℝ) ^ (1 / 4 : ℝ) / 3⌋₊ / 3

noncomputable def weierstrass_prime_factor (p : ℕ) : ℝ := (p : ℝ) ^ (1 / 2 : ℝ) / 10

end Corollaries_1
