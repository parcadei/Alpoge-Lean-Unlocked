module
public import P.WeierstrassLevelStructure_M66912
public import P.ModularTorsionCoordinate_M25666

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical NNReal

noncomputable def upper_half_plane_point (c : ℕ) : ℍ :=
  if c = 0 then UpperHalfPlane.mk (-1 / 2 + ((√3 / 2 : ℝ) : ℂ) * Complex.I) (by simp)
  else UpperHalfPlane.I

def ternary_index (c : ℕ) : Fin 3 := if c = 0 then 2 else 1

def extends_prime_valuation {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (K : Subfield ℂ) (hK : ∀ x : L, ι x ∈ K) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ x : L, x ≠ 0 → v' ⟨ι x, hK x⟩ = (2 : ℝ≥0) ^ (-finite_place_order w x)

def complex_subfield_parameter_condition (K : Subfield ℂ) (p c : ℕ) : Prop :=
  ∀ (γ : SL(2, ℤ)) (k : Fin 3) (a b : Fin 2 → ZMod p),
    modular_torsion_coordinate k p a (γ • upper_half_plane_point c) ∈ K ∧ residue_pair_modular_value p a b (γ • upper_half_plane_point c) ∈ K

def modular_point_valuation_condition {L : Type} [Field L] [NumberField L] (ι : L →+* ℂ) (w : HeightOneSpectrum (𝓞 L))
    (p : ℕ) (k : Fin 3) (τ τ₀ : ℍ) (g : SL(2, ℤ)) (K : Subfield ℂ) (v' : Valuation K ℝ≥0) : Prop :=
  ∀ a : Fin 2 → ZMod p, a ≠ 0 → ∃ (h₁ : modular_torsion_coordinate k p a τ ∈ K) (h₂ : modular_torsion_coordinate k p a (g • τ₀) ∈ K),
    v' ⟨_, h₂⟩ ≤ 1 ∧ v' (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1

end Corollaries_1
