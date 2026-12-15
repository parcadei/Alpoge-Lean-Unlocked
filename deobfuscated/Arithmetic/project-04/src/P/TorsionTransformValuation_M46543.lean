module
public import P.MapTorsionCoordinate_M89144

@[expose] public section

namespace Corollaries_1

open AbcStatement_1 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [Field L] [Algebra F L]

def torsion_transform_valuation {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ)) (κ : prime_complex_subring p →+* L) (x : Ω) (g : SL(2, ℤ)) (Λ : ℝ) :
    Prop :=
  ∀ (k : Fin 3) (a : Fin 2 → ZMod p) (β : ℕ → prime_complex_subring p), a ≠ 0 →
    fourier_expansion_condition p p (fun τ => valuation_exponent_1 k p *
      modular_torsion_coordinate k p ((g.1.map ((↑) : ℤ → ZMod p)).mulVec a) τ) (fun i => β i) →
    ∃ D₀ : ℕ, ∀ D, D₀ ≤ D → ((Λ : ℝ) : WithTop ℝ) ≤
      ν (algebraMap L Ω ((valuation_exponent_1 k p : L) * torsion_point_coordinate e k a) * x ^ p -
        ∑ i ∈ Finset.range (D + 1), algebraMap L Ω (κ (β i)) * x ^ i)

theorem torsion_transform_valuation.mono {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {Ω : Type} [Field Ω] [Algebra L Ω]
    {ν : AddValuation Ω (WithTop ℝ)} {κ : prime_complex_subring p →+* L} {x : Ω} {g : SL(2, ℤ)}
    {Λ Λ' : ℝ} (h : torsion_transform_valuation e ν κ x g Λ) (hΛ : Λ' ≤ Λ) : torsion_transform_valuation e ν κ x g Λ' := by
  intro k a β ha hβ
  obtain ⟨D₀, hD⟩ := h k a β ha hβ
  exact ⟨D₀, fun D h_loc_8654 => le_trans (WithTop.coe_le_coe.2 hΛ) (hD D h_loc_8654)⟩

end Corollaries_1
