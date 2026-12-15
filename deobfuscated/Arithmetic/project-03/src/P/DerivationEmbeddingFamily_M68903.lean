import P.ExistsResidueSpecialization_M93374

namespace int_106

open CategoryTheory AlgebraicGeometry MonObj Polynomial
section
variable {F Ω : Type} [Field F] [Field Ω] {p : ℕ} [Fact p.Prime]

def DerivationEmbeddingFamily (e : Ω →+* PadicAlgCl p) (q : ℕ) (ψ : RingAut Ω) : Prop :=
  ∀ z, ‖e z‖ ≤ 1 → ‖e (ψ z - z ^ q)‖ < 1

def Abe_100.padic_abelian_variety_condition (A : Abe_100 F) (i : F →+* Ω) (e : Ω →+* PadicAlgCl p) (N : ℕ) : Prop :=
  ∀ ψ ∈ bou_100 (Set.range i), DerivationEmbeddingFamily e 1 ψ → ∀ P : A.TorusCoordinateRealization i, P ^ N = 1 → TranslatedFrame ψ P P

end

def eventual_padic_abelian_variety_condition : Prop :=
  ∀ (M : Equ_100) [NumberField M] (A : Abe_100 M), ∃ m : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (e : Alg_100 →+* PadicAlgCl p), m < p → ∀ N : ℕ, N.Coprime p → A.padic_abelian_variety_condition (algebraMap M Alg_100) e N

end int_106
