import Mathlib

noncomputable section
namespace w_arith.AbelianHeights_1.WeierstrassModelHeights
open Function

abbrev field_extension_type (k : Type) [Field k] : Type := AlgebraicClosure (RatFunc k)

def exists_complex_lattice_realization (k : Type) [Field k] : field_extension_type k := algebraMap (RatFunc k) (field_extension_type k) RatFunc.X

variable {k : Type} [Field k]

abbrev finite_place_subring (u : field_extension_type k) : Subalgebra (Algebra.adjoin k {u}) (field_extension_type k) :=
  integralClosure (Algebra.adjoin k {u}) (field_extension_type k)

def pointwise_stabilizer_1 (s : Set (field_extension_type k)) : Subgroup (field_extension_type k ≃ₐ[k] field_extension_type k) :=
  fixingSubgroup _ (insert (exists_complex_lattice_realization k) s ∪ {x | IsAlgebraic k x})

def congruent_mod_valuation {Ω : Type} [Field Ω] (O : ValuationSubring Ω) (σ τ : Ω → Ω) : Prop :=
  ∀ x ∈ O, σ x ∈ O ∧ τ x ∈ O ∧ σ x - τ x ∈ O.nonunits

def valuation_subfield_element_condition {s : Set (field_extension_type k)} {M : Type} [Group M] (χ : pointwise_stabilizer_1 s →* M) : Prop :=
  (∃ s' : Set (field_extension_type k), s'.Finite ∧ ∀ σ, (∀ x ∈ s', σ.1 x = x) → χ σ = 1) ∧
    ∀ σ (O : ValuationSubring (field_extension_type k)), (∀ c, algebraMap k _ c ∈ O) → congruent_mod_valuation O σ.1 id → χ σ = 1

def valuation_descent_condition : Prop := ∀ (E K : Type) [Field E] [Field K] [Algebra E K], Algebra.EssFiniteType E K →
  (∀ s : K →ₐ[E] DualNumber K, (∀ x, (s x).fst = x) → ∀ x, (s x).snd = 0) → Algebra.IsAlgebraic E K

def ramification_subgroup_condition : Prop := ∀ (R K Ω : Type) [CommRing R] [Field K] [Field Ω] [IsAlgClosed Ω] (j : R →+* K)
  (f : R →+* Ω), Injective j → ∃ (O : ValuationSubring K) (e : O →+* Ω) (h : ∀ a, j a ∈ O), ∀ a, e ⟨j a, h a⟩ = f a

def intermediate_valuation_extension_condition : Prop := ∀ (k R K : Type) [Field k] [CommRing R] [Field K] [Algebra k R] [Algebra k K]
  [Algebra R K] [IsScalarTower k R K] [IsFractionRing R K] (g : R →ₐ[k] K), Algebra.EssFiniteType k K →
    Algebra.IsAlgebraic (IntermediateField.adjoin k (Set.range g)) K → Injective g

def TorsionPhasePermutation : Prop := ∀ (L Ω F : Type) [Field L] [Field Ω] [Algebra L Ω] [IsGalois L Ω] [Field F] (S : Subring Ω)
  (h : ∀ (σ : Ω ≃ₐ[L] Ω), ∀ x ∈ S, σ x ∈ S) (e e' : S →+* F), (∀ (x : S) (c : L), x = algebraMap L Ω c → e x = e' x) →
    ∃ σ : Ω ≃ₐ[L] Ω, ∀ x : S, e' x = e ⟨σ x, h σ x x.2⟩

def valuation_subring_localization_spec : Prop := ∀ (k : Type) [Field k] (u : field_extension_type k) (P : Ideal (finite_place_subring u)),
  u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹ → P.IsMaximal → (∀ x : finite_place_subring u, ∃ c : finite_place_subring u, IsAlgebraic k c.1 ∧ x - c ∈ P) ∧
    ∃ O : ValuationSubring (field_extension_type k), (∀ x, x ∈ O ↔ ∃ a b : finite_place_subring u, b ∉ P ∧ x * b = a) ∧
      ∀ x : finite_place_subring u, x.1 ∈ O.nonunits ↔ x ∈ P

def absolute_value_valuation_compatibility_1 : Prop := ∀ (k : Type) [Field k] (y : field_extension_type k), y ∈ finite_place_subring (exists_complex_lattice_realization k) → y ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹ →
  IsAlgebraic k y

def finite_counting_condition_1 : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (field_extension_type k))
  (χ : pointwise_stabilizer_1 s →* Multiplicative (ZMod p)) (u : field_extension_type k), u = exists_complex_lattice_realization k ∨ u = (exists_complex_lattice_realization k)⁻¹ → valuation_subfield_element_condition χ →
    ∃ y ∈ finite_place_subring u, ∀ σ : pointwise_stabilizer_1 s, σ.1 y - y = ((χ σ).toAdd.val : ℕ)

def fixed_difference_frobenius_decomposition : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (field_extension_type k)), s.Finite →
  ∃ v : Finset (field_extension_type k), ∀ y ∈ finite_place_subring (exists_complex_lattice_realization k), ∀ y' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹,
    (∀ σ ∈ pointwise_stabilizer_1 s, σ (y - y') = y - y') → ∃ i : ℕ, ∃ a ∈ finite_place_subring (exists_complex_lattice_realization k), ∃ a' ∈ finite_place_subring (exists_complex_lattice_realization k)⁻¹,
      (∀ σ ∈ pointwise_stabilizer_1 s, σ a = a) ∧
        (y - y') ^ p ^ i - a - a' ∈ Submodule.span (algebraicClosure k (field_extension_type k)) (v : Set (field_extension_type k))

def intermediate_valuation_restriction_condition : Prop := ∀ (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : Set (field_extension_type k)), s.Finite →
  ∃ r : ℕ, ∀ (M : Type) [CommGroup M] (χ : pointwise_stabilizer_1 s →* M), (∀ σ, χ σ ^ p = 1) → valuation_subfield_element_condition χ →
    (Set.range χ).encard ≤ r

def intermediate_valuation_lifting_condition : Prop := ∀ (k : Type) [Field k] [Fintype k] (s : Set (field_extension_type k)) (N : ℕ), s.Finite →
  ∃ (m : ℕ) (a : Fin N → field_extension_type k) (O : Fin N → ValuationSubring (field_extension_type k))
    (φ : Fin N → field_extension_type k ≃ₐ[k] field_extension_type k), 0 < m ∧ Injective a ∧ ∀ i, IsAlgebraic k (a i) ∧
      (∀ y ∈ finite_place_subring (exists_complex_lattice_realization k), y ∈ O i) ∧ exists_complex_lattice_realization k - a i ∈ (O i).nonunits ∧ (∀ x ∈ insert (exists_complex_lattice_realization k) s, φ i x = x) ∧
        congruent_mod_valuation (O i) (φ i) (· ^ Fintype.card k ^ m)

def valuation_stabilizer_condition : Prop := TorsionPhasePermutation → valuation_subring_localization_spec → finite_counting_condition_1
def valuation_extension_condition_203 : Prop := absolute_value_valuation_compatibility_1 → finite_counting_condition_1 → fixed_difference_frobenius_decomposition → intermediate_valuation_restriction_condition
def intermediate_field_condition_25 : Prop := TorsionPhasePermutation → valuation_subring_localization_spec → intermediate_valuation_lifting_condition

end w_arith.AbelianHeights_1.WeierstrassModelHeights
