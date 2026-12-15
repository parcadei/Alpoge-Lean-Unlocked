module

public import P.FinitePlaceAutomorphismCondition_M58662
public import P.InducedFunctionCondition_M41277
public import P.IdealCharacterData_M79029
public import P.DirichletSeriesCondition_M84816
public import P.ExistsAevalCompatibleSpecialization_M98670
public import P.GaloisPrimeWeight_M29208
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

def ideal_galois_pairs (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : Set (Ideal (𝓞 L) × Gal(L/K)) :=
  {x | x.1.IsPrime ∧ x.1.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal ∧
    ∀ y : 𝓞 L, x.2 • y - y ^ (Nat.card (𝓞 K ⧸ v.asIdeal) ^ j) ∈ x.1}

def frobenius_power_value (φ : Gal(L/K) → ℂ) (v : HeightOneSpectrum (𝓞 K)) (j : ℕ) : ℂ :=
  (∑ᶠ x ∈ ideal_galois_pairs (L := L) v j, φ x.2) / ((ideal_galois_pairs (L := L) v j).ncard : ℂ)

def prime_power_term (φ : Gal(L/K) → ℂ) (s : ℂ) (vj : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  frobenius_power_value φ vj.1 (vj.2 + 1) * (Ideal.absNorm vj.1.asIdeal : ℂ) ^ (-(((vj.2 : ℂ) + 1) * s)) /
    ((vj.2 : ℂ) + 1)

def galois_series (φ : Gal(L/K) → ℂ) (s : ℂ) : ℂ :=
  ∑' vj, prime_power_term φ s vj

def cyclotomic_galois_character {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (g : Gal(L/K)) : ℂ :=
  LinearMap.trace ℂ V (ρ g)

variable (K L) in
def distinguished_galois_subgroup : Subgroup Gal(L/ℚ) where
  carrier := {σ | ∀ x : K, σ (algebraMap K L x) = algebraMap K L x}
  mul_mem' {a b} ha hb x := by
    change a (b (algebraMap K L x)) = _
    rw [hb x, ha x]
  one_mem' x := rfl
  inv_mem' {a} ha x := by
    change a.symm (algebraMap K L x) = _
    conv_lhs => rw [← ha x]
    exact a.symm_apply_apply _

def distinguished_automorphism (h : distinguished_galois_subgroup K L) : Gal(L/K) :=
  AlgEquiv.ofRingEquiv (f := (h : Gal(L/ℚ)).toRingEquiv) h.2

def distinguished_subgroup_inclusion : distinguished_galois_subgroup K L →* Gal(L/K) where
  toFun := distinguished_automorphism
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

def restrict_galois_character_1 (ψ : Gal(L/K) →* ℂˣ) : distinguished_galois_subgroup K L →* ℂˣ :=
  ψ.comp distinguished_subgroup_inclusion

open scoped Classical in
def is_compatible_ideal_character [IsGalois K L] (ψ : Gal(L/K) →* ℂˣ) (c : IdealCharacterData K) : Prop :=
  ∀ (Q : Ideal (𝓞 L)) [Q.IsMaximal] (σ : Gal(L/K)), IsArithFrobAt (𝓞 K) σ Q →
    c.toFun (Q.under (𝓞 K)) = if ∀ g ∈ Q.inertia Gal(L/K), ψ g = 1 then (ψ σ : ℂ) else 0

def galois_character_matches_ideal_character (ψ : Gal(L/K) →* ℂˣ) (c : IdealCharacterData K) : Prop :=
  ∀ (v : {v : InfinitePlace K // v.IsReal}) (φ : L →+* ℂ) (τ : Gal(L/K)),
    φ.comp (algebraMap K L) = v.1.embedding → ComplexEmbedding.IsConj φ τ →
      (v ∈ c.real_places ↔ ψ τ ≠ 1)

def subgroup_character_sum (φ : Gal(L/K) → ℂ) (h : distinguished_galois_subgroup K L) : ℂ :=
  φ (distinguished_automorphism h)

def galois_series_1 [IsGalois ℚ L] (σ : Gal(L/ℚ)) (s : ℂ) : ℂ :=
  ∑' pj, dirichlet_term (com_125.galois_prime_weight L) σ s pj

end

end ExtendedRiemannHypothesis_1
