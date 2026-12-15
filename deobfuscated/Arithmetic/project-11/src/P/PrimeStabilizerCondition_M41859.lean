import P.NumberFieldPrimeCondition_M78240
import Mathlib.RingTheory.DedekindDomain.AdicValuation

section

noncomputable section
namespace ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
open CountingFields_1 NumberField Module IsDedekindDomain

open Classical in
def automorphism_index (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
    (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L)
      (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def prime_stabilizer_condition {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def number_field_element_bound {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z =
      w.valuation K y ^ l

def discriminant_dvd_rank_power : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def adic_valuation_condition_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, prime_stabilizer_condition w σ ∧ automorphism_index K σ ≠ 0

def adic_valuation_bound_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    prime_stabilizer_condition w σ → (p : ℤ) ^ automorphism_index K σ ∣ discr K

def exists_index_pow_dvd_discr : Prop := ∀ (K : Subfields_1) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def radical_discriminant_support : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M]
    [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z →
    IntermediateField.adjoin K {θ} = ⊤ → number_field_element_bound m l z → p.Prime → (p : ℤ) ∣ discr M →
        p ∣ l * m ∨ (p : ℤ) ∣ discr K

def radical_class_card_bound : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M]
    [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def adic_valuation_condition : Prop := adic_valuation_condition_1 → adic_valuation_bound_1 → exists_index_pow_dvd_discr

end ExplicitBounds_1.NumberFieldIdeals_1.ArithmeticModel
