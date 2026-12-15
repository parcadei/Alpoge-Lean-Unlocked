module
public import P.NumberFieldPrimeCondition_M78240
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

noncomputable section
namespace CountingFields_1.InvariantPolynomialCorrespondence
open NumberField Module IsDedekindDomain

open Classical in
def automorphism_index (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L] (σ : L ≃ₐ[ℚ] L) : ℕ :=
  (Multiset.map (· - 1) (Equiv.Perm.cycleType (α := K →ₐ[ℚ] L) (AlgEquiv.arrowCongr AlgEquiv.refl σ))).sum

def prime_stabilizer_condition {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) (σ : L ≃ₐ[ℚ] L) : Prop :=
  ∀ x : 𝓞 L, w.valuation L (σ x - x) < 1

def number_field_element_bound {K : Type} [Field K] [NumberField K] (m l : ℕ) (z : K) : Prop :=
  ∀ w : HeightOneSpectrum (𝓞 K), (m : 𝓞 K) ∉ w.asIdeal → ∃ y : K, w.valuation K z = w.valuation K y ^ l

def discriminant_dvd_rank_power : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ), 0 < m →
  (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) → discr K ∣ (m : ℤ) ^ finrank ℚ K ^ 2

def adic_valuation_condition_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ), Nonempty (K →ₐ[ℚ] L) → p.Prime → (p : 𝓞 L) ∈ w.asIdeal →
    (p : ℤ) ∣ discr K → ∃ σ, prime_stabilizer_condition w σ ∧ automorphism_index K σ ≠ 0

def adic_valuation_bound_1 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [IsGalois ℚ L]
  (w : HeightOneSpectrum (𝓞 L)) (p : ℕ) (σ : L ≃ₐ[ℚ] L), p.Prime → (p : 𝓞 L) ∈ w.asIdeal → prime_stabilizer_condition w σ →
    (p : ℤ) ^ automorphism_index K σ ∣ discr K

def exists_index_pow_dvd_discr : Prop := ∀ (K : Subfields_1) (p : ℕ), p.Prime → (p : ℤ) ∣ discr K.1 →
  ∃ σ, index K σ ≠ 0 ∧ (p : ℤ) ^ index K σ ∣ discr K.1

def radical_discriminant_support : Prop := ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  (m l p : ℕ) (z : K) (θ : M), z ≠ 0 → θ ^ l = algebraMap K M z → IntermediateField.adjoin K {θ} = ⊤ →
    number_field_element_bound m l z → p.Prime → (p : ℤ) ∣ discr M → p ∣ l * m ∨ (p : ℤ) ∣ discr K

def radical_class_card_bound : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]
  [Fintype ι] (l : ℕ) (θ : ι → M), 0 < l → (∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range) →
    (∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) → Fintype.card ι ≤ l ^ finrank K M

def power_class_count_bound : Prop := ∀ d l : ℕ, 0 < l → ∀ ε > (0 : ℝ), ∃ C : ℝ, ∀ (K ι : Type) [Field K] [NumberField K]
  [Fintype ι] (m : ℕ) (z : ι → K), finrank ℚ K = d → 0 < m → (∀ p : ℕ, p.Prime → (p : ℤ) ∣ discr K → p ∣ m) →
    (∀ i, z i ≠ 0 ∧ number_field_element_bound m l (z i)) → (∀ i j, (∃ y : K, z i = z j * y ^ l) → i = j) →
    (Fintype.card ι : ℝ) ≤ C * (m : ℝ) ^ ε

def has_adic_valuation : Prop := discriminant_dvd_rank_power → number_field_prime_condition_65 → class_group_field_condition
def adic_valuation_condition_2 : Prop := class_group_field_condition → class_group_field_condition_1 ∧ number_field_count_bound
def adic_valuation_condition : Prop := adic_valuation_condition_1 → adic_valuation_bound_1 → exists_index_pow_dvd_discr
def adic_estimate_reduction : Prop := exists_index_pow_dvd_discr → class_group_field_condition → class_group_bound_condition
def adic_valuation_criterion : Prop := radical_discriminant_support → radical_class_card_bound → class_group_field_condition → power_class_count_bound
def adic_power_class_reduction : Prop := power_class_count_bound → class_field_condition

theorem arithmetic_growth_of_auxiliary_bounds (core : number_field_prime_condition_65) (dvd : discriminant_dvd_rank_power) (mat_109 : adic_valuation_condition_1) (le : adic_valuation_bound_1) (root : radical_discriminant_support)
    (roots : radical_class_card_bound) (aeval_unramified_of_derivations_eq_zero : has_adic_valuation) (multiplicity : adic_valuation_condition_2) (index : adic_valuation_condition)
    (h_arg_7871 : adic_estimate_reduction) (classes : adic_valuation_criterion) (torsion : adic_power_class_reduction) :
    class_group_field_condition ∧ class_group_field_condition_1 ∧ number_field_count_bound ∧ class_group_bound_condition ∧ class_field_condition :=
  have h := aeval_unramified_of_derivations_eq_zero dvd core
  ⟨h, (multiplicity h).1, (multiplicity h).2, h_arg_7871 (index mat_109 le) h, torsion (classes root roots h)⟩

end CountingFields_1.InvariantPolynomialCorrespondence
