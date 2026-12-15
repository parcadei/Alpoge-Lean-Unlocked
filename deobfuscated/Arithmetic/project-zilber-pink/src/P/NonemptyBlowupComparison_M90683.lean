module
public import P.ImageEqInf_M69161
public import P.ExistsEvalEncoding_M47615
public import P.MulVecInjectiveOfDetNeZero_M50673

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure PrimeIdealApproximation (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : adic_sequence_condition P ε
  congruent_one_pow : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (h_arg_14111 : Ideal (𝓞 L)), h_arg_14111.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_arg_14111 → h_arg_14111 ≠ 𝔓 → ε N ∈ h_arg_14111 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : subobject_family_compatible (h.A.pl P).T h.ω ε u
  hu' : subobject_family_compatible (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ prime_ideal_index L P 𝔓
  prime_ideal_data : RelativeMeasureTransfer (h.A.pl P).T h.ω P 𝔓 u (prime_ideal_index L P 𝔓)
  a : prime_ideal_data.T'.AdmissibleSubobjectAction (configuration_permutation_subgroup prime_measure_index)
  ha : ∀ (g : configuration_permutation_subgroup prime_measure_index) {κ : Type} [Fintype κ], ∀ S ∈ prime_ideal_data.T'.C κ,
    prime_ideal_data.J κ (a.app g S) = (h.A.exists_universal_polynomial_system P).app g (prime_ideal_data.J κ S)

theorem adic_sequence_one_sub {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : adic_sequence_condition P ε) :
    adic_sequence_condition P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem PrimeIdealApproximation.nonempty_blowup_comparison {P : Nat.Primes} (hP : Num_100 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_prime_20 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.PrimeIdealApproximation P 𝔓) := by
  obtain ⟨ε, hε, congruent_one_pow, hε0⟩ := exists_prime_power_separators hP 𝔓 h_prime_20
  obtain ⟨val, com_102, coordinate_pair_polynomial_1⟩ := exists_eval_encoding hP 𝔓 h_prime_20
  obtain ⟨hf, hcard⟩ := prime_ideal_residue_card (L := L) 𝔓 h_prime_20
  obtain ⟨u, hu⟩ := exists_compatible_adic_family (h.A.pl P).T h.ω (h.A.prime_condition_of_integral_family P) hε
  obtain ⟨u', hu'⟩ := exists_compatible_adic_family (h.A.pl P).T h.ω (h.A.prime_condition_of_integral_family P) (adic_sequence_one_sub hε)
  obtain ⟨prime_ideal_data, -⟩ := prime_power_membership_valuation (h.A.pl P).T h.ω (h.A.prime_condition_of_integral_family P) hε 𝔓 val com_102 coordinate_pair_polynomial_1 congruent_one_pow hε0 hu
    (prime_ideal_index L P 𝔓) hf hcard (fun p hp => Ari_102.polynomial_matrix_compatibility.rel_map_eq_padic_val_det h.A P hp)
  obtain ⟨a, ha⟩ := relative_measure_transfer_estimate (h.A.prime_condition_of_integral_family P) hε hu prime_ideal_data (h.A.exists_universal_polynomial_system P)
  exact ⟨⟨ε, hε, congruent_one_pow, hε0, u, u', hu, hu', hcard, prime_ideal_data, a, ha⟩⟩

end Ext

end com_125.Field
