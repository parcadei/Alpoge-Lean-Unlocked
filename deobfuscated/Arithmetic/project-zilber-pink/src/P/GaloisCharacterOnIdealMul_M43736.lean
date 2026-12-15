import Mathlib
import P.CubicSplittingHeightData_M33870
import P.FrobeniusScalingOfPowMemSubring_M96595

namespace Deduction_1

namespace two_operator_vanishing_principle

open NumberField NumberField.InfinitePlace

noncomputable section

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

theorem galois_character_top (ψ : Gal(M/K) →* ℂˣ) : galois_character_on_ideal K M ψ ⊤ = 1 := by
  unfold galois_character_on_ideal
  rw [← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero,
    Multiset.prod_zero]

theorem galois_character_on_ideal_mul (ψ : Gal(M/K) →* ℂˣ) {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (blo_104 : J ≠ ⊥) :
    galois_character_on_ideal K M ψ (I * J) = galois_character_on_ideal K M ψ I * galois_character_on_ideal K M ψ J := by
  unfold galois_character_on_ideal
  rw [UniqueFactorizationMonoid.normalizedFactors_mul (by simpa using hI) (by simpa using blo_104),
    Multiset.map_add, Multiset.prod_add]

theorem ideal_character_eq_frobenius (ψ : Gal(M/K) →* ℂˣ) {p : Ideal (𝓞 K)} (hp : p.IsMaximal)
    (hp0 : p ≠ ⊥) : galois_character_on_ideal K M ψ p = ψ (frobenius_scaling_of_pow_mem_subring K M p) := by
  unfold galois_character_on_ideal
  have hirr : Irreducible p := (Ideal.prime_of_isPrime hp0 hp.isPrime).irreducible
  rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hirr, normalize_eq,
    Multiset.map_singleton, Multiset.prod_singleton]

theorem norm_galois_character_ideal (ψ : Gal(M/K) →* ℂˣ) (I : Ideal (𝓞 K)) : ‖galois_character_on_ideal K M ψ I‖ = 1 := by
  have hg : ∀ g : Gal(M/K), ‖(ψ g : ℂ)‖ = 1 := by
    intro g
    have ten_101 : (ψ g : ℂ) ^ Nat.card Gal(M/K) = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one', map_one, Units.val_one]
    exact Complex.norm_eq_one_of_pow_eq_one ten_101 Nat.card_pos.ne'
  unfold galois_character_on_ideal
  induction UniqueFactorizationMonoid.normalizedFactors I using Multiset.induction_on with
  | empty => simp
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, ih, hg, mul_one]

end

end two_operator_vanishing_principle

end Deduction_1
