module
public import P.ProjectiveKobayashiChain_M22455
public import P.DistLeOfRareResidueError_M33057
public import P.MemIdealPowIffLeValuation_M06013
public import P.AbsNormEqPrimeAndUnramified_M44806
public import P.BoundOfGaloisAction_M48304

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open scoped NumberField BigOperators
noncomputable section
namespace com_125.Field.Quantitative_1.GaloisFamily
open com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem exists_bounded_integers (w : FlatUltrafilterModel L) (p₀ : PadicComplexValuation L) (hs : (p₀.1.P : ℕ) ∈ com_125.exceptional_primes L) (R : ℕ) (hR : 0 < R)
    (τ₀ τ₁ : L ≃ₐ[ℚ] L) :
    ∃ π : ℕ → 𝓞 L, (∀ k, NumberField.house (π k : L) ≤ w.extension_set_of_finset ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ∧
      (∀ k < R, p₀.1.ι (galois_word R τ₀ τ₁ (R - 1 - k) • π k) = 0) ∧
      ∀ e : ℕ, 1 ≤ e → Ideal.absNorm (Ideal.span {∑ k ∈ Finset.range R,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
        (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R}) ≤ (p₀.1.P : ℕ) ^ R := by
  classical
  let 𝔮 : (L ≃ₐ[ℚ] L) → Ideal (𝓞 L) := fun σ =>
    Ideal.comap (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) (RingHom.ker p₀.1.ι)
  have hmem : ∀ σ x, x ∈ 𝔮 σ ↔ p₀.1.ι (σ • x) = 0 := fun _ _ => Iff.rfl
  have hprime : ∀ σ, (𝔮 σ).IsPrime := fun σ => by
    haveI := RingHom.ker_isPrime p₀.1.ι
    exact Ideal.comap_isPrime _ _
  have hq : ∀ σ, ((p₀.1.P : ℕ) : 𝓞 L) ∈ 𝔮 σ := fun σ => by
    show _ ∈ Ideal.comap _ _
    rw [Ideal.mem_comap, map_natCast]
    exact prime_mem_ker _
  have over_object : ∀ σ, 𝔮 σ ∈ (Ideal.span {(((p₀.1.P : ℕ) : ℤ))}).primesOver (𝓞 L) := fun σ => by
    refine ⟨hprime σ, ⟨?_⟩⟩
    refine (prime_span_is_maximal p₀.1.P.2).eq_of_le ?_ ?_
    · haveI := hprime σ
      exact Ideal.IsPrime.ne_top inferInstance
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      show _ ∈ Ideal.comap _ _
      rw [Ideal.mem_comap, map_natCast]
      exact hq σ
  have hnorm : ∀ σ, Ideal.absNorm (𝔮 σ) = (p₀.1.P : ℕ) := fun σ =>
    (abs_norm_eq_prime_and_unramified hs (over_object σ)).1
  obtain ⟨a, ha, polynomial_differentiation, hao, h_loc_16679⟩ :=
    com_125.Field.IntegralBasisPrimeParameters.exists_isolated_uniformizer (w.radial_contraction.bound_of_galois_action 1) p₀.1.P (𝔮 τ₀) (hprime τ₀) (hq τ₀)
  obtain ⟨b, hb, hb2, hbo, h_loc_13085⟩ :=
    com_125.Field.IntegralBasisPrimeParameters.exists_isolated_uniformizer (w.radial_contraction.bound_of_galois_action 1) p₀.1.P (𝔮 τ₁) (hprime τ₁) (hq τ₁)
  refine ⟨fun k => if k = 0 then a else b, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split_ifs
    exacts [h_loc_16679, h_loc_13085]
  · intro k hk
    by_cases h0 : k = 0
    · have hl : galois_word R τ₀ τ₁ (R - 1 - k) = τ₀ := by
        unfold galois_word
        rw [if_pos (by omega)]
      dsimp only
      rw [hl, if_pos h0]
      exact (hmem τ₀ a).1 ha
    · have hl : galois_word R τ₀ τ₁ (R - 1 - k) = τ₁ := by
        unfold galois_word
        rw [if_neg (by omega)]
      dsimp only
      rw [hl, if_neg h0]
      exact (hmem τ₁ b).1 hb
  · intro e he
    exact com_125.Field.IntegralBasisPrimeParameters.uniformizer_power_congruence p₀.1.P e R (fun k => if k = 0 then a else b) (𝔮 τ₀) (𝔮 τ₁)
      (hnorm τ₀) (hnorm τ₁) he (by omega) ⟨ha, polynomial_differentiation⟩
      (fun k val_151 _ => by rw [if_neg (by omega)]; exact ⟨hb, hb2⟩)
      (fun 𝔯 h1 h2 h3 => hao 𝔯 h1 h2 h3)
      (fun k val_151 _ 𝔯 h1 h2 h3 => by rw [if_neg (by omega)]; exact hbo 𝔯 h1 h2 h3)

end com_125.Field.Quantitative_1.GaloisFamily
