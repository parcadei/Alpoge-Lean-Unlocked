module

public import P.GaloisSeries_M82919
public import Mathlib.RingTheory.Frobenius
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.NumberTheory.NumberField.Discriminant.Different

@[expose] public section

namespace ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition.polynomial_matrix_condition_over_field

open NumberField IsDedekindDomain

variable {M : Type} [Field M] [NumberField M] [IsGalois ℚ M]

theorem frobenius_pow_congruence_iff {p : ℕ} (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr M) {Q : Ideal (𝓞 M)}
    (hQ : Q ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 M)) {σ : Gal(M/ℚ)}
    (hσ : IsArithFrobAt ℤ σ Q) (j : ℕ) (g : Gal(M/ℚ)) :
    (∀ y : 𝓞 M, g • y - y ^ (p ^ j) ∈ Q) ↔ g = σ ^ j := by
  haveI : Q.IsPrime := hQ.1
  have over_object := hQ.2.over
  have hcard : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← over_object, Int.card_ideal_quot]
  have hpQ : ((p : ℤ) : 𝓞 M) ∈ Q := by
    have hmem : (p : ℤ) ∈ Q.under ℤ := over_object ▸ Ideal.mem_span_singleton_self _
    simpa using Ideal.mem_comap.mp hmem
  haveI : Algebra.IsUnramifiedAt ℤ Q :=
    (NumberField.not_dvd_discr_iff_forall_mem M (𝓞 M) (Nat.prime_iff_prime_int.mp hp)).mp hd
      Q inferInstance hpQ
  have hiff : ∀ (h : Gal(M/ℚ)) (n : ℕ), (∀ y : 𝓞 M, h • y - y ^ n ∈ Q) ↔
      ∀ y : 𝓞 M, Ideal.Quotient.mk Q (h • y) = Ideal.Quotient.mk Q y ^ n := fun h n => by
    refine forall_congr' fun y => ?_
    rw [← map_pow, Ideal.Quotient.eq]
  have h_loc_2950 : ∀ y : 𝓞 M, Ideal.Quotient.mk Q (σ • y) = Ideal.Quotient.mk Q y ^ p := by
    refine (hiff σ p).1 fun y => ?_
    have h := hσ y
    rwa [MulSemiringAction.toAlgHom_apply, hcard] at h
  have ten_101 : ∀ (i : ℕ) (y : 𝓞 M),
      Ideal.Quotient.mk Q ((σ ^ i) • y) = Ideal.Quotient.mk Q y ^ (p ^ i) := by
    intro i
    induction i with
    | zero => intro y; simp
    | succ i ih =>
      intro y
      rw [pow_succ' σ i, mul_smul, h_loc_2950, ih, pow_succ p i, pow_mul]
  rw [hiff]
  refine ⟨fun H => ?_, fun hg => hg ▸ ten_101 j⟩
  have hτ : ∀ y : 𝓞 M, Ideal.Quotient.mk Q ((g * (σ ^ j)⁻¹) • y) = Ideal.Quotient.mk Q y := by
    intro y
    obtain ⟨z, rfl⟩ : ∃ z, y = (σ ^ j) • z := ⟨(σ ^ j)⁻¹ • y, (smul_inv_smul _ _).symm⟩
    rw [mul_smul, inv_smul_smul, H, ten_101]
  have hfr : IsArithFrobAt ℤ (g * (σ ^ j)⁻¹ * σ) Q := fun x => by
    rw [MulSemiringAction.toAlgHom_apply, hcard, ← Ideal.Quotient.eq, map_pow, mul_smul, hτ, h_loc_2950]
  have hcompl : Q.primeCompl ≤ nonZeroDivisors (𝓞 M) := fun x hx =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => hx (h0 ▸ Q.zero_mem)
  have heq := AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hfr hσ hcompl
  have hfix : ∀ y : 𝓞 M, (g * (σ ^ j)⁻¹) • y = y := by
    intro y
    have h1 := DFunLike.congr_fun heq (σ⁻¹ • y)
    simp only [MulSemiringAction.toAlgHom_apply, mul_smul, smul_inv_smul] at h1
    rw [mul_smul]
    exact h1
  have hτ1 : g * (σ ^ j)⁻¹ = 1 := by
    ext m
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 M) m
    have hc : ∀ z : 𝓞 M,
        (g * (σ ^ j)⁻¹) (algebraMap (𝓞 M) M z) = algebraMap (𝓞 M) M z :=
      fun z => congrArg ((↑) : 𝓞 M → M) (hfix z)
    rw [map_div₀, hc, hc, AlgEquiv.one_apply]
  exact mul_inv_eq_one.mp hτ1

end ExtendedRiemannHypothesis_1.FiniteModularConfigurations.padic_abelian_variety_condition.polynomial_matrix_condition_over_field
