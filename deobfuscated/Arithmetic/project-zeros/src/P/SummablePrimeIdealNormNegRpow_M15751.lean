module

public import P.GaloisPrimeWeight_M29208
public import P.FractionalIdealAbsNormPos_M58920

@[expose] public section

namespace com_125

open Filter Ideal NumberField

variable (K : Type*) [Field K] [NumberField K]

noncomputable def prime_ideal_factor (P : Ideal (𝓞 K)) (w : ℂ) : ℂ :=
  if (absNorm P).Prime then (absNorm P : ℂ) ^ (-w) else 0

theorem summable_prime_ideal_norm_neg_rpow {s : ℝ} (hs : 1 < s) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ (absNorm P.1 : ℝ) ^ (-s) :=
  (summable_abs_norm_neg_rpow K hs).comp_injective
    (i := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥}))
    fun P Q h ↦ by
      simp only [Subtype.mk.injEq] at h
      exact Subtype.ext h

theorem dedekind_prime_ideal_series {w : ℂ} (hw : 1 < w.re) :
    Summable fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦ prime_ideal_factor K P.1 w := by
  refine (summable_prime_ideal_norm_neg_rpow K hw).of_norm_bounded fun P ↦ ?_
  unfold prime_ideal_factor
  split_ifs
  · rw [Complex.norm_natCast_cpow_of_pos (fractional_ideal_abs_norm_pos K ⟨P.1, P.2.2⟩), Complex.neg_re]
  · rw [norm_zero]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _

abbrev index_space : Type _ :=
  {P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} // (absNorm P.1).Prime}

noncomputable def underlying_rational_prime (x : index_space K) : Nat.Primes := ⟨absNorm x.1.1, x.2⟩

noncomputable def prime_norm_fiber_equiv (p : Nat.Primes) :
    {x : index_space K // underlying_rational_prime K x = p} ≃
      {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} where
  toFun x := ⟨x.1.1.1, x.1.1.2.1, congrArg Subtype.val x.2⟩
  invFun P := ⟨⟨⟨P.1, P.2.1, ne_bot_of_abs_norm_ne_zero K P.2.2 p.2.ne_zero⟩, by rw [P.2.2]; exact p.2⟩,
    Subtype.ext P.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance finite_prime_norm_fiber (p : Nat.Primes) :
    Finite {x : index_space K // underlying_rational_prime K x = p} := by
  have : Finite {P : Ideal (𝓞 K) // P.IsPrime ∧ absNorm P = p} :=
    Finite.of_injective (fun P ↦ (⟨P.1, P.2.2⟩ : {I : Ideal (𝓞 K) // absNorm I = p}))
      fun P Q h ↦ Subtype.ext (by simpa using h)
  exact Finite.of_equiv _ (prime_norm_fiber_equiv K p).symm

theorem dedekind_prime_sum_expansion {w : ℂ} (hw : 1 < w.re) :
    ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, prime_ideal_factor K P.1 w =
      ∑' p : Nat.Primes, (prime_field_degree K p : ℂ) * (p : ℂ) ^ (-w) := by
  have h1 : ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, prime_ideal_factor K P.1 w =
      ∑' x : index_space K, (absNorm x.1.1 : ℂ) ^ (-w) := by
    rw [← Subtype.val_injective.tsum_eq (f := fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      prime_ideal_factor K P.1 w) fun P hP ↦ ?_]
    · exact tsum_congr fun x ↦ by simp [prime_ideal_factor, x.2]
    · by_contra h
      apply hP
      have hn : ¬ (absNorm P.1).Prime := fun hp ↦ h ⟨⟨P, hp⟩, rfl⟩
      simp [prime_ideal_factor, hn]
  have hs : Summable fun x : index_space K ↦ (absNorm x.1.1 : ℂ) ^ (-w) := by
    refine ((summable_prime_ideal_norm_neg_rpow K hw).comp_injective Subtype.val_injective).of_norm_bounded
      fun x ↦ ?_
    rw [Complex.norm_natCast_cpow_of_pos (fractional_ideal_abs_norm_pos K ⟨x.1.1, x.1.2.2⟩), Complex.neg_re]
    rfl
  have h2 := ((Equiv.sigmaFiberEquiv (underlying_rational_prime K)).hasSum_iff.mpr hs.hasSum).sigma
    fun p ↦ (Summable.of_finite).hasSum
  rw [h1, ← h2.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  have hc : ∀ y : {x : index_space K // underlying_rational_prime K x = p},
      (absNorm ((Equiv.sigmaFiberEquiv (underlying_rational_prime K)) ⟨p, y⟩).1.1 : ℂ) ^ (-w) =
        (p : ℂ) ^ (-w) := fun y ↦ by
    have h3 : absNorm y.1.1.1 = (p : ℕ) := congrArg Subtype.val y.2
    show (absNorm y.1.1.1 : ℂ) ^ (-w) = _
    rw [h3]
  refine (tsum_congr hc).trans ?_
  rw [tsum_const, nsmul_eq_mul, Nat.card_congr (prime_norm_fiber_equiv K p)]
  rfl

end com_125
