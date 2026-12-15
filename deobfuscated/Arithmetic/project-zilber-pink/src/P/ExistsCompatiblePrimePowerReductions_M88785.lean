module
public import P.GeneratedAlgebraOfIdealBounds_M44901
public import P.GaloisPrimeWeight_M29208
public import P.AbsNormEqPrimeAndUnramified_M44806
public import P.KerMaximalAndLiesOver_M07723

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 com_125.Field

section h_arg_12619
variable {L : Type} [Field L] [NumberField L]

theorem exists_compatible_prime_power_reductions {P : Nat.Primes} (hG : Num_100 L P) {𝔓 : Ideal (𝓞 L)} (h_prime_20 : 𝔓.IsPrime)
    (hN : Ideal.absNorm 𝔓 = (P : ℕ)) :
    ∃ pow_100 : ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n), (∀ n, RingHom.ker (pow_100 n) = 𝔓 ^ n) ∧
      ∀ (n : ℕ) (a : 𝓞 L), (((pow_100 (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = pow_100 n a := by
  have hPp : (P : ℕ).Prime := P.2
  have : Fact (P : ℕ).Prime := ⟨hPp⟩
  have hmem : (((P : ℕ) : ℤ) : 𝓞 L) ∈ 𝔓 := by
    have h0 := Ideal.absNorm_mem 𝔓
    rw [hN] at h0
    exact_mod_cast h0
  have h_loc_18076 : (Ideal.span {((P : ℕ) : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hPp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hPp)).isMaximal (by simpa using hPp.ne_zero)
  have hle : Ideal.span {((P : ℕ) : ℤ)} ≤ 𝔓.under ℤ := by
    rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.under, Ideal.mem_comap]
    simpa using hmem
  have h_loc_14332 : Ideal.span {((P : ℕ) : ℤ)} = 𝔓.under ℤ :=
    h_loc_18076.eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.under ℤ 𝔓)) hle
  have over_object : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L) := ⟨h_prime_20, ⟨h_loc_14332⟩⟩
  have := is_maximal_of_mem_primes_over hPp over_object
  have := over_object.2
  have hf : 𝔓.inertiaDeg ℤ = 1 := by
    have h := abs_norm_eq_pow_inertia_deg over_object
    rw [hN] at h
    exact (Nat.pow_eq_self_iff hPp.one_lt).1 h.symm
  have hq := fun n : ℕ => com_125.Field.integer_quotient_surjective_and_kernel (L := L) (P : ℕ) hG 𝔓 hf n
  let e : ∀ n : ℕ, (𝓞 L ⧸ 𝔓 ^ n) ≃+* ZMod ((P : ℕ) ^ n) := fun n =>
    ((RingHom.quotientKerEquivOfSurjective (hq n).1).symm.trans
      (Ideal.quotEquivOfEq (by rw [(hq n).2]; norm_cast))).trans
      (Int.quotientSpanNatEquivZMod ((P : ℕ) ^ n))
  refine ⟨fun n => (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)), fun n => ?_, ?_⟩
  · ext x
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  · intro n x
    have hc : (ZMod.castHom (pow_dvd_pow (P : ℕ) (Nat.le_succ n)) (ZMod ((P : ℕ) ^ n))).comp
        ((e (n + 1)).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ (n + 1)))) =
        (e n).toRingHom.comp (Ideal.Quotient.mk (𝔓 ^ n)) := by
      ext y
      obtain ⟨k, hk⟩ := (hq (n + 1)).1 (Ideal.Quotient.mk _ y)
      have hxk : y - (k : 𝓞 L) ∈ 𝔓 ^ (n + 1) := by
        rw [← Ideal.Quotient.eq, ← hk]
        simp
      have h_loc_1286 : y - (k : 𝓞 L) ∈ 𝔓 ^ n := Ideal.pow_le_pow_right (Nat.le_succ n) hxk
      have h1 : Ideal.Quotient.mk (𝔓 ^ (n + 1)) y = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 hxk
      have h2 : Ideal.Quotient.mk (𝔓 ^ n) y = Ideal.Quotient.mk (𝔓 ^ n) (k : 𝓞 L) :=
        Ideal.Quotient.eq.2 h_loc_1286
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, h1, h2, map_intCast]
    have := congrArg (fun f => f x) hc
    simp only [RingHom.comp_apply, ZMod.castHom_apply] at this
    simp only [RingHom.comp_apply]
    rw [← this, ZMod.cast_eq_val]

theorem prime_power_window_of_exceptional {P : Nat.Primes} (hP : (P : ℕ) ∈ exceptional_primes L) : Num_100 L P := by
  obtain ⟨_, h1⟩ := hP
  unfold galois_prime_weight at h1
  split_ifs at h1 with hc
  · exact hc.2
  · exact absurd h1 zero_ne_one

theorem abs_norm_eq_of_exceptional_prime {P : Nat.Primes} (hP : (P : ℕ) ∈ exceptional_primes L) {𝔓 : Ideal (𝓞 L)}
    (h_prime_20 : 𝔓 ∈ (Ideal.span {((P : ℕ) : ℤ)}).primesOver (𝓞 L)) : Ideal.absNorm 𝔓 = (P : ℕ) :=
  (abs_norm_eq_prime_and_unramified hP h_prime_20).1

end h_arg_12619

namespace FlatUltrafilterModel
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : FlatUltrafilterModel L)

def prime_power_residue_hom (GermExpressionBound : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ GermExpressionBound, Num_100 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) (P : Nat.Primes) (hP : P ∈ GermExpressionBound)
    (n : ℕ) : 𝓞 L →+* ZMod ((P : ℕ) ^ n) :=
  (exists_compatible_prime_power_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose n

def flat_model_of_prime_ideals (GermExpressionBound : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
    (h : ∀ P ∈ GermExpressionBound, Num_100 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ)) : FlatUltrafilterModel L :=
  { w with
    GermExpressionBound := GermExpressionBound
    prime_power_window_2 := fun P hP => (h P hP).1
    ι := fun P hP => (ZMod.castHom (dvd_pow_self (P : ℕ) one_ne_zero) (prime_field_alg_closure P)).comp (prime_power_residue_hom GermExpressionBound 𝔓 h P hP 1)
    prime_power_reduction := prime_power_residue_hom GermExpressionBound 𝔓 h
    prime_power_residue_data := fun P hP n a => (exists_compatible_prime_power_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.2 n a
    residue_embedding_eq_cast_1 := fun P hP a => by
      simp only [RingHom.comp_apply, ZMod.castHom_apply]
      exact ZMod.cast_eq_val _ }

variable (GermExpressionBound : Set Nat.Primes) (𝔓 : Nat.Primes → Ideal (𝓞 L))
  (h : ∀ P ∈ GermExpressionBound, Num_100 L P ∧ (𝔓 P).IsPrime ∧ Ideal.absNorm (𝔓 P) = (P : ℕ))

@[simp] theorem change_prime_base : (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).toMaskedCoefficientBounds = w.toMaskedCoefficientBounds := rfl

@[simp] theorem change_prime_extension_set : (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).extension_set_of_finset = w.extension_set_of_finset := rfl

@[simp] theorem change_prime_initial_index : (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).m0 = w.m0 := rfl

@[simp] theorem change_prime_derivation : (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).exists_derivation_over_algebraic_extension = w.exists_derivation_over_algebraic_extension := rfl

@[simp] theorem change_prime_germ_bound : (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).GermExpressionBound = GermExpressionBound := rfl

theorem ker_prime_power_reduction_eq_pow (P : Nat.Primes) (hP : P ∈ GermExpressionBound) (n : ℕ) :
    RingHom.ker ((w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).prime_power_reduction P hP n) = 𝔓 P ^ n :=
  (exists_compatible_prime_power_reductions (h P hP).1 (h P hP).2.1 (h P hP).2.2).choose_spec.1 n

theorem reduction_eq_zero_iff_mem_prime_power {P : Nat.Primes} (hP : P ∈ GermExpressionBound) (n : ℕ) (a : 𝓞 L) :
    (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).pow_100 P n a = 0 ↔ a ∈ 𝔓 P ^ n := by
  have hP' : P ∈ (w.flat_model_of_prime_ideals GermExpressionBound 𝔓 h).GermExpressionBound := hP
  rw [← ker_prime_power_reduction_eq_pow w GermExpressionBound 𝔓 h P hP n, RingHom.mem_ker]
  simp only [FlatUltrafilterModel.pow_100, dif_pos hP']
  rfl

end FlatUltrafilterModel

end com_125.Field.Quantitative_1
