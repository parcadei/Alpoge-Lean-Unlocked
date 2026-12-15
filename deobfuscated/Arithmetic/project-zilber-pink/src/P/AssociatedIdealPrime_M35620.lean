module

public import P.FractionalIdealAbsNormPos_M58920
public import Mathlib.NumberTheory.EulerProduct.ExpLog
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

@[expose] public section

namespace com_125

open Filter Ideal NumberField UniqueFactorizationMonoid

variable (K : Type*) [Field K] [NumberField K]

theorem ring_of_integers_countable : Countable (𝓞 K) :=
  (Module.Free.chooseBasis ℤ (𝓞 K)).equivFun.toEquiv.injective.countable

theorem countable_integral_ideals : Countable (Ideal (𝓞 K)) := by
  have := ring_of_integers_countable K
  refine Function.Surjective.countable
    (f := fun s : Finset (𝓞 K) ↦ Ideal.span (s : Set (𝓞 K))) fun I ↦ ?_
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  exact ⟨s, hs⟩

noncomputable def ideal_index_3 : Ideal (𝓞 K) → ℕ :=
  (@exists_injective_nat _ (countable_integral_ideals K)).choose

theorem ideal_encoding_injective : Function.Injective (ideal_index_3 K) :=
  (@exists_injective_nat _ (countable_integral_ideals K)).choose_spec

noncomputable def ideal_size (I : Ideal (𝓞 K)) : ℕ :=
  Nat.nth Nat.Prime (ideal_index_3 K I)

theorem prime_ideal_map_injective : Function.Injective (ideal_size K) :=
  (Nat.nth_injective Nat.infinite_setOfPred_prime).comp (ideal_encoding_injective K)

theorem associated_ideal_prime (I : Ideal (𝓞 K)) : (ideal_size K I).Prime :=
  Nat.prime_nth_prime _

noncomputable def ideal_index (I : Ideal (𝓞 K)) : ℕ :=
  ((normalizedFactors I).map (ideal_size K)).prod

omit [NumberField K] in
theorem ideal_ne_zero_of_ne_bot {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : I ≠ 0 := by
  rwa [Ideal.zero_eq_bot]

theorem encode_ideal_mul {I J : Ideal (𝓞 K)} (hI : I ≠ ⊥) (blo_104 : J ≠ ⊥) :
    ideal_index K (I * J) = ideal_index K I * ideal_index K J := by
  simp [ideal_index, normalizedFactors_mul (ideal_ne_zero_of_ne_bot K hI) (ideal_ne_zero_of_ne_bot K blo_104)]

theorem encode_prime_ideal_eq {P : Ideal (𝓞 K)} (hP : P.IsPrime) (h0 : P ≠ ⊥) :
    ideal_index K P = ideal_size K P := by
  simp [ideal_index, normalizedFactors_irreducible (Ideal.prime_of_isPrime h0 hP).irreducible]

theorem encode_top_ideal : ideal_index K ⊤ = 1 := by
  simp [ideal_index, ← Ideal.one_eq_top, normalizedFactors_one]

theorem normalized_factors_map_prime_ideals (I : Ideal (𝓞 K)) :
    normalizedFactors (ideal_index K I) = (normalizedFactors I).map (ideal_size K) :=
  normalizedFactors_prod_of_prime fun p hp ↦ by
    obtain ⟨P, -, rfl⟩ := Multiset.mem_map.1 hp
    exact (associated_ideal_prime K P).prime

theorem nonzero_ideal_map_injective : Function.Injective
    (fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ideal_index K I.1) := by
  intro I J h
  have h1 := congrArg normalizedFactors h
  simp only [normalized_factors_map_prime_ideals] at h1
  have h2 := Multiset.map_injective (prime_ideal_map_injective K) h1
  refine Subtype.ext ?_
  rw [← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K I.2)),
    ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K J.2)), h2]

open scoped Classical in
noncomputable def dedekind_prime_factor (w : ℂ) (p : ℕ) : ℂ :=
  if h : ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_size K P.1 = p then
    (absNorm h.choose.1 : ℂ) ^ (-w)
  else 0

theorem prime_term_at_index (w : ℂ) (P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}) :
    dedekind_prime_factor K w (ideal_size K P.1) = (absNorm P.1 : ℂ) ^ (-w) := by
  have h : ∃ Q : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_size K Q.1 = ideal_size K P.1 :=
    ⟨P, rfl⟩
  rw [dedekind_prime_factor, dite_eq_left_of_eq_true (eq_true h), prime_ideal_map_injective K h.choose_spec]

theorem exists_prime_of_index {w : ℂ} {p : ℕ} (h : dedekind_prime_factor K w p ≠ 0) :
    ∃ P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥}, ideal_size K P.1 = p := by
  by_contra hn
  exact h (by rw [dedekind_prime_factor, dite_eq_right_of_eq_false (eq_false hn)])

noncomputable def natural_complex_power (w : ℂ) : ℕ →*₀ ℂ where
  toFun n := if n = 0 then 0 else n.factorization.prod fun p k ↦ dedekind_prime_factor K w p ^ k
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    simp only [mul_eq_zero, hm, hn, or_self, ↓reduceIte, Nat.factorization_mul hm hn]
    exact Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ _ _ ↦ pow_add _ _ _

theorem dedekind_prime_eq_ideal_prime (w : ℂ) {p : ℕ} (hp : p.Prime) :
    natural_complex_power K w p = dedekind_prime_factor K w p := by
  simp [natural_complex_power, hp.ne_zero, hp.factorization]

noncomputable def ideal_norm_character (w : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun I := (absNorm I : ℂ) ^ (-w)
  map_one' := by simp
  map_mul' I J := by simp [map_mul, Complex.natCast_mul_natCast_cpow]

theorem ideal_term_at_index (w : ℂ) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    natural_complex_power K w (ideal_index K I) = (absNorm I : ℂ) ^ (-w) := by
  have h1 : (absNorm I : ℂ) ^ (-w) = ideal_norm_character K w I := rfl
  conv_rhs => rw [h1, ← associated_iff_eq.mp (prod_normalizedFactors (ideal_ne_zero_of_ne_bot K hI))]
  rw [ideal_index, map_multiset_prod, map_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun P hP ↦ ?_
  have hp := prime_of_normalized_factor P hP
  have h0 : P ≠ ⊥ := by
    rw [← Ideal.zero_eq_bot]
    exact hp.ne_zero
  simp only [Function.comp_apply]
  rw [dedekind_prime_eq_ideal_prime K w (associated_ideal_prime K P),
    prime_term_at_index K w ⟨P, Ideal.isPrime_of_prime hp, h0⟩]
  rfl

theorem exists_ideal_of_coeff_ne_zero (w : ℂ) (n : ℕ) (hn : natural_complex_power K w n ≠ 0) :
    ∃ I : {I : Ideal (𝓞 K) // I ≠ ⊥}, ideal_index K I.1 = n := by
  induction n using Nat.recOnMul with
  | zero => exact absurd (map_zero _) hn
  | one => exact ⟨⟨⊤, top_ne_bot⟩, encode_top_ideal K⟩
  | prime p hp =>
    obtain ⟨P, hP⟩ := exists_prime_of_index K (dedekind_prime_eq_ideal_prime K w hp ▸ hn)
    exact ⟨⟨P.1, P.2.2⟩, (encode_prime_ideal_eq K P.2.1 P.2.2).trans hP⟩
  | mul a b ha hb =>
    rw [map_mul, mul_ne_zero_iff] at hn
    obtain ⟨I, hI⟩ := ha hn.1
    obtain ⟨J, blo_104⟩ := hb hn.2
    refine ⟨⟨I.1 * J.1, fun h ↦ ?_⟩, ?_⟩
    · rcases Ideal.mul_eq_bot.mp h with h | h
      exacts [I.2 h, J.2 h]
    · rw [encode_ideal_mul K I.2 J.2, hI, blo_104]

theorem ideal_term_zero_off_range (w : ℂ) (n : ℕ)
    (hn : n ∉ Set.range fun I : {I : Ideal (𝓞 K) // I ≠ ⊥} ↦ ideal_index K I.1) :
    natural_complex_power K w n = 0 := by
  by_contra h
  obtain ⟨I, hI⟩ := exists_ideal_of_coeff_ne_zero K w n h
  exact hn ⟨I, hI⟩

theorem summable_norm_dedekind_terms {w : ℂ} (hw : 1 < w.re) :
    Summable fun n ↦ ‖natural_complex_power K w n‖ := by
  rw [← (nonzero_ideal_map_injective K).summable_iff fun n hn ↦ by
    rw [ideal_term_zero_off_range K w n hn, norm_zero]]
  refine (summable_abs_norm_neg_rpow K hw).congr fun I ↦ ?_
  simp only [Function.comp_apply, ideal_term_at_index K w I.2]
  rw [Complex.norm_natCast_cpow_of_pos (fractional_ideal_abs_norm_pos K I), Complex.neg_re]

theorem dedekind_tsum_eq_ideal_sum (w : ℂ) :
    ∑' n, natural_complex_power K w n = ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, (absNorm I.1 : ℂ) ^ (-w) := by
  rw [← (nonzero_ideal_map_injective K).tsum_eq (f := fun n ↦ natural_complex_power K w n) fun n hn ↦ by
    by_contra h
    exact hn (ideal_term_zero_off_range K w n h)]
  exact tsum_congr fun I ↦ ideal_term_at_index K w I.2

theorem dedekind_log_euler_expansion (w : ℂ) :
    ∑' p : Nat.Primes, -Complex.log (1 - natural_complex_power K w p) =
      ∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
        -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w)) := by
  have hg : Function.Injective fun P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥} ↦
      (⟨ideal_size K P.1, associated_ideal_prime K P.1⟩ : Nat.Primes) := fun P Q h ↦
    Subtype.ext (prime_ideal_map_injective K (congrArg Subtype.val h))
  refine Eq.trans (hg.tsum_eq (f := fun p : Nat.Primes ↦ -Complex.log (1 - natural_complex_power K w p))
    fun p hp ↦ ?_).symm ?_
  rotate_left
  · refine tsum_congr fun P ↦ ?_
    simp only
    rw [dedekind_prime_eq_ideal_prime K w (associated_ideal_prime K P.1), prime_term_at_index]
  · have h1 : dedekind_prime_factor K w p ≠ 0 := by
      intro h
      apply hp
      simp only
      rw [dedekind_prime_eq_ideal_prime K w p.2, h, sub_zero, Complex.log_one, neg_zero]
    obtain ⟨P, hP⟩ := exists_prime_of_index K h1
    exact ⟨P, Subtype.ext hP⟩

theorem exp_prime_log_sum_eq_zeta {w : ℂ} (hw : 1 < w.re) :
    Complex.exp (∑' P : {P : Ideal (𝓞 K) // P.IsPrime ∧ P ≠ ⊥},
      -Complex.log (1 - (absNorm P.1 : ℂ) ^ (-w))) = dedekindZeta K w := by
  rw [← dedekind_log_euler_expansion K w,
    EulerProduct.exp_tsum_primes_log_eq_tsum (summable_norm_dedekind_terms K hw), dedekind_tsum_eq_ideal_sum K w,
    dedekind_lseries_eq_ideal_sum K hw]

end com_125
