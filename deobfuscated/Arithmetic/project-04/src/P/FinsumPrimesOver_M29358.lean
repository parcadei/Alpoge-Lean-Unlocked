module
public import P.IsScalarMatrix_M39924
public import P.SymplecticValuationWeierstrassBound_M62728

@[expose] public section

namespace Corollaries_1.SubspaceDegree


open AbcStatement_1 IsDedekindDomain NumberField Real Module
open scoped Classical

section Helpers

variable {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M] [Algebra L M]

omit [NumberField L] [NumberField M] in
private lemma prime_lies_over_iff_ideal_lies_over (w' : HeightOneSpectrum (𝓞 M)) (w : HeightOneSpectrum (𝓞 L)) :
    prime_lies_over w' w ↔ w'.asIdeal.LiesOver w.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under_def, eq_comm]
  rfl

private lemma finite_primes_lying_over (w : HeightOneSpectrum (𝓞 L)) :
    {w' : HeightOneSpectrum (𝓞 M) | prime_lies_over w' w}.Finite := by
  refine ((IsDedekindDomain.primesOver_finite w.asIdeal (𝓞 M)).preimage
    (f := HeightOneSpectrum.asIdeal) fun a _ b _ h => HeightOneSpectrum.ext h).subset ?_
  intro w' hw'
  exact ⟨w'.isPrime, (prime_lies_over_iff_ideal_lies_over w' w).mp hw'⟩

private lemma sum_prime_indices_above (w : HeightOneSpectrum (𝓞 L)) (c : ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), if prime_lies_over w' w then
        c * ((prime_ideal_index_1 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0) =
      c * (finrank L M * log (Ideal.absNorm w.asIdeal)) := by
  have hS := finite_primes_lying_over (M := M) w
  rw [finsum_eq_sum_of_support_subset (s := hS.toFinset) _ (Function.support_subset_iff'.mpr
    fun w' hw' => by
      have h' : ¬ prime_lies_over w' w := fun h'' => hw' (by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        exact h'')
      simp [h'])]
  rw [Finset.sum_ite_of_true (p := fun w' => prime_lies_over w' w) fun w' hw' => (Set.Finite.mem_toFinset hS).mp hw', ← Finset.mul_sum]
  congr 1
  let emb : HeightOneSpectrum (𝓞 M) ↪ Ideal (𝓞 M) :=
    ⟨HeightOneSpectrum.asIdeal, fun a b h => HeightOneSpectrum.ext h⟩
  have hmem : ∀ I, I ∈ hS.toFinset.map emb ↔ I ∈ w.asIdeal.primesOver (𝓞 M) := by
    intro I
    simp only [Finset.mem_map, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w', hw', rfl⟩
      exact ⟨w'.isPrime, (prime_lies_over_iff_ideal_lies_over w' w).mp hw'⟩
    · rintro ⟨hI, hlo⟩
      refine ⟨⟨I, hI, Ideal.ne_bot_of_mem_primesOver w.ne_bot ⟨hI, hlo⟩⟩, ?_, rfl⟩
      exact (prime_lies_over_iff_ideal_lies_over _ w).mpr hlo
  have hsum : ∑ I ∈ hS.toFinset.map emb,
      ((I.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm I) =
      ∑ w' ∈ hS.toFinset, ((w'.asIdeal.ramificationIdx (𝓞 L) : ℕ) : ℝ) *
        log (Ideal.absNorm w'.asIdeal) :=
    Finset.sum_map _ _ _
  simp only [prime_ideal_index_1]
  rw [← hsum, Finset.sum_subtype _ hmem]
  have h_loc_19514 := Ideal.sum_ramification_inertia_eq_finrank w.asIdeal (𝓞 M)
  rw [← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 M) M] at h_loc_19514
  have h_loc_5629 : ∀ q : w.asIdeal.primesOver (𝓞 M),
      ((q.1.ramificationIdx (𝓞 L) : ℕ) : ℝ) * log (Ideal.absNorm q.1) =
        ((q.1.ramificationIdx (𝓞 L) * q.1.inertiaDeg (𝓞 L) : ℕ) : ℝ) *
          log (Ideal.absNorm w.asIdeal) := by
    intro q
    have := q.2.1
    have := q.2.2
    rw [← Ideal.absNorm_pow_inertiaDeg w.asIdeal q.1, Nat.cast_pow, Real.log_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun q _ => h_loc_5629 q, ← Finset.sum_mul, ← Nat.cast_sum]
  congr 2

end Helpers

theorem finsum_primes_over_1 {L M : Type} [Field L] [NumberField L] [Field M] [NumberField M]
    [Algebra L M] (Z : Finset (HeightOneSpectrum (𝓞 L))) (g : HeightOneSpectrum (𝓞 L) → ℝ) :
    (∑ᶠ w' : HeightOneSpectrum (𝓞 M), (∑ w ∈ Z, if prime_lies_over w' w then
        g w * prime_ideal_index_1 (F := L) w' else 0) * log (Ideal.absNorm w'.asIdeal)) /
      finrank ℚ M = (∑ w ∈ Z, g w * log (Ideal.absNorm w.asIdeal)) / finrank ℚ L := by
  have h_loc_5629 : ∀ w' : HeightOneSpectrum (𝓞 M),
      (∑ w ∈ Z, if prime_lies_over w' w then g w * prime_ideal_index_1 (F := L) w' else 0) *
          log (Ideal.absNorm w'.asIdeal) =
        ∑ w ∈ Z, if prime_lies_over w' w then
          g w * ((prime_ideal_index_1 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0 := by
    intro w'
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    split_ifs <;> ring
  simp_rw [h_loc_5629]
  rw [← sum_finsum_comm Z (fun (w : HeightOneSpectrum (𝓞 L)) (w' : HeightOneSpectrum (𝓞 M)) => if prime_lies_over w' w then
      g w * ((prime_ideal_index_1 (F := L) w' : ℝ) * log (Ideal.absNorm w'.asIdeal)) else 0)]
  swap
  · intro w _
    show (Function.support _).Finite
    refine (finite_primes_lying_over (M := M) w).subset fun w' hw' => ?_
    by_contra h
    exact hw' (by simp [show ¬ prime_lies_over w' w from h])
  simp_rw [sum_prime_indices_above]
  have h_loc_23854 : (finrank L M : ℝ) ≠ 0 := by
    have : 0 < finrank L M := Module.finrank_pos
    positivity
  have hL : (finrank ℚ L : ℝ) ≠ 0 := by
    have : 0 < finrank ℚ L := Module.finrank_pos
    positivity
  rw [← Module.finrank_mul_finrank ℚ L M, Nat.cast_mul]
  field_simp
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  ring

end Corollaries_1.SubspaceDegree
