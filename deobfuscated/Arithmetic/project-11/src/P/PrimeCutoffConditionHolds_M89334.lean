import P.ArithmeticComplexityBounds_M32193

noncomputable section
namespace ExplicitBounds_1
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.number_field_zeta_condition.scale_lift_block_sum_laws MetricCone

def prime_residue_condition_21 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.prime_interval_estimate m q → m ≤ m' → (∀ P ∈ S.finite_place_sum_bound, q P → q' P) →
  S.prime_interval_estimate m' q'

def prime_cutoff_condition_2 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (m m' : ℝ)
  (q q' : Nat.Primes → Prop), S.prime_interval_estimate m q → S.prime_interval_estimate m' q' →
  S.prime_interval_estimate (m + m') fun P => q P ∧ q' P

def residue_class_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n)
  {ι : Type} (s : Finset ι) (m : ℝ) (r : ι → Nat.Primes → Prop), (∀ i ∈ s, S.prime_interval_estimate m (r i)) →
  S.prime_interval_estimate (s.card * m) fun P => ∀ i ∈ s, r i P

def prime_modulus_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (m : ℝ)
  (q : Nat.Primes → Prop), S.prime_interval_estimate m q → m < S.finite_place_sum_bound.card → ∃ P ∈ S.finite_place_sum_bound, q P

def residue_distribution_condition_1 : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n)
  (q : Nat.Primes → Prop), (∀ P ∈ S.finite_place_sum_bound, q P) → S.prime_interval_estimate 0 q

def prime_local_compatibility : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n)
  (f : Nat.Primes → ℝ) (T ε : ℝ), (∀ P, 0 ≤ f P) → 0 < ε →
  (∀ s : Finset Nat.Primes, ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) →
  S.prime_interval_estimate (2 * T / ε) fun P => f P ≤ ε

def modular_counting_bound : Prop := ∀ {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {n : ℕ} (S : PrimeCutoffData d n) (u : ℤ)
  (T : ℝ), u ≠ 0 → (|u| : ℝ) ≤ Real.exp T →
  S.prime_interval_estimate (2 * T) fun P => ¬ ((P : ℕ) : ℤ) ∣ u ∧ IsUnit (u : ZMod ((P : ℕ) ^ n))

theorem prime_index_criterion : prime_residue_condition_21 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ hm hlo_172
  exact ⟨B, hB.trans hm, fun P hP h_loc_24806 => hlo_172 P hP (hq P hP h_loc_24806)⟩

theorem prime_cutoff_condition_holds : prime_cutoff_condition_2 := by
  rintro A d n S m m' q q' ⟨B, hB, hq⟩ ⟨B', hB', hq'⟩
  refine ⟨B ∪ B', ?_, fun P hP h_loc_24806 => ?_⟩
  · have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := mod_cast Finset.card_union_le B B'
    linarith
  · rw [Finset.mem_union, not_or] at h_loc_24806
    exact ⟨hq P hP h_loc_24806.1, hq' P hP h_loc_24806.2⟩

theorem prime_finset_card_bound : residue_class_bound := by
  intro A d n S ι s m r h
  choose! B hB hr using h
  refine ⟨s.biUnion B, ?_, fun P hP h_loc_24806 i hi =>
    hr i hi P hP fun hPi => h_loc_24806 (Finset.mem_biUnion.2 ⟨i, hi, hPi⟩)⟩
  calc ((s.biUnion B).card : ℝ) ≤ ∑ i ∈ s, ((B i).card : ℝ) := mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hB
    _ = s.card * m := by rw [Finset.sum_const, nsmul_eq_mul]

theorem prime_number_bound : prime_modulus_bound := by
  rintro A d n S m q ⟨B, hB, hq⟩ hm
  have hlt : B.card < S.finite_place_sum_bound.card := mod_cast hB.trans_lt hm
  obtain ⟨P, hP, h_loc_24806⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  exact ⟨P, hP, hq P hP h_loc_24806⟩

theorem prime_parameter_criterion : residue_distribution_condition_1 :=
  fun _S _q h => ⟨∅, by simp, fun P hP _ => h P hP⟩

private theorem card_large_prime_weights_le (s : Finset Nat.Primes) (f : Nat.Primes → ℝ)
    (hf : ∀ P, 0 ≤ f P) {T ε : ℝ} (hε : 0 < ε)
    (h : ∑ P ∈ s, f P * Real.log (P : ℕ) ≤ T) :
    ((s.filter fun P => ε < f P).card : ℝ) ≤ 2 * T / ε := by
  rw [le_div_iff₀ hε]
  have hsum : (s.filter fun P => ε < f P).card • (ε / 2) ≤
      ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) :=
    Finset.card_nsmul_le_sum _ _ _ fun P hP => by
      have := Ari_102.number_field_zeta_condition.prime_interval_estimate.half_le_log_prime P.2
      have hP := (Finset.mem_filter.1 hP).2
      nlinarith
  have hsub : ∑ P ∈ s.filter fun P => ε < f P, f P * Real.log (P : ℕ) ≤
      ∑ P ∈ s, f P * Real.log (P : ℕ) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P _ _ =>
      mul_nonneg (hf P) (Real.log_natCast_nonneg _)
  rw [nsmul_eq_mul] at hsum
  linarith

theorem prime_local_compatibility_holds : prime_local_compatibility := by
  intro A d n S f T ε hf hε hT
  exact ⟨S.finite_place_sum_bound.filter fun P => ε < f P,
    card_large_prime_weights_le S.finite_place_sum_bound f hf hε (hT S.finite_place_sum_bound),
    fun P hP h_loc_24806 => not_lt.1 fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)⟩

theorem residue_exponential_estimate : modular_counting_bound := by
  intro A d n S u T hu h_loc_1774
  refine ⟨S.finite_place_sum_bound.filter fun P => ((P : ℕ) : ℤ) ∣ u, ?_, fun P hP h_loc_24806 => ?_⟩
  · have hc : (S.finite_place_sum_bound.filter fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ u).card ≤
        u.natAbs.primeFactors.card := by
      refine Finset.card_le_card_of_injOn (fun P : Nat.Primes => (P : ℕ)) (fun P hP => ?_)
        fun _ _ _ _ h => Subtype.ext h
      exact Nat.mem_primeFactors.2 ⟨P.2, Int.natCast_dvd.1 (Finset.mem_filter.1 hP).2,
        Int.natAbs_ne_zero.2 hu⟩
    exact (Nat.cast_le.2 hc).trans (Ari_102.number_field_zeta_condition.prime_interval_estimate.scaled_modulus_prime_card_le hu h_loc_1774)
  · have hnd : ¬ ((P : ℕ) : ℤ) ∣ u := fun h => h_loc_24806 (Finset.mem_filter.2 ⟨hP, h⟩)
    refine ⟨hnd, ?_⟩
    rw [ZMod.coe_int_isUnit_iff_isCoprime]
    push_cast
    exact ((Nat.prime_iff_prime_int.1 P.2).coprime_iff_not_dvd.2 hnd).pow_left

end ExplicitBounds_1
