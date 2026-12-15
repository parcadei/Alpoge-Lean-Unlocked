module

public import P.EtaleCoordinateChart_M09024
public import P.DeterminantOfWeightedIntegralRealizati_M22960

@[expose] public section

noncomputable section

namespace w_arith.V.SchemeSetting_1

open MvPolynomial w_arith.V.EffectiveForm_1 EtaleCoordinateChart

variable {K : Type} [Field K]

section h_arg_4210

variable {k : Type} [Field k] [Algebra k K] {B : Subalgebra k K} {q : PrimeSpectrum B}

private theorem mem_localization_of_mem_1 {w : K} (hw : w ∈ B) : w ∈ localization_at_prime_1 B q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hw⟩

private theorem inv_mem_localization_of_not_mem_prime {t : B} (ht : t ∉ q.asIdeal) : (t : K)⁻¹ ∈ localization_at_prime_1 B q := by
  have exc_101 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  exact ⟨t, ht, by rw [mul_inv_cancel₀ exc_101]; exact B.one_mem⟩

private theorem localization_at_prime_mul_mem {a b : K} (ha : a ∈ localization_at_prime_1 B q) (hb : b ∈ localization_at_prime_1 B q) :
    a * b ∈ localization_at_prime_1 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, denominator_mul_height_le_prod⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.mul_mem hsa denominator_mul_height_le_prod
  simpa [mul_mul_mul_comm] using this

private theorem localization_at_prime_add_mem {a b : K} (ha : a ∈ localization_at_prime_1 B q) (hb : b ∈ localization_at_prime_1 B q) :
    a + b ∈ localization_at_prime_1 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  obtain ⟨t, ht, denominator_mul_height_le_prod⟩ := hb
  refine ⟨s * t, q.isPrime.mul_notMem hs ht, ?_⟩
  have := B.add_mem (B.mul_mem t.2 hsa) (B.mul_mem s.2 denominator_mul_height_le_prod)
  convert this using 1
  push_cast
  ring

private theorem neg_mem_localization {a : K} (ha : a ∈ localization_at_prime_1 B q) : -a ∈ localization_at_prime_1 B q := by
  obtain ⟨s, hs, hsa⟩ := ha
  exact ⟨s, hs, by simpa using B.neg_mem hsa⟩

end h_arg_4210

private def algebraic_element_subfield {k : Type} [Field k] [Algebra k K] (B : Subalgebra k K) :
    Subfield K where
  carrier := {w | ∃ a s : K, a ∈ B ∧ s ∈ B ∧ s ≠ 0 ∧ w = a / s}
  mul_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, exc_101, rfl⟩
    exact ⟨a * b, s * t, B.mul_mem ha hb, B.mul_mem hs ht, mul_ne_zero hs0 exc_101,
      div_mul_div_comm a s b t⟩
  one_mem' := ⟨1, 1, B.one_mem, B.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, s, ha, hs, hs0, rfl⟩ ⟨b, t, hb, ht, exc_101, rfl⟩
    exact ⟨a * t + s * b, s * t, B.add_mem (B.mul_mem ha ht) (B.mul_mem hs hb),
      B.mul_mem hs ht, mul_ne_zero hs0 exc_101, div_add_div a b hs0 exc_101⟩
  zero_mem' := ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    exact ⟨-a, s, B.neg_mem ha, hs, hs0, (neg_div s a).symm⟩
  inv_mem' := by
    rintro _ ⟨a, s, ha, hs, hs0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, 1, B.zero_mem, B.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨s, a, hs, ha, ha0, inv_div a s⟩

variable [CharZero K] {n : ℕ} {y : Fin 0 → K}


section Differentials

variable {k : Type} [Field k] [Algebra k K]

private theorem exists_differential_expansion_1 (A : EtaleCoordinateChart y n) {w : K}
    (hw : w ∈ Algebra.adjoin k (Set.range A.x)) :
    ∃ c : Fin n → K, (∀ i, c i ∈ Algebra.adjoin k (Set.range A.x)) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  classical
  set B := Algebra.adjoin k (Set.range A.x)
  induction hw using Algebra.adjoin_induction with
  | mem w hw =>
    obtain ⟨m, rfl⟩ := hw
    rcases m with l | j
    · refine ⟨Pi.single l 1, fun i => ?_, ?_⟩
      · by_cases h : i = l
        · subst h; simp
        · simp [h]
      · simp [Pi.single_apply]
    · refine ⟨fun l => aeval (Sum.elim y A.x) (chart_coordinate_polynomial A j l), fun l => ?_,
        derivation_dependent_coordinate _ A j⟩
      refine aeval_int_mem_valuation_subring_2 (B := B.toSubring) _ (fun m => ?_) _
      rcases m with i | m
      · exact i.elim0
      · exact Algebra.subset_adjoin ⟨m, rfl⟩
  | algebraMap r => exact ⟨0, fun _ => B.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    exact ⟨c + d, fun i => B.add_mem (hc i) (hd i), by
      simp [hca, hdb, add_smul, Finset.sum_add_distrib]⟩
  | mul a b ha' hb' ha hb =>
    obtain ⟨c, hc, hca⟩ := ha
    obtain ⟨d, hd, hdb⟩ := hb
    refine ⟨fun i => a * d i + b * c i, fun i => B.add_mem (B.mul_mem ha' (hd i))
      (B.mul_mem hb' (hc i)), ?_⟩
    rw [Derivation.leibniz, hca, hdb]
    simp [add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

private theorem exists_local_differential_coeffs (A : EtaleCoordinateChart y n)
    (q : PrimeSpectrum (Algebra.adjoin k (Set.range A.x))) {w : K}
    (hw : w ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q) :
    ∃ c : Fin n → K, (∀ i, c i ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q) ∧
      KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) := by
  obtain ⟨t, ht, hlo_166⟩ := hw
  have exc_101 : (t : K) ≠ 0 := fun h => ht (by
    have : t = 0 := Subtype.ext h
    rw [this]; exact q.asIdeal.zero_mem)
  obtain ⟨c, hc, hca⟩ := exists_differential_expansion_1 A hlo_166
  obtain ⟨d, hd, hdt⟩ := exists_differential_expansion_1 A t.2
  refine ⟨fun i => (t : K)⁻¹ * (c i - w * d i), fun i => localization_at_prime_mul_mem (inv_mem_localization_of_not_mem_prime ht)
    (by
      rw [sub_eq_add_neg]
      exact localization_at_prime_add_mem (mem_localization_of_mem_1 (hc i))
        (neg_mem_localization (localization_at_prime_mul_mem ⟨t, ht, hlo_166⟩ (mem_localization_of_mem_1 (hd i))))), ?_⟩
  · have h := Derivation.leibniz (KaehlerDifferential.D k K) (t : K) w
    rw [hca, hdt] at h
    have key : KaehlerDifferential.D k K w = (t : K)⁻¹ • ((t : K) • KaehlerDifferential.D k K w) :=
      by rw [smul_smul, inv_mul_cancel₀ exc_101, one_smul]
    rw [key, eq_sub_of_add_eq h.symm]
    simp only [sub_eq_add_neg, mul_add, add_smul, Finset.sum_add_distrib, smul_add,
      Finset.smul_sum, mul_smul, mul_neg, neg_smul, Finset.sum_neg_distrib, smul_neg]

end Differentials

theorem number_field_polynomial_reduction_6 : differential_expansion_in_chart := by
  classical
  intro k K _ _ _ _ _ n y A trace_bound_of_entry_bounds
  have hloc : ∀ q, ∀ w ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q, ∃ c : Fin n → K,
      (∀ i, c i ∈ localization_at_prime_1 (Algebra.adjoin k (Set.range A.x)) q) ∧
        KaehlerDifferential.D k K w = ∑ i, c i • KaehlerDifferential.D k K (A.x (.inl i)) :=
    fun q w hw => exists_local_differential_coeffs A q hw
  refine ⟨⟨?_, fun w => ?_, fun q => regular_local_ring_coordinate_algebra k A trace_bound_of_entry_bounds q, fun q =>
    ⟨fun l => A.x (.inl l), fun l => mem_localization_of_mem_1 (Algebra.subset_adjoin ⟨_, rfl⟩),
      hloc q⟩⟩, hloc⟩
  · exact ⟨Finset.univ.image A.x, by simp⟩
  · refine mem_subfield_of_gen_eq_top A.top (algebraic_element_subfield (Algebra.adjoin k (Set.range A.x))) ?_ w
    rintro (i | m)
    · exact i.elim0
    · exact ⟨A.x m, 1, Algebra.subset_adjoin ⟨m, rfl⟩, one_mem _, one_ne_zero, (div_one _).symm⟩

end w_arith.V.SchemeSetting_1
