module

public import P.MinpolyEqOfMonicIrreducible_M26907
public import P.MemPrimeValuationSet_M45037

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField

namespace ExtendedRiemannHypothesis_1.GaloisLogMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem log_place_weight_eq (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (p : PadicComplexValuation L) :
    w.log_place_weight p = Real.log ((p.1.P : ℕ) : ℝ) / Module.finrank ℚ L := by
  simp only [Ext.log_place_weight]
  rw [← Module.finrank_eq_card_basis w.b]

theorem log_place_weight_nonneg (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (p : PadicComplexValuation L) : 0 ≤ w.log_place_weight p := by
  rw [log_place_weight_eq]
  exact div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem harmonic_sum_le_one_add_log (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ)) ≤ 1 + Real.log M := by
  calc ∑ n ∈ Finset.range (M + 1), (1 / (n : ℝ))
      = (harmonic M : ℝ) := by
        rw [Finset.sum_range_succ']
        simp [harmonic]
    _ ≤ 1 + Real.log M := harmonic_le_one_add_log M

theorem sum_log_place_weight_div_prime_le (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (M : ℕ) (s : Finset (PadicComplexValuation L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) ≤ M) :
    ∑ p ∈ s, w.log_place_weight p / ((p.1.P : ℕ) : ℝ) ≤ Real.log M * (1 + Real.log M) := by
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset Nat.Primes, ∀ P : Nat.Primes, P ∈ S ↔ (P : ℕ) ≤ M :=
    ⟨(Finset.range (M + 1)).preimage (fun P : Nat.Primes => (P : ℕ))
      (fun a _ b _ hab => Subtype.ext hab), fun _ =>
      (Finset.mem_preimage.trans Finset.mem_range).trans Nat.lt_succ_iff⟩
  let e : Nat.Primes ↪ ℕ := ⟨fun P => (P : ℕ), fun a b hab => Subtype.ext hab⟩
  have hsub : s ⊆ com_125.Field.Quantitative_1.places_above_primes (L := L) S :=
    fun p hp => (com_125.Field.Quantitative_1.mem_prime_valuation_set S p).2 ((hS _).2 (hs p hp))
  have h := com_125.Field.Quantitative_1.sum_over_prime_window (L := L) S (fun P => 1 / ((P : ℕ) : ℝ))
  have h_le_2254 : 0 ≤ Real.log M := Real.log_natCast_nonneg M
  calc ∑ p ∈ s, w.log_place_weight p / ((p.1.P : ℕ) : ℝ)
      ≤ ∑ p ∈ com_125.Field.Quantitative_1.places_above_primes (L := L) S,
          w.log_place_weight p / ((p.1.P : ℕ) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg (log_place_weight_nonneg w p) (Nat.cast_nonneg _))
    _ = ∑ P ∈ S.filter (fun P => Num_100 L P),
          Real.log ((P : ℕ) : ℝ) * (1 / ((P : ℕ) : ℝ)) := by
        rw [← h]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [log_place_weight_eq]
        ring
    _ ≤ ∑ P ∈ S, Real.log M * (1 / ((P : ℕ) : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_).trans
          (Finset.sum_le_sum fun P hP => ?_)
        · intro P _ _
          exact mul_nonneg (Real.log_natCast_nonneg _) (by positivity)
        · have h_loc_14038 : (P : ℕ) ≤ M := (hS P).1 hP
          exact mul_le_mul_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast P.2.pos) (by exact_mod_cast h_loc_14038)) (by positivity)
    _ = Real.log M * ∑ n ∈ S.map e, (1 / (n : ℝ)) := by
        rw [← Finset.mul_sum, Finset.sum_map]
        rfl
    _ ≤ Real.log M * (1 + Real.log M) := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg ?_
          (fun n _ _ => by positivity)).trans (harmonic_sum_le_one_add_log M)) h_le_2254
        intro n hn
        obtain ⟨P, hP, rfl⟩ := Finset.mem_map.1 hn
        exact Finset.mem_range.2 (Nat.lt_succ_of_le ((hS P).1 hP))

theorem sum_log_place_weight_le_log (w : com_125.Field.Quantitative_1.FlatUltrafilterModel L) (Q : ℕ) (s : Finset (PadicComplexValuation L))
    (hs : ∀ p ∈ s, (p.1.P : ℕ) = Q) : ∑ p ∈ s, w.log_place_weight p ≤ Real.log Q := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simpa using Real.log_natCast_nonneg Q
  · have hsub : s ⊆ com_125.Field.Quantitative_1.places_above_primes (L := L) {p₀.1.P} := fun p hp => by
      rw [com_125.Field.Quantitative_1.mem_prime_valuation_set, Finset.mem_singleton]
      exact Subtype.ext ((hs p hp).trans (hs p₀ hp₀).symm)
    have h := com_125.Field.Quantitative_1.sum_over_prime_window (L := L) {p₀.1.P} (fun _ => (1 : ℝ))
    calc ∑ p ∈ s, w.log_place_weight p
        ≤ ∑ p ∈ com_125.Field.Quantitative_1.places_above_primes (L := L) {p₀.1.P}, w.log_place_weight p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_place_weight_nonneg w p)
      _ = ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes).filter (fun P => Num_100 L P),
            Real.log ((P : ℕ) : ℝ) * 1 := by
          rw [← h]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [log_place_weight_eq, mul_one]
      _ ≤ ∑ P ∈ ({p₀.1.P} : Finset Nat.Primes), Real.log ((P : ℕ) : ℝ) * 1 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun P _ _ => by rw [mul_one]; exact Real.log_natCast_nonneg _)
      _ = Real.log Q := by
          rw [Finset.sum_singleton, mul_one, hs p₀ hp₀]

end ExtendedRiemannHypothesis_1.GaloisLogMeasure

end
