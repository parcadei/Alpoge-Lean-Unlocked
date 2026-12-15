module
public import P.SkolemPeriod_M40951

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField Polynomial

def SkolemZerosPeriodic_1 (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin N → ℤ), (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    0 < P N ∧ ZerosPeriodicFrom_1 (recSeq_1 N c u0) (P N) (B N M)

def skolem_zero_condition_3 : Prop := ∃ B : ℕ → ℕ → ℕ, SkolemBound_1 B

def skolem_bound_condition_1 (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  abc_bound_condition_2 A → uniform_polynomial_bound_condition_3 C → SkolemZerosPeriodic_1 skolemPeriod_1 (combined_parameter_bound_1 A C)

def skolem_period_condition (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  abc_bound_condition_2 A → uniform_polynomial_bound_condition_3 C → SkolemBound_1 (combined_degree_bound_of_two_parameters A C)

def skolem_zero_condition_4 : Prop := effective_abc_condition → rational_abc_condition_2 → skolem_problem_condition

def skolem_periodicity : Prop := effective_abc_condition → rational_abc_condition_2 → SkolemDecidable_1

def skolem_uniform_bound : Prop := effective_abc_condition → rational_abc_condition_2 → SkolemZeroSet_1

def skolem_zero_problem : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] (N n : ℕ) (α : Fin n → F) (P : Fin n → F[X]),
    Function.Injective α → (∀ i, α i ≠ 0) → ∑ i, ((P i).natDegree + 1) ≤ N →
    (∀ k < N, expPolySum_1 α P k = 0) → ∀ i, P i = 0

def recurrence_of_characteristic_root_multiplicity : Prop :=
  ∀ (F : Type) [Field F] (N : ℕ) (c : Fin N → ℤ) (a : F) (m : ℕ), a ≠ 0 →
    (X - C a) ^ m ∣ (recurrence_polynomial N c).map (Int.castRingHom F) →
    ∀ j < m, satisfies_linear_recurrence N c (fun k => (k : F) ^ j * a ^ k)

def skolem_decision_condition : Prop :=
  (∀ (N : ℕ) (c u0 : Fin N → ℤ),
      (∀ k : Fin N, recSeq_1 N c u0 k = u0 k) ∧ satisfies_linear_recurrence N c (recSeq_1 N c u0)) ∧
    ∀ (R : Type) [CommRing R] (N : ℕ) (c : Fin N → ℤ) (s t : ℕ → R),
      satisfies_linear_recurrence N c s → satisfies_linear_recurrence N c t → (∀ k < N, s k = t k) → s = t

def skolem_problem_hypothesis : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c : Fin N → ℤ), (∀ i, |c i| ≤ M) →
    ∀ x : K, aeval x (recurrence_polynomial N c) = 0 → positivity_bound (M + 1) x

def skolem_finiteness_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (m : Fin n → ℕ)
    (b : Fin N → ℤ), Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, positivity_bound (M + 1) (α i)) → ∑ i, m i = N → (∀ k, |b k| ≤ M) →
    ∃ (D : K) (P : Fin n → K[X]), D ≠ 0 ∧ positivity_bound (recurrence_length_bound N M) D ∧
      (∀ i, (P i).degree < m i) ∧
      (∀ i j, positivity_bound (recurrence_length_bound N M) ((P i).coeff j)) ∧
      ∀ k : Fin N, D * (b k : K) = expPolySum_1 α P k

def skolem_decidability_condition_1 : Prop := skolem_zero_problem → skolem_finiteness_condition

def skolem_effectivity_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M : ℕ) (c u0 : Fin (N + 1) → ℤ),
    c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) → (∀ i, |u0 i| ≤ M) →
    Multiset.card ((recurrence_polynomial (N + 1) c).map (Int.castRingHom K)).roots = N + 1 →
    ∃ (n : ℕ) (α : Fin n → K) (D : K) (P : Fin n → K[X]), n ≤ N + 1 ∧ Function.Injective α ∧
      (∀ i, α i ≠ 0) ∧ (∀ i, positivity_bound (M + 1) (α i)) ∧
      (∀ x : K, aeval x (recurrence_polynomial (N + 1) c) = 0 → ∃ i, α i = x) ∧ D ≠ 0 ∧
      positivity_bound (recurrence_length_bound (N + 1) M) D ∧ (∀ i, (P i).natDegree < N + 1) ∧
      (∀ i j, positivity_bound (recurrence_length_bound (N + 1) M) ((P i).coeff j)) ∧
      ∀ k, D * (recSeq_1 (N + 1) c u0 k : K) = expPolySum_1 α P k

def skolem_problem_condition_1 : Prop :=
  recurrence_of_characteristic_root_multiplicity → skolem_decision_condition → skolem_problem_hypothesis → skolem_finiteness_condition → skolem_effectivity_condition

def skolem_problem_reduction : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (R : ℝ) (Q : K[X]), Q ≠ 0 → 1 ≤ R →
    (∀ j, positivity_bound R (Q.coeff j)) → ∀ k : ℤ, Q.eval (k : K) = 0 → |(k : ℝ)| ≤ R + 1

def skolem_problem_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (R : ℝ) (x : Fin n → K), 1 ≤ R →
    (∀ j, positivity_bound R (x j)) → formHeight_1 x ≤ Real.log R

def skolem_recurrence_condition : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M L R n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) → (∀ i, positivity_bound (M + 1) (α i)) →
    (∀ i, (P i).natDegree < N) → (∀ i j, positivity_bound R ((P i).coeff j)) → 0 < L →
    (∀ ζ : K, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ζ ^ L = 1) → ∀ r < L,
    ∃ (n' : ℕ) (β : Fin n' → K) (Q : Fin n' → K[X]), n' ≤ n ∧ abc_tuple_condition β ∧
      (∀ s, Q s ≠ 0) ∧ (∀ s, (Q s).natDegree < N) ∧
      (∀ s, positivity_bound (((M + 1) ^ L : ℕ) : ℝ) (β s)) ∧
      (∀ s j, positivity_bound (auxiliary_dimension N M L R) ((Q s).coeff j)) ∧
      ∀ m, expPolySum_1 α P (L * m + r) = expPolySum_1 β Q m

def skolem_degree_height_bound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (N M n : ℕ) (α : Fin n → K) (P : Fin n → K[X]),
    Module.finrank ℚ K ≤ N.factorial → n ≤ N → Function.Injective α → (∀ i, α i ≠ 0) →
    (∀ i, positivity_bound (M + 1) (α i)) → IntermediateField.adjoin ℚ (Set.range α) = ⊤ →
    (∀ i, (P i).natDegree < N) →
    (∀ i j, positivity_bound (recurrence_length_bound N M) ((P i).coeff j)) →
    ∀ r m, r < skolemPeriod_1 N → skolem_bound_2 A C N M < m →
      expPolySum_1 α P (skolemPeriod_1 N * m + r) = 0 →
      ∀ m', expPolySum_1 α P (skolemPeriod_1 N * m' + r) = 0

def skolem_recurrence_condition_2 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), skolem_problem_reduction → skolem_problem_bound →
    skolem_recurrence_condition → abc_bound_condition_2 A → uniform_polynomial_bound_condition_3 C → skolem_degree_height_bound A C

def skolem_recurrence_bound (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (N M : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) ≠ 0 → (∀ i, |c i| ≤ M) →
    (∀ i, |u0 i| ≤ M) →
    ZerosPeriodicFrom_1 (recSeq_1 (N + 1) c u0) (skolemPeriod_1 (N + 1))
      (skolemPeriod_1 (N + 1) * (skolem_bound_2 A C (N + 1) M + 1))

def skolem_zero_problem_1 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), skolem_effectivity_condition → skolem_degree_height_bound A C →
    skolem_recurrence_bound A C

def skolem_problem_conclusion : Prop :=
  ∀ (N : ℕ) (c u0 : Fin (N + 1) → ℤ), c (Fin.last N) = 0 → ∀ k,
    recSeq_1 (N + 1) c u0 (k + 1) = recSeq_1 N (fun i => c i.castSucc) (fun i => u0 i.succ) k

def skolem_decidability : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), skolem_problem_conclusion → skolem_recurrence_bound A C →
    SkolemZerosPeriodic_1 skolemPeriod_1 (combined_parameter_bound_1 A C)

def skolem_bound_of_periodic_zeros : Prop :=
  ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), SkolemZerosPeriodic_1 P B → SkolemBound_1 fun N M => B N M + P N

def skolem_recurrence_condition_1 : Prop :=
  ∀ (A : ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ → ℕ), Computable (fun q : ℕ × ℕ × ℕ => A q.1 q.2.1 q.2.2) →
    Computable (fun q : ℕ × ℕ => C q.1 q.2) →
    Computable skolemPeriod_1 ∧ Computable₂ (combined_parameter_bound_1 A C) ∧
      Computable₂ (combined_degree_bound_of_two_parameters A C)

def skolem_sequence_condition : Prop :=
  Computable fun q : (List ℤ × List ℤ) × ℕ => recSeqList_1 q.1.1 q.1.2 q.2

def skolem_decidability_condition : Prop :=
  skolem_sequence_condition → ∀ B : ℕ → ℕ → ℕ, Computable₂ B → SkolemBound_1 B → SkolemDecidable_1

def skolem_effectivity : Prop :=
  skolem_sequence_condition → ∀ (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ), Computable P → Computable₂ B →
    SkolemZerosPeriodic_1 P B → SkolemZeroSet_1

end w_arith.Roth_1.Subspace_1
