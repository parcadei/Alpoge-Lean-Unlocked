import P.DominantModulus_M75304

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

def skolem_positivity_property : Prop :=
  ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), Function.Injective β → (∀ i, β i ≠ 0) →
    (∀ m, expPolySum_1 β Q m = 0) → ∀ i, Q i = 0

def skolem_root_condition : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q ∧
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ abc_tuple_condition β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def skolem_positivity_bound_condition (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u →
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (τ : K →+* K),
      Module.finrank ℚ K ≤ k.factorial ∧ (∀ x, σ (τ x) = starRingEnd ℂ (σ x)) ∧
      ∀ r < skolemPeriod_1 k, ∃ (s : ℕ) (β : Fin s → K) (Q : Fin s → K[X]) (D : K), D ≠ 0 ∧
        positivity_bound (B k H) D ∧ (∀ i, positivity_bound (B k H) (β i)) ∧
        (∀ i j, positivity_bound (B k H) ((Q i).coeff j)) ∧
        IsClassForm_1 u (skolemPeriod_1 k) r (fun i => σ (β i))
          (fun i => C (σ D)⁻¹ * (Q i).map σ)

def exists_computable_skolem_positivity_bound : Prop := ∃ B : ℕ → ℕ → ℕ, Computable₂ B ∧ skolem_positivity_bound_condition B

def skolem_positivity_criterion_3 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k ∧ abc_tuple_condition β ∧
        ∀ i, ∃ j, β j = starRingEnd ℂ (β i) ∧ Q j = (Q i).map (starRingEnd ℂ)

def skolem_positivity_condition_6 : Prop :=
  skolem_positivity_property → skolem_root_condition → skolem_positivity_criterion_3

def skolem_sequence_condition_2 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      0 < s → ¬IsOscillatingClass_1 β Q →
        ∃ i, β i = (dominantModulus_1 β : ℂ) ∧ (Q i).natDegree = dominantDegree_1 β Q

def skolem_growth_condition : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      0 < s → ¬IsStableClass_1 β Q → ¬IsOscillatingClass_1 β Q →
        1 ≤ dominantDegree_1 β Q ∧ ∃ j ∈ dominantIndices_1 β,
          β j ≠ (dominantModulus_1 β : ℂ) ∧ (Q j).natDegree = dominantDegree_1 β Q

def skolem_sign_condition : Prop :=
  skolem_positivity_criterion_3 → skolem_sequence_condition_2 → skolem_growth_condition → skolem_sign_condition_1

def skolem_positivity_condition : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ skolem_positivity_bound_3 N

def skolem_positivity_condition_1 : Prop :=
  ∃ N W : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ W ∧ skolem_positivity_witness_bound N W

def skolem_positivity_bound_spec (N' : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (N k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      dominantCount_1 β Q = 6 → ¬IsCriticalClass_1 7 β Q → ¬IsStableClass_1 β Q →
        ∃ m, N ≤ m ∧ m ≤ N' N k H ∧ u (skolemPeriod_1 k * m + r) < 0

def skolem_dominance_condition : Prop :=
  ∃ N' : ℕ × ℕ × ℕ → ℕ, Computable N' ∧ skolem_positivity_bound_spec fun N k H => N' (N, k, H)

def skolem_eventual_positivity : Prop :=
  skolem_sign_condition_1 → skolem_positivity_condition → skolem_positivity_condition_1 → skolem_dominance_condition →
    ClassDichotomyEffective_1 fun _ β Q => IsTameClass_1 β Q

def skolem_threshold_condition : Prop :=
  ∀ a init : List ℤ, IsRecList_1 a init →
    IsRecurrence_1 a.length (recurrence_size a init) (fun i => a.get i) (listRecurrence_1 a init)

def skolem_positivity_criterion_1 : Prop :=
  ∀ P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop, ClassDichotomyEffective_1 P →
    PositivityDecisionOn_1 P ∧ UltimatePositivityDecisionOn_1 P

end w_arith.Roth_1.Positivity_1
