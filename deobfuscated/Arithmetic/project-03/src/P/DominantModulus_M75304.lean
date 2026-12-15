import P.SkolemPeriod_M40951
import P.ListRecurrence_M43655

noncomputable section

namespace w_arith.Roth_1.Positivity_1

open w_arith.Roth_1.Subspace_1 Polynomial

def IsRecurrence_1 (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ) : Prop :=
  IsLinearRecurrence_1 a u ∧ (recurrenceCharPoly_1 a).coeff 0 ≠ 0 ∧ (∀ i, |a i| ≤ H) ∧
    ∀ i < k, |u i| ≤ H

def IsClassForm_1 (u : ℕ → ℤ) (L r : ℕ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  Function.Injective β ∧ (∀ i, β i ≠ 0) ∧ (∀ i, Q i ≠ 0) ∧
    ∀ m, (u (L * m + r) : ℂ) = expPolySum_1 β Q m

def IsRecList_1 (a init : List ℤ) : Prop :=
  init.length = a.length ∧ (recurrenceCharPoly_1 fun i : Fin a.length => a.get i).coeff 0 ≠ 0

def dominantModulus_1 {s : ℕ} (β : Fin s → ℂ) : ℝ :=
  ((Finset.univ.sup fun i => ‖β i‖₊ : NNReal) : ℝ)

def dominantIndices_1 {s : ℕ} (β : Fin s → ℂ) : Finset (Fin s) :=
  Finset.univ.filter fun i => ‖β i‖ = dominantModulus_1 β

def dominantPart_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (x : ℝ) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices_1 β, (Q i).eval (x : ℂ) * β i ^ m).re

def dominantDegree_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  (dominantIndices_1 β).sup fun i => (Q i).natDegree

def dominantLead_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (m : ℕ) : ℝ :=
  (∑ i ∈ dominantIndices_1 β, (Q i).coeff (dominantDegree_1 β Q) * β i ^ m).re

def dominantCount_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : ℕ :=
  ∑ i ∈ dominantIndices_1 β, ((Q i).natDegree + 1)

def IsStableClass_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ X : ℝ, ∀ x : ℝ, X ≤ x → ∀ m : ℕ, 0 ≤ dominantPart_1 β Q x m

def IsOscillatingClass_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ m : ℕ, dominantLead_1 β Q m < 0

def IsCriticalClass_1 (c : ℝ) {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  ∃ (l z : ℂ) (A B C : ℝ), ‖l‖ = 1 ∧ ‖z‖ = 1 ∧ 0 < A ∧ 0 < |B| ∧ |B| < c * A ∧
    ∀ (x : ℝ) (m : ℕ), dominantPart_1 β Q x m =
      dominantModulus_1 β ^ m * ((A * x + C) * (1 - (l ^ m / z).re) + B * (l ^ m / z).im)

def IsTameClass_1 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) : Prop :=
  IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q ∨ dominantCount_1 β Q ≤ 5 ∨ dominantCount_1 β Q = 7 ∨
    (dominantCount_1 β Q = 6 ∧ ¬IsCriticalClass_1 7 β Q)

def ClassesSatisfy_1 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) (k : ℕ) (u : ℕ → ℤ) :
    Prop :=
  ∀ r < skolemPeriod_1 k, ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]),
    IsClassForm_1 u (skolemPeriod_1 k) r β Q → 0 < s → P s β Q

def ClassFormExists_1 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∃ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q

def ClassFormCount_1 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      ∑ i, ((Q i).natDegree + 1) ≤ k

def SignThresholdWith_1 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      0 < s → ∀ m, N k H ≤ m →
        0 < (u (skolemPeriod_1 k * m + r) : ℝ) * dominantPart_1 β Q m m

def SignThresholdEffective_1 : Prop := ∃ N : ℕ → ℕ → ℕ, Computable₂ N ∧ SignThresholdWith_1 N

def skolem_positivity_bound_3 (N : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      IsStableClass_1 β Q → ∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod_1 k * m + r)

def skolem_positivity_witness_bound (N W : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      IsOscillatingClass_1 β Q → ∀ M, N k H ≤ M →
        ∃ m, M ≤ m ∧ m < M + W k H ∧ u (skolemPeriod_1 k * m + r) < 0

def skolem_sign_condition_1 : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      0 < s → ¬IsStableClass_1 β Q → ¬IsOscillatingClass_1 β Q →
        6 ≤ dominantCount_1 β Q ∧ dominantCount_1 β Q ≠ 7

def skolem_positivity_bounds (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      dominantCount_1 β Q = 6 → ¬IsCriticalClass_1 7 β Q → ¬IsStableClass_1 β Q →
        (∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod_1 k * m + r) < 0) ∧
          ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod_1 k * m + r) < 0

def ClassDichotomyWith_1 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop)
    (N N' : ℕ → ℕ → ℕ) : Prop :=
  ∀ (k H : ℕ) (a : Fin k → ℤ) (u : ℕ → ℤ), IsRecurrence_1 k H a u → ∀ r < skolemPeriod_1 k,
    ∀ (s : ℕ) (β : Fin s → ℂ) (Q : Fin s → ℂ[X]), IsClassForm_1 u (skolemPeriod_1 k) r β Q →
      0 < s → P s β Q →
        (∀ m, N k H ≤ m → 0 ≤ u (skolemPeriod_1 k * m + r)) ∨
          ((∃ m, N k H ≤ m ∧ m ≤ N' k H ∧ u (skolemPeriod_1 k * m + r) < 0) ∧
            ∀ M, ∃ m, M ≤ m ∧ u (skolemPeriod_1 k * m + r) < 0)

def ClassDichotomyEffective_1 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ N N' : ℕ → ℕ → ℕ, Computable₂ N ∧ Computable₂ N' ∧ ClassDichotomyWith_1 P N N'

def PositivityDecisionOn_1 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList_1 a init →
    ClassesSatisfy_1 P a.length (listRecurrence_1 a init) →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m)

def UltimatePositivityDecisionOn_1 (P : (s : ℕ) → (Fin s → ℂ) → (Fin s → ℂ[X]) → Prop) : Prop :=
  ∃ f : List ℤ × List ℤ → Bool, Computable f ∧ ∀ a init : List ℤ, IsRecList_1 a init →
    ClassesSatisfy_1 P a.length (listRecurrence_1 a init) →
      (f (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence_1 a init m)

def PositivityStableOrOscillating_1 : Prop :=
  ClassDichotomyEffective_1 (fun _ β Q => IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q) ∧
    PositivityDecisionOn_1 (fun _ β Q => IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q) ∧
      UltimatePositivityDecisionOn_1 (fun _ β Q => IsStableClass_1 β Q ∨ IsOscillatingClass_1 β Q)

def PositivitySimpleDominant_1 : Prop :=
  PositivityDecisionOn_1 (fun _ β Q => dominantDegree_1 β Q = 0) ∧
    UltimatePositivityDecisionOn_1 (fun _ β Q => dominantDegree_1 β Q = 0)

def PositivityTame_1 : Prop :=
  ClassDichotomyEffective_1 (fun _ β Q => IsTameClass_1 β Q) ∧
    PositivityDecisionOn_1 (fun _ β Q => IsTameClass_1 β Q) ∧
      UltimatePositivityDecisionOn_1 (fun _ β Q => IsTameClass_1 β Q)

def PositivityOrderFive_1 : Prop :=
  ∃ f g : List ℤ × List ℤ → Bool, Computable f ∧ Computable g ∧
    ∀ a init : List ℤ, IsRecList_1 a init → a.length ≤ 5 →
      (f (a, init) = true ↔ ∀ m, 0 ≤ listRecurrence_1 a init m) ∧
        (g (a, init) = true ↔ ∀ᶠ m in Filter.atTop, 0 ≤ listRecurrence_1 a init m)

end w_arith.Roth_1.Positivity_1
