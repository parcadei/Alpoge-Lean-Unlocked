module

public import P.FgAdjoinAndIsTranscendenceBasis_M02841

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma indicator_eq_one_iff_3 (p : Prop) : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by
  by_cases h : p <;> simp [h]

lemma exists_unique_boolean_support (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : finite_support_data, ∀ c, a c = algebraic_independent_of_adjoin_eq_top (s = some c) := by
  have two : ∀ x : F, x = 0 ∨ x = 1 := by decide
  refine existsUnique_of_exists_of_unique ?_ fun s t hs ht => ?_
  · rcases two (a false) with h0 | h0 <;> rcases two (a true) with h1 | h1
    · exact ⟨none, by simp [h0, h1]⟩
    · exact ⟨some true, by simp [h0, h1]⟩
    · exact ⟨some false, by simp [h0, h1]⟩
    · exact absurd ⟨h0, h1⟩ h
  · refine Option.ext fun c => ?_
    rw [← indicator_eq_one_iff_3 (s = some c), ← indicator_eq_one_iff_3 (t = some c), ← hs, ← ht]

variable {V B : Type} [Fintype V]

lemma support_count_indicator_eq (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → finite_support_data, (algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * algebraic_independent_of_adjoin_eq_top (∀ v c, a v c = algebraic_independent_of_adjoin_eq_top (st v = some c)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_boolean_support (a v) (h v)
  have e : ∀ st : V → finite_support_data, (∀ v c, a v c = algebraic_independent_of_adjoin_eq_top (st v = some c)) ↔ st = s :=
    fun st => ⟨fun H => funext fun v => hu v _ (H v), fun H v => H ▸ hs v⟩
  simp only [e, mul_comm (algebraic_independent_of_adjoin_eq_top (support_size_condition σ _))]
  rw [sum_indicator_eq_mul s fun st => algebraic_independent_of_adjoin_eq_top (support_size_condition σ st)]
  refine indicator_congr (forall_congr' fun c => ?_)
  simp only [hs _ c, indicator_eq_one_iff_3]

lemma sum_over_boolean_support [Fintype B] (σ : ℕ) (g : V → finite_support_data → DifferentialHeightData) (g' : V → (Bool ⊕ B → F) → DifferentialHeightData)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  simp only [hg, ← sum_pi_prod_eq_prod_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  rw [← sum_mul]
  by_cases h : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
  · rw [support_count_indicator_eq σ (fun v c => β v (.inl c)) h]
  · push Not at h
    obtain ⟨v, h0, h1⟩ := h
    rw [prod_eq_zero (mem_univ v) (hz v _ h0 h1), mul_zero, mul_zero]

lemma sum_split_assignments {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → DifferentialHeightData) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv
    ⟨fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b))),
      fun p q => Sum.elim (p.1 q) fun r => p.2 (q, r.1) r.2, fun ω => ?_, fun _ => rfl⟩ _ _ fun _ => rfl
  funext q r
  cases r <;> rfl

end
end Ari_102.PolynomialEliminationData
