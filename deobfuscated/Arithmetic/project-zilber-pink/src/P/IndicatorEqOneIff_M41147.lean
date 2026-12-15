module
public import P.FgAdjoinAndIsTranscendenceBasis_M02841

@[expose] public section

namespace Ari_102.PolynomialEliminationData
open Finset FiniteCombinatorics_1 Classical
open Fintype (card)
noncomputable section
open W (F)

lemma indicator_eq_one_iff_3 (p : Prop) : (algebraic_independent_of_adjoin_eq_top p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [algebraic_independent_of_adjoin_eq_top, hp]

lemma exists_unique_boolean_support (a : Bool → F) (h : ¬ (a false = 1 ∧ a true = 1)) :
    ∃! s : finite_support_data, ∀ c, a c = algebraic_independent_of_adjoin_eq_top (s = some c) := by
  simp only [indep_congr_1, Bool.forall_bool, ExistsUnique] at h ⊢
  generalize a false = x, a true = y at h ⊢
  revert x y
  decide

variable {V B : Type} [Fintype V]

lemma support_count_indicator_eq (σ : ℕ) (a : V → Bool → F) (h : ∀ v, ¬ (a v false = 1 ∧ a v true = 1)) :
    ∑ st : V → finite_support_data, (algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * algebraic_independent_of_adjoin_eq_top (∀ v c, a v c = algebraic_independent_of_adjoin_eq_top (st v = some c)) : DifferentialHeightData) =
      algebraic_independent_of_adjoin_eq_top (∀ c, #{v | a v c = 1} ≤ σ) := by
  choose s hs hu using fun v => exists_unique_boolean_support (a v) (h v)
  have key : ∀ st : V → finite_support_data, (∀ v c, a v c = algebraic_independent_of_adjoin_eq_top (st v = some c)) ↔ st = s := fun st =>
    ⟨fun H => funext fun v => hu v _ (H v), by rintro rfl; exact hs⟩
  simp_rw [indicator_congr (key _), mul_comm (algebraic_independent_of_adjoin_eq_top (support_size_condition σ _) : DifferentialHeightData), sum_indicator_eq_mul]
  refine indicator_congr (forall_congr' fun c => ?_)
  simp_rw [hs, indicator_eq_one_iff_3]

lemma sum_over_boolean_support [Fintype B] (σ : ℕ) (g : V → finite_support_data → DifferentialHeightData) (g' : V → (Bool ⊕ B → F) → DifferentialHeightData)
    (hg : ∀ v s, g v s = ∑ b : Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, b (.inl c) = algebraic_independent_of_adjoin_eq_top (s = some c)) * g' v b)
    (hz : ∀ v b, b (.inl false) = 1 → b (.inl true) = 1 → g' v b = 0) :
    ∑ st : V → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g v (st v) =
      ∑ β : V → Bool ⊕ B → F, algebraic_independent_of_adjoin_eq_top (∀ c, #{v | β v (.inl c) = 1} ≤ σ) * ∏ v, g' v (β v) := by
  calc ∑ st : V → finite_support_data, algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * ∏ v, g v (st v)
      = ∑ st : V → finite_support_data, ∑ β : V → Bool ⊕ B → F,
          algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * algebraic_independent_of_adjoin_eq_top (∀ v c, β v (.inl c) = algebraic_independent_of_adjoin_eq_top (st v = some c)) * ∏ v, g' v (β v) := by
        refine sum_congr rfl fun st _ => ?_
        simp_rw [hg, Fintype.prod_sum, mul_sum, prod_mul_distrib, prod_indicator_eq_indicator_forall, mul_assoc]
    _ = ∑ β : V → Bool ⊕ B → F, (∑ st : V → finite_support_data,
          algebraic_independent_of_adjoin_eq_top (support_size_condition σ st) * algebraic_independent_of_adjoin_eq_top (∀ v c, β v (.inl c) = algebraic_independent_of_adjoin_eq_top (st v = some c))) * ∏ v, g' v (β v) := by
        rw [sum_comm]; simp_rw [sum_mul]
    _ = _ := by
        refine sum_congr rfl fun β _ => ?_
        by_cases hb : ∀ v, ¬ (β v (.inl false) = 1 ∧ β v (.inl true) = 1)
        · exact congrArg (· * _) (support_count_indicator_eq σ (fun v c => β v (.inl c)) hb)
        · push Not at hb
          obtain ⟨v, h1, h2⟩ := hb
          rw [prod_eq_zero (mem_univ v) (hz v _ h1 h2), mul_zero, mul_zero]

lemma sum_split_assignments {Q R U C : Type} [Fintype Q] [Fintype R] [Fintype U] [Fintype C]
    (G : (Q → R → F) → (Q × U → C → F) → DifferentialHeightData) :
    ∑ ω : Q → R ⊕ U × C → F, G (fun q r => ω q (.inl r)) (fun v b => ω v.1 (.inr (v.2, b))) = ∑ κ, ∑ β, G κ β := by
  let e : (Q → R ⊕ U × C → F) ≃ (Q → R → F) × (Q × U → C → F) :=
    { toFun := fun ω => (fun q r => ω q (.inl r), fun v b => ω v.1 (.inr (v.2, b)))
      invFun := fun p q => Sum.elim (p.1 q) fun x => p.2 (q, x.1) x.2
      left_inv := fun ω => by funext q x; rcases x with r | ⟨u, c⟩ <;> rfl
      right_inv := fun p => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun ω => rfl

end
end Ari_102.PolynomialEliminationData
