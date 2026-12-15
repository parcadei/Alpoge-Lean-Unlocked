module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g M : ℕ}

private lemma mem_span_relation_terms {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    (y : ι → K) (n : ℕ) :
    local_sq_error_cutoff_estimate B y n = Submodule.span B (Set.range (relation_term_combination y : (Fin n → ι) → K)) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · induction n with
    | zero =>
      rw [local_sq_error_cutoff_estimate, pow_zero, Submodule.one_eq_span]
      refine Submodule.span_mono ?_
      rintro _ rfl
      exact ⟨Fin.elim0, by simp [relation_term_combination]⟩
    | succ n ih =>
      rw [local_sq_error_cutoff_estimate, pow_succ]
      refine Submodule.mul_le.2 fun a ha b hb => ?_
      have ha' : a ∈ Submodule.span B (Set.range (relation_term_combination y : (Fin n → ι) → K)) := ih ha
      have hmul : Submodule.span B (Set.range (relation_term_combination y : (Fin n → ι) → K)) *
          Submodule.span B (Set.range y) ≤
          Submodule.span B (Set.range (relation_term_combination y : (Fin (n + 1) → ι) → K)) := by
        rw [Submodule.span_mul_span]
        refine Submodule.span_le.2 ?_
        rintro _ ⟨_, ⟨β, rfl⟩, _, ⟨i, rfl⟩, rfl⟩
        refine Submodule.subset_span ⟨Fin.snoc β i, ?_⟩
        simp [relation_term_combination, Fin.prod_univ_castSucc]
      exact hmul (Submodule.mul_mem_mul ha' hb)
  · rintro _ ⟨β, rfl⟩
    exact monomial_mem_span_1 B y β

theorem finrank_le_card_pow {B K ι : Type} [CommRing B] [Nontrivial B] [Field K] [Algebra B K] [Fintype ι]
    (y : ι → K) (n : ℕ) : Module.finrank B (local_sq_error_cutoff_estimate B y n) ≤ Fintype.card ι ^ n := by
  rw [mem_span_relation_terms]
  have h := finrank_range_le_card (R := B) (relation_term_combination y : (Fin n → ι) → K)
  rw [Fintype.card_fun, Fintype.card_fin] at h
  exact h

end w_arith.AbelianHeights_1.PolynomialRelations_11
