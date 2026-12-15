import P.PolynomialCoefficientBound_M55684
import P.MapEvalNestedMvPolynomial_M23190

noncomputable section
namespace w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
open MvPolynomial NumberField AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality.intermediate_number_field_generator_bound (coeff_subst_eq_aeval bounded_split_coeff)

namespace coordinate_bound_of_specialization_zero

theorem eval_nested_algebra_map {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : eval_nested_mv_polynomial (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [eval_nested_mv_polynomial, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [eval_nested_mv_polynomial, subst] at hp ⊢ <;> rw [hp]

theorem height_coeff_subst_le {F γ ι : Type} [Field F] [NumberField F] [Fintype γ] {G : ℕ → ℕ} (hQ : quot_of_size_height_bound G)
    (c : γ → F) {q : MvPolynomial (γ ⊕ ι) ℤ} {N : ℕ} (hq : Bounded_1 N q) (α : ι →₀ ℕ) :
    ht ((subst c q).coeff α) ≤ G N * (1 + ∑ k, ht (c k)) := by
  rw [coeff_subst_eq_aeval]
  refine hQ N F γ c _ ⟨_, 1, bounded_split_coeff hq α, ?_, by simp, by simp⟩
  exact ⟨by simp, by simp; exact Nat.one_le_two_pow⟩

end coordinate_bound_of_specialization_zero

open coordinate_bound_of_specialization_zero in
theorem growth_bound_of_coset_bound (G : ℕ → ℕ) (hQ : quot_of_size_height_bound G) : coordinate_bound_of_specialization_zero G := by
  intro F γ K _ _ _ _ _ s N c T q t hq hgen hz
  refine ⟨subst c q, fun h => hgen ?_,
    (w_arith.V.CoprimeSumHypotheses.ArithmeticPolynomials_8.total_degree_subst_le_2 c q).trans hq.1, height_coeff_subst_le hQ c hq, ?_⟩
  · rw [eval_nested_algebra_map, h, map_zero]
  · have := eval_nested_algebra_map (S := F) c t q
    rw [Algebra.algebraMap_self, RingHom.coe_id, Function.id_comp] at this
    rw [← MvPolynomial.coe_aeval_eq_eval]
    exact this.symm.trans hz

end w_arith.Variants_1.FieldPointFunctor.exponential_arithmetic_degree_bound_1
