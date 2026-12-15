module
public import P.HomCongruenceOfTraceNondegenerate_M87273

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
open MvPolynomial
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)

namespace is_degree_preserving

variable {σ υ : Type}

theorem sum_elim_injective_left (β : υ →₀ ℕ) : Function.Injective fun a : σ →₀ ℕ => a.sumElim β := by
  intro a a' h
  have := congrArg (fun s => (Finsupp.sumFinsuppEquivProdFinsupp s).1) h
  simpa [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] using this

theorem sum_elim_eq_iff (a a' : σ →₀ ℕ) (b b' : υ →₀ ℕ) : a.sumElim b = a'.sumElim b' ↔ a = a' ∧ b = b' := by
  rw [← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a, b), ← Finsupp.sumFinsuppEquivProdFinsupp_symm_apply (a', b'),
    Finsupp.sumFinsuppEquivProdFinsupp.symm.injective.eq_iff, Prod.mk.injEq]

def weighted_sum_on_count_fibre (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) : MvPolynomial σ ℤ :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun a : σ →₀ ℕ => a.sumElim β) H.coeff
    (sum_elim_injective_left β).injOn)

theorem coeff_fiber_eq_coeff_sum_elim (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) (a : σ →₀ ℕ) :
    (weighted_sum_on_count_fibre β H).coeff a = H.coeff (a.sumElim β) := by
  rfl

theorem inf_weighted_fibre_le_add (β : υ →₀ ℕ) (H₁ H₂ : MvPolynomial (σ ⊕ υ) ℤ) : weighted_sum_on_count_fibre β (H₁ + H₂) = weighted_sum_on_count_fibre β H₁ + weighted_sum_on_count_fibre β H₂ := by
  ext a
  simp [coeff_fiber_eq_coeff_sum_elim]

theorem weighted_sum_on_count_fibre_monomial [DecidableEq σ] [DecidableEq υ] (β b : υ →₀ ℕ) (a : σ →₀ ℕ) (c : ℤ) :
    weighted_sum_on_count_fibre β (monomial (a.sumElim b) c) = if b = β then monomial a c else 0 := by
  ext x
  rw [coeff_fiber_eq_coeff_sum_elim, coeff_monomial]
  by_cases hb : b = β <;> by_cases ha : a = x <;> simp [hb, ha, coeff_monomial, sum_elim_eq_iff]

theorem coeff_subst_eq_aeval (p : σ → ℚ) (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (subst p H).coeff β = aeval p (weighted_sum_on_count_fibre β H) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | monomial s c =>
    obtain ⟨⟨a, b⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
    rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply, weighted_sum_on_count_fibre_monomial]
    have hX : (b.prod fun i k => (X i : MvPolynomial υ ℚ) ^ k) = monomial b 1 := by
      rw [monomial_eq, C_1, one_mul]
    have hC : (a.prod fun i k => (C (p i) : MvPolynomial υ ℚ) ^ k) = C (a.prod fun i k => p i ^ k) := by
      simp [map_finsuppProd]
    simp only [subst, aeval_monomial, Finsupp.prod_sumElim, Function.comp_def, Sum.elim_inl, Sum.elim_inr, hX, hC,
      C_mul_monomial, mul_one]
    rw [eq_intCast, ← map_intCast (C : ℚ →+* MvPolynomial υ ℚ), C_mul_monomial, coeff_monomial]
    by_cases hb : b = β <;> simp [hb, aeval_monomial]
  | add H₁ H₂ h₁ h₂ =>
    rw [subst, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ← subst, ← subst, h₁, h₂, inf_weighted_fibre_le_add, map_add]

theorem total_degree_weighted_sum_on_count_fibre_le (β : υ →₀ ℕ) (H : MvPolynomial (σ ⊕ υ) ℤ) :
    (weighted_sum_on_count_fibre β H).totalDegree ≤ H.totalDegree := by
  refine Finset.sup_le fun a ha => ?_
  have hs : a.sumElim β ∈ H.support := by
    rw [mem_support_iff, ← coeff_fiber_eq_coeff_sum_elim]; exact mem_support_iff.mp ha
  refine le_trans ?_ (le_totalDegree hs)
  rw [Finsupp.sum_sumElim]
  exact Nat.le_add_right _ _

end is_degree_preserving

open is_degree_preserving in
theorem degree_preservation : is_degree_preserving := by
  intro σ υ p H hH hsub
  obtain ⟨s, hs⟩ := MvPolynomial.ne_zero_iff.mp hH
  obtain ⟨⟨a, β⟩, rfl⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective s
  rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_apply] at hs
  refine ⟨weighted_sum_on_count_fibre β H, ?_, total_degree_weighted_sum_on_count_fibre_le β H, fun b => ⟨b.sumElim β, coeff_fiber_eq_coeff_sum_elim β H b⟩, ?_⟩
  · exact MvPolynomial.ne_zero_iff.mpr ⟨a, by rwa [coeff_fiber_eq_coeff_sum_elim]⟩
  · rw [← coeff_subst_eq_aeval, hsub]
    rfl

end w_arith.V.number_field_polynomial_2.exponential_integrability_inequality
