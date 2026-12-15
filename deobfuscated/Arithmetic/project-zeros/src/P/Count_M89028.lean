module

public import P.ExistsUniformValuationBoundOfIsAlgebra_M61052

@[expose] public section

open Finset

namespace Ari_102.WeightedRingFiltration

open LogarithmicSum

set_option linter.unusedSectionVars false

variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem tensor_comparison_of_pointwise_family {κ : Type} [Fintype κ] [DecidableEq κ] (T : (∀ v, X v) → ℚ) :
    tensor_comparison (family_comparison_of_pointwise (X := fun _ : κ => X) fun _ => T) (exists_uniform_valuation_bound_of_is_algebraic (Fintype.card κ) T) :=
  tensor_comparison.sub' (fun _ f => f ∘ (Fintype.equivFin κ).symm) fun _ =>
    ((Fintype.equivFin κ).symm.prod_comp _).symm

theorem bounded_integral_data_estimate (S : (∀ v, X v) → ℚ) (T : (∀ v, Y v) → ℚ) (n a c : ι → ℕ) :
    tensor_comparison (family_comparison_of_pointwise fun i => exists_uniform_valuation_bound_of_is_algebraic (n i) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (a i) S) (exists_uniform_valuation_bound_of_is_algebraic (c i) T)))
      (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (∑ i, n i * a i) S) (exists_uniform_valuation_bound_of_is_algebraic (∑ i, n i * c i) T)) := by
  have e (b : ι → ℕ) : (Σ i, Fin (n i) × Fin (b i)) ≃ Fin (∑ i, n i * b i) :=
    Fintype.equivFinOfCardEq (by simp)
  refine tensor_comparison.sub' (fun _ z => (fun p => let s := (e a).symm p; (z s.1 s.2.1).1 s.2.2,
    fun q => let s := (e c).symm q; (z s.1 s.2.1).2 s.2.2)) fun x => ?_
  simp only [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic, exists_bounded_integer_kernel_generators, prod_mul_distrib, ← Fintype.prod_prod_type']
  simp only [← Fintype.prod_sigma']
  rw [← (e a).symm.prod_comp, ← (e c).symm.prod_comp]

def count_1 {j : ℕ} (ω : Fin j → ι) (i : ι) : ℕ := Fintype.card {l // ω l = i}

theorem sum_count_mul {j : ℕ} (ω : Fin j → ι) (a : ι → ℕ) :
    ∑ i, count_1 ω i * a i = ∑ l, a (ω l) := by
  rw [← Fintype.sum_fiberwise' ω a]
  simp only [sum_const, card_univ, smul_eq_mul, count_1]

theorem exists_equiv_of_count_fibres {j : ℕ} (ω : Fin j → ι) (B : ι → (∀ v, X v) → ℚ) :
    ∃ g : ∀ v, (Fin j → X v) → ∀ i, Fin (count_1 ω i) → X v, ∀ x,
      family_comparison_of_pointwise (X := fun _ => X) (fun l => B (ω l)) x =
        family_comparison_of_pointwise (fun i => exists_uniform_valuation_bound_of_is_algebraic (count_1 ω i) (B i)) fun v => g v (x v) := by
  refine ⟨fun _ f i k => f ((Fintype.equivFin _).symm k).1, fun x => ?_⟩
  simp only [family_comparison_of_pointwise, exists_uniform_valuation_bound_of_is_algebraic]
  rw [← Fintype.prod_fiberwise ω]
  exact prod_congr rfl fun i _ => Fintype.prod_equiv (Fintype.equivFin _) _ _ fun l => by
    rw [Equiv.symm_apply_apply, l.2]

variable [Nonempty V]

theorem rational_comparison_exp {T : (∀ v, X v) → ℚ} (hT : Integral T ∧ T ≠ 0) {m n : ℕ} (h : m ≤ n) :
    rational_family_comparison (Real.exp (exists_quartic_decomposition T * n)) (exists_uniform_valuation_bound_of_is_algebraic m T) (exists_uniform_valuation_bound_of_is_algebraic n T) :=
  (rational_family_comparison.comparison_span_powers hT.1 hT.2 (abs_eval_le_quartic_bound T) h).mono ((auxiliary_product_pow_le_exp (rational_family_bound_nonneg T) _).trans
    (Real.exp_le_exp.2 (by gcongr; exacts [rational_family_bound_nonneg T, Nat.sub_le n m])))

theorem functional_comparison_bound.prime_bound_finset_combination {B : ι → (∀ v, X v) → ℚ} {S : (∀ v, Y v) → ℚ} {T : (∀ v, Z v) → ℚ}
    (hS : Integral S ∧ S ≠ 0) (hT : Integral T ∧ T ≠ 0) {a c : ι → ℕ} {K : ι → ℝ} {η H : ℝ}
    (h : ∀ i (n : ℕ), functional_comparison_bound (K i * Real.exp (η * n)) (H ^ n) (exists_uniform_valuation_bound_of_is_algebraic n (B i))
      (exists_uniform_valuation_bound_of_is_algebraic n (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic (a i) S) (exists_uniform_valuation_bound_of_is_algebraic (c i) T))))
    {j : ℕ} (ω : Fin j → ι) {α β : ℕ} (hα : ∑ l, a (ω l) ≤ α) (hβ : ∑ l, c (ω l) ≤ β) :
    functional_comparison_bound ((∏ i, K i) * Real.exp (η * j)) (H ^ j * (Real.exp (exists_quartic_decomposition S * α) * Real.exp (exists_quartic_decomposition T * β)))
      (family_comparison_of_pointwise (X := fun _ => X) fun l => B (ω l)) (exists_bounded_integer_kernel_generators (exists_uniform_valuation_bound_of_is_algebraic α S) (exists_uniform_valuation_bound_of_is_algebraic β T)) := by
  obtain ⟨g, hg⟩ := exists_equiv_of_count_fibres ω B
  have hj : ∑ i, count_1 ω i = j := by simpa using sum_count_mul ω fun _ => 1
  refine ((((functional_comparison_bound.family_comparison_of_pointwise fun i => h i (count_1 ω i)).functional_comparison_of_tensor_comparison
    (bounded_integral_data_estimate S T (count_1 ω) a c)).functional_comparison_trans ((rational_comparison_exp hS ((sum_count_mul ω a).trans_le hα)).exists_bounded_integer_kernel_generators
    (rational_comparison_exp hT ((sum_count_mul ω c).trans_le hβ)))).fg_adjoin_and_is_transcendence_basis g hg).mono
    (by rw [prod_mul_distrib, ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hj])
    (by rw [prod_pow_eq_pow_sum, hj])

end Ari_102.WeightedRingFiltration
