module
public import P.ExistsPolynomialOfIndependentRatios_M53709

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
open w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety w_arith.V Module

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

variable (A : V.CartierDivisor)

private theorem weighted_frame_finset_product {ι : Type} (t : Finset ι) (m : ι → ℕ) (g : ι → V.K)
    (hg : ∀ j ∈ t, A.Wei_100 (m j) (g j)) : A.Wei_100 (∑ j ∈ t, m j) (∏ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    intro x
    simpa using formal_relation_constant x (1 : k)
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    exact weighted_frame_polynomials_mul A (hg a (Finset.mem_insert_self a t))
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

theorem independent_section_ratios_common_degree (m : Fin V.dim → ℕ) (s s' : Fin V.dim → V.K)
    (h : ∀ i, A.Wei_100 (m i) (s i) ∧ A.Wei_100 (m i) (s' i) ∧ s' i ≠ 0)
    (hind : AlgebraicIndependent k fun i => s i / s' i) {m₀ : ℕ} (hm₀ : 0 < m₀) {f₀ : V.K} (hf₀ : f₀ ≠ 0)
    (hs₀ : A.Wei_100 m₀ f₀) : ∃ m σ, A.divisor_coordinate_condition m σ := by
  classical
  have hs' : ∀ j, s' j ≠ 0 := fun j => (h j).2.2
  have h_ne_zero_819 : f₀ * ∏ j, s' j ≠ 0 := mul_ne_zero hf₀ (Finset.prod_ne_zero_iff.mpr fun j _ => hs' j)
  refine ⟨m₀ + ∑ j, m j, Fin.cases (f₀ * ∏ j, s' j) (fun i => s i / s' i * (f₀ * ∏ j, s' j)),
    ?_, ?_, ?_, ?_⟩
  · exact Nat.add_pos_left hm₀ _
  · simpa using h_ne_zero_819
  · intro l
    refine Fin.cases ?_ (fun i => ?_) l
    · simpa using weighted_frame_polynomials_mul A hs₀ (weighted_frame_finset_product A Finset.univ m s' fun j _ => (h j).2.1)
    · have hi := Finset.mem_univ i
      have heq : s i / s' i * (f₀ * ∏ j, s' j) = f₀ * (s i * ∏ j ∈ Finset.univ.erase i, s' j) := by
        rw [← Finset.mul_prod_erase _ s' hi]
        field_simp [hs' i]
      have exists_weighted_homogeneous_monic_relation : m₀ + (m i + ∑ j ∈ Finset.univ.erase i, m j) = m₀ + ∑ j, m j := by
        rw [Finset.add_sum_erase _ m hi]
      simp only [Fin.cases_succ]
      rw [heq, ← exists_weighted_homogeneous_monic_relation]
      exact weighted_frame_polynomials_mul A hs₀ (weighted_frame_polynomials_mul A (h i).1
        (weighted_frame_finset_product A _ m s' fun j _ => (h j).2.1))
  · convert hind using 2 with l
    simp only [Fin.cases_succ, Fin.cases_zero]
    exact mul_div_cancel_right₀ _ h_ne_zero_819

end w_arith.MonotoneChainCompleteness.finite_set_bound_reduction
