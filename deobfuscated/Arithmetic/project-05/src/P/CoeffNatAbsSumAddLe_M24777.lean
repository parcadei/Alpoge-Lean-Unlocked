module
public import P.DirectionalDerivativeNonnegCriterion_M94209

public section

noncomputable section

namespace w_arith.witt_homogeneous_certificate.polynomial_height_condition_1

open MvPolynomial

variable {K σ : Type} [Field K] (v : AbsoluteValue K ℝ)

private theorem absolute_size_eq_sum_of_support_subset (p : MvPolynomial σ K) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    mvp_100 v p = ∑ μ ∈ S, v (p.coeff μ) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, map_zero]

private theorem polynomial_absolute_size_nonneg (p : MvPolynomial σ K) : 0 ≤ mvp_100 v p :=
  Finset.sum_nonneg fun _ _ => v.nonneg _

private theorem coefficient_norm_nonneg (p : MvPolynomial σ K) : 0 ≤ coefficient_norm v p :=
  Real.iSup_nonneg fun _ => v.nonneg _

private theorem coeff_le_coefficient_norm (p : MvPolynomial σ K) (μ : σ →₀ ℕ) : v (p.coeff μ) ≤ coefficient_norm v p := by
  by_cases hμ : μ ∈ p.support
  · exact le_ciSup (f := fun ν : p.support => v (p.coeff ν)) (Set.finite_range _).bddAbove ⟨μ, hμ⟩
  · rw [notMem_support_iff.mp hμ, map_zero]
    exact coefficient_norm_nonneg v p

private theorem coefficient_norm_le (p : MvPolynomial σ K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ μ, v (p.coeff μ) ≤ c) : coefficient_norm v p ≤ c :=
  Real.iSup_le (fun μ => h μ) hc

private theorem sum_nat_abs_coeff_monomial_2 (μ : σ →₀ ℕ) (c : K) : mvp_100 v (monomial μ c) = v c := by
  classical
  rw [absolute_size_eq_sum_of_support_subset v _ (support_monomial_subset (s := μ) (a := c)), Finset.sum_singleton,
    coeff_monomial, ite_eq_left_iff.mpr fun h => (h rfl).elim]

private theorem coe_107 (p p' : MvPolynomial σ K) :
    mvp_100 v (p + p') ≤ mvp_100 v p + mvp_100 v p' := by
  classical
  rw [absolute_size_eq_sum_of_support_subset v _ support_add, absolute_size_eq_sum_of_support_subset v p Finset.subset_union_left,
    absolute_size_eq_sum_of_support_subset v p' Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by simpa using v.add_le (p.coeff μ) (p'.coeff μ)

private theorem polynomial_size_product_bound_3 (p p' : MvPolynomial σ K) :
    mvp_100 v (p * p') ≤ mvp_100 v p * mvp_100 v p' := by
  classical
  have height_bound_prod : p * p' = ∑ α ∈ p.support, ∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β) := by
    conv_lhs => rw [p.as_sum, p'.as_sum]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul_monomial]
  have house_zero_2 : mvp_100 v (0 : MvPolynomial σ K) = 0 := by simp [mvp_100]
  calc mvp_100 v (p * p')
      ≤ ∑ α ∈ p.support, mvp_100 v (∑ β ∈ p'.support, monomial (α + β) (p.coeff α * p'.coeff β)) := by
        rw [height_bound_prod]; exact Finset.le_sum_of_subadditive _ house_zero_2.le (coe_107 v) _ _
    _ ≤ ∑ α ∈ p.support, ∑ β ∈ p'.support, v (p.coeff α) * v (p'.coeff β) := by
        refine Finset.sum_le_sum fun α _ => ?_
        refine (Finset.le_sum_of_subadditive _ house_zero_2.le (coe_107 v) _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun β _ => by rw [sum_nat_abs_coeff_monomial_2, map_mul]
    _ = mvp_100 v p * mvp_100 v p' := by rw [mvp_100, mvp_100, Finset.sum_mul_sum]

private theorem coefficient_norm_mul_le (wed_100 : IsNonarchimedean v) (p p' : MvPolynomial σ K) :
    coefficient_norm v (p * p') ≤ coefficient_norm v p * coefficient_norm v p' := by
  classical
  have hc := mul_nonneg (coefficient_norm_nonneg v p) (coefficient_norm_nonneg v p')
  refine coefficient_norm_le v _ hc fun μ => ?_
  rw [coeff_mul]
  refine Finset.sum_induction _ (fun x => v x ≤ coefficient_norm v p * coefficient_norm v p') ?_ ?_ ?_
  · exact fun a b ha hb => (wed_100 a b).trans (max_le ha hb)
  · rw [map_zero]; exact hc
  · intro x _
    rw [map_mul]
    exact mul_le_mul (coeff_le_coefficient_norm v p _) (coeff_le_coefficient_norm v p' _) (v.nonneg _) (coefficient_norm_nonneg v p)

private theorem absolute_size_one : mvp_100 v (1 : MvPolynomial σ K) = 1 := by
  rw [← C_1, C_apply, sum_nat_abs_coeff_monomial_2, map_one]

private theorem coefficient_norm_one_le : coefficient_norm v (1 : MvPolynomial σ K) ≤ 1 := by
  classical
  refine coefficient_norm_le v _ zero_le_one fun μ => ?_
  rw [coeff_one]
  split_ifs <;> simp

theorem absolute_value_bound_holds_2 : absolute_value_bound_10 := by
  intro K _ v σ α s f
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [absolute_size_one], fun _ => by simpa using coefficient_norm_one_le v⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    refine ⟨(polynomial_size_product_bound_3 v _ _).trans (mul_le_mul_of_nonneg_left ih.1 (polynomial_absolute_size_nonneg v _)), fun wed_100 => ?_⟩
    exact (coefficient_norm_mul_le v wed_100 _ _).trans (mul_le_mul_of_nonneg_left (ih.2 wed_100) (coefficient_norm_nonneg v _))

end w_arith.witt_homogeneous_certificate.polynomial_height_condition_1
