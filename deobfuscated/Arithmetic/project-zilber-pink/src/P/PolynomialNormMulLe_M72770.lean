import Mathlib
import P.BoundedCoefficientFamily_M44476

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.G

namespace WeierstrassCoordinates_2

open MvPolynomial

variable {σ τ : Type}

theorem coefficient_complexity_eq_sum_of_support_subset (f : MvPolynomial σ ℤ) (S : Finset (σ →₀ ℕ))
    (h : f.support ⊆ S) : coefficient_complexity f = ∑ m ∈ S, (f.coeff m).natAbs := by
  unfold coefficient_complexity
  refine Finset.sum_subset h ?_
  intro m _ hm
  rw [notMem_support_iff.mp hm]
  rfl

theorem coefficient_complexity_add_le_2 (f g : MvPolynomial σ ℤ) : coefficient_complexity (f + g) ≤ coefficient_complexity f + coefficient_complexity g := by
  classical
  rw [coefficient_complexity_eq_sum_of_support_subset (f + g) (f.support ∪ g.support) support_add,
    coefficient_complexity_eq_sum_of_support_subset f (f.support ∪ g.support) Finset.subset_union_left,
    coefficient_complexity_eq_sum_of_support_subset g (f.support ∪ g.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun m _ => ?_
  rw [MvPolynomial.coeff_add]
  exact Int.natAbs_add_le _ _

theorem coefficient_complexity_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_complexity (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficient_complexity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coefficient_complexity]
  | insert a s is_unit_of_invertible_change ih =>
    rw [Finset.sum_insert is_unit_of_invertible_change, Finset.sum_insert is_unit_of_invertible_change]
    exact (coefficient_complexity_add_le_2 _ _).trans (Nat.add_le_add_left ih _)

theorem coefficient_complexity_monomial (m : σ →₀ ℕ) (c : ℤ) : coefficient_complexity (monomial m c) = c.natAbs := by
  classical
  rw [coefficient_complexity_eq_sum_of_support_subset _ {m} support_monomial_subset, Finset.sum_singleton,
    coeff_monomial, if_pos rfl]

theorem polynomial_norm_mul_le (f g : MvPolynomial σ ℤ) : coefficient_complexity (f * g) ≤ coefficient_complexity f * coefficient_complexity g := by
  have e : f * g = ∑ a ∈ f.support, ∑ b ∈ g.support,
      monomial (a + b) (f.coeff a * g.coeff b) := by
    conv_lhs => rw [as_sum f, as_sum g]
    rw [Finset.sum_mul_sum]
    simp only [monomial_mul]
  rw [e]
  refine (coefficient_complexity_sum_le _ _).trans ?_
  unfold coefficient_complexity
  rw [Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (coefficient_complexity_sum_le _ _).trans ?_
  refine le_of_eq (Finset.sum_congr rfl fun b _ => ?_)
  rw [coefficient_complexity_monomial, Int.natAbs_mul]

theorem coefficient_complexity_one_le : coefficient_complexity (1 : MvPolynomial σ ℤ) ≤ 1 := by
  rw [one_def, coefficient_complexity_monomial]
  rfl

theorem coefficient_complexity_constant (c : ℤ) : coefficient_complexity (C c : MvPolynomial σ ℤ) = c.natAbs := by
  rw [C_apply, coefficient_complexity_monomial]

theorem coefficient_complexity_pow_le (f : MvPolynomial σ ℤ) (n : ℕ) : coefficient_complexity (f ^ n) ≤ coefficient_complexity f ^ n := by
  induction n with
  | zero => simpa using (coefficient_complexity_one_le (σ := σ))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem coefficient_complexity_prod_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coefficient_complexity (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficient_complexity (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (coefficient_complexity_one_le (σ := σ))
  | insert a s is_unit_of_invertible_change ih =>
    rw [Finset.prod_insert is_unit_of_invertible_change, Finset.prod_insert is_unit_of_invertible_change]
    exact (polynomial_norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

theorem exponent_le_total_degree (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  by_cases hi : i ∈ m.support
  · exact Finset.single_le_sum (f := fun j => m j) (fun _ _ => Nat.zero_le _) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Nat.zero_le _

theorem sum_exponents_tsub_le (m n : σ →₀ ℕ) :
    ((m - n : σ →₀ ℕ).sum fun _ e => e) ≤ m.sum fun _ e => e := by
  classical
  show ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j ≤ ∑ j ∈ m.support, m j
  calc ∑ j ∈ (m - n : σ →₀ ℕ).support, (m - n : σ →₀ ℕ) j
      ≤ ∑ j ∈ m.support, (m - n : σ →₀ ℕ) j :=
        Finset.sum_le_sum_of_subset Finsupp.support_tsub
    _ ≤ ∑ j ∈ m.support, m j :=
        Finset.sum_le_sum fun j _ => by
          rw [Finsupp.tsub_apply]
          exact Nat.sub_le _ _

end WeierstrassCoordinates_2

open MvPolynomial WeierstrassCoordinates_2

theorem polynomial_degree_result : bounded_bad_places := by
  intro σ ι s f
  exact ⟨coefficient_complexity_sum_le s f, totalDegree_finsetSum s f⟩

theorem polynomial_coefficient_result : valuation_comparison_11 := by
  intro σ f g
  exact ⟨polynomial_norm_mul_le f g, totalDegree_mul f g⟩

theorem polynomial_derivative_property : simultaneous_place_bound := by
  intro σ i f
  have e : pderiv i f = ∑ m ∈ f.support,
      monomial (m - Finsupp.single i 1) (f.coeff m * (m i : ℤ)) := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [pderiv_monomial]
  rw [e]
  refine ⟨(coefficient_complexity_sum_le _ _).trans ?_, ?_⟩
  · rw [show coefficient_complexity f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    rw [coefficient_complexity_monomial, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ ((exponent_le_total_degree m i).trans (le_totalDegree hm))
  · refine totalDegree_finsetSum_le fun m hm => ?_
    exact (totalDegree_monomial_le _ _).trans ((sum_exponents_tsub_le m (Finsupp.single i 1)).trans (le_totalDegree hm))

theorem effective_valuation_condition_holds : effective_valuation_condition_1 := by
  intro σ τ f lam
  have e : bind₁ lam f = ∑ m ∈ f.support, C (f.coeff m) * ∏ i ∈ m.support, lam i ^ m i := by
    conv_lhs => rw [as_sum f]
    rw [map_sum]
    simp only [bind₁_monomial]
  rw [e]
  refine ⟨fun M hM homogeneous_pred => (coefficient_complexity_sum_le _ _).trans ?_, fun exists_weighted_homogeneous_monic_relation => ?_⟩
  · rw [show coefficient_complexity f = ∑ m ∈ f.support, (f.coeff m).natAbs from rfl, Finset.sum_mul]
    refine Finset.sum_le_sum fun m hm => ?_
    refine (polynomial_norm_mul_le _ _).trans ?_
    rw [coefficient_complexity_constant]
    refine Nat.mul_le_mul_left _ ?_
    calc coefficient_complexity (∏ i ∈ m.support, lam i ^ m i)
        ≤ ∏ i ∈ m.support, coefficient_complexity (lam i ^ m i) := coefficient_complexity_prod_le _ _
      _ ≤ ∏ i ∈ m.support, M ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (coefficient_complexity_pow_le _ _).trans (Nat.pow_le_pow_left (homogeneous_pred i) _))
      _ = M ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ M ^ f.totalDegree := Nat.pow_le_pow_right hM (le_totalDegree hm)
  · refine totalDegree_finsetSum_le fun m hm => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, Nat.zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ i ∈ m.support, (lam i ^ m i).totalDegree
        ≤ ∑ i ∈ m.support, m i :=
          Finset.sum_le_sum fun i _ =>
            (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m i) (exists_weighted_homogeneous_monic_relation i))
      _ ≤ f.totalDegree := le_totalDegree hm

end residue_matrix_condition_6.G
