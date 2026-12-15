import P.ExistsUniformTraceBound_M87425

noncomputable section

namespace w_arith.EffectiveForm_1.PolynomialSpecialization_1

open MvPolynomial
open scoped Classical

variable {σ τ : Type}

def sum_nat_abs_coeff_le (p : MvPolynomial σ ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem homogeneous_vanishing_bound_eq (p : MvPolynomial σ ℤ) : primrec_homogeneous_vanishing_bound p = p.totalDegree + sum_nat_abs_coeff_le p := rfl

theorem coeff_nat_abs_sum_eq_of_support_subset (p : MvPolynomial σ ℤ) {S : Finset (σ →₀ ℕ)} (h : p.support ⊆ S) :
    sum_nat_abs_coeff_le p = ∑ m ∈ S, (p.coeff m).natAbs :=
  Finset.sum_subset h fun m _ hm => by rw [notMem_support_iff.1 hm]; rfl

theorem antitone_sum_additivity (p q : MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (p + q) ≤ sum_nat_abs_coeff_le p + sum_nat_abs_coeff_le q := by
  rw [coeff_nat_abs_sum_eq_of_support_subset (p + q) support_add, coeff_nat_abs_sum_eq_of_support_subset p (S := p.support ∪ q.support) Finset.subset_union_left,
    coeff_nat_abs_sum_eq_of_support_subset q (S := p.support ∪ q.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by simpa using Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem coeff_norm_neg (p : MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (-p) = sum_nat_abs_coeff_le p := by
  rw [coeff_nat_abs_sum_eq_of_support_subset (-p) (S := p.support) (by rw [support_neg])]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_neg, Int.natAbs_neg]

theorem coeff_norm_sub_le (p q : MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (p - q) ≤ sum_nat_abs_coeff_le p + sum_nat_abs_coeff_le q := by
  rw [sub_eq_add_neg, ← coeff_norm_neg q]
  exact antitone_sum_additivity _ _

theorem coeff_mass_monomial (m : σ →₀ ℕ) (a : ℤ) : sum_nat_abs_coeff_le (monomial m a) = a.natAbs := by
  rw [coeff_nat_abs_sum_eq_of_support_subset _ support_monomial_subset, Finset.sum_singleton, coeff_monomial, ite_eq_left rfl]

theorem coeff_norm_sum_le_2 {κ : Type} (S : Finset κ) (f : κ → MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (∑ i ∈ S, f i) ≤ ∑ i ∈ S, sum_nat_abs_coeff_le (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [sum_nat_abs_coeff_le]
  | insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (antitone_sum_additivity _ _).trans (Nat.add_le_add_left ih _)

theorem coeff_norm_variable (i : σ) : sum_nat_abs_coeff_le (X i : MvPolynomial σ ℤ) = 1 := coeff_mass_monomial _ _

theorem coeff_norm_mul_variables (i j : σ) : sum_nat_abs_coeff_le (X i * X j : MvPolynomial σ ℤ) = 1 := by
  rw [X, X, monomial_mul_monomial, coeff_mass_monomial]
  rfl

theorem coeff_norm_rename_le (f : σ → τ) (p : MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (rename f p) ≤ sum_nat_abs_coeff_le p := by
  conv_lhs => rw [p.as_sum, map_sum]
  exact (coeff_norm_sum_le_2 _ _).trans (Finset.sum_le_sum fun m _ => by rw [rename_monomial, coeff_mass_monomial])

theorem vanishing_bound_rename_le (f : σ → τ) (p : MvPolynomial σ ℤ) : primrec_homogeneous_vanishing_bound (rename f p) ≤ primrec_homogeneous_vanishing_bound p :=
  Nat.add_le_add (totalDegree_rename_le f p) (coeff_norm_rename_le f p)

theorem coeff_norm_pderiv_le (i : σ) (p : MvPolynomial σ ℤ) : sum_nat_abs_coeff_le (pderiv i p) ≤ sum_nat_abs_coeff_le p * p.totalDegree := by
  conv_lhs => rw [p.as_sum, map_sum]
  refine (coeff_norm_sum_le_2 _ _).trans ?_
  rw [sum_nat_abs_coeff_le, Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [pderiv_monomial, coeff_mass_monomial, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ ((Finsupp.le_degree i m).trans (le_totalDegree hm))

theorem vanishing_bound_sub_le (p q : MvPolynomial σ ℤ) : primrec_homogeneous_vanishing_bound (p - q) ≤ primrec_homogeneous_vanishing_bound p + primrec_homogeneous_vanishing_bound q := by
  have h1 := totalDegree_sub p q
  have h2 := coeff_norm_sub_le p q
  rw [homogeneous_vanishing_bound_eq, homogeneous_vanishing_bound_eq, homogeneous_vanishing_bound_eq]
  omega

theorem vanishing_bound_variable (i : σ) : primrec_homogeneous_vanishing_bound (X i : MvPolynomial σ ℤ) = 2 := by rw [homogeneous_vanishing_bound_eq, totalDegree_X, coeff_norm_variable]

theorem variable_product_complexity_le (i j : σ) : primrec_homogeneous_vanishing_bound (X i * X j : MvPolynomial σ ℤ) ≤ 3 := by
  have h := totalDegree_mul (X i : MvPolynomial σ ℤ) (X j)
  rw [totalDegree_X, totalDegree_X] at h
  rw [homogeneous_vanishing_bound_eq, coeff_norm_mul_variables]
  omega

end w_arith.EffectiveForm_1.PolynomialSpecialization_1
